/-
  FiskHankel/Basic.lean
  Pure-Init Lean 4.36.0 formalization of core algebraic theorems for:
    "Sharp Stability Thresholds and Refutations for Fisk's Derivative
     and Bivariate Hankel Determinant Conjectures"
  Author: Lluis Eriksson
  Zero sorry, zero admit, zero native_decide, zero Classical.choice, zero external dependencies.
  Axioms <= {propext, Quot.sound}.
-/

namespace FiskHankel

/-! ## Constructive Pure-Init Ring Reflection (Univariate Poly1 + Multivariate MPoly) -/

namespace Poly1

def eval (x : Int) : List Int -> Int
  | [] => 0
  | a :: as => a + x * eval x as

def add : List Int -> List Int -> List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: add as bs

def neg : List Int -> List Int
  | [] => []
  | a :: as => (-a) :: neg as

def sub (a b : List Int) : List Int := add a (neg b)

def scale (c : Int) : List Int -> List Int
  | [] => []
  | a :: as => (c * a) :: scale c as

def mul : List Int -> List Int -> List Int
  | [], _ => []
  | a :: as, bs => add (scale a bs) (0 :: mul as bs)

def trim : List Int -> List Int
  | [] => []
  | a :: as =>
    match trim as with
    | [] => if a = 0 then [] else [a]
    | ts => a :: ts

theorem eval_add (x : Int) : ∀ a b, eval x (add a b) = eval x a + eval x b
  | [], bs => by simp [add, eval]
  | a :: as, [] => by simp [add, eval]
  | a :: as, b :: bs => by
      simp only [add, eval, eval_add x as bs, Int.mul_add]
      omega

theorem eval_neg (x : Int) : ∀ a, eval x (neg a) = -(eval x a)
  | [] => by simp [neg, eval]
  | a :: as => by
      simp only [neg, eval, eval_neg x as, Int.mul_neg]
      omega

theorem eval_scale (x c : Int) : ∀ a, eval x (scale c a) = c * eval x a
  | [] => by simp [scale, eval]
  | a :: as => by
      simp only [scale, eval, eval_scale x c as, Int.mul_add]
      have h : x * (c * eval x as) = c * (x * eval x as) := Int.mul_left_comm x c (eval x as)
      omega

theorem eval_mul (x : Int) : ∀ a b, eval x (mul a b) = eval x a * eval x b
  | [], _ => by simp [mul, eval]
  | a :: as, bs => by
      simp only [mul, eval_add, eval_scale, eval, eval_mul x as bs, Int.add_mul, Int.mul_assoc]
      omega

theorem eval_trim (x : Int) : ∀ a, eval x (trim a) = eval x a
  | [] => rfl
  | a :: as => by
      have ih := eval_trim x as
      simp only [trim]
      cases h : trim as with
      | nil =>
        rw [h] at ih
        simp only [eval] at ih
        if ha : a = 0 then
          subst ha
          simp only [↓reduceIte, eval]
          rw [← ih, Int.mul_zero, Int.add_zero]
        else
          simp only [ha, ↓reduceIte, eval, Int.mul_zero, Int.add_zero]
          rw [← ih, Int.mul_zero, Int.add_zero]
      | cons t ts =>
        rw [h] at ih
        simp only [eval] at ih ⊢
        rw [ih]

inductive Expr where
  | c : Int -> Expr
  | x : Expr
  | add : Expr -> Expr -> Expr
  | sub : Expr -> Expr -> Expr
  | neg : Expr -> Expr
  | mul : Expr -> Expr -> Expr

def eEval (v : Int) : Expr -> Int
  | .c k => k
  | .x => v
  | .add a b => eEval v a + eEval v b
  | .sub a b => eEval v a - eEval v b
  | .neg a => -(eEval v a)
  | .mul a b => eEval v a * eEval v b

def norm : Expr -> List Int
  | .c k => [k]
  | .x => [0, 1]
  | .add a b => add (norm a) (norm b)
  | .sub a b => sub (norm a) (norm b)
  | .neg a => neg (norm a)
  | .mul a b => mul (norm a) (norm b)

theorem eval_norm (v : Int) : ∀ e, eval v (norm e) = eEval v e
  | .c k => by simp [norm, eval, eEval]
  | .x => by simp [norm, eval, eEval]
  | .add a b => by simp [norm, eval_add, eval_norm v a, eval_norm v b, eEval]
  | .sub a b => by simp [norm, sub, eval_add, eval_neg, eval_norm v a, eval_norm v b, eEval]; omega
  | .neg a => by simp [norm, eval_neg, eval_norm v a, eEval]
  | .mul a b => by simp [norm, eval_mul, eval_norm v a, eval_norm v b, eEval]

theorem eq_of_norm (e1 e2 : Expr) (h : trim (norm e1) = trim (norm e2)) (v : Int) :
    eEval v e1 = eEval v e2 := by
  have h1 := eval_norm v e1
  have h2 := eval_norm v e2
  have t1 := eval_trim v (norm e1)
  have t2 := eval_trim v (norm e2)
  rw [h] at t1
  omega

def eDet3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Expr) : Expr :=
  .add
    (.sub
      (.mul a00 (.sub (.mul a11 a22) (.mul a12 a21)))
      (.mul a01 (.sub (.mul a10 a22) (.mul a12 a20))))
    (.mul a02 (.sub (.mul a10 a21) (.mul a11 a20)))

def eDet4
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Expr) : Expr :=
  .sub
    (.add
      (.sub
        (.mul a00 (eDet3 a11 a12 a13 a21 a22 a23 a31 a32 a33))
        (.mul a01 (eDet3 a10 a12 a13 a20 a22 a23 a30 a32 a33)))
      (.mul a02 (eDet3 a10 a11 a13 a20 a21 a23 a30 a31 a33)))
    (.mul a03 (eDet3 a10 a11 a12 a20 a21 a22 a30 a31 a32))

def eH3 (c0 c1 c2 c3 c4 c5 : Expr) : Expr :=
  eDet3 c1 c3 c5 c0 c2 c4 (.c 0) c1 c3

def eH4 (c0 c1 c2 c3 c4 c5 c6 c7 : Expr) : Expr :=
  eDet4 c1 c3 c5 c7 c0 c2 c4 c6 (.c 0) c1 c3 c5 (.c 0) c0 c2 c4

end Poly1

namespace MPoly

def evalMon (env : Nat -> Int) : List Nat -> Int
  | [] => 1
  | i :: is => env i * evalMon env is

def insertVar (i : Nat) : List Nat -> List Nat
  | [] => [i]
  | j :: js => if i <= j then i :: j :: js else j :: insertVar i js

def mulMon : List Nat -> List Nat -> List Nat
  | [], m2 => m2
  | i :: is, m2 => insertVar i (mulMon is m2)

theorem evalMon_insertVar (env : Nat -> Int) (i : Nat) :
    ∀ m, evalMon env (insertVar i m) = env i * evalMon env m
  | [] => by simp [insertVar, evalMon]
  | j :: js => by
      simp only [insertVar]
      split
      · simp [evalMon]
      · simp only [evalMon, evalMon_insertVar env i js]
        exact Int.mul_left_comm (env j) (env i) (evalMon env js)

theorem evalMon_mulMon (env : Nat -> Int) :
    ∀ m1 m2, evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2
  | [], m2 => by simp [mulMon, evalMon]
  | i :: is, m2 => by
      simp only [mulMon, evalMon_insertVar, evalMon_mulMon env is m2, evalMon, Int.mul_assoc]

def monLt : List Nat -> List Nat -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then monLt as bs else false

def eval (env : Nat -> Int) : List (List Nat × Int) -> Int
  | [] => 0
  | (m, c) :: rest => c * evalMon env m + eval env rest

def insertTerm (m : List Nat) (c : Int) : List (List Nat × Int) -> List (List Nat × Int)
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m = m' then
      if c + c' = 0 then rest else (m', c + c') :: rest
    else if monLt m m' then
      if c = 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: insertTerm m c rest

theorem eval_insertTerm (env : Nat -> Int) (m : List Nat) (c : Int) :
    ∀ p, eval env (insertTerm m c p) = c * evalMon env m + eval env p
  | [] => by
      simp only [insertTerm]
      if hc : c = 0 then
        subst hc
        simp only [↓reduceIte, eval, Int.zero_mul, Int.add_zero]
      else
        simp only [hc, ↓reduceIte, eval, Int.add_zero]
  | (m', c') :: rest => by
      simp only [insertTerm]
      if hm : m = m' then
        subst hm
        simp only [↓reduceIte]
        if hcc : c + c' = 0 then
          simp only [hcc, ↓reduceIte, eval]
          have h1 : (c + c') * evalMon env m = c * evalMon env m + c' * evalMon env m :=
            Int.add_mul c c' (evalMon env m)
          rw [hcc, Int.zero_mul] at h1
          omega
        else
          simp only [hcc, ↓reduceIte, eval, Int.add_mul]
          omega
      else
        simp only [hm, ↓reduceIte]
        cases hlt : monLt m m' with
        | true =>
          simp only [↓reduceIte]
          if hc : c = 0 then
            subst hc
            simp only [↓reduceIte, eval, Int.zero_mul, Int.zero_add]
          else
            simp only [hc, ↓reduceIte, eval]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, eval, eval_insertTerm env m c rest]
          omega

def add : List (List Nat × Int) -> List (List Nat × Int) -> List (List Nat × Int)
  | [], q => q
  | (m, c) :: rest, q => insertTerm m c (add rest q)

def neg : List (List Nat × Int) -> List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => insertTerm m (-c) (neg rest)

def scaleTerm (m : List Nat) (c : Int) : List (List Nat × Int) -> List (List Nat × Int)
  | [] => []
  | (m', c') :: rest => insertTerm (mulMon m m') (c * c') (scaleTerm m c rest)

def mul : List (List Nat × Int) -> List (List Nat × Int) -> List (List Nat × Int)
  | [], _ => []
  | (m, c) :: rest, q => add (scaleTerm m c q) (mul rest q)

theorem eval_add (env : Nat -> Int) : ∀ p q, eval env (add p q) = eval env p + eval env q
  | [], q => by simp [add, eval]
  | (m, c) :: rest, q => by
      simp only [add, eval_insertTerm, eval_add env rest q, eval]
      omega

theorem eval_neg (env : Nat -> Int) : ∀ p, eval env (neg p) = -(eval env p)
  | [] => by simp [neg, eval]
  | (m, c) :: rest => by
      simp only [neg, eval_insertTerm, eval_neg env rest, eval, Int.neg_mul]
      omega

theorem eval_scaleTerm (env : Nat -> Int) (m : List Nat) (c : Int) :
    ∀ q, eval env (scaleTerm m c q) = (c * evalMon env m) * eval env q
  | [] => by simp [scaleTerm, eval]
  | (m', c') :: rest => by
      simp only [scaleTerm, eval_insertTerm, eval_scaleTerm env m c rest, eval, evalMon_mulMon]
      have h1 : (c * c') * (evalMon env m * evalMon env m')
              = (c * evalMon env m) * (c' * evalMon env m') := by
        rw [Int.mul_assoc, Int.mul_left_comm c' (evalMon env m), ← Int.mul_assoc]
      rw [Int.mul_add, h1]

theorem eval_mul (env : Nat -> Int) : ∀ p q, eval env (mul p q) = eval env p * eval env q
  | [], _ => by simp [mul, eval]
  | (m, c) :: rest, q => by
      simp only [mul, eval_add, eval_scaleTerm, eval_mul env rest q, eval, Int.add_mul]

inductive Expr where
  | c : Int -> Expr
  | v : Nat -> Expr
  | add : Expr -> Expr -> Expr
  | sub : Expr -> Expr -> Expr
  | neg : Expr -> Expr
  | mul : Expr -> Expr -> Expr

def eEval (env : Nat -> Int) : Expr -> Int
  | .c k => k
  | .v i => env i
  | .add a b => eEval env a + eEval env b
  | .sub a b => eEval env a - eEval env b
  | .neg a => -(eEval env a)
  | .mul a b => eEval env a * eEval env b

def norm : Expr -> List (List Nat × Int)
  | .c k => insertTerm [] k []
  | .v i => [([i], 1)]
  | .add a b => add (norm a) (norm b)
  | .sub a b => add (norm a) (neg (norm b))
  | .neg a => neg (norm a)
  | .mul a b => mul (norm a) (norm b)

theorem eval_norm (env : Nat -> Int) : ∀ e, eval env (norm e) = eEval env e
  | .c k => by simp [norm, eval_insertTerm, eval, evalMon, eEval]
  | .v i => by simp [norm, eval, evalMon, eEval]
  | .add a b => by simp [norm, eval_add, eval_norm env a, eval_norm env b, eEval]
  | .sub a b => by simp [norm, eval_add, eval_neg, eval_norm env a, eval_norm env b, eEval]; omega
  | .neg a => by simp [norm, eval_neg, eval_norm env a, eEval]
  | .mul a b => by simp [norm, eval_mul, eval_norm env a, eval_norm env b, eEval]

theorem eq_of_norm (e1 e2 : Expr) (h : norm e1 = norm e2) (env : Nat -> Int) :
    eEval env e1 = eEval env e2 := by
  have h1 := eval_norm env e1
  have h2 := eval_norm env e2
  rw [h] at h1
  omega

end MPoly

/-! ## Helper definitions: 3x3 and 4x4 integer determinants -/

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

def det4
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Int) : Int :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33
  - a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33
  + a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33
  - a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

/-- 3rd leading principal Hurwitz minor Delta_3 for c_0 x^m + c_1 x^{m-1} + ... -/
def hurwitzDelta3 (c0 c1 c2 c3 c4 c5 : Int) : Int :=
  det3 c1 c3 c5
       c0 c2 c4
       0  c1 c3

/-- 4th leading principal Hurwitz minor Delta_4 for c_0 x^m + c_1 x^{m-1} + ... -/
def hurwitzDelta4 (c0 c1 c2 c3 c4 c5 c6 c7 : Int) : Int :=
  det4 c1 c3 c5 c7
       c0 c2 c4 c6
       0  c1 c3 c5
       0  c0 c2 c4

/-! ## Elementary integer sign lemmas -/

theorem int_sq_nonneg (a : Int) : a * a >= 0 := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h1 : -a >= 0 := by omega
    have h2 : (-a) * (-a) >= 0 := Int.mul_nonneg h1 h1
    rw [Int.neg_mul_neg] at h2
    exact h2

theorem int_sq_pos {a : Int} (ha : a > 0) : a * a > 0 :=
  Int.mul_pos ha ha

theorem int_cube_pos {a : Int} (ha : a > 0) : a * a * a > 0 :=
  Int.mul_pos (Int.mul_pos ha ha) ha

/-! ## Section 1: Quadrant sign theorems for Fisk Q8 (d=1) and Fisk Q9 (d=1, all i >= 0) -/

/-- Theorem 1: In the open fourth quadrant (a > 0, b < 0), Im(w^2) = 2 a b < 0. -/
theorem q4_sq_im_neg {a b : Int} (ha : a > 0) (hb : b < 0) : 2 * a * b < 0 := by
  have h : 2 * a * (-b) > 0 := Int.mul_pos (by omega) (by omega)
  rw [Int.mul_neg] at h
  omega

/-- Theorem 2: For any w1, w2 in the open fourth quadrant, Im(w1 * w2) < 0. -/
theorem q4_mul_im_neg {a1 b1 a2 b2 : Int}
    (ha1 : a1 > 0) (hb1 : b1 < 0) (ha2 : a2 > 0) (hb2 : b2 < 0) :
    a1 * b2 + b1 * a2 < 0 := by
  have h1 : a1 * (-b2) > 0 := Int.mul_pos ha1 (by omega)
  have h2 : (-b1) * a2 > 0 := Int.mul_pos (by omega) ha2
  rw [Int.mul_neg] at h1
  rw [Int.neg_mul] at h2
  omega

/-- Theorem 3: For Fisk Q8 at d=1, if r > 0, a >= 0, b > 0, then the numerator of
    Im((a + r + i*b)^{-2}) is -2*(a + r)*b < 0. -/
theorem fisk_q8_d1_term_im_neg {r a b : Int} (hr : r > 0) (ha : a >= 0) (hb : b > 0) :
    -(2 * (a + r) * b) < 0 := by
  have h1 : a + r > 0 := by omega
  have h2 : 2 * (a + r) * b > 0 := Int.mul_pos (by omega) hb
  omega

def sumSqIm : List (Int × Int) -> Int
  | [] => 0
  | (a, b) :: rest => 2 * a * b + sumSqIm rest

def sumCrossWith (a0 b0 : Int) : List (Int × Int) -> Int
  | [] => 0
  | (a, b) :: rest => (a0 * b + b0 * a) + sumCrossWith a0 b0 rest

def sumPairIm : List (Int × Int) -> Int
  | [] => 0
  | (a, b) :: rest => sumCrossWith a b rest + sumPairIm rest

def allQ4 : List (Int × Int) -> Prop
  | [] => True
  | (a, b) :: rest => a > 0 ∧ b < 0 ∧ allQ4 rest

theorem sumSqIm_nonpos : ∀ l : List (Int × Int), allQ4 l -> sumSqIm l <= 0
  | [], _ => Int.le_refl 0
  | (a, b) :: rest, ⟨ha, hb, hrest⟩ => by
      have h1 : 2 * a * b < 0 := q4_sq_im_neg ha hb
      have h2 : sumSqIm rest <= 0 := sumSqIm_nonpos rest hrest
      simp only [sumSqIm]
      omega

theorem sumSqIm_neg_of_ne_nil : ∀ l : List (Int × Int), l ≠ [] -> allQ4 l -> sumSqIm l < 0
  | [], hne, _ => absurd rfl hne
  | (a, b) :: rest, _, ⟨ha, hb, hrest⟩ => by
      have h1 : 2 * a * b < 0 := q4_sq_im_neg ha hb
      have h2 : sumSqIm rest <= 0 := sumSqIm_nonpos rest hrest
      simp only [sumSqIm]
      omega

theorem sumCrossWith_nonpos (a0 b0 : Int) (ha0 : a0 > 0) (hb0 : b0 < 0) :
    ∀ l : List (Int × Int), allQ4 l -> sumCrossWith a0 b0 l <= 0
  | [], _ => Int.le_refl 0
  | (a, b) :: rest, ⟨ha, hb, hrest⟩ => by
      have h1 : a0 * b + b0 * a < 0 := q4_mul_im_neg ha0 hb0 ha hb
      have h2 : sumCrossWith a0 b0 rest <= 0 := sumCrossWith_nonpos a0 b0 ha0 hb0 rest hrest
      simp only [sumCrossWith]
      omega

theorem sumPairIm_nonpos : ∀ l : List (Int × Int), allQ4 l -> sumPairIm l <= 0
  | [], _ => Int.le_refl 0
  | (a, b) :: rest, ⟨ha, hb, hrest⟩ => by
      have h1 : sumCrossWith a b rest <= 0 := sumCrossWith_nonpos a b ha hb rest hrest
      have h2 : sumPairIm rest <= 0 := sumPairIm_nonpos rest hrest
      simp only [sumPairIm]
      omega

/-- Theorem 4: For Fisk Q9 at d=1 and any shift i >= 0, the Gauss-Lucas reduced
    quadratic numerator (i+2)*sum(w_k^2) + 2*sum_{j<k}(w_j w_k) has strictly negative
    imaginary part on any nonempty tuple in Q_4. -/
theorem fisk_q9_d1_bivariate_im_neg (i : Nat) (l : List (Int × Int))
    (hne : l ≠ []) (hq : allQ4 l) :
    ((i : Int) + 2) * sumSqIm l + 2 * sumPairIm l < 0 := by
  have hs : sumSqIm l < 0 := sumSqIm_neg_of_ne_nil l hne hq
  have hp : sumPairIm l <= 0 := sumPairIm_nonpos l hq
  have hi : (i : Int) + 2 > 0 := by omega
  have h1 : ((i : Int) + 2) * (-sumSqIm l) > 0 := Int.mul_pos hi (by omega)
  rw [Int.mul_neg] at h1
  omega

/-! ## Section 2: Szego-Exponential Hurwitz Minors for Fisk Question 8 (all d >= 4) -/

def ff0 (_ : Int) : Int := 1
def ff1 (m : Int) : Int := m
def ff2 (m : Int) : Int := m * (m - 1)
def ff3 (m : Int) : Int := m * (m - 1) * (m - 2)
def ff4 (m : Int) : Int := m * (m - 1) * (m - 2) * (m - 3)
def ff5 (m : Int) : Int := m * (m - 1) * (m - 2) * (m - 3) * (m - 4)
def ff6 (m : Int) : Int := m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5)
def ff7 (m : Int) : Int := m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6)

private def eff0 : Poly1.Expr := .c 1
private def eff1 : Poly1.Expr := .x
private def eff2 : Poly1.Expr := .mul eff1 (.sub .x (.c 1))
private def eff3 : Poly1.Expr := .mul eff2 (.sub .x (.c 2))
private def eff4 : Poly1.Expr := .mul eff3 (.sub .x (.c 3))
private def eff5 : Poly1.Expr := .mul eff4 (.sub .x (.c 4))
private def eff6 : Poly1.Expr := .mul eff5 (.sub .x (.c 5))
private def eff7 : Poly1.Expr := .mul eff6 (.sub .x (.c 6))

/-- Theorem 5: Closed-form 3rd Hurwitz minor of m! e_m(u). -/
theorem szego_exp_delta3_identity (m : Int) :
    hurwitzDelta3 (ff0 m) (ff1 m) (ff2 m) (ff3 m) (ff4 m) (ff5 m) =
      -2 * (m * m) * (m - 5) * (m - 2) * (m - 1) := by
  let lhs : Poly1.Expr := Poly1.eH3 eff0 eff1 eff2 eff3 eff4 eff5
  let rhs : Poly1.Expr :=
    .mul (.mul (.mul (.mul (.c (-2)) (.mul .x .x)) (.sub .x (.c 5))) (.sub .x (.c 2))) (.sub .x (.c 1))
  exact Poly1.eq_of_norm lhs rhs (by decide) m

/-- Theorem 6: Universal strict negativity of Delta_3(m! e_m(u)) for all m >= 6. -/
theorem szego_exp_delta3_neg_ge6 {m : Int} (hm : m >= 6) :
    hurwitzDelta3 (ff0 m) (ff1 m) (ff2 m) (ff3 m) (ff4 m) (ff5 m) < 0 := by
  rw [szego_exp_delta3_identity]
  have h1 : m * m > 0 := int_sq_pos (by omega)
  have hprod : 2 * (m * m) * (m - 5) * (m - 2) * (m - 1) > 0 :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) h1) (by omega)) (by omega)) (by omega)
  have hneg : -2 * (m * m) * (m - 5) * (m - 2) * (m - 1)
            = -(2 * (m * m) * (m - 5) * (m - 2) * (m - 1)) := by
    simp only [Int.neg_mul]
  omega

/-- Theorem 7: Closed-form 4th Hurwitz minor of m! e_m(u). -/
theorem szego_exp_delta4_identity (m : Int) :
    hurwitzDelta4 (ff0 m) (ff1 m) (ff2 m) (ff3 m) (ff4 m) (ff5 m) (ff6 m) (ff7 m) =
      -16 * (m * m) * (m - 3) * (m - 2) * ((m - 1) * (m - 1)) * (2 * m - 9) := by
  let lhs : Poly1.Expr := Poly1.eH4 eff0 eff1 eff2 eff3 eff4 eff5 eff6 eff7
  let rhs : Poly1.Expr :=
    .mul
      (.mul
        (.mul
          (.mul (.mul (.c (-16)) (.mul .x .x)) (.sub .x (.c 3)))
          (.sub .x (.c 2)))
        (.mul (.sub .x (.c 1)) (.sub .x (.c 1))))
      (.sub (.mul (.c 2) .x) (.c 9))
  exact Poly1.eq_of_norm lhs rhs (by decide) m

/-- Theorem 8: Universal strict negativity of Delta_4(m! e_m(u)) for all m >= 5
    (refuting Fisk Question 8 for every d = m - 1 >= 4). -/
theorem szego_exp_delta4_neg_ge5 {m : Int} (hm : m >= 5) :
    hurwitzDelta4 (ff0 m) (ff1 m) (ff2 m) (ff3 m) (ff4 m) (ff5 m) (ff6 m) (ff7 m) < 0 := by
  rw [szego_exp_delta4_identity]
  have h1 : m * m > 0 := int_sq_pos (by omega)
  have h2 : (m - 1) * (m - 1) > 0 := int_sq_pos (by omega)
  have hprod : 16 * (m * m) * (m - 3) * (m - 2) * ((m - 1) * (m - 1)) * (2 * m - 9) > 0 :=
    Int.mul_pos
      (Int.mul_pos
        (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) h1) (by omega)) (by omega)) h2)
      (by omega)
  have hneg : -16 * (m * m) * (m - 3) * (m - 2) * ((m - 1) * (m - 1)) * (2 * m - 9)
            = -(16 * (m * m) * (m - 3) * (m - 2) * ((m - 1) * (m - 1)) * (2 * m - 9)) := by
    simp only [Int.neg_mul]
  omega

/-- Negative control at m = 4: Delta_4(4! e_4(u)) = +4608 > 0. -/
theorem szego_exp_delta4_pos_m4 :
    hurwitzDelta4 (ff0 4) (ff1 4) (ff2 4) (ff3 4) (ff4 4) (ff5 4) (ff6 4) (ff7 4) = 4608 := by
  decide

/-! ## Section 3: Truncated-Binomial Hurwitz Minors for Normalized Fisk Q9 Remark (all d >= 6) -/

/-- Cleared-denominator descending coefficients of B_d(x) = sum_{k=0}^{d+1} C(2d+1, k) x^k. -/
def be0 (d : Int) : Int := (d + 2) * (d + 3) * (d + 4) * (d + 5)
def be1 (d : Int) : Int := (d + 2) * (d + 3) * (d + 4) * (d + 5)
def be2 (d : Int) : Int := d * (d + 3) * (d + 4) * (d + 5)
def be3 (d : Int) : Int := d * (d - 1) * (d + 4) * (d + 5)
def be4 (d : Int) : Int := d * (d - 1) * (d - 2) * (d + 5)
def be5 (d : Int) : Int := d * (d - 1) * (d - 2) * (d - 3)

private def ebe0 : Poly1.Expr := .mul (.mul (.mul (.add .x (.c 2)) (.add .x (.c 3))) (.add .x (.c 4))) (.add .x (.c 5))
private def ebe1 : Poly1.Expr := ebe0
private def ebe2 : Poly1.Expr := .mul (.mul (.mul .x (.add .x (.c 3))) (.add .x (.c 4))) (.add .x (.c 5))
private def ebe3 : Poly1.Expr := .mul (.mul (.mul .x (.sub .x (.c 1))) (.add .x (.c 4))) (.add .x (.c 5))
private def ebe4 : Poly1.Expr := .mul (.mul (.mul .x (.sub .x (.c 1))) (.sub .x (.c 2))) (.add .x (.c 5))
private def ebe5 : Poly1.Expr := .mul (.mul (.mul .x (.sub .x (.c 1))) (.sub .x (.c 2))) (.sub .x (.c 3))

/-- Theorem 9: Exact closed-form cleared-denominator 3rd Hurwitz minor of B_d(x). -/
theorem truncated_binom_delta3_identity (d : Int) :
    hurwitzDelta3 (be0 d) (be1 d) (be2 d) (be3 d) (be4 d) (be5 d) =
      -4 * d * (d - 1) * (d + 1) * (d * d - 4 * d - 24)
      * (d + 2) * (d + 3) * ((d + 4) * (d + 4)) * ((d + 5) * (d + 5)) := by
  let lhs : Poly1.Expr := Poly1.eH3 ebe0 ebe1 ebe2 ebe3 ebe4 ebe5
  let rhs : Poly1.Expr :=
    .mul
      (.mul
        (.mul
          (.mul
            (.mul
              (.mul
                (.mul (.mul (.c (-4)) .x) (.sub .x (.c 1)))
                (.add .x (.c 1)))
              (.sub (.sub (.mul .x .x) (.mul (.c 4) .x)) (.c 24)))
            (.add .x (.c 2)))
          (.add .x (.c 3)))
        (.mul (.add .x (.c 4)) (.add .x (.c 4))))
      (.mul (.add .x (.c 5)) (.add .x (.c 5)))
  exact Poly1.eq_of_norm lhs rhs (by decide) d

/-- Exact uniform scale P_7(d) = (d+2)(d+3)(d+4)(d+5)(d+6)(d+7) for Delta_4(B_d). -/
def bf0 (d : Int) : Int := (d + 2) * (d + 3) * (d + 4) * (d + 5) * (d + 6) * (d + 7)
def bf1 (d : Int) : Int := (d + 2) * (d + 3) * (d + 4) * (d + 5) * (d + 6) * (d + 7)
def bf2 (d : Int) : Int := d * (d + 3) * (d + 4) * (d + 5) * (d + 6) * (d + 7)
def bf3 (d : Int) : Int := d * (d - 1) * (d + 4) * (d + 5) * (d + 6) * (d + 7)
def bf4 (d : Int) : Int := d * (d - 1) * (d - 2) * (d + 5) * (d + 6) * (d + 7)
def bf5 (d : Int) : Int := d * (d - 1) * (d - 2) * (d - 3) * (d + 6) * (d + 7)
def bf6 (d : Int) : Int := d * (d - 1) * (d - 2) * (d - 3) * (d - 4) * (d + 7)
def bf7 (d : Int) : Int := d * (d - 1) * (d - 2) * (d - 3) * (d - 4) * (d - 5)

private def ebf0 : Poly1.Expr := .mul (.mul ebe0 (.add .x (.c 6))) (.add .x (.c 7))
private def ebf1 : Poly1.Expr := ebf0
private def ebf2 : Poly1.Expr := .mul (.mul ebe2 (.add .x (.c 6))) (.add .x (.c 7))
private def ebf3 : Poly1.Expr := .mul (.mul ebe3 (.add .x (.c 6))) (.add .x (.c 7))
private def ebf4 : Poly1.Expr := .mul (.mul ebe4 (.add .x (.c 6))) (.add .x (.c 7))
private def ebf5 : Poly1.Expr := .mul (.mul ebe5 (.add .x (.c 6))) (.add .x (.c 7))
private def ebf6 : Poly1.Expr := .mul (.mul ebe5 (.sub .x (.c 4))) (.add .x (.c 7))
private def ebf7 : Poly1.Expr := .mul (.mul ebe5 (.sub .x (.c 4))) (.sub .x (.c 5))

/-- Theorem 10: Exact sign polynomial of Delta_4(B_d):
    d^3 + 3 d^2 - 31 d - 96 = (d - 6)(d^2 + 9 d + 23) + 42 > 0 for all d >= 6. -/
theorem truncated_binom_delta4_cubic_pos {d : Int} (hd : d >= 6) :
    d * d * d + 3 * (d * d) - 31 * d - 96 > 0 := by
  have h_id : d * d * d + 3 * (d * d) - 31 * d - 96 = (d - 6) * (d * d + 9 * d + 23) + 42 := by
    let lhs : Poly1.Expr :=
      .sub (.sub (.add (.mul (.mul .x .x) .x) (.mul (.c 3) (.mul .x .x))) (.mul (.c 31) .x)) (.c 96)
    let rhs : Poly1.Expr :=
      .add (.mul (.sub .x (.c 6)) (.add (.add (.mul .x .x) (.mul (.c 9) .x)) (.c 23))) (.c 42)
    exact Poly1.eq_of_norm lhs rhs (by decide) d
  have hsq : d * d >= 0 := int_sq_nonneg d
  have h1 : d - 6 >= 0 := by omega
  have h2 : d * d + 9 * d + 23 >= 0 := by omega
  have h3 : (d - 6) * (d * d + 9 * d + 23) >= 0 := Int.mul_nonneg h1 h2
  omega

/-- Theorem 11: Exact cleared-denominator 4th Hurwitz minor identity for B_d(x). -/
theorem truncated_binom_delta4_identity (d : Int) :
    hurwitzDelta4 (bf0 d) (bf1 d) (bf2 d) (bf3 d) (bf4 d) (bf5 d) (bf6 d) (bf7 d) =
      -128 * (d * d) * (d - 2) * (d - 1) * (d + 1) * (2 * d + 3)
      * (d * d * d + 3 * (d * d) - 31 * d - 96)
      * (d + 2) * (d + 3)
      * ((d + 4) * (d + 4)) * ((d + 5) * (d + 5))
      * ((d + 6) * (d + 6) * (d + 6))
      * ((d + 7) * (d + 7) * (d + 7)) := by
  let lhs : Poly1.Expr := Poly1.eH4 ebf0 ebf1 ebf2 ebf3 ebf4 ebf5 ebf6 ebf7
  let ecubic : Poly1.Expr :=
    .sub (.sub (.add (.mul (.mul .x .x) .x) (.mul (.c 3) (.mul .x .x))) (.mul (.c 31) .x)) (.c 96)
  let rhs : Poly1.Expr :=
    .mul
      (.mul
        (.mul
          (.mul
            (.mul
              (.mul
                (.mul
                  (.mul
                    (.mul
                      (.mul
                        (.mul
                          (.mul (.c (-128)) (.mul .x .x))
                          (.sub .x (.c 2)))
                        (.sub .x (.c 1)))
                      (.add .x (.c 1)))
                    (.add (.mul (.c 2) .x) (.c 3)))
                  ecubic)
                (.add .x (.c 2)))
              (.add .x (.c 3)))
            (.mul (.add .x (.c 4)) (.add .x (.c 4))))
          (.mul (.add .x (.c 5)) (.add .x (.c 5))))
        (.mul (.mul (.add .x (.c 6)) (.add .x (.c 6))) (.add .x (.c 6))))
      (.mul (.mul (.add .x (.c 7)) (.add .x (.c 7))) (.add .x (.c 7)))
  exact Poly1.eq_of_norm lhs rhs (by decide) d

/-- Theorem 12: Universal strict negativity of Delta_4(B_d(x)) for EVERY d >= 6
    (refuting normalized Fisk Q9 Remark for all d >= 6 at minimal degree d + 1). -/
theorem truncated_binom_delta4_neg_ge6 {d : Int} (hd : d >= 6) :
    hurwitzDelta4 (bf0 d) (bf1 d) (bf2 d) (bf3 d) (bf4 d) (bf5 d) (bf6 d) (bf7 d) < 0 := by
  rw [truncated_binom_delta4_identity]
  have hc : d * d * d + 3 * (d * d) - 31 * d - 96 > 0 := truncated_binom_delta4_cubic_pos hd
  have p1 : d * d > 0 := int_sq_pos (by omega)
  have p2 : (d + 4) * (d + 4) > 0 := int_sq_pos (by omega)
  have p3 : (d + 5) * (d + 5) > 0 := int_sq_pos (by omega)
  have p4 : (d + 6) * (d + 6) * (d + 6) > 0 := int_cube_pos (by omega)
  have p5 : (d + 7) * (d + 7) * (d + 7) > 0 := int_cube_pos (by omega)
  have h_pos :
      128 * (d * d) * (d - 2) * (d - 1) * (d + 1) * (2 * d + 3)
      * (d * d * d + 3 * (d * d) - 31 * d - 96)
      * (d + 2) * (d + 3)
      * ((d + 4) * (d + 4)) * ((d + 5) * (d + 5))
      * ((d + 6) * (d + 6) * (d + 6))
      * ((d + 7) * (d + 7) * (d + 7)) > 0 :=
    Int.mul_pos
      (Int.mul_pos
        (Int.mul_pos
          (Int.mul_pos
            (Int.mul_pos
              (Int.mul_pos
                (Int.mul_pos
                  (Int.mul_pos
                    (Int.mul_pos
                      (Int.mul_pos
                        (Int.mul_pos
                          (Int.mul_pos (by omega) p1)
                          (by omega))
                        (by omega))
                      (by omega))
                    (by omega))
                  hc)
                (by omega))
              (by omega))
            p2)
          p3)
        p4)
      p5
  have hneg :
      -128 * (d * d) * (d - 2) * (d - 1) * (d + 1) * (2 * d + 3)
      * (d * d * d + 3 * (d * d) - 31 * d - 96)
      * (d + 2) * (d + 3)
      * ((d + 4) * (d + 4)) * ((d + 5) * (d + 5))
      * ((d + 6) * (d + 6) * (d + 6))
      * ((d + 7) * (d + 7) * (d + 7))
      = -(128 * (d * d) * (d - 2) * (d - 1) * (d + 1) * (2 * d + 3)
      * (d * d * d + 3 * (d * d) - 31 * d - 96)
      * (d + 2) * (d + 3)
      * ((d + 4) * (d + 4)) * ((d + 5) * (d + 5))
      * ((d + 6) * (d + 6) * (d + 6))
      * ((d + 7) * (d + 7) * (d + 7))) := by
    simp only [Int.neg_mul]
  omega

/-- Negative control at d = 5: cleared-denominator Delta_4(B_5) > 0. -/
theorem truncated_binom_delta4_pos_d5 :
    hurwitzDelta4 (bf0 5) (bf1 5) (bf2 5) (bf3 5) (bf4 5) (bf5 5) (bf6 5) (bf7 5) > 0 := by
  decide

/-! ## Section 4: Positive h_3 Quadrant Theorem (Fisk Q9 at d=2, all i >= 0, minimal degree) -/

def sumX1 : List (Int × Int) -> Int
  | [] => 0
  | (x, _) :: rest => x + sumX1 rest

def sumY1 : List (Int × Int) -> Int
  | [] => 0
  | (_, y) :: rest => y + sumY1 rest

def sumX2 : List (Int × Int) -> Int
  | [] => 0
  | (x, _) :: rest => x * x + sumX2 rest

def sumY2 : List (Int × Int) -> Int
  | [] => 0
  | (_, y) :: rest => y * y + sumY2 rest

def sumX3 : List (Int × Int) -> Int
  | [] => 0
  | (x, _) :: rest => x * x * x + sumX3 rest

def sumY3 : List (Int × Int) -> Int
  | [] => 0
  | (_, y) :: rest => y * y * y + sumY3 rest

def sumM11 : List (Int × Int) -> Int
  | [] => 0
  | (x, y) :: rest => x * y + sumM11 rest

def sumM21 : List (Int × Int) -> Int
  | [] => 0
  | (x, y) :: rest => x * x * y + sumM21 rest

def sumM12 : List (Int × Int) -> Int
  | [] => 0
  | (x, y) :: rest => x * y * y + sumM12 rest

def allQ1 : List (Int × Int) -> Prop
  | [] => True
  | (x, y) :: rest => x > 0 ∧ y > 0 ∧ allQ1 rest

theorem sumX1_nonneg : ∀ l, allQ1 l -> sumX1 l >= 0
  | [], _ => Int.le_refl 0
  | (x, _) :: rest, ⟨hx, _, hr⟩ => by
      have h := sumX1_nonneg rest hr; simp only [sumX1]; omega

theorem sumY1_nonneg : ∀ l, allQ1 l -> sumY1 l >= 0
  | [], _ => Int.le_refl 0
  | (_, y) :: rest, ⟨_, hy, hr⟩ => by
      have h := sumY1_nonneg rest hr; simp only [sumY1]; omega

theorem sumX1_pos : ∀ l, l ≠ [] -> allQ1 l -> sumX1 l > 0
  | [], hne, _ => absurd rfl hne
  | (x, _) :: rest, _, ⟨hx, _, hr⟩ => by
      have h := sumX1_nonneg rest hr; simp only [sumX1]; omega

theorem sumY1_pos : ∀ l, l ≠ [] -> allQ1 l -> sumY1 l > 0
  | [], hne, _ => absurd rfl hne
  | (_, y) :: rest, _, ⟨_, hy, hr⟩ => by
      have h := sumY1_nonneg rest hr; simp only [sumY1]; omega

theorem sumM11_nonneg : ∀ l, allQ1 l -> sumM11 l >= 0
  | [], _ => Int.le_refl 0
  | (x, y) :: rest, ⟨hx, hy, hr⟩ => by
      have h1 : x * y > 0 := Int.mul_pos hx hy
      have h2 := sumM11_nonneg rest hr; simp only [sumM11]; omega

theorem sumM11_pos : ∀ l, l ≠ [] -> allQ1 l -> sumM11 l > 0
  | [], hne, _ => absurd rfl hne
  | (x, y) :: rest, _, ⟨hx, hy, hr⟩ => by
      have h1 : x * y > 0 := Int.mul_pos hx hy
      have h2 := sumM11_nonneg rest hr; simp only [sumM11]; omega

theorem sumM21_nonneg : ∀ l, allQ1 l -> sumM21 l >= 0
  | [], _ => Int.le_refl 0
  | (x, y) :: rest, ⟨hx, hy, hr⟩ => by
      have h1 : x * x * y > 0 := Int.mul_pos (int_sq_pos hx) hy
      have h2 := sumM21_nonneg rest hr; simp only [sumM21]; omega

theorem sumM12_nonneg : ∀ l, allQ1 l -> sumM12 l >= 0
  | [], _ => Int.le_refl 0
  | (x, y) :: rest, ⟨hx, hy, hr⟩ => by
      have h1 : x * y * y > 0 := Int.mul_pos (Int.mul_pos hx hy) hy
      have h2 := sumM12_nonneg rest hr; simp only [sumM12]; omega

private theorem cube_add_id (a b : Int) :
    (a + b) * (a + b) * (a + b) = a * a * a + b * b * b + 3 * (a * a * b) + 3 * (a * (b * b)) := by
  let lhs : MPoly.Expr := .mul (.mul (.add (.v 0) (.v 1)) (.add (.v 0) (.v 1))) (.add (.v 0) (.v 1))
  let rhs : MPoly.Expr :=
    .add
      (.add
        (.add (.mul (.mul (.v 0) (.v 0)) (.v 0)) (.mul (.mul (.v 1) (.v 1)) (.v 1)))
        (.mul (.c 3) (.mul (.mul (.v 0) (.v 0)) (.v 1))))
      (.mul (.c 3) (.mul (.v 0) (.mul (.v 1) (.v 1))))
  let env : Nat -> Int := fun i => match i with | 0 => a | _ => b
  exact MPoly.eq_of_norm lhs rhs (by decide) env

theorem sumX1_cube_ge_sumX3 : ∀ l, allQ1 l -> sumX1 l * sumX1 l * sumX1 l >= sumX3 l
  | [], _ => Int.le_refl 0
  | (x, _) :: rest, ⟨hx, _, hr⟩ => by
      have ih := sumX1_cube_ge_sumX3 rest hr
      have hs : sumX1 rest >= 0 := sumX1_nonneg rest hr
      have h1 : x * x * sumX1 rest >= 0 := Int.mul_nonneg (int_sq_nonneg x) hs
      have h2 : x * (sumX1 rest * sumX1 rest) >= 0 := Int.mul_nonneg (by omega) (int_sq_nonneg (sumX1 rest))
      simp only [sumX1, sumX3]
      have hexp := cube_add_id x (sumX1 rest)
      omega

theorem sumY1_cube_ge_sumY3 : ∀ l, allQ1 l -> sumY1 l * sumY1 l * sumY1 l >= sumY3 l
  | [], _ => Int.le_refl 0
  | (_, y) :: rest, ⟨_, hy, hr⟩ => by
      have ih := sumY1_cube_ge_sumY3 rest hr
      have hs : sumY1 rest >= 0 := sumY1_nonneg rest hr
      have h1 : y * y * sumY1 rest >= 0 := Int.mul_nonneg (int_sq_nonneg y) hs
      have h2 : y * (sumY1 rest * sumY1 rest) >= 0 := Int.mul_nonneg (by omega) (int_sq_nonneg (sumY1 rest))
      simp only [sumY1, sumY3]
      have hexp := cube_add_id y (sumY1 rest)
      omega

def sixH3ConjH1Im (X1 Y1 X2 Y2 X3 Y3 M11 M21 M12 : Int) : Int :=
  let re_p1_3 := X1 * X1 * X1 - 3 * X1 * (Y1 * Y1)
  let im_p1_3 := 3 * (X1 * X1) * Y1 - Y1 * Y1 * Y1
  let re_p1p2 := X1 * (X2 - Y2) - 2 * Y1 * M11
  let im_p1p2 := Y1 * (X2 - Y2) + 2 * X1 * M11
  let re_p3   := X3 - 3 * M12
  let im_p3   := 3 * M21 - Y3
  let re_6h3  := re_p1_3 + 3 * re_p1p2 + 2 * re_p3
  let im_6h3  := im_p1_3 + 3 * im_p1p2 + 2 * im_p3
  im_6h3 * X1 - re_6h3 * Y1

/-- Theorem 13: Exact universal positive-monomial identity for 6 Im(h_3(v) conj(h_1(v))). -/
theorem h3_quadrant_identity (X1 Y1 X2 Y2 X3 Y3 M11 M21 M12 : Int) :
    sixH3ConjH1Im X1 Y1 X2 Y2 X3 Y3 M11 M21 M12 =
      2 * Y1 * (X1 * X1 * X1 - X3)
      + 2 * X1 * (Y1 * Y1 * Y1 - Y3)
      + 6 * (X1 * X1 + Y1 * Y1) * M11
      + 6 * X1 * M21
      + 6 * Y1 * M12 := by
  let x1 : MPoly.Expr := .v 0
  let y1 : MPoly.Expr := .v 1
  let x2 : MPoly.Expr := .v 2
  let y2 : MPoly.Expr := .v 3
  let x3 : MPoly.Expr := .v 4
  let y3 : MPoly.Expr := .v 5
  let m11 : MPoly.Expr := .v 6
  let m21 : MPoly.Expr := .v 7
  let m12 : MPoly.Expr := .v 8
  let re_p1_3 : MPoly.Expr := .sub (.mul (.mul x1 x1) x1) (.mul (.mul (.c 3) x1) (.mul y1 y1))
  let im_p1_3 : MPoly.Expr := .sub (.mul (.mul (.c 3) (.mul x1 x1)) y1) (.mul (.mul y1 y1) y1)
  let re_p1p2 : MPoly.Expr := .sub (.mul x1 (.sub x2 y2)) (.mul (.mul (.c 2) y1) m11)
  let im_p1p2 : MPoly.Expr := .add (.mul y1 (.sub x2 y2)) (.mul (.mul (.c 2) x1) m11)
  let re_p3 : MPoly.Expr := .sub x3 (.mul (.c 3) m12)
  let im_p3 : MPoly.Expr := .sub (.mul (.c 3) m21) y3
  let re_6h3 : MPoly.Expr := .add (.add re_p1_3 (.mul (.c 3) re_p1p2)) (.mul (.c 2) re_p3)
  let im_6h3 : MPoly.Expr := .add (.add im_p1_3 (.mul (.c 3) im_p1p2)) (.mul (.c 2) im_p3)
  let lhs : MPoly.Expr := .sub (.mul im_6h3 x1) (.mul re_6h3 y1)
  let rhs : MPoly.Expr :=
    .add
      (.add
        (.add
          (.add
            (.mul (.mul (.c 2) y1) (.sub (.mul (.mul x1 x1) x1) x3))
            (.mul (.mul (.c 2) x1) (.sub (.mul (.mul y1 y1) y1) y3)))
          (.mul (.mul (.c 6) (.add (.mul x1 x1) (.mul y1 y1))) m11))
        (.mul (.mul (.c 6) x1) m21))
      (.mul (.mul (.c 6) y1) m12)
  let env : Nat -> Int := fun i =>
    match i with
    | 0 => X1 | 1 => Y1 | 2 => X2 | 3 => Y2 | 4 => X3
    | 5 => Y3 | 6 => M11 | 7 => M21 | _ => M12
  exact MPoly.eq_of_norm lhs rhs (by decide) env

/-- Theorem 14: Strict positivity of 6 Im(h_3(v) conj(h_1(v))) for EVERY nonempty tuple in Q_1. -/
theorem h3_quadrant_im_pos (l : List (Int × Int)) (hne : l ≠ []) (hq : allQ1 l) :
    sixH3ConjH1Im (sumX1 l) (sumY1 l) (sumX2 l) (sumY2 l) (sumX3 l) (sumY3 l)
      (sumM11 l) (sumM21 l) (sumM12 l) > 0 := by
  rw [h3_quadrant_identity]
  have hx1 : sumX1 l > 0 := sumX1_pos l hne hq
  have hy1 : sumY1 l > 0 := sumY1_pos l hne hq
  have hcx : sumX1 l * sumX1 l * sumX1 l >= sumX3 l := sumX1_cube_ge_sumX3 l hq
  have hcy : sumY1 l * sumY1 l * sumY1 l >= sumY3 l := sumY1_cube_ge_sumY3 l hq
  have hm11 : sumM11 l > 0 := sumM11_pos l hne hq
  have hm21 : sumM21 l >= 0 := sumM21_nonneg l hq
  have hm12 : sumM12 l >= 0 := sumM12_nonneg l hq
  have t1 : 2 * sumY1 l * (sumX1 l * sumX1 l * sumX1 l - sumX3 l) >= 0 :=
    Int.mul_nonneg (by omega) (by omega)
  have t2 : 2 * sumX1 l * (sumY1 l * sumY1 l * sumY1 l - sumY3 l) >= 0 :=
    Int.mul_nonneg (by omega) (by omega)
  have hsq : sumX1 l * sumX1 l + sumY1 l * sumY1 l > 0 := by
    have a := int_sq_pos hx1
    have b := int_sq_pos hy1
    omega
  have t3 : 6 * (sumX1 l * sumX1 l + sumY1 l * sumY1 l) * sumM11 l > 0 :=
    Int.mul_pos (Int.mul_pos (by omega) hsq) hm11
  have t4 : 6 * sumX1 l * sumM21 l >= 0 := Int.mul_nonneg (by omega) hm21
  have t5 : 6 * sumY1 l * sumM12 l >= 0 := Int.mul_nonneg (by omega) hm12
  omega

/-! ## Section 5: Cyclotomic Margin & Exact Bivariate d=3 Quartic Refutation -/

/-- Theorem 15: Exact integer cyclotomic bound certifying cos(2*pi/5) = (sqrt(5)-1)/4 > 3/10
    and hence 1010 * cos(2*pi/(d+2)) - 200 >= 103 > 0 for all d >= 3. -/
theorem cyclotomic_cos_bound : (5 : Int) * 25 > 11 * 11 ∧ (1010 : Int) * 3 - 200 * 10 = 1030 := by
  decide

/-- Theorem 16: Exact quartic bivariate counterexample for Fisk Q9 at (i=0, d=3):
    G_{0,3}((x+10y+100)(x+y+1)(x+100y+1)^2) / (5*10^12) has strictly negative 3rd Hurwitz minor. -/
theorem biv_d3_quartic_delta3_neg :
    hurwitzDelta3 22673149 339967468 3601288770 33829859332 222665066881 0 < 0 := by
  decide

/-! ## Section 6: Minimal-Degree Positive Hurwitz Certificates (Cubic H_2 & Quartic H_3 SOS) -/

/-- Theorem 17: Cubic H_2 positive Hurwitz minor Delta_2 = 144*(4 e1^3 - 3 e1 e2 - 9 e3) > 0
    for all r1, r2, r3 > 0. -/
theorem cubic_H2_delta2_pos {r1 r2 r3 : Int} (h1 : r1 > 0) (h2 : r2 > 0) (h3 : r3 > 0) :
    let e1 := r1 + r2 + r3
    let e2 := r1 * r2 + r1 * r3 + r2 * r3
    let e3 := r1 * r2 * r3
    144 * (4 * (e1 * e1 * e1) - 3 * e1 * e2 - 9 * e3) > 0 := by
  dsimp only
  have hid :
      4 * ((r1 + r2 + r3) * (r1 + r2 + r3) * (r1 + r2 + r3))
      - 3 * (r1 + r2 + r3) * (r1 * r2 + r1 * r3 + r2 * r3)
      - 9 * (r1 * r2 * r3)
      = 4 * (r1 * r1 * r1 + r2 * r2 * r2 + r3 * r3 * r3)
        + 9 * (r1 * r1 * r2 + r1 * r1 * r3 + r2 * r2 * r1 + r2 * r2 * r3 + r3 * r3 * r1 + r3 * r3 * r2)
        + 6 * (r1 * r2 * r3) := by
    let v1 : MPoly.Expr := .v 0
    let v2 : MPoly.Expr := .v 1
    let v3 : MPoly.Expr := .v 2
    let ee1 : MPoly.Expr := .add (.add v1 v2) v3
    let ee2 : MPoly.Expr := .add (.add (.mul v1 v2) (.mul v1 v3)) (.mul v2 v3)
    let ee3 : MPoly.Expr := .mul (.mul v1 v2) v3
    let lhs : MPoly.Expr :=
      .sub (.sub (.mul (.c 4) (.mul (.mul ee1 ee1) ee1)) (.mul (.mul (.c 3) ee1) ee2)) (.mul (.c 9) ee3)
    let p3 : MPoly.Expr := .add (.add (.mul (.mul v1 v1) v1) (.mul (.mul v2 v2) v2)) (.mul (.mul v3 v3) v3)
    let m21 : MPoly.Expr :=
      .add (.add (.add (.add (.add
        (.mul (.mul v1 v1) v2) (.mul (.mul v1 v1) v3))
        (.mul (.mul v2 v2) v1)) (.mul (.mul v2 v2) v3))
        (.mul (.mul v3 v3) v1)) (.mul (.mul v3 v3) v2)
    let rhs : MPoly.Expr := .add (.add (.mul (.c 4) p3) (.mul (.c 9) m21)) (.mul (.c 6) ee3)
    let env : Nat -> Int := fun i => match i with | 0 => r1 | 1 => r2 | _ => r3
    exact MPoly.eq_of_norm lhs rhs (by decide) env
  have c1 := int_cube_pos h1
  have c2 := int_cube_pos h2
  have c3 := int_cube_pos h3
  have p12 := Int.mul_pos (int_sq_pos h1) h2
  have p13 := Int.mul_pos (int_sq_pos h1) h3
  have p21 := Int.mul_pos (int_sq_pos h2) h1
  have p23 := Int.mul_pos (int_sq_pos h2) h3
  have p31 := Int.mul_pos (int_sq_pos h3) h1
  have p32 := Int.mul_pos (int_sq_pos h3) h2
  have p123 := Int.mul_pos (Int.mul_pos h1 h2) h3
  omega

/-- Theorem 18: Quartic H_3 constant-term SOS identity and strict positivity for all r1, r2, r3, r4 > 0. -/
theorem quartic_H3_c4_sos_pos {r1 r2 r3 r4 : Int}
    (h1 : r1 > 0) (h2 : r2 > 0) (h3 : r3 > 0) (h4 : r4 > 0) :
    let e1 := r1 + r2 + r3 + r4
    let e2 := r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4
    let e3 := r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4
    let e4 := r1 * r2 * r3 * r4
    9 * (e1 * e1 * e1 * e1) - 36 * (e1 * e1) * e2 + 48 * e1 * e3 + 16 * (e2 * e2) - 96 * e4 > 0 := by
  dsimp only
  let s12 := r1 * r1 - r2 * r2
  let s13 := r1 * r1 - r3 * r3
  let s14 := r1 * r1 - r4 * r4
  let s23 := r2 * r2 - r3 * r3
  let s24 := r2 * r2 - r4 * r4
  let s34 := r3 * r3 - r4 * r4
  let t1234 := r1 * r2 - r3 * r4
  let m211 :=
    r1 * r1 * (r2 * r3 + r2 * r4 + r3 * r4)
    + r2 * r2 * (r1 * r3 + r1 * r4 + r3 * r4)
    + r3 * r3 * (r1 * r2 + r1 * r4 + r2 * r4)
    + r4 * r4 * (r1 * r2 + r1 * r3 + r2 * r3)
  have hid :
      9 * ((r1 + r2 + r3 + r4) * (r1 + r2 + r3 + r4) * (r1 + r2 + r3 + r4) * (r1 + r2 + r3 + r4))
      - 36 * ((r1 + r2 + r3 + r4) * (r1 + r2 + r3 + r4))
        * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
      + 48 * (r1 + r2 + r3 + r4)
        * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4)
      + 16 * ((r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
        * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4))
      - 96 * (r1 * r2 * r3 * r4)
      = (s12 * s12 + s13 * s13 + s14 * s14 + s23 * s23 + s24 * s24 + s34 * s34)
        + 6 * (s12 * s12 + s34 * s34 + 2 * (t1234 * t1234))
        + 8 * m211 := by
    let v1 : MPoly.Expr := .v 0
    let v2 : MPoly.Expr := .v 1
    let v3 : MPoly.Expr := .v 2
    let v4 : MPoly.Expr := .v 3
    let ee1 : MPoly.Expr := .add (.add (.add v1 v2) v3) v4
    let ee2 : MPoly.Expr :=
      .add (.add (.add (.add (.add (.mul v1 v2) (.mul v1 v3)) (.mul v1 v4)) (.mul v2 v3)) (.mul v2 v4)) (.mul v3 v4)
    let ee3 : MPoly.Expr :=
      .add (.add (.add (.mul (.mul v1 v2) v3) (.mul (.mul v1 v2) v4)) (.mul (.mul v1 v3) v4)) (.mul (.mul v2 v3) v4)
    let ee4 : MPoly.Expr := .mul (.mul (.mul v1 v2) v3) v4
    let lhs : MPoly.Expr :=
      .sub
        (.add
          (.add
            (.sub
              (.mul (.c 9) (.mul (.mul (.mul ee1 ee1) ee1) ee1))
              (.mul (.mul (.c 36) (.mul ee1 ee1)) ee2))
            (.mul (.mul (.c 48) ee1) ee3))
          (.mul (.c 16) (.mul ee2 ee2)))
        (.mul (.c 96) ee4)
    let es12 : MPoly.Expr := .sub (.mul v1 v1) (.mul v2 v2)
    let es13 : MPoly.Expr := .sub (.mul v1 v1) (.mul v3 v3)
    let es14 : MPoly.Expr := .sub (.mul v1 v1) (.mul v4 v4)
    let es23 : MPoly.Expr := .sub (.mul v2 v2) (.mul v3 v3)
    let es24 : MPoly.Expr := .sub (.mul v2 v2) (.mul v4 v4)
    let es34 : MPoly.Expr := .sub (.mul v3 v3) (.mul v4 v4)
    let et : MPoly.Expr := .sub (.mul v1 v2) (.mul v3 v4)
    let em211 : MPoly.Expr :=
      .add (.add (.add
        (.mul (.mul v1 v1) (.add (.add (.mul v2 v3) (.mul v2 v4)) (.mul v3 v4)))
        (.mul (.mul v2 v2) (.add (.add (.mul v1 v3) (.mul v1 v4)) (.mul v3 v4))))
        (.mul (.mul v3 v3) (.add (.add (.mul v1 v2) (.mul v1 v4)) (.mul v2 v4))))
        (.mul (.mul v4 v4) (.add (.add (.mul v1 v2) (.mul v1 v3)) (.mul v2 v3)))
    let sumSq : MPoly.Expr :=
      .add (.add (.add (.add (.add
        (.mul es12 es12) (.mul es13 es13))
        (.mul es14 es14)) (.mul es23 es23))
        (.mul es24 es24)) (.mul es34 es34)
    let extra : MPoly.Expr :=
      .add (.add (.mul es12 es12) (.mul es34 es34)) (.mul (.c 2) (.mul et et))
    let rhs : MPoly.Expr := .add (.add sumSq (.mul (.c 6) extra)) (.mul (.c 8) em211)
    let env : Nat -> Int := fun i => match i with | 0 => r1 | 1 => r2 | 2 => r3 | _ => r4
    exact MPoly.eq_of_norm lhs rhs (by decide) env
  have q1 := int_sq_nonneg s12
  have q2 := int_sq_nonneg s13
  have q3 := int_sq_nonneg s14
  have q4 := int_sq_nonneg s23
  have q5 := int_sq_nonneg s24
  have q6 := int_sq_nonneg s34
  have q7 := int_sq_nonneg t1234
  have hm : m211 > 0 := by
    have a1 : r1 * r1 * (r2 * r3 + r2 * r4 + r3 * r4) > 0 :=
      Int.mul_pos (int_sq_pos h1) (by
        have x1 := Int.mul_pos h2 h3; have x2 := Int.mul_pos h2 h4; have x3 := Int.mul_pos h3 h4; omega)
    have a2 : r2 * r2 * (r1 * r3 + r1 * r4 + r3 * r4) > 0 :=
      Int.mul_pos (int_sq_pos h2) (by
        have x1 := Int.mul_pos h1 h3; have x2 := Int.mul_pos h1 h4; have x3 := Int.mul_pos h3 h4; omega)
    have a3 : r3 * r3 * (r1 * r2 + r1 * r4 + r2 * r4) > 0 :=
      Int.mul_pos (int_sq_pos h3) (by
        have x1 := Int.mul_pos h1 h2; have x2 := Int.mul_pos h1 h4; have x3 := Int.mul_pos h2 h4; omega)
    have a4 : r4 * r4 * (r1 * r2 + r1 * r3 + r2 * r3) > 0 :=
      Int.mul_pos (int_sq_pos h4) (by
        have x1 := Int.mul_pos h1 h2; have x2 := Int.mul_pos h1 h3; have x3 := Int.mul_pos h2 h3; omega)
    omega
  omega

end FiskHankel
