module

public import SumOfSquares.Calculus
public import SumOfSquares.Soundness
public import SumOfSquares.Toolkit.Hypercube.Boolean

/-!
# Norm bookkeeping for sums of squares plus an ideal, in powers of a base

The identifiability argument of the small-radius analysis (`BS23/SmallRadius/Ident.lean`) builds
many proofs `SoS.Derives A k 0 Z g`, with no inequality of `A` in any term of the proof (a sum of
squares plus a combination of the equalities of `A`), and must bound their sizes `Z`. Here every
size is a power `W^a` of one base `W ≥ 2`, and the rules of sos-lean are restated with exponents
in `ℕ`: sums (`SoS.Derives.addW`, `SoS.Derives.sumW`), products (`SoS.Derives.mulW`,
`SoS.Derives.mulSOSW`), constants (`SoS.Derives.smulW`), powers (`SoS.Derives.powW`) and
differences of powers (`SoS.Derives.pow_sub_powW`: from `0 ≤ X ≤ Y` to `X^m ≤ Y^m`, the analogue
of `SoS.isSumSq_pow_sub_pow`).

For variables `wᵢ` that are Boolean in `A` (`wᵢ² - wᵢ ∈ A.eq`):

* `wᵢ y^(2r) ≥ 0` (`BS23.SmallRadius.w_mul_pow`), `(1 - wᵢ) y^(2r) ≥ 0`
  (`BS23.SmallRadius.one_sub_w_mul_pow`), `∑_{i ∈ T} wᵢ ≥ 0` (`BS23.SmallRadius.sum_wW`) and
  `|T| - ∑_{i ∈ T} wᵢ ≥ 0` (`BS23.SmallRadius.card_sub_sum_wW`);
* `wᵢ wᵢ' ≥ 0` and `wᵢ (1 - wᵢ') ≥ 0`, in degree `4` (`BS23.SmallRadius.w_mul_w`,
  `BS23.SmallRadius.w_mul_one_sub_w`);
* **Hölder's inequality** `(∑_T wⱼ yⱼ)^(2r) ≤ (∑_T wⱼ)^(2r-1) ∑_T wⱼ yⱼ^(2r)`
  (`BS23.SmallRadius.holder_w`), by substituting `wⱼ` and `yⱼ` into sos-lean's power mean with
  Boolean weights `SoS.Derives.pow_mean_boolean`.
-/

@[expose] public section

/-! ### Powers of a base `W ≥ 2` -/

namespace BS23.SmallRadius

variable {W : ℝ}

theorem pow_le_pow_of_two_le (hW : 2 ≤ W) {a b : ℕ} (h : a ≤ b) : W ^ a ≤ W ^ b :=
  pow_le_pow_right₀ (by linarith) h

theorem pow_nonneg_of_two_le (hW : 2 ≤ W) (a : ℕ) : 0 ≤ W ^ a :=
  pow_nonneg (by linarith) a

theorem one_le_pow_of_two_le (hW : 2 ≤ W) (n : ℕ) : 1 ≤ W ^ n :=
  one_le_pow₀ (by linarith)

/-- `x + y ≤ W^(c + 1)` if `x, y ≤ W^c`. -/
theorem add_le_pow_succ (hW : 2 ≤ W) {x y : ℝ} {c : ℕ} (hx : x ≤ W ^ c) (hy : y ≤ W ^ c) :
    x + y ≤ W ^ (c + 1) := by
  rw [pow_succ]
  nlinarith [pow_nonneg_of_two_le hW c]

/-- A sum over a set of at most `W^c` elements of terms at most `W^a` is at most `W^(a + c)`. -/
theorem sum_le_pow {ι : Type*} (hW : 2 ≤ W) (s : Finset ι) {f : ι → ℝ} {a c : ℕ}
    (hf : ∀ i ∈ s, f i ≤ W ^ a) (hs : (s.card : ℝ) ≤ W ^ c) : ∑ i ∈ s, f i ≤ W ^ (a + c) := by
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, W ^ a := Finset.sum_le_sum hf
    _ = s.card * W ^ a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ W ^ c * W ^ a := mul_le_mul_of_nonneg_right hs (pow_nonneg_of_two_le hW a)
    _ = W ^ (a + c) := by rw [pow_add, mul_comm]

/-- `c ≤ W^e` for a constant `0 ≤ c ≤ 2^e`. -/
theorem le_pow_of_le_two_pow (hW : 2 ≤ W) {c : ℝ} {e : ℕ} (hc : c ≤ 2 ^ e) : c ≤ W ^ e :=
  hc.trans (pow_le_pow_left₀ (by norm_num) hW e)

end BS23.SmallRadius

/-! ### The rules, in powers of `W` -/

namespace SoS.Derives

open MvPolynomial Finset BS23.SmallRadius

variable {σ : Type*} {A : System σ} {W : ℝ} {k k' k₁ k₂ : ℕ} {g g₁ g₂ : MvPolynomial σ ℝ}

theorem monoW (hW : 2 ≤ W) {a a' : ℕ} (h : Derives A k 0 (W ^ a) g) (hk : k ≤ k')
    (ha : a ≤ a') : Derives A k' 0 (W ^ a') g :=
  h.mono hk (pow_le_pow_of_two_le hW ha)

theorem of_isSumSqW (A : System σ) {a : ℕ} (hs : IsSumSq g) (hd : g.totalDegree ≤ k)
    (hn : coeffNorm1 g ≤ W ^ a) : Derives A k 0 (W ^ a) g :=
  of_isSumSq A hs hd hn

theorem addW (hW : 2 ≤ W) {a b e : ℕ} (h₁ : Derives A k 0 (W ^ a) g₁)
    (h₂ : Derives A k 0 (W ^ b) g₂) (ha : a ≤ e) (hb : b ≤ e) :
    Derives A k 0 (W ^ (e + 1)) (g₁ + g₂) :=
  (h₁.add h₂).mono le_rfl
    (add_le_pow_succ hW (pow_le_pow_of_two_le hW ha) (pow_le_pow_of_two_le hW hb))

theorem sumW (hW : 2 ≤ W) {ι : Type*} (T : Finset ι) {g : ι → MvPolynomial σ ℝ} {a c : ℕ}
    (hT : (T.card : ℝ) ≤ W ^ c) (h : ∀ j ∈ T, Derives A k 0 (W ^ a) (g j)) :
    Derives A k 0 (W ^ (a + c)) (∑ j ∈ T, g j) := by
  refine (sum T (Z := fun _ ↦ W ^ a) h).mono le_rfl ?_
  rw [sum_const, nsmul_eq_mul, pow_add, mul_comm (W ^ a)]
  exact mul_le_mul_of_nonneg_right hT (pow_nonneg_of_two_le hW a)

theorem mulW (hW : 2 ≤ W) {a b c e : ℕ} (h₁ : Derives A k₁ 0 (W ^ a) g₁)
    (h₂ : Derives A k₂ 0 (W ^ b) g₂) (_hg₂ : coeffNorm1 g₂ ≤ W ^ c) (hb : b ≤ e) (_hc : c ≤ e) :
    Derives A (k₁ + k₂) 0 (W ^ (a + e + 1)) (g₁ * g₂) := by
  refine (h₁.mul h₂).mono le_rfl ?_
  rw [← pow_add]
  exact pow_le_pow_of_two_le hW (by omega)

theorem mulSOSW (hW : 2 ≤ W) {q : MvPolynomial σ ℝ} {a c : ℕ} (hq : IsSumSq q)
    (hqd : q.totalDegree ≤ k₁) (hqn : coeffNorm1 q ≤ W ^ c) (h : Derives A k₂ 0 (W ^ a) g) :
    Derives A (k₁ + k₂) 0 (W ^ (c + a)) (q * g) := by
  refine (h.mul_left hq).mono (by omega) ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hqn (pow_nonneg_of_two_le hW a)

theorem smulW (hW : 2 ≤ W) {c : ℝ} {a e : ℕ} (hc0 : 0 ≤ c) (hc : c ≤ W ^ e)
    (h : Derives A k 0 (W ^ a) g) : Derives A k 0 (W ^ (e + a)) (C c * g) := by
  refine (h.C_mul hc0).mono le_rfl ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg_of_two_le hW a)

theorem powW (hW : 2 ≤ W) {a c e : ℕ} (h : Derives A k 0 (W ^ a) g)
    (_hg : coeffNorm1 g ≤ W ^ c) (ha : a ≤ e) (_hc : c ≤ e) (r : ℕ) :
    Derives A (r * k) 0 (W ^ ((e + 1) * r)) (g ^ r) := by
  have h' := h.pow r
  rw [mul_zero] at h'
  refine h'.mono le_rfl ?_
  rw [← pow_mul]
  exact pow_le_pow_of_two_le hW (Nat.mul_le_mul_right r (by omega))

/-- `‖Y^m - X^m‖₁ ≤ W^(c m + 1)` when `‖X‖₁, ‖Y‖₁ ≤ W^c`. -/
theorem coeffNorm1_pow_sub_pow_le (hW : 2 ≤ W) {X Y : MvPolynomial σ ℝ} {c : ℕ}
    (hX : coeffNorm1 X ≤ W ^ c) (hY : coeffNorm1 Y ≤ W ^ c) (m : ℕ) :
    coeffNorm1 (Y ^ m - X ^ m) ≤ W ^ (c * m + 1) := by
  have hX' : coeffNorm1 (X ^ m) ≤ W ^ (c * m) := (coeffNorm1_pow_le _ _).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (coeffNorm1_nonneg _) hX m)
  have hY' : coeffNorm1 (Y ^ m) ≤ W ^ (c * m) := (coeffNorm1_pow_le _ _).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (coeffNorm1_nonneg _) hY m)
  exact (coeffNorm1_sub_le _ _).trans (add_le_pow_succ hW hY' hX')

/-- **Powers of an inequality**: if `X ≥ 0` and `Y - X ≥ 0` in degree `k`, with sizes `W^a` and
`W^b` and `‖X‖₁, ‖Y‖₁ ≤ W^c`, then `Y^m - X^m ≥ 0` in degree `m k`, with size `W^(m E)`,
`E = max a b c + 4`. By induction, `Y^(m+1) - X^(m+1) = Y (Y^m - X^m) + (Y - X) X^m`. -/
theorem pow_sub_powW (hW : 2 ≤ W) {X Y : MvPolynomial σ ℝ} {a b c : ℕ}
    (hX : Derives A k 0 (W ^ a) X) (hYX : Derives A k 0 (W ^ b) (Y - X))
    (hXn : coeffNorm1 X ≤ W ^ c) (hYn : coeffNorm1 Y ≤ W ^ c) (m : ℕ) :
    Derives A (m * k) 0 (W ^ (m * (max a (max b c) + 4))) (Y ^ m - X ^ m) := by
  set F := max a (max b c) with hF
  have haF : a ≤ F := by omega
  have hbF : b ≤ F := by omega
  have hcF : c ≤ F := by omega
  have hY : Derives A k 0 (W ^ (F + 1)) Y := by
    have := addW hW hX hYX haF hbF
    rwa [add_sub_cancel] at this
  induction m with
  | zero =>
    simp only [pow_zero, sub_self, zero_mul]
    exact zero A 0 0 zero_le_one
  | succ m ih =>
    have e : Y ^ (m + 1) - X ^ (m + 1) = Y * (Y ^ m - X ^ m) + (Y - X) * X ^ m := by ring
    rw [e]
    have hcm : c * m ≤ m * (F + 4) := by rw [mul_comm]; exact Nat.mul_le_mul_left m (by omega)
    have hFm : (F + 1) * m ≤ m * (F + 4) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left m (by omega)
    have hsucc : (m + 1) * (F + 4) = m * (F + 4) + (F + 4) := by ring
    -- `Y (Y^m - X^m)`.
    have h₁ := mulW hW (e := m * (F + 4) + 1) hY ih (coeffNorm1_pow_sub_pow_le hW hXn hYn m)
      (by omega) (by omega)
    -- `(Y - X) X^m`.
    have hXm := powW hW hX hXn haF hcF m
    have hXmn : coeffNorm1 (X ^ m) ≤ W ^ (c * m) := (coeffNorm1_pow_le _ _).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (coeffNorm1_nonneg _) hXn m)
    have hcm' : c * m ≤ (F + 1) * m := Nat.mul_le_mul_right m (by omega)
    have h₂ := mulW hW (e := (F + 1) * m) hYX hXm hXmn le_rfl hcm'
    have h := addW hW (e := m * (F + 4) + F + 3) h₁ h₂ (by omega) (by omega)
    exact h.mono (by rw [Nat.succ_mul]; omega) (pow_le_pow_of_two_le hW (by omega))

end SoS.Derives

/-! ### Boolean variables -/

namespace BS23.SmallRadius

open MvPolynomial Finset SoS

variable {σ : Type*} {A : System σ} {W : ℝ} {ι : Type*} {wv : ι → σ}

theorem coeffNorm1_X_sq_sub_X (i : σ) : coeffNorm1 (X i ^ 2 - X i : MvPolynomial σ ℝ) ≤ 2 :=
  (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_X_pow, coeffNorm1_X]; norm_num)

theorem totalDegree_X_sq_sub_X_le (i : σ) : (X i ^ 2 - X i : MvPolynomial σ ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X_pow]) (by rw [totalDegree_X]; omega))

theorem coeffNorm1_one_sub_X (i : σ) : coeffNorm1 (1 - X i : MvPolynomial σ ℝ) ≤ 2 :=
  (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_one, coeffNorm1_X]; norm_num)

theorem totalDegree_one_sub_X_le (i : σ) : (1 - X i : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) (by rw [totalDegree_X]))

section Boolean

variable (hbool : ∀ i, X (wv i) ^ 2 - X (wv i) ∈ A.eq)
include hbool

/-- `wᵢ = wᵢ² - (wᵢ² - wᵢ) ≥ 0`, in degree `2` with size `3`. -/
theorem w_nonneg (i : ι) : Derives A 2 0 3 (X (wv i)) := by
  have h₁ := Derives.of_isSumSq A (k := 2) (q := 0) (IsSumSq.sq (X (wv i)))
    (by rw [totalDegree_X_pow]) (coeffNorm1_X_pow (wv i) 2).le
  have h₂ := Derives.ideal (k := 2) (q := 0) (hbool i) (-1)
    (by rw [totalDegree_neg, totalDegree_one, zero_add]; exact totalDegree_X_sq_sub_X_le _)
  refine ((h₁.add h₂).mono le_rfl ?_).congr (by ring)
  rw [coeffNorm1_neg, coeffNorm1_one, one_mul]
  linarith [coeffNorm1_X_sq_sub_X (σ := σ) (wv i)]

/-- `1 - wᵢ = (1 - wᵢ)² - (wᵢ² - wᵢ) ≥ 0`, in degree `2` with size `6`. -/
theorem one_sub_w (i : ι) : Derives A 2 0 6 (1 - X (wv i)) := by
  have h₁ := Derives.of_isSumSq A (k := 2) (q := 0) (IsSumSq.sq (1 - X (wv i)))
    ((totalDegree_pow _ 2).trans (by have := totalDegree_one_sub_X_le (σ := σ) (wv i); omega))
    le_rfl
  have h₂ := Derives.ideal (k := 2) (q := 0) (hbool i) (-1)
    (by rw [totalDegree_neg, totalDegree_one, zero_add]; exact totalDegree_X_sq_sub_X_le _)
  refine ((h₁.add h₂).mono le_rfl ?_).congr (by ring)
  have h4 : coeffNorm1 ((1 - X (wv i) : MvPolynomial σ ℝ) ^ 2) ≤ 4 :=
    (coeffNorm1_pow_le _ 2).trans (by
      have := coeffNorm1_one_sub_X (σ := σ) (wv i)
      have := coeffNorm1_nonneg (1 - X (wv i) : MvPolynomial σ ℝ)
      nlinarith)
  rw [coeffNorm1_neg, coeffNorm1_one, one_mul]
  linarith [coeffNorm1_X_sq_sub_X (σ := σ) (wv i)]

/-- `wᵢ y^(2r) = (wᵢ y^r)² - y^(2r) (wᵢ² - wᵢ) ≥ 0`, for `deg y ≤ e` and `‖y‖₁ ≤ W^c`. -/
theorem w_mul_pow (hW : 2 ≤ W) (i : ι) {y : MvPolynomial σ ℝ} {e c : ℕ}
    (hyd : y.totalDegree ≤ e) (hyn : coeffNorm1 y ≤ W ^ c) (r : ℕ) :
    Derives A (2 * (r * e) + 2) 0 (W ^ (2 * c * r + 2)) (X (wv i) * y ^ (2 * r)) := by
  have hyr : coeffNorm1 (y ^ r) ≤ W ^ (c * r) := (coeffNorm1_pow_le _ _).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (coeffNorm1_nonneg _) hyn r)
  have hyrd : (y ^ r).totalDegree ≤ r * e :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left r hyd)
  have hy2 : coeffNorm1 (y ^ (2 * r)) ≤ W ^ (2 * c * r) := (coeffNorm1_pow_le _ _).trans
    (by
      calc coeffNorm1 y ^ (2 * r) ≤ (W ^ c) ^ (2 * r) :=
            pow_le_pow_left₀ (coeffNorm1_nonneg _) hyn _
        _ = W ^ (2 * c * r) := by rw [← pow_mul]; ring_nf)
  have h₁ := Derives.of_isSumSq A (k := 2 * (r * e) + 2) (q := 0)
    (IsSumSq.sq (X (wv i) * y ^ r)) (by
      refine (totalDegree_pow _ 2).trans ?_
      have := (totalDegree_mul (X (wv i)) (y ^ r)).trans (add_le_add (totalDegree_X (R := ℝ)
        (wv i)).le hyrd)
      omega) le_rfl
  have h₂ := Derives.ideal (k := 2 * (r * e) + 2) (q := 0) (hbool i) (-(y ^ (2 * r))) (by
    rw [totalDegree_neg]
    have h3 : 2 * r * y.totalDegree ≤ 2 * (r * e) := by
      calc 2 * r * y.totalDegree ≤ 2 * r * e := Nat.mul_le_mul_left _ hyd
        _ = 2 * (r * e) := by ring
    have h1 := (totalDegree_pow y (2 * r)).trans h3
    have h2 := totalDegree_X_sq_sub_X_le (σ := σ) (wv i)
    omega)
  refine ((h₁.add h₂).mono le_rfl ?_).congr (by ring)
  have hsq : coeffNorm1 ((X (wv i) * y ^ r) ^ 2) ≤ W ^ (2 * c * r) := by
    refine (coeffNorm1_pow_le _ 2).trans ?_
    have h : coeffNorm1 (X (wv i) * y ^ r) ≤ W ^ (c * r) :=
      (coeffNorm1_mul_le (X (wv i)) (y ^ r)).trans (by rw [coeffNorm1_X, one_mul]; exact hyr)
    calc coeffNorm1 (X (wv i) * y ^ r) ^ 2 ≤ (W ^ (c * r)) ^ 2 :=
          pow_le_pow_left₀ (coeffNorm1_nonneg _) h 2
      _ = W ^ (2 * c * r) := by rw [← pow_mul]; ring_nf
  have hb := coeffNorm1_X_sq_sub_X (σ := σ) (wv i)
  have hW0 := pow_nonneg_of_two_le hW (2 * c * r)
  have hW2 : (4 : ℝ) ≤ W ^ 2 := by nlinarith
  have hp : coeffNorm1 (y ^ (2 * r)) * coeffNorm1 (X (wv i) ^ 2 - X (wv i) : MvPolynomial σ ℝ) ≤
      W ^ (2 * c * r) * 2 :=
    mul_le_mul hy2 hb (coeffNorm1_nonneg _) hW0
  rw [coeffNorm1_neg, pow_add]
  nlinarith

/-- `(1 - wᵢ) y^(2r) ≥ 0`, for `deg y ≤ e` and `‖y‖₁ ≤ W^c`. -/
theorem one_sub_w_mul_pow (hW : 2 ≤ W) (i : ι) {y : MvPolynomial σ ℝ} {e c : ℕ}
    (hyd : y.totalDegree ≤ e) (hyn : coeffNorm1 y ≤ W ^ c) (r : ℕ) :
    Derives A (2 * (r * e) + 2) 0 (W ^ (2 * c * r + 3)) ((1 - X (wv i)) * y ^ (2 * r)) := by
  have hq : IsSumSq (y ^ (2 * r)) := by rw [pow_mul']; exact IsSumSq.sq _
  have hqd : (y ^ (2 * r)).totalDegree ≤ 2 * (r * e) := (totalDegree_pow _ _).trans
    (by
      calc 2 * r * y.totalDegree ≤ 2 * r * e := Nat.mul_le_mul_left _ hyd
        _ = 2 * (r * e) := by ring)
  have hqn : coeffNorm1 (y ^ (2 * r)) ≤ W ^ (2 * c * r) := (coeffNorm1_pow_le _ _).trans
    (by
      calc coeffNorm1 y ^ (2 * r) ≤ (W ^ c) ^ (2 * r) :=
            pow_le_pow_left₀ (coeffNorm1_nonneg _) hyn _
        _ = W ^ (2 * c * r) := by rw [← pow_mul]; ring_nf)
  have h8 : (6 : ℝ) ≤ W ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hW 3
    norm_num at this
    linarith
  have h := Derives.mulSOSW hW hq hqd hqn ((one_sub_w hbool i).mono (Z' := W ^ 3) le_rfl h8)
  exact h.congr (mul_comm _ _)

/-- `∑_{i ∈ T} wᵢ ≥ 0`, for `|T| ≤ W^c`. -/
theorem sum_wW (hW : 2 ≤ W) (T : Finset ι) {c : ℕ} (hT : (T.card : ℝ) ≤ W ^ c) :
    Derives A 2 0 (W ^ (c + 2)) (∑ i ∈ T, X (wv i)) := by
  have h3 : (3 : ℝ) ≤ W ^ 2 := by nlinarith
  refine (Derives.sum T (Z := fun _ ↦ (3 : ℝ)) fun i _ ↦ w_nonneg hbool i).mono le_rfl ?_
  rw [sum_const, nsmul_eq_mul, pow_add, mul_comm (W ^ c)]
  exact mul_le_mul h3 hT (Nat.cast_nonneg _) (pow_nonneg_of_two_le hW 2) |>.trans_eq'
    (by ring)

/-- `|T| - ∑_{i ∈ T} wᵢ ≥ 0`, for `|T| ≤ W^c`. -/
theorem card_sub_sum_wW (hW : 2 ≤ W) (T : Finset ι) {c : ℕ} (hT : (T.card : ℝ) ≤ W ^ c) :
    Derives A 2 0 (W ^ (c + 3)) (C (T.card : ℝ) - ∑ i ∈ T, X (wv i)) := by
  have h6 : (6 : ℝ) ≤ W ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hW 3
    norm_num at this
    linarith
  refine ((Derives.sum T (Z := fun _ ↦ (6 : ℝ)) fun i _ ↦ one_sub_w hbool i).mono le_rfl ?_).congr
    ?_
  · rw [sum_const, nsmul_eq_mul, pow_add, mul_comm (W ^ c)]
    exact mul_le_mul h6 hT (Nat.cast_nonneg _) (pow_nonneg_of_two_le hW 3) |>.trans_eq'
      (by ring)
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, map_natCast]

/-- `wᵢ wᵢ' = (wᵢ wᵢ')² - wᵢ'² (wᵢ² - wᵢ) - wᵢ (wᵢ'² - wᵢ') ≥ 0`, in degree `4` with size `5`. -/
theorem w_mul_w (i i' : ι) : Derives A 4 0 5 (X (wv i) * X (wv i')) := by
  have hXX : coeffNorm1 (X (wv i) * X (wv i') : MvPolynomial σ ℝ) ≤ 1 :=
    (coeffNorm1_mul_le _ _).trans (by rw [coeffNorm1_X, coeffNorm1_X, one_mul])
  have h₁ := Derives.of_isSumSq A (k := 4) (q := 0) (IsSumSq.sq (X (wv i) * X (wv i')))
    ((totalDegree_pow _ 2).trans (by
      have := (totalDegree_mul (X (wv i)) (X (wv i') : MvPolynomial σ ℝ)).trans
        (by rw [totalDegree_X, totalDegree_X])
      omega)) le_rfl
  have h₂ := Derives.ideal (k := 4) (q := 0) (hbool i) (-(X (wv i') ^ 2)) (by
    rw [totalDegree_neg, totalDegree_X_pow]
    have := totalDegree_X_sq_sub_X_le (σ := σ) (wv i)
    omega)
  have h₃ := Derives.ideal (k := 4) (q := 0) (hbool i') (-X (wv i)) (by
    rw [totalDegree_neg, totalDegree_X]
    have := totalDegree_X_sq_sub_X_le (σ := σ) (wv i')
    omega)
  refine (((h₁.add h₂).add h₃).mono le_rfl ?_).congr (by ring)
  have hsq : coeffNorm1 ((X (wv i) * X (wv i') : MvPolynomial σ ℝ) ^ 2) ≤ 1 :=
    (coeffNorm1_pow_le _ 2).trans (pow_le_one₀ (coeffNorm1_nonneg _) hXX)
  rw [coeffNorm1_neg, coeffNorm1_neg, coeffNorm1_X_pow, coeffNorm1_X, one_mul, one_mul]
  linarith [coeffNorm1_X_sq_sub_X (σ := σ) (wv i), coeffNorm1_X_sq_sub_X (σ := σ) (wv i')]

/-- `wᵢ (1 - wᵢ') = (wᵢ (1 - wᵢ'))² - (1 - wᵢ')² (wᵢ² - wᵢ) - wᵢ (wᵢ'² - wᵢ') ≥ 0`, in degree `4`
with size `14`. -/
theorem w_mul_one_sub_w (i i' : ι) : Derives A 4 0 14 (X (wv i) * (1 - X (wv i'))) := by
  have hn : coeffNorm1 (X (wv i) * (1 - X (wv i')) : MvPolynomial σ ℝ) ≤ 2 :=
    (coeffNorm1_mul_le _ _).trans (by rw [coeffNorm1_X, one_mul]; exact coeffNorm1_one_sub_X _)
  have hd : (X (wv i) * (1 - X (wv i')) : MvPolynomial σ ℝ).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by
      rw [totalDegree_X]; have := totalDegree_one_sub_X_le (σ := σ) (wv i'); omega)
  have h₁ := Derives.of_isSumSq A (k := 4) (q := 0) (IsSumSq.sq (X (wv i) * (1 - X (wv i'))))
    ((totalDegree_pow _ 2).trans (by omega)) le_rfl
  have h₂ := Derives.ideal (k := 4) (q := 0) (hbool i) (-((1 - X (wv i')) ^ 2)) (by
    rw [totalDegree_neg]
    have := (totalDegree_pow (1 - X (wv i') : MvPolynomial σ ℝ) 2).trans
      (Nat.mul_le_mul_left 2 (totalDegree_one_sub_X_le (σ := σ) (wv i')))
    have := totalDegree_X_sq_sub_X_le (σ := σ) (wv i)
    omega)
  have h₃ := Derives.ideal (k := 4) (q := 0) (hbool i') (-X (wv i)) (by
    rw [totalDegree_neg, totalDegree_X]
    have := totalDegree_X_sq_sub_X_le (σ := σ) (wv i')
    omega)
  refine (((h₁.add h₂).add h₃).mono le_rfl ?_).congr (by ring)
  have hn0 := coeffNorm1_nonneg (X (wv i) * (1 - X (wv i')) : MvPolynomial σ ℝ)
  have hsq : coeffNorm1 ((X (wv i) * (1 - X (wv i')) : MvPolynomial σ ℝ) ^ 2) ≤ 4 :=
    (coeffNorm1_pow_le _ 2).trans (by nlinarith)
  have h1 := coeffNorm1_one_sub_X (σ := σ) (wv i')
  have h10 := coeffNorm1_nonneg (1 - X (wv i') : MvPolynomial σ ℝ)
  have hsq' : coeffNorm1 ((1 - X (wv i') : MvPolynomial σ ℝ) ^ 2) ≤ 4 :=
    (coeffNorm1_pow_le _ 2).trans (by nlinarith)
  have hb := coeffNorm1_X_sq_sub_X (σ := σ) (wv i)
  have hb' := coeffNorm1_X_sq_sub_X (σ := σ) (wv i')
  have hp : coeffNorm1 ((1 - X (wv i') : MvPolynomial σ ℝ) ^ 2) *
      coeffNorm1 (X (wv i) ^ 2 - X (wv i) : MvPolynomial σ ℝ) ≤ 4 * 2 :=
    mul_le_mul hsq' hb (coeffNorm1_nonneg _) (by norm_num)
  rw [coeffNorm1_neg, coeffNorm1_neg, coeffNorm1_X, one_mul]
  linarith

/-- **Hölder's inequality for Boolean weights**:
`(∑_{j ∈ T} wⱼ yⱼ)^(2r) ≤ (∑_T wⱼ)^(2r-1) ∑_T wⱼ yⱼ^(2r)`, for polynomials `yⱼ` of degree at most
`e ≥ 1` and `‖yⱼ‖₁ ≤ L`, `L ≥ 1`, and `r ≥ 1`: in degree `(4r + 2) e` and size
`L^(4r+2) · 10 r² |T|^(2r)`, by substituting `wⱼ` and `yⱼ` into
`SoS.Derives.pow_mean_boolean`. -/
theorem holder_w (T : Finset ι) (y : ι → MvPolynomial σ ℝ) {e : ℕ} (he : 1 ≤ e)
    (hyd : ∀ j, (y j).totalDegree ≤ e) {L : ℝ} (hL : 1 ≤ L) (hyn : ∀ j, coeffNorm1 (y j) ≤ L)
    {r : ℕ} (hr : 1 ≤ r) :
    Derives A ((4 * r + 2) * e) 0 (L ^ (4 * r + 2) * (10 * (r : ℝ) ^ 2 * (T.card : ℝ) ^ (2 * r)))
      ((∑ j ∈ T, X (wv j)) ^ (2 * r - 1) * ∑ j ∈ T, X (wv j) * y j ^ (2 * r) -
        (∑ j ∈ T, X (wv j) * y j) ^ (2 * r)) := by
  have h := (Derives.pow_mean_boolean T hr).subst
    (Sum.elim (fun j ↦ X (wv j)) y : ι ⊕ ι → MvPolynomial σ ℝ) (e := e) (L := L)
    (fun j ↦ by
      cases j with
      | inl j => simpa using he
      | inr j => simpa using hyd j) hL
    (fun j ↦ by
      cases j with
      | inl j => simpa [coeffNorm1_X] using hL
      | inr j => simpa using hyn j)
  simp only [map_sub, map_mul, map_pow, map_sum, aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  refine h.of_width_zero ?_
  intro f hf
  simp only [System.eq_map, Set.mem_image, mem_booleanSystem] at hf
  obtain ⟨_, ⟨j, -, rfl⟩, rfl⟩ := hf
  simpa using hbool j

end Boolean

end BS23.SmallRadius
