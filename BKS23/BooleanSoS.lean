module

public import SumOfSquares.Toolkit.Hypercube.Stirling

/-!
# Boolean variables in sum-of-squares proofs

The facts about Boolean variables that the certificates of [BKS23] use, as proofs in the canonical
form of the sum-of-squares library (`SoS.Derives`, `SoS.DerivesEq`), from a system whose
equalities include `xᵢ² = xᵢ` for every variable (`BKS23.Boolean`):

* `x_S² = x_S` for the monomial `x_S = ∏_{i ∈ S} xᵢ` of a set `S` (`BKS23.Boolean.sq_sub`), and
  `x_S ≥ 0`, `x_S x_T ≥ 0` (`BKS23.Boolean.nonneg`, `BKS23.Boolean.mul_nonneg`);
* products of literals `xᵢ` and `1 - xᵢ` are nonnegative (`BKS23.Boolean.litProd_nonneg`).

Sizes are bounded by powers of a size parameter `W ≥ 2` (`BKS23.sum_le_pow` and its companions):
sums and products of such bounds are again powers.
-/

@[expose] public section

namespace BKS23

open SoS MvPolynomial Finset

variable {σ : Type*}

/-! ### Bounds as powers of a size parameter -/

section Pow

variable {W : ℝ}

theorem pow_le_pow_of_two_le (hW : 2 ≤ W) {a b : ℕ} (h : a ≤ b) : W ^ a ≤ W ^ b :=
  pow_le_pow_right₀ (by linarith) h

theorem pow_nonneg_of_two_le (hW : 2 ≤ W) (a : ℕ) : 0 ≤ W ^ a :=
  pow_nonneg (by linarith) a

theorem le_pow_of_two_le (hW : 2 ≤ W) {n : ℕ} (hn : 1 ≤ n) : W ≤ W ^ n :=
  (pow_one W).symm.le.trans (pow_le_pow_of_two_le hW hn)

theorem one_le_pow_of_two_le (hW : 2 ≤ W) (n : ℕ) : 1 ≤ W ^ n :=
  one_le_pow₀ (by linarith)

/-- `c ≤ W^n` for a constant `c ≤ 2^n`. -/
theorem le_pow_of_le_two_pow (hW : 2 ≤ W) {c : ℝ} {n : ℕ} (hc : c ≤ 2 ^ n) : c ≤ W ^ n :=
  hc.trans (pow_le_pow_left₀ (by norm_num) hW n)

/-- `x + y ≤ W^(c + 1)` if `x, y ≤ W^c`. -/
theorem add_le_pow_succ (hW : 2 ≤ W) {x y : ℝ} {c : ℕ} (hx : x ≤ W ^ c) (hy : y ≤ W ^ c) :
    x + y ≤ W ^ (c + 1) := by
  rw [pow_succ]
  nlinarith [pow_nonneg_of_two_le hW c]

/-- `(x + 1)² ≤ W^(2b + 2)` if `0 ≤ x ≤ W^b`. -/
theorem add_one_sq_le_pow (hW : 2 ≤ W) {x : ℝ} {b : ℕ} (hx₀ : 0 ≤ x) (hx : x ≤ W ^ b) :
    (x + 1) ^ 2 ≤ W ^ (2 * b + 2) := by
  have h1 : 1 ≤ W ^ b := one_le_pow₀ (by linarith)
  have : x + 1 ≤ W ^ (b + 1) := by
    rw [pow_succ]
    nlinarith
  calc (x + 1) ^ 2 ≤ (W ^ (b + 1)) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
    _ = W ^ (2 * b + 2) := by rw [← pow_mul]; ring_nf

/-- A sum over a set of at most `W^c` elements of terms at most `W^a` is at most `W^(a + c)`. -/
theorem sum_le_pow {ι : Type*} (hW : 2 ≤ W) (s : Finset ι) {f : ι → ℝ} {a c : ℕ}
    (hf : ∀ i ∈ s, f i ≤ W ^ a) (hs : (s.card : ℝ) ≤ W ^ c) : ∑ i ∈ s, f i ≤ W ^ (a + c) := by
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, W ^ a := Finset.sum_le_sum hf
    _ = s.card * W ^ a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ W ^ c * W ^ a := mul_le_mul_of_nonneg_right hs (pow_nonneg_of_two_le hW a)
    _ = W ^ (a + c) := by rw [pow_add, mul_comm]

end Pow

/-! ### Monomials of sets -/

/-- The monomial `x_S = ∏ i ∈ S, xᵢ` of a set `S` of variables. -/
noncomputable def xS (S : Finset σ) : MvPolynomial σ ℝ := ∏ i ∈ S, X i

@[simp] theorem xS_empty : xS (∅ : Finset σ) = 1 := prod_empty

theorem xS_insert [DecidableEq σ] {i : σ} {S : Finset σ} (h : i ∉ S) :
    xS (insert i S) = X i * xS S :=
  prod_insert h

theorem X_mul_xS_erase [DecidableEq σ] {i : σ} {S : Finset σ} (h : i ∈ S) :
    X i * xS (S.erase i) = xS S :=
  mul_prod_erase S _ h

/-- `e_m = ∑_{|S| = m} x_S`. -/
theorem esymmOn_eq (U : Finset σ) (m : ℕ) : esymmOn U m = ∑ S ∈ U.powersetCard m, xS S := rfl

theorem totalDegree_xS_le (S : Finset σ) : (xS S).totalDegree ≤ S.card :=
  (totalDegree_finsetProd _ _).trans (by simp)

/-- A product of variables has `‖·‖₁ ≤ 1`. -/
theorem coeffNorm1_prod_X_le (s : Finset σ) :
    coeffNorm1 (∏ i ∈ s, X i : MvPolynomial σ ℝ) ≤ 1 :=
  (coeffNorm1_prod_le s _).trans (by simp [coeffNorm1_X])

/-- A product of variables indexed by any finite type has `‖·‖₁ ≤ 1`. -/
theorem coeffNorm1_prod_X_le' {ι : Type*} [Fintype ι] (Q : ι → σ) :
    coeffNorm1 (∏ j, X (Q j) : MvPolynomial σ ℝ) ≤ 1 :=
  (coeffNorm1_prod_le _ _).trans (by simp [coeffNorm1_X])

theorem coeffNorm1_xS_le (S : Finset σ) : coeffNorm1 (xS S) ≤ 1 := coeffNorm1_prod_X_le S

theorem totalDegree_X_sq_sub_X_le (i : σ) : (X i ^ 2 - X i : MvPolynomial σ ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X_pow]) (by rw [totalDegree_X]; omega))

theorem coeffNorm1_X_sq_le (i : σ) : coeffNorm1 (X i ^ 2 : MvPolynomial σ ℝ) ≤ 1 :=
  (coeffNorm1_pow_le _ 2).trans (by rw [coeffNorm1_X]; norm_num)

theorem coeffNorm1_X_sq_sub_X_le (i : σ) : coeffNorm1 (X i ^ 2 - X i : MvPolynomial σ ℝ) ≤ 2 :=
  (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_X]; linarith [coeffNorm1_X_sq_le (σ := σ) i])

/-- `x_S x_T = x_{S ∩ T}² x_{S ∖ T ∪ T ∖ S}`. -/
theorem xS_mul_xS [DecidableEq σ] (S T : Finset σ) :
    xS S * xS T = xS (S ∩ T) ^ 2 * xS (S \ T ∪ T \ S) := by
  unfold xS
  rw [prod_union disjoint_sdiff_sdiff, ← prod_inter_mul_prod_sdiff S T, ←
    prod_inter_mul_prod_sdiff T S, inter_comm T S]
  ring

/-! ### Boolean variables -/

/-- All variables are Boolean: the equalities of `A` include `xᵢ² = xᵢ` for every `i`. -/
def Boolean (A : System σ) : Prop := ∀ i, (X i ^ 2 - X i : MvPolynomial σ ℝ) ∈ A.eq

namespace Boolean

variable {A : System σ} {q : ℕ}

theorem eq (hB : Boolean A) (i : σ) : DerivesEq A 2 2 (X i ^ 2 - X i) :=
  (DerivesEq.of_mem (hB i) (totalDegree_X_sq_sub_X_le i)).mono_size (coeffNorm1_X_sq_sub_X_le i)

/-- `x_S² = x_S`. -/
theorem sq_sub (hB : Boolean A) (S : Finset σ) :
    DerivesEq A (2 * S.card) (2 * S.card) (xS S ^ 2 - xS S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using DerivesEq.zero A 0 le_rfl
  | insert a S ha ih =>
    rw [xS_insert ha, card_insert_of_notMem ha]
    have h₁ := DerivesEq.mul_left (X a ^ 2) ih
    have h₂ := DerivesEq.mul_left (xS S) (hB.eq a)
    have hd₁ := totalDegree_X_pow (R := ℝ) a 2
    have hd₂ := totalDegree_xS_le S
    have hn₁ := coeffNorm1_X_sq_le (σ := σ) a
    have hn₂ := coeffNorm1_xS_le S
    refine ((h₁.mono (k' := 2 * (S.card + 1)) (by omega) (Z' := 2 * S.card) ?_).add
      (h₂.mono (k' := 2 * (S.card + 1)) (by omega) (Z' := 2) ?_)).mono le_rfl
      (by push_cast; linarith) |>.congr (by ring)
    · nlinarith [coeffNorm1_nonneg (X a ^ 2 : MvPolynomial σ ℝ)]
    · nlinarith [coeffNorm1_nonneg (xS S)]

/-- `xᵢ x_S = x_S` for `i ∈ S`. -/
theorem X_mul_sub (hB : Boolean A) {S : Finset σ} {i : σ} (hi : i ∈ S) :
    DerivesEq A (2 * S.card) 2 (X i * xS S - xS S) := by
  classical
  have h := DerivesEq.mul_left (xS (S.erase i)) (hB.eq i)
  have hd := totalDegree_xS_le (S.erase i)
  have hc := card_erase_of_mem hi
  have hpos := card_pos.2 ⟨i, hi⟩
  have hn := coeffNorm1_xS_le (S.erase i)
  refine (h.mono (by omega) ?_).congr ?_
  · nlinarith [coeffNorm1_nonneg (xS (S.erase i))]
  · rw [← X_mul_xS_erase hi]
    ring

/-- `x_S ≥ 0`, as `x_S = x_S² - (x_S² - x_S)`. -/
theorem nonneg (hB : Boolean A) (S : Finset σ) :
    Derives A (2 * S.card) q (2 * S.card + 1) (xS S) := by
  have h₁ := Derives.of_isSumSq A (q := q) (IsSumSq.sq (xS S)) (k := 2 * S.card)
    ((totalDegree_pow _ 2).trans (by have := totalDegree_xS_le S; omega))
    ((coeffNorm1_pow_le _ 2).trans (pow_le_one₀ (coeffNorm1_nonneg _) (coeffNorm1_xS_le S)))
  refine ((h₁.add (hB.sq_sub S).neg.derives).mono le_rfl (by linarith)).congr (by ring)

/-- `x_S x_T ≥ 0`, from `x_S x_T = x_{S ∩ T}² x_{S ∖ T ∪ T ∖ S}`. -/
theorem mul_nonneg (hB : Boolean A) (S T : Finset σ) :
    Derives A (2 * (S.card + T.card)) q (2 * (S.card + T.card) + 1) (xS S * xS T) := by
  classical
  have h := Derives.mul_left (IsSumSq.sq (xS (S ∩ T))) (hB.nonneg (q := q) (S \ T ∪ T \ S))
  have hR : (S \ T ∪ T \ S).card = (S \ T).card + (T \ S).card :=
    card_union_of_disjoint disjoint_sdiff_sdiff
  have h₁ := card_inter_add_card_sdiff S T
  have h₂ := card_inter_add_card_sdiff T S
  rw [inter_comm T S] at h₂
  have hd : (xS (S ∩ T) ^ 2).totalDegree ≤ 2 * (S ∩ T).card :=
    (totalDegree_pow _ 2).trans (by have := totalDegree_xS_le (S ∩ T); omega)
  have hn : coeffNorm1 (xS (S ∩ T) ^ 2) ≤ 1 :=
    (coeffNorm1_pow_le _ 2).trans (pow_le_one₀ (coeffNorm1_nonneg _) (coeffNorm1_xS_le _))
  refine (h.mono (by omega) ?_).congr (xS_mul_xS S T).symm
  have : ((S \ T ∪ T \ S).card : ℝ) ≤ S.card + T.card := by exact_mod_cast (by omega)
  nlinarith [coeffNorm1_nonneg (xS (S ∩ T) ^ 2)]

end Boolean

/-! ### Products of literals -/

/-- A literal: `xᵢ` (`true`) or `1 - xᵢ` (`false`). -/
noncomputable def lit (b : Bool) (i : σ) : MvPolynomial σ ℝ := if b then X i else 1 - X i

/-- The product of a list of literals. -/
noncomputable def litProd (l : List (Bool × σ)) : MvPolynomial σ ℝ :=
  (l.map fun x ↦ lit x.1 x.2).prod

theorem litProd_cons (x : Bool × σ) (l : List (Bool × σ)) :
    litProd (x :: l) = lit x.1 x.2 * litProd l := by
  simp [litProd]

theorem totalDegree_lit_le (b : Bool) (i : σ) : (lit b i).totalDegree ≤ 1 := by
  unfold lit
  split_ifs
  · rw [totalDegree_X]
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_X]))

theorem coeffNorm1_lit_le (b : Bool) (i : σ) : coeffNorm1 (lit b i) ≤ 2 := by
  unfold lit
  split_ifs
  · rw [coeffNorm1_X]; norm_num
  · have := coeffNorm1_sub_le (1 : MvPolynomial σ ℝ) (X i)
    rw [coeffNorm1_one, coeffNorm1_X] at this
    linarith

theorem totalDegree_litProd_le (l : List (Bool × σ)) : (litProd l).totalDegree ≤ l.length := by
  induction l with
  | nil => simp [litProd]
  | cons x l ih =>
    rw [litProd_cons, List.length_cons]
    have := totalDegree_lit_le x.1 x.2
    exact (totalDegree_mul _ _).trans (by omega)

theorem coeffNorm1_litProd_le (l : List (Bool × σ)) : coeffNorm1 (litProd l) ≤ 2 ^ l.length := by
  induction l with
  | nil => simp [litProd, coeffNorm1_one]
  | cons x l ih =>
    rw [litProd_cons, List.length_cons, pow_succ]
    refine (coeffNorm1_mul_le _ _).trans ?_
    have := coeffNorm1_lit_le x.1 x.2
    nlinarith [coeffNorm1_nonneg (lit x.1 x.2), coeffNorm1_nonneg (litProd l)]

namespace Boolean

variable {A : System σ} {q : ℕ}

/-- `ℓ² = ℓ` for a literal: `(1 - xᵢ)² - (1 - xᵢ) = xᵢ² - xᵢ`. -/
theorem lit_sq_sub (hB : Boolean A) (b : Bool) (i : σ) :
    DerivesEq A 2 2 (lit b i ^ 2 - lit b i) := by
  refine (hB.eq i).congr ?_
  unfold lit
  split_ifs <;> ring

/-- `p² = p` for a product `p` of literals. -/
theorem litProd_sq_sub (hB : Boolean A) (l : List (Bool × σ)) :
    DerivesEq A (2 * l.length) (10 ^ l.length) (litProd l ^ 2 - litProd l) := by
  induction l with
  | nil => simpa [litProd] using DerivesEq.zero A 0 zero_le_one
  | cons x l ih =>
    rw [litProd_cons, List.length_cons]
    set a := lit x.1 x.2
    set b := litProd l
    have hda : a.totalDegree ≤ 1 := totalDegree_lit_le x.1 x.2
    have hdb : b.totalDegree ≤ l.length := totalDegree_litProd_le l
    have hna : coeffNorm1 a ≤ 2 := coeffNorm1_lit_le x.1 x.2
    have hnb : coeffNorm1 b ≤ 2 ^ l.length := coeffNorm1_litProd_le l
    have h₁ := DerivesEq.mul_left (b ^ 2) (hB.lit_sq_sub x.1 x.2)
    have h₂ := DerivesEq.mul_left a ih
    have hb2 : coeffNorm1 (b ^ 2) ≤ 4 ^ l.length :=
      (coeffNorm1_pow_le _ 2).trans ((pow_le_pow_left₀ (coeffNorm1_nonneg _) hnb 2).trans_eq
        (by rw [← pow_mul, mul_comm, pow_mul]; norm_num))
    refine ((h₁.mono (k' := 2 * (l.length + 1)) ?_ (Z' := 2 * 4 ^ l.length) ?_).add
      (h₂.mono (k' := 2 * (l.length + 1)) (by omega) (Z' := 2 * 10 ^ l.length) ?_)).mono le_rfl
      ?_ |>.congr (by ring)
    · have := (totalDegree_pow b 2).trans (by omega : 2 * b.totalDegree ≤ 2 * l.length)
      omega
    · nlinarith [coeffNorm1_nonneg (b ^ 2)]
    · exact mul_le_mul_of_nonneg_right hna (by positivity)
    · have : (4 : ℝ) ^ l.length ≤ 10 ^ l.length := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h0 : (0 : ℝ) ≤ 10 ^ l.length := by positivity
      rw [pow_succ]
      linarith

/-- **A product of literals is nonnegative**: `p = p² - (p² - p)`. -/
theorem litProd_nonneg (hB : Boolean A) (l : List (Bool × σ)) :
    Derives A (2 * l.length) q (2 * 10 ^ l.length) (litProd l) := by
  have h₁ := Derives.of_isSumSq A (q := q) (IsSumSq.sq (litProd l)) (k := 2 * l.length)
    (Z := 10 ^ l.length)
    ((totalDegree_pow _ 2).trans (by have := totalDegree_litProd_le l; omega))
    ((coeffNorm1_pow_le _ 2).trans ((pow_le_pow_left₀ (coeffNorm1_nonneg _)
      (coeffNorm1_litProd_le l) 2).trans (by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _)))
  exact ((h₁.add (hB.litProd_sq_sub l).neg.derives).mono le_rfl (by linarith)).congr (by ring)

end Boolean

/-! ### The coefficients of powers of a sum of Boolean variables -/

/-- The coefficients `a(t, m) = m! S(t, m)` of `s^t = ∑_m a(t, m) e_m` for a sum `s` of Boolean
variables: `a(0, 0) = 1` and `a(t + 1, m + 1) = (m + 1) (a(t, m) + a(t, m + 1))`. -/
def stirlingCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | t + 1, m + 1 => (m + 1) * (stirlingCoeff t m + stirlingCoeff t (m + 1))

/-- `a(t, m) = m! S(t, m)`, the coefficients of the Stirling expansion
(`SoS.DerivesEq.pow_sum_of_mem`). -/
theorem stirlingCoeff_eq (t m : ℕ) : stirlingCoeff t m = m.factorial * Nat.stirlingSecond t m := by
  induction t generalizing m with
  | zero => cases m <;> simp [stirlingCoeff]
  | succ t ih =>
    cases m with
    | zero => simp [stirlingCoeff]
    | succ m =>
      rw [stirlingCoeff, ih, ih, Nat.stirlingSecond, Nat.factorial_succ]
      ring

theorem stirlingCoeff_eq_zero_of_lt : ∀ {t m : ℕ}, t < m → stirlingCoeff t m = 0
  | 0, _ + 1, _ => rfl
  | t + 1, m + 1, h => by
    rw [stirlingCoeff, stirlingCoeff_eq_zero_of_lt (by omega : t < m),
      stirlingCoeff_eq_zero_of_lt (by omega : t < m + 1), Nat.mul_zero]

/-- The sum of the coefficients, the ordered Bell number, is at most `(2t + 1)^t`. -/
theorem sum_stirlingCoeff_le (t : ℕ) :
    ∑ m ∈ range (t + 1), stirlingCoeff t m ≤ (2 * t + 1) ^ t := by
  induction t with
  | zero => simp [stirlingCoeff]
  | succ t ih =>
    rw [sum_range_succ', stirlingCoeff]
    simp only [stirlingCoeff, add_zero]
    have h₁ : ∀ m ∈ range (t + 1), (m + 1) * (stirlingCoeff t m + stirlingCoeff t (m + 1)) ≤
        (t + 1) * (stirlingCoeff t m + stirlingCoeff t (m + 1)) := fun m hm ↦
      Nat.mul_le_mul_right _ (by have := mem_range.1 hm; omega)
    have h₂ : ∑ m ∈ range (t + 1), stirlingCoeff t (m + 1) ≤
        ∑ m ∈ range (t + 1), stirlingCoeff t m := by
      have e1 := sum_range_succ' (stirlingCoeff t) (t + 1)
      have e2 := sum_range_succ (stirlingCoeff t) (t + 1)
      rw [stirlingCoeff_eq_zero_of_lt (by omega : t < t + 1), add_zero] at e2
      omega
    calc ∑ m ∈ range (t + 1), (m + 1) * (stirlingCoeff t m + stirlingCoeff t (m + 1))
        ≤ ∑ m ∈ range (t + 1), (t + 1) * (stirlingCoeff t m + stirlingCoeff t (m + 1)) :=
          sum_le_sum h₁
      _ = (t + 1) * (∑ m ∈ range (t + 1), stirlingCoeff t m +
            ∑ m ∈ range (t + 1), stirlingCoeff t (m + 1)) := by
          rw [← mul_sum, sum_add_distrib]
      _ ≤ (t + 1) * (2 * (2 * t + 1) ^ t) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * (t + 1)) * (2 * t + 1) ^ t := by ring
      _ ≤ (2 * (t + 1) + 1) * (2 * (t + 1) + 1) ^ t :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) t)
      _ = (2 * (t + 1) + 1) ^ (t + 1) := by ring

/-- **Powers of a sum of Boolean variables**: `(∑_{i ∈ U} xᵢ)^t = ∑_{m ≤ t} a(t, m) e_m`, in degree
`t` and size `t (t - 1) |U|^(t-1)` (`SoS.DerivesEq.pow_sum_of_mem`). -/
theorem Boolean.pow_sub_esymm {A : System σ} (hB : Boolean A) (U : Finset σ) (t : ℕ) :
    DerivesEq A t ((t : ℝ) * (t - 1) * U.card ^ (t - 1))
      ((∑ i ∈ U, X i) ^ t - ∑ m ∈ range (t + 1), C (stirlingCoeff t m : ℝ) * esymmOn U m) := by
  simpa [stirlingCoeff_eq] using DerivesEq.pow_sum_of_mem (U := U) (fun i _ ↦ hB i) t

end BKS23
