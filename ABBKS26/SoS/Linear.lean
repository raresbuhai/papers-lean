module

public import ABBKS26.SoS.Kit

/-!
# Linear sum-of-squares proofs

The nested proofs of [ABBKS26, Lemma 4.3] are *linear* in a list of constraints `f₀, …, fₘ₋₁`
(read as `fᵢ ≥ 0`): `g = s + ∑ᵢ sᵢ fᵢ` for sums of squares `s, s₀, …, sₘ₋₁`, one multiplier per
listed constraint. This is the form that their Gram encoding needs, and its size is measured by the
norms `‖·‖₁` of the multipliers, each at most `M`.

* `ABBKS26.LinCert A k g`: such a certificate of degree `k`, as data.
* `ABBKS26.LinDerives A k M g`: one exists whose multipliers have `‖·‖₁ ≤ M`.
* The rules `of_isSumSq`, `of_mem`, `add`, `mul_left`, `smul`, `sum`, `mono`, `congr`, `zero`,
  substitution `aeval`, and composition `trans`, which keeps the degree and pays once for each
  entry of the intermediate list.
* The derived rules `one_sub_pow`, `ball_pow`, `dehomogenize` (powers of the unit-ball
  constraint), `sqrt_sub`, `sqrt_add` and `root` (roots of constant upper bounds).
* `ABBKS26.LinDerives.derives`: a linear proof is a sum-of-squares proof `SoS.Derives` of width
  `1` from every system that contains each listed constraint as an inequality, or it or its
  negation as an equality, of size `M (1 + ∑ᵢ ‖fᵢ‖₁)`.
-/

@[expose] public section

namespace ABBKS26

noncomputable section

open MvPolynomial Finset SoS

variable {σ τ : Type*}

/-- A linear sum-of-squares certificate of degree `k` that the list `A` of constraints `f ≥ 0`
implies `g ≥ 0`: a sum of squares `mult0` and one sum of squares `mult i` for each entry
`A.get i`, with `g = mult0 + ∑ᵢ mult i * A.get i`, `deg mult0 ≤ k`, and
`deg (mult i) + deg (A.get i) ≤ k` unless `mult i = 0`. -/
structure LinCert (A : List (MvPolynomial σ ℝ)) (k : ℕ) (g : MvPolynomial σ ℝ) where
  /-- The multiplier of the constant `1`. -/
  mult0 : MvPolynomial σ ℝ
  /-- The multiplier of the constraint `A.get i`. -/
  mult : Fin A.length → MvPolynomial σ ℝ
  isSumSq_mult0 : IsSumSq mult0
  isSumSq_mult : ∀ i, IsSumSq (mult i)
  degree_mult0 : mult0.totalDegree ≤ k
  degree_mult : ∀ i, mult i ≠ 0 → (mult i).totalDegree + (A.get i).totalDegree ≤ k
  eq_sum : g = mult0 + ∑ i, mult i * A.get i

/-- `A` proves `g ≥ 0` by a linear certificate of degree `k` whose multipliers have
`‖·‖₁ ≤ M`. -/
def LinDerives (A : List (MvPolynomial σ ℝ)) (k : ℕ) (M : ℝ) (g : MvPolynomial σ ℝ) : Prop :=
  ∃ P : LinCert A k g, coeffNorm1 P.mult0 ≤ M ∧ ∀ i, coeffNorm1 (P.mult i) ≤ M

namespace LinCert

variable {A : List (MvPolynomial σ ℝ)} {k k' : ℕ} {g g₁ g₂ : MvPolynomial σ ℝ}

/-- The certificate in a larger degree. -/
def weaken (P : LinCert A k g) (hk : k ≤ k') : LinCert A k' g where
  mult0 := P.mult0
  mult := P.mult
  isSumSq_mult0 := P.isSumSq_mult0
  isSumSq_mult := P.isSumSq_mult
  degree_mult0 := P.degree_mult0.trans hk
  degree_mult i hi := (P.degree_mult i hi).trans hk
  eq_sum := P.eq_sum

/-- The certificate of `0`. -/
def zero (A : List (MvPolynomial σ ℝ)) (k : ℕ) : LinCert A k 0 where
  mult0 := 0
  mult := 0
  isSumSq_mult0 := IsSumSq.zero
  isSumSq_mult _ := IsSumSq.zero
  degree_mult0 := by simp
  degree_mult _ h := absurd rfl h
  eq_sum := by simp

/-- A sum of squares, with no constraint. -/
def ofIsSumSq (A : List (MvPolynomial σ ℝ)) {p : MvPolynomial σ ℝ} (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ k) : LinCert A k p where
  mult0 := p
  mult := 0
  isSumSq_mult0 := hp
  isSumSq_mult _ := IsSumSq.zero
  degree_mult0 := hdeg
  degree_mult _ h := absurd rfl h
  eq_sum := by simp

/-- The listed constraint `A.get i`. -/
def ofMem (i : Fin A.length) (hdeg : (A.get i).totalDegree ≤ k) : LinCert A k (A.get i) where
  mult0 := 0
  mult j := if j = i then 1 else 0
  isSumSq_mult0 := IsSumSq.zero
  isSumSq_mult j := by
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  degree_mult0 := by simp
  degree_mult j hj := by
    by_cases hji : j = i
    · subst hji
      simpa using hdeg
    · simp [hji] at hj
  eq_sum := by simp [ite_mul]

/-- The sum of two certificates. -/
def add (P : LinCert A k g₁) (Q : LinCert A k g₂) : LinCert A k (g₁ + g₂) where
  mult0 := P.mult0 + Q.mult0
  mult i := P.mult i + Q.mult i
  isSumSq_mult0 := P.isSumSq_mult0.add Q.isSumSq_mult0
  isSumSq_mult i := (P.isSumSq_mult i).add (Q.isSumSq_mult i)
  degree_mult0 := (totalDegree_add _ _).trans (max_le P.degree_mult0 Q.degree_mult0)
  degree_mult i hi := by
    by_cases hz : P.mult i = 0
    · simpa [hz] using Q.degree_mult i (by simpa [hz] using hi)
    by_cases hz' : Q.mult i = 0
    · simpa [hz'] using P.degree_mult i hz
    have := P.degree_mult i hz
    have := Q.degree_mult i hz'
    have := totalDegree_add (P.mult i) (Q.mult i)
    omega
  eq_sum := by
    simp only [add_mul, Finset.sum_add_distrib]
    linear_combination P.eq_sum + Q.eq_sum

/-- The certificate multiplied by a sum of squares `s`. -/
def mulLeft {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (P : LinCert A k g) :
    LinCert A (s.totalDegree + k) (s * g) where
  mult0 := s * P.mult0
  mult i := s * P.mult i
  isSumSq_mult0 := hs.mul P.isSumSq_mult0
  isSumSq_mult i := hs.mul (P.isSumSq_mult i)
  degree_mult0 := (totalDegree_mul _ _).trans (Nat.add_le_add_left P.degree_mult0 _)
  degree_mult i hi := by
    have hz : P.mult i ≠ 0 := fun hz ↦ hi (by simp [hz])
    have := P.degree_mult i hz
    have := totalDegree_mul s (P.mult i)
    omega
  eq_sum := by
    simp only [mul_assoc, ← Finset.mul_sum]
    linear_combination s * P.eq_sum

end LinCert

namespace LinDerives

variable {A B : List (MvPolynomial σ ℝ)} {k k' : ℕ} {M M' M₁ M₂ : ℝ}
  {g g' g₁ g₂ : MvPolynomial σ ℝ}

theorem nonneg (h : LinDerives A k M g) : 0 ≤ M := by
  obtain ⟨P, h0, -⟩ := h
  exact (coeffNorm1_nonneg _).trans h0

theorem mono (h : LinDerives A k M g) (hk : k ≤ k') (hM : M ≤ M') : LinDerives A k' M' g := by
  obtain ⟨P, h0, hn⟩ := h
  exact ⟨P.weaken hk, h0.trans hM, fun i ↦ (hn i).trans hM⟩

theorem congr (h : LinDerives A k M g) (e : g = g') : LinDerives A k M g' := e ▸ h

theorem zero (A : List (MvPolynomial σ ℝ)) (k : ℕ) (hM : 0 ≤ M) : LinDerives A k M 0 :=
  ⟨LinCert.zero A k, by simpa [LinCert.zero] using hM,
    fun _ ↦ by simpa [LinCert.zero] using hM⟩

/-- A sum of squares, with no constraint. -/
theorem of_isSumSq (A : List (MvPolynomial σ ℝ)) {p : MvPolynomial σ ℝ} (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ k) (hM : coeffNorm1 p ≤ M) : LinDerives A k M p :=
  ⟨LinCert.ofIsSumSq A hp hdeg, hM,
    fun _ ↦ by simpa [LinCert.ofIsSumSq] using (coeffNorm1_nonneg p).trans hM⟩

/-- A listed constraint. -/
theorem of_mem {f : MvPolynomial σ ℝ} (hf : f ∈ A) (hdeg : f.totalDegree ≤ k) (hM : 1 ≤ M) :
    LinDerives A k M f := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
  refine ⟨LinCert.ofMem i hdeg, by simpa [LinCert.ofMem] using zero_le_one.trans hM,
    fun j ↦ ?_⟩
  by_cases hji : j = i
  · simpa [LinCert.ofMem, hji] using hM
  · simpa [LinCert.ofMem, hji] using zero_le_one.trans hM

theorem add (h₁ : LinDerives A k M₁ g₁) (h₂ : LinDerives A k M₂ g₂) :
    LinDerives A k (M₁ + M₂) (g₁ + g₂) := by
  obtain ⟨P, h0, hn⟩ := h₁
  obtain ⟨Q, h0', hn'⟩ := h₂
  exact ⟨P.add Q, (coeffNorm1_add_le _ _).trans (add_le_add h0 h0'),
    fun i ↦ (coeffNorm1_add_le _ _).trans (add_le_add (hn i) (hn' i))⟩

/-- Multiplication by a sum of squares `s` multiplies the norm bound by `‖s‖₁`. -/
theorem mul_left {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (h : LinDerives A k M g) :
    LinDerives A (s.totalDegree + k) (coeffNorm1 s * M) (s * g) := by
  obtain ⟨P, h0, hn⟩ := h
  exact ⟨P.mulLeft hs,
    (coeffNorm1_mul_le _ _).trans (mul_le_mul_of_nonneg_left h0 (coeffNorm1_nonneg _)),
    fun i ↦ (coeffNorm1_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hn i) (coeffNorm1_nonneg _))⟩

theorem smul {c : ℝ} (hc : 0 ≤ c) (h : LinDerives A k M g) :
    LinDerives A k (c * M) (C c * g) := by
  have := h.mul_left (isSumSq_C hc)
  rwa [totalDegree_C, zero_add, coeffNorm1_C, abs_of_nonneg hc] at this

theorem sum {ι : Type*} (s : Finset ι) {g : ι → MvPolynomial σ ℝ} {M : ι → ℝ}
    (h : ∀ i ∈ s, LinDerives A k (M i) (g i)) :
    LinDerives A k (∑ i ∈ s, M i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero A k le_rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- Substituting polynomials `φ i` of degree at most `e` and `‖φ i‖₁ ≤ β`, `β ≥ 1`. -/
theorem aeval (h : LinDerives A k M g) (φ : σ → MvPolynomial τ ℝ) {e : ℕ}
    (hd : ∀ i, (φ i).totalDegree ≤ e) {β : ℝ} (hβ : 1 ≤ β) (hn : ∀ i, coeffNorm1 (φ i) ≤ β) :
    LinDerives (A.map (MvPolynomial.aeval φ)) (k * e) (M * β ^ k)
      (MvPolynomial.aeval φ g) := by
  classical
  have hM := h.nonneg
  obtain ⟨P, h0, hnP⟩ := h
  let c : Fin (A.map (MvPolynomial.aeval φ)).length → Fin A.length :=
    Fin.cast (List.length_map _)
  have hget : ∀ j, (A.map (MvPolynomial.aeval φ)).get j =
      MvPolynomial.aeval φ (A.get (c j)) := fun j ↦ by simp [c]
  have hnorm : ∀ m : MvPolynomial σ ℝ, coeffNorm1 m ≤ M → m.totalDegree ≤ k →
      coeffNorm1 (MvPolynomial.aeval φ m) ≤ M * β ^ k := fun m hm hmd ↦
    (coeffNorm1_aeval_le φ hβ hn m).trans
      (mul_le_mul hm (pow_le_pow_right₀ hβ hmd) (pow_nonneg (by linarith) _) hM)
  refine ⟨⟨MvPolynomial.aeval φ P.mult0, fun j ↦ MvPolynomial.aeval φ (P.mult (c j)),
    P.isSumSq_mult0.map _, fun j ↦ (P.isSumSq_mult _).map _,
    (totalDegree_aeval_le (f := φ) _ fun i _ ↦ hd i).trans
      (Nat.mul_le_mul_right e P.degree_mult0),
    fun j hj ↦ ?_, ?_⟩, hnorm _ h0 P.degree_mult0, fun j ↦ ?_⟩
  · have hz : P.mult (c j) ≠ 0 := fun hz ↦ hj (by simp [hz])
    have hdeg := P.degree_mult (c j) hz
    rw [hget]
    calc _ ≤ (P.mult (c j)).totalDegree * e + (A.get (c j)).totalDegree * e :=
          Nat.add_le_add (totalDegree_aeval_le (f := φ) _ fun i _ ↦ hd i)
            (totalDegree_aeval_le (f := φ) _ fun i _ ↦ hd i)
      _ = ((P.mult (c j)).totalDegree + (A.get (c j)).totalDegree) * e := by ring
      _ ≤ k * e := Nat.mul_le_mul_right e hdeg
  · conv_lhs => rw [P.eq_sum, map_add, map_sum]
    congr 1
    refine (Fintype.sum_equiv (finCongr (List.length_map _)).symm _ _ fun i ↦ ?_)
    rw [hget, map_mul]
    rfl
  · by_cases hz : P.mult (c j) = 0
    · simpa [hz] using mul_nonneg hM (pow_nonneg (by linarith) k)
    · have hdeg := P.degree_mult (c j) hz
      exact hnorm _ (hnP _) (by omega)

/-- Linear composition keeps the degree and pays once for each entry of `B`. -/
theorem trans (hAB : ∀ f ∈ B, LinDerives A f.totalDegree M f) (h : LinDerives B k M' g) :
    LinDerives A k (M' * (1 + B.length * M)) g := by
  classical
  have hM' := h.nonneg
  obtain ⟨P, h0, hn⟩ := h
  have hP₀ : LinDerives A k M' P.mult0 := of_isSumSq A P.isSumSq_mult0 P.degree_mult0 h0
  have hi : ∀ i : Fin B.length, LinDerives A k (M' * M) (P.mult i * B.get i) := by
    intro i
    have hf := hAB _ (List.get_mem B i)
    by_cases hz : P.mult i = 0
    · simpa [hz] using zero A k (mul_nonneg hM' hf.nonneg)
    · exact ((hf.mul_left (P.isSumSq_mult i)).mono (P.degree_mult i hz)
        (mul_le_mul_of_nonneg_right (hn i) hf.nonneg))
  have hs := hP₀.add (sum univ fun i _ ↦ hi i)
  rw [← P.eq_sum] at hs
  convert hs using 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### A linear proof is a sum-of-squares proof -/

/-- A linear proof from a list is a proof of width `1` from every system that contains each
listed constraint as an inequality, or it or its negation as an equality, of size
`M (1 + ∑ᵢ ‖fᵢ‖₁)`. -/
theorem derives (h : LinDerives A k M g) {S : SoS.System σ}
    (hA : ∀ f ∈ A, f ∈ S.ineq ∨ f ∈ S.eq ∨ -f ∈ S.eq) :
    SoS.Derives S k 1 (M * (1 + (A.map coeffNorm1).sum)) g := by
  classical
  have hM := h.nonneg
  obtain ⟨P, h0, hn⟩ := h
  have hterm : ∀ i : Fin A.length,
      SoS.Derives S k 1 (M * coeffNorm1 (A.get i)) (P.mult i * A.get i) := by
    intro i
    by_cases hz : P.mult i = 0
    · simpa [hz] using SoS.Derives.zero S k 1 (mul_nonneg hM (coeffNorm1_nonneg _))
    have hd := P.degree_mult i hz
    have hle : coeffNorm1 (P.mult i) * coeffNorm1 (A.get i) ≤ M * coeffNorm1 (A.get i) :=
      mul_le_mul_of_nonneg_right (hn i) (coeffNorm1_nonneg _)
    rcases hA _ (List.get_mem A i) with hf | hf | hf
    · exact (((SoS.Derives.of_mem hf le_rfl).mul_left (P.isSumSq_mult i)).mono hd
        le_rfl).mono_size hle
    · exact (SoS.Derives.ideal hf (P.mult i) hd).mono_size hle
    · have h' := SoS.Derives.ideal (k := k) (q := 1) hf (-P.mult i)
        (by rwa [totalDegree_neg, totalDegree_neg])
      rw [coeffNorm1_neg, coeffNorm1_neg, neg_mul_neg] at h'
      exact h'.mono_size hle
  have hs := (SoS.Derives.of_isSumSq (q := 1) S P.isSumSq_mult0 P.degree_mult0 h0).add
    (SoS.Derives.sum univ fun i _ ↦ hterm i)
  rw [← P.eq_sum] at hs
  refine hs.mono_size (le_of_eq ?_)
  rw [← mul_sum, mul_add, mul_one, ← List.sum_ofFn]
  congr 3
  simp [List.ofFn_getElem_eq_map]

/-! ### Derived rules -/

/-- Powers of any sum of squares bounded by one, with a coefficient norm bound `b`. -/
theorem one_sub_pow {p : MvPolynomial σ ℝ} (hp : IsSumSq p) (hf : 1 - p ∈ A)
    {e : ℕ} (hd : p.totalDegree ≤ e) {b : ℝ} (hn : coeffNorm1 p ≤ b) (m : ℕ) :
    LinDerives A (e * m) ((b + 1) ^ m) (1 - p ^ m) := by
  classical
  have hb : 0 ≤ b := (coeffNorm1_nonneg _).trans hn
  cases m with
  | zero => simpa using zero A 0 (by norm_num : (0 : ℝ) ≤ 1)
  | succ m =>
    let s := ∑ i ∈ range (m + 1), p ^ i
    have hs : IsSumSq s := IsSumSq.sum fun i _ ↦ hp.pow i
    have hsd : s.totalDegree ≤ m * e := totalDegree_finsetSum_le fun i hi ↦
      (totalDegree_pow _ _).trans (by
        have := mem_range.1 hi
        exact (Nat.mul_le_mul_left i hd).trans (Nat.mul_le_mul_right e (by omega)))
    have hgeom : ∑ i ∈ range (m + 1), b ^ i ≤ (b + 1) ^ (m + 1) := by
      clear hs hsd
      induction m with
      | zero => simp; linarith
      | succ m ih =>
        rw [geom_sum_succ, pow_succ]
        have := one_le_pow₀ (show 1 ≤ b + 1 by linarith) (n := m + 1)
        nlinarith
    have hsn : coeffNorm1 s ≤ (b + 1) ^ (m + 1) := by
      refine (coeffNorm1_sum_le _ _).trans (le_trans (sum_le_sum fun i _ ↦ ?_) hgeom)
      exact (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn i)
    have hd₁ : (1 - p).totalDegree ≤ e :=
      (totalDegree_sub _ _).trans (max_le (by simp) hd)
    have h := (of_mem hf hd₁ le_rfl).mul_left hs
    refine (h.mono (k' := e * (m + 1)) (by nlinarith) ?_).congr
      (geom_sum_mul_neg p (m + 1))
    simpa using hsn

/-- Powers of the unit-ball constraint in any finite variable type. -/
theorem ball_pow [Fintype σ]
    (hf : 1 - ∑ i : σ, (X i : MvPolynomial σ ℝ) ^ 2 ∈ A) (m : ℕ) :
    LinDerives A (2 * m) (((Fintype.card σ : ℝ) + 1) ^ m)
      (1 - (∑ i : σ, (X i : MvPolynomial σ ℝ) ^ 2) ^ m) := by
  classical
  refine one_sub_pow (IsSumSq.sum_sq _ _) hf
    (totalDegree_finsetSum_le fun i _ ↦ by rw [totalDegree_X_pow]) ?_ m
  refine (coeffNorm1_sum_le _ _).trans ?_
  calc ∑ i : σ, coeffNorm1 ((X i : MvPolynomial σ ℝ) ^ 2)
      ≤ ∑ _i : σ, (1 : ℝ) := sum_le_sum fun i _ ↦ by simp
    _ = Fintype.card σ := by simp

/-- Replace `e N^m - g` by `e - g` using the unit-ball constraint. -/
theorem dehomogenize [Fintype σ]
    (hf : 1 - ∑ i : σ, (X i : MvPolynomial σ ℝ) ^ 2 ∈ A)
    {e : ℝ} (he : 0 ≤ e) {m : ℕ}
    (h : LinDerives A k M (C e * (∑ i : σ, (X i : MvPolynomial σ ℝ) ^ 2) ^ m - g)) :
    LinDerives A (max k (2 * m)) (M + e * ((Fintype.card σ : ℝ) + 1) ^ m) (C e - g) := by
  have h₁ := h.mono (le_max_left k (2 * m)) le_rfl
  have h₂ := ((ball_pow hf m).smul he).mono (le_max_right k _) le_rfl
  exact (h₁.add h₂).congr (by ring)

/-- A constant square bound implies an upper bound, with an additive norm bound. -/
theorem sqrt_sub {e : ℝ} (he : 0 < e) {x : MvPolynomial σ ℝ}
    (h : LinDerives A k M (C (e ^ 2) - x ^ 2)) :
    LinDerives A (max k (2 * x.totalDegree))
      ((M + (coeffNorm1 x + e) ^ 2) / (2 * e)) (C e - x) := by
  have hd : ((C e - x) ^ 2).totalDegree ≤ 2 * x.totalDegree :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2
      ((totalDegree_sub _ _).trans (max_le (by simp) le_rfl)))
  have hn : coeffNorm1 ((C e - x) ^ 2) ≤ (coeffNorm1 x + e) ^ 2 := by
    refine (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) ?_ 2)
    have := coeffNorm1_sub_le (C e : MvPolynomial σ ℝ) x
    rw [coeffNorm1_C, abs_of_pos he] at this
    linarith
  have hs := of_isSumSq A (IsSumSq.sq (C e - x)) (hd.trans (le_max_right k _)) hn
  have ht := ((h.mono (le_max_left _ _) le_rfl).add hs).smul
    (show 0 ≤ 1 / (2 * e) by positivity)
  have hc : (C (1 / (2 * e)) * C (2 * e) : MvPolynomial σ ℝ) = 1 := by
    rw [← C_mul, one_div_mul_cancel (ne_of_gt (by positivity : 0 < 2 * e)), C_1]
  have hx : C (e ^ 2) - x ^ 2 + (C e - x) ^ 2 = C (2 * e) * (C e - x) := by
    simp only [C_pow, C_mul, map_ofNat]
    ring
  convert ht.congr (by rw [hx, ← mul_assoc, hc, one_mul]) using 1
  ring

/-- The corresponding lower bound. -/
theorem sqrt_add {e : ℝ} (he : 0 < e) {x : MvPolynomial σ ℝ}
    (h : LinDerives A k M (C (e ^ 2) - x ^ 2)) :
    LinDerives A (max k (2 * x.totalDegree))
      ((M + (coeffNorm1 x + e) ^ 2) / (2 * e)) (C e + x) := by
  have ht := sqrt_sub (x := -x) he (h.congr (by ring))
  simpa [totalDegree_neg, coeffNorm1_neg] using ht

private theorem isSumSq_root_gap {Q : MvPolynomial σ ℝ} (hQ : IsSumSq Q)
    {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    IsSumSq (Q ^ (m + 1) - C (((m : ℝ) + 1) * c ^ m) * Q + C (m * c ^ (m + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := (isSumSq_C (show 0 ≤ ((m : ℝ) + 1) * c ^ m by positivity)).mul
      (IsSumSq.sq (Q - C c))
    convert (hQ.mul ih).add hs using 1
    push_cast
    simp only [pow_succ, C_mul, C_add, C_pow, C_1]
    ring

/-- Take the root of a constant upper bound for a sum of squares. The norm bound uses the
triangle inequality on the homogeneous tangent polynomial. -/
theorem root {r : ℕ} {c : ℝ} {Q : MvPolynomial σ ℝ}
    (hQ : IsSumSq Q) (hc : 0 < c) (hr : 1 ≤ r)
    (h : LinDerives A k M (C (c ^ r) - Q ^ r)) :
    LinDerives A (max k (r * Q.totalDegree))
      ((M + coeffNorm1 Q ^ r + (r : ℝ) * c ^ (r - 1) * coeffNorm1 Q +
        ((r : ℝ) - 1) * c ^ r) / ((r : ℝ) * c ^ (r - 1))) (C c - Q) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let a : ℝ := ((m : ℝ) + 1) * c ^ m
  let T := Q ^ (m + 1) - C a * Q + C ((m : ℝ) * c ^ (m + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hTd : T.totalDegree ≤ (m + 1) * Q.totalDegree := by
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    refine (totalDegree_sub _ _).trans (max_le (totalDegree_pow _ _) ?_)
    have hd := totalDegree_mul (C a : MvPolynomial σ ℝ) Q
    rw [totalDegree_C, zero_add] at hd
    exact hd.trans (by nlinarith)
  have hTn : coeffNorm1 T ≤ coeffNorm1 Q ^ (m + 1) + a * coeffNorm1 Q +
      (m : ℝ) * c ^ (m + 1) := by
    refine (coeffNorm1_add_le _ _).trans ?_
    refine add_le_add ((coeffNorm1_sub_le _ _).trans (add_le_add
      (coeffNorm1_pow_le _ _) ?_)) ?_
    · rw [coeffNorm1_C_mul, abs_of_pos ha]
    · rw [coeffNorm1_C, abs_of_nonneg (by positivity)]
  have hTs : IsSumSq T := isSumSq_root_gap hQ hc.le m
  have hs := of_isSumSq A hTs (hTd.trans (le_max_right k _)) hTn
  have ht := ((h.mono (le_max_left _ _) le_rfl).add hs).smul (inv_nonneg.2 ha.le)
  have he : C (c ^ (m + 1)) - Q ^ (m + 1) + T = C a * (C c - Q) := by
    dsimp [T, a]
    simp only [pow_succ, C_mul, C_add, C_pow, C_1]
    ring
  have hi : (C a⁻¹ * C a : MvPolynomial σ ℝ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ ha.ne', C_1]
  have ht' := ht.congr (by rw [he, ← mul_assoc, hi, one_mul])
  convert ht' using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  dsimp [a]
  ring

end LinDerives

end

end ABBKS26
