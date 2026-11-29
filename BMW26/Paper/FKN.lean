module

public import BMW26.SoS.FKN
public import SumOfSquares.Calculus

/-!
# Theorem 4.1, as stated in `Challenge.lean`

`BMW26.sos_fkn_of_fkn`, with `K = 2^200`. It comes from `BMW26.fkn`, which proves
`∑ᵢ f̂(i)⁴ - 1 + 10 (1 - ∑ᵢ f̂(i)²) ≥ 0` from the Boolean constraints alone, in the variables
`Cube d`, by a proof of size at most `2^(40 (d + 4))`:

* take for the Boolean constraints the cube system `SoS.cubeSystem (Cube d)` (the equalities
  `X x² - 1`), and rename the variables `x ↦ some x` (`SoS.Derives.subst`: substituting variables
  for variables keeps the degree and the size), which turns `aP {i}` into `fourierCoeff i` and the
  cube system into the equalities of `fknSystem q` (`SoS.Derives.of_subset`);
* add `10 (∑ᵢ ⟨f, χᵢ⟩² - (1 - q))` and `(K - 10) q`, multiples of the two inequalities of
  `fknSystem q`:
  `∑ ⟨f, χᵢ⟩⁴ - (1 - K q) = (∑ ⟨f, χᵢ⟩⁴ - 1 + 10 (1 - ∑ ⟨f, χᵢ⟩²)) + 10 (∑ ⟨f, χᵢ⟩² - (1 - q)) +
  (K - 10) q`. Every term uses at most one inequality, so the width is `1`;
* bound the size: since `‖⟨f, χᵢ⟩‖₁ ≤ 1`, it is at most
  `2^(40 (d + 4)) + 10 (d + 1) + K ‖q‖₁ ≤ K^(d + 1) (1 + ‖q‖₁)`.

The one constant `K` is both the factor of `q` and the base of the size bound, hence large.
-/

@[expose] public section

namespace BMW26

open MvPolynomial SoS

/-- Renaming the variables `x ↦ some x` turns `aP {i}` into `⟨f, χᵢ⟩`. -/
theorem aeval_aP {d : ℕ} (i : Fin d) :
    aeval (fun x : Cube d ↦ (X (some x) : MvPolynomial (FKNVar d) ℝ)) (aP {i}) =
      fourierCoeff i := by
  simp [aP, fcP, fourierCoeff, chi_singleton, MvPolynomial.algebraMap_eq]

theorem totalDegree_fourierCoeff {d : ℕ} (i : Fin d) : (fourierCoeff i).totalDegree ≤ 1 :=
  FKN.deg_C_mul _ (FKN.deg_sum _ fun _ _ ↦ FKN.deg_C_mul _ (totalDegree_X _).le)

theorem coeffNorm1_fourierCoeff {d : ℕ} (i : Fin d) : coeffNorm1 (fourierCoeff i) ≤ 1 := by
  refine (FKN.nm_C_mul _ (FKN.nm_sum (a := 1) _ fun x _ ↦ ?_)).trans (le_of_eq ?_)
  · rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one]
    unfold sgn
    split_ifs <;> norm_num
  · rw [FKN.card_cube, mul_one, abs_of_pos (by positivity)]
    field_simp

/-- `‖∑ᵢ ⟨f, χᵢ⟩ʲ - 1‖₁ ≤ d + 1`. -/
theorem coeffNorm1_sum_fourierCoeff_pow_sub_one {d : ℕ} (j : ℕ) :
    coeffNorm1 (∑ i, fourierCoeff i ^ j - 1 : MvPolynomial (FKNVar d) ℝ) ≤ d + 1 := by
  have h : coeffNorm1 (∑ i, fourierCoeff i ^ j - 1 : MvPolynomial (FKNVar d) ℝ) ≤
      (Finset.univ : Finset (Fin d)).card * 1 + 1 := FKN.nm_sub (FKN.nm_sum Finset.univ fun i _ ↦
    ((coeffNorm1_pow_le (fourierCoeff i) j).trans
      (pow_le_one₀ (coeffNorm1_nonneg _) (coeffNorm1_fourierCoeff i)))) coeffNorm1_one.le
  simpa using h

/-- The cube system, renamed `x ↦ some x`, is part of `fknSystem q`. -/
theorem map_cubeSystem_le {d : ℕ} (q : MvPolynomial (FKNVar d) ℝ) :
    (cubeSystem (Cube d)).map (fun x ↦ (X (some x) : MvPolynomial (FKNVar d) ℝ)) ≤
      fknSystem q := by
  refine ⟨by simp [cubeSystem], ?_⟩
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨x, by simp⟩

/-- **[BMW26, Theorem 4.1]**, the statement of `Challenge.lean`, with `K = 2^200`. -/
theorem sos_fkn_of_fkn :
    ∃ K : ℝ, ∀ (d : ℕ) (q : MvPolynomial (FKNVar d) ℝ), q.totalDegree ≤ 2 →
      Derives (fknSystem q) 4 1 (K ^ (d + 1) * (1 + coeffNorm1 q))
        (∑ i, fourierCoeff i ^ 4 - (1 - C K * q)) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 200 := ⟨_, rfl⟩
  refine ⟨K, fun d q hq ↦ ?_⟩
  -- `fkn` over `Cube d`, renamed `x ↦ some x`.
  have h0 := fkn (w := 1) (cubeSystem (Cube d)) X_sq_sub_one_mem_cubeSystem
  have h1 := (h0.subst (fun x ↦ (X (some x) : MvPolynomial (FKNVar d) ℝ)) (e := 1) (L := 1)
    (fun x ↦ (totalDegree_X _).le) le_rfl (fun x ↦ (coeffNorm1_X _).le)).of_subset
    (map_cubeSystem_le q)
  rw [mul_one, one_pow, one_mul] at h1
  simp only [map_add, map_sub, map_sum, map_pow, map_one, map_mul, map_ofNat, aeval_aP] at h1
  -- The two inequalities.
  set a : MvPolynomial (FKNVar d) ℝ := ∑ i, fourierCoeff i ^ 2 - (1 - q) with ha
  have hdeg2 : (∑ i, fourierCoeff i ^ 2 : MvPolynomial (FKNVar d) ℝ).totalDegree ≤ 2 :=
    FKN.deg_sum _ fun i _ ↦ FKN.deg_sq (totalDegree_fourierCoeff i)
  have hI1 : Derives (fknSystem q) 4 1 (coeffNorm1 a) a :=
    Derives.of_mem (Set.mem_insert _ _)
      ((FKN.deg_sub hdeg2 (FKN.deg_sub FKN.deg_one hq)).trans (by norm_num))
  have hI2 : Derives (fknSystem q) 4 1 (coeffNorm1 q) q :=
    Derives.of_mem (Set.mem_insert_of_mem _ rfl) (hq.trans (by norm_num))
  have hK10 : (10 : ℝ) ≤ K := by rw [hK]; norm_num
  have h := (h1.add (hI1.C_mul (by norm_num : (0 : ℝ) ≤ 10))).add
    (hI2.C_mul (sub_nonneg.2 hK10))
  refine (h.congr ?_).mono_size ?_
  · rw [ha, C_sub, show (C 10 : MvPolynomial (FKNVar d) ℝ) = 10 from map_ofNat C 10]
    ring
  -- The size.
  have hq0 := coeffNorm1_nonneg q
  have ha1 : coeffNorm1 a ≤ d + 1 + coeffNorm1 q := by
    have e : a = (∑ i, fourierCoeff i ^ 2 - 1) + q := by rw [ha]; ring
    rw [e]
    exact (coeffNorm1_add_le _ _).trans
      (add_le_add (coeffNorm1_sum_fourierCoeff_pow_sub_one 2) le_rfl)
  have hd : 10 * ((d : ℝ) + 1) ≤ 2 ^ (40 * (d + 4)) := by
    have h1 : (d : ℝ) + 1 ≤ 2 ^ (d + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := d + 1)).le
    have h2 : (2 : ℝ) ^ 4 * 2 ^ (d + 1) ≤ 2 ^ (40 * (d + 4)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hB : 2 * 2 ^ (40 * (d + 4)) ≤ K ^ (d + 1) := by
    rw [hK, ← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hKK : K ≤ K ^ (d + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hKK hq0, mul_le_mul_of_nonneg_left ha1
    (by norm_num : (0 : ℝ) ≤ 10)]

end BMW26
