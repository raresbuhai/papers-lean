module

public import ABBKS26.Assembly.ExecRoundCertificatesAuxGeometry

/-! Solver interpretation and concentration for the concrete rounder. -/

@[expose] public section

namespace ABBKS26.Assembly.Exec.RoundCertificates.Reading

open Common Rounding Matrix MvPolynomial
open scoped BigOperators

noncomputable section

theorem objective_valid (I : RoundInput) (hI : I.Concentrated)
    (Q : Matrix (Fin I.ambient) (Fin I.ambient) ℚ) : (objectiveProblem I Q).Valid := by
  obtain ⟨ha, hvalid, _, _, _, _, _, R, ε, _, _, _, _, emb, hemb, _⟩ := hI
  refine ⟨hvalid.even_degree, hvalid.two_le_degree, ?_, hvalid.ball, hvalid.nodup,
    hvalid.const_nonneg, hvalid.numVars_pos⟩
  intro q hq
  have hq' : q = (objectiveProblem I Q).2.2.2.1 := by
    simpa [objectiveProblem, SoS.Solver.Problem.linearTerm, SoS.Solver.Problem.squaredTerms]
      using hq
  subst q
  change (((objectiveProblem I Q).2.2.2.1).toPoly I.problem.numVars).totalDegree ≤ _
  rw [objective_poly I ha Q emb hemb]
  apply (totalDegree_rename_le _ _).trans
  apply le_trans _ hvalid.two_le_degree
  unfold quad
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by
    have h := totalDegree_mul (C ((Q.map (algebraMap ℚ ℝ)) i j)) (X i)
    simpa using Nat.add_le_add_right h 1)

theorem accuracy_error (I : RoundInput) (P : SoS.Solver.Problem)
    (hγ : 0 < I.radius) (_hN : 1 ≤ I.normBound) :
    (solverAccuracy I P : ℝ) * I.normBound *
      2 ^ (2 * (SoS.Solver.encProblem P).length) ≤ (I.radius : ℝ) ^ 4 / 2 ^ 24 := by
  let L := (SoS.Solver.encProblem P).length
  let b := Nat.clog 2 ⌈I.normBound⌉₊
  let c := Nat.clog 2 ⌈1 / I.radius⌉₊
  have hb : (I.normBound : ℝ) ≤ (2 : ℝ) ^ b := by
    have h : I.normBound ≤ (2 : ℚ) ^ b :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
    exact_mod_cast h
  have hc : (1 : ℝ) ≤ I.radius * (2 : ℝ) ^ c := by
    have h : 1 / I.radius ≤ (2 : ℚ) ^ c :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
    have h' := (div_le_iff₀ hγ).1 h
    have h'' := Rat.cast_le (K := ℝ) |>.2 h'
    push_cast at h''
    linarith
  have hγr : (0 : ℝ) < I.radius := Rat.cast_pos.2 hγ
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hc 4
  rw [one_pow, mul_pow] at hpow
  let k := 2 * L + b + 4 * c + Nat.clog 2 (I.ambient + 2) + 24
  have hk : (2 : ℝ) ^ (2 * L) * 2 ^ b * (2 ^ c) ^ 4 * 2 ^ 24 ≤ 2 ^ k := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp only [k]; omega)
  change ((1 / (2 : ℚ) ^ k : ℚ) : ℝ) * I.normBound * 2 ^ (2 * L) ≤ _
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ b * 2 ^ (2 * L) * 2 ^ 24 := by gcongr
    _ ≤ (I.radius : ℝ) ^ 4 *
        (2 ^ (2 * L) * 2 ^ b * (2 ^ c) ^ 4 * 2 ^ 24) := by
      nlinarith [mul_le_mul_of_nonneg_right hpow
        (by positivity : 0 ≤ (2 : ℝ) ^ b * 2 ^ (2 * L) * 2 ^ 24)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

theorem concentration (I : RoundInput) (hI : I.Concentrated)
    (R : Mat I.ambient) (ε : ℝ) (emb : Fin I.ambient ↪ Fin I.problem.numVars)
    (hemb : ∀ i, (emb i).val = i.val)
    (hε : ε ≤ (I.radius : ℝ) ^ 4 / 160000)
    (hsp : rename emb (nsq - 1) ∈ I.problem.system.eq)
    (hDer : SoS.Derives I.problem.system I.problem.degree 1 I.sizeBound
      (rename emb (quad R) - C (1 - ε)))
    (Q : Matrix (Fin I.ambient) (Fin I.ambient) ℚ) (out : SoS.Solver.Output)
    (hc : SoS.Solver.Correct (objectiveProblem I Q)
      (solverAccuracy I (objectiveProblem I Q))
      (solverAccuracy I (objectiveProblem I Q)) out) :
    ((1 - R) * readMoments I out).trace ≤ (I.radius : ℝ) ^ 4 / 150000 := by
  let P := objectiveProblem I Q
  let η : ℝ := solverAccuracy I P
  have hη : 0 ≤ η := by dsimp only [η, solverAccuracy]; positivity
  obtain ⟨y₀, hy₀⟩ := hI.2.2.2.2.2.2.1
  have hfeas : (SoS.PseudoExpectation.ofPoint P.degree y₀).ApproxSatisfies P.system η :=
    (SoS.PseudoExpectation.satisfies_ofPoint hy₀.1 hy₀.2).approxSatisfies.weaken hη
  cases out with
  | none => exact absurd hfeas (hc _)
  | some out =>
  rcases hc with ⟨E, hE, hA, _⟩
  change SoS.PseudoExpectation (Fin I.problem.numVars) I.problem.degree at E
  change SoS.Solver.HasMoments E (out.toPoly I.problem.numVars) at hE
  change E.ApproxSatisfies I.problem.system (η + η) at hA
  have hdeg2 := hI.2.1.two_le_degree
  have hderive := hDer.neg_le_apply (add_nonneg hη hη) hA le_rfl
  rw [map_sub E, E.map_C, moment_quad I hI.1 out E hdeg2 hE emb hemb] at hderive
  have hdeg : (rename emb (nsq - 1 : RPoly I.ambient)).totalDegree ≤ I.problem.degree := by
    simp only [map_sub, map_one, nsq, map_sum, map_pow, rename_X]
    apply (totalDegree_sub _ _).trans
    apply max_le _ (by simp)
    apply le_trans _ hdeg2
    apply totalDegree_finsetSum_le
    intro i _
    simp
  have ht := hA.2 _ hsp 1 (by simpa using hdeg)
  rw [one_mul, SoS.coeffNorm_one, mul_one, map_sub, map_one, map_sub E, E.map_one,
    moment_nsq I hI.1 out E hdeg2 hE emb hemb] at ht
  have hsize : I.sizeBound ≤ I.normBound * 2 ^ (2 * (SoS.Solver.encProblem P).length) := by
    have hN : (0 : ℝ) ≤ I.normBound := by
      exact_mod_cast (zero_le_one.trans hI.2.2.2.2.2.1)
    exact mul_le_mul_of_nonneg_left (constraint_norm_le P) hN
  have hcoef : SoS.coeffNorm (rename emb (nsq - 1 : RPoly I.ambient)) ≤
      2 ^ (2 * (SoS.Solver.encProblem P).length) :=
    ((SoS.coeffNorm_le_coeffNorm1 _).trans
      (coeffNorm1_constraint_le P (List.mem_append_right _ hsp))).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hbound := accuracy_error I P hI.2.2.1 hI.2.2.2.2.2.1
  have hN : (1 : ℝ) ≤ I.normBound := by exact_mod_cast hI.2.2.2.2.2.1
  have hderr := mul_le_mul_of_nonneg_left hsize (add_nonneg hη hη)
  have hterr := mul_le_mul_of_nonneg_left hcoef (add_nonneg hη hη)
  simp only [map_sub, map_one] at hterr
  have hscale : η * 2 ^ (2 * (SoS.Solver.encProblem P).length) ≤
      η * I.normBound * 2 ^ (2 * (SoS.Solver.encProblem P).length) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hη hN) (by positivity)
  rw [sub_mul, one_mul, trace_sub]
  change η * I.normBound * 2 ^ (2 * (SoS.Solver.encProblem P).length) ≤ _ at hbound
  norm_num only [show (2 : ℝ) ^ 24 = 16777216 by norm_num] at hbound
  have hr' : 1 - ε - (I.radius : ℝ) ^ 4 / 8388608 ≤
      (R * readMoments I (some out)).trace := by nlinarith only [hderive, hderr, hbound]
  have ht' : (readMoments I (some out)).trace ≤ 1 + (I.radius : ℝ) ^ 4 / 8388608 := by
    have := (abs_le.1 ht).2
    nlinarith only [this, hterr, hscale, hbound]
  have hγ4 : 0 ≤ (I.radius : ℝ) ^ 4 := by positivity
  linarith

theorem rounded_projection_error (a : RoundArgs) (hγ : 0 < a.2.2.1) (B : Points)
    (hB : RoundProgram.GoodBasis a B) :
    frobSq ((matrixOf a.2.1 (RoundProgram.roundedProjection a B)).map
      (algebraMap ℚ ℝ) - (RoundProgram.output a B).proj) ≤
        (a.2.2.1 : ℝ) ^ 4 / 65536 := by
  let P := (RoundProgram.output a B).proj
  let p := RoundProgram.objectivePrecision a
  have hP : Projection P := (Geometry.basis_geometry a B hB).1
  have hentry (i j : Fin a.2.1) : |P i j| ≤ 1 := by
    let e : Vec a.2.1 := Pi.single j 1
    have he : sqnorm e = 1 := by simp [e, sqnorm]
    have hcol : (P *ᵥ e) i = P i j := by simp [e, mulVec_single]
    have hc := DetRoundAux.projection_contract P hP e
    have hi : (P *ᵥ e) i ^ 2 ≤ sqnorm (P *ᵥ e) := by
      simpa only [sqnorm, dotProduct, ← pow_two] using
        Finset.single_le_sum (fun k _ ↦ sq_nonneg ((P *ᵥ e) k)) (Finset.mem_univ i)
    rw [hcol] at hi
    rw [he] at hc
    nlinarith [sq_abs (P i j), abs_nonneg (P i j)]
  have hproj (i j : Fin a.2.1) :
      (FrameAux.Linear.ent (RoundProgram.projection a.2.1 B) i j : ℝ) =
        P i j := congrArg (fun A ↦ A i j) (Geometry.projection_eq a B)
  have hr (i j : Fin a.2.1) :
      |((matrixOf a.2.1 (RoundProgram.roundedProjection a B)).map
        (algebraMap ℚ ℝ) - P) i j| ≤ 1 / (2 : ℝ) ^ p := by
    have he : FrameAux.Linear.ent (RoundProgram.roundedProjection a B) i j =
        roundRat p (FrameAux.Linear.ent (RoundProgram.projection a.2.1 B) i j) := by
      unfold RoundProgram.roundedProjection FrameAux.Linear.ent
      rw [SoS.Solver.PDTestRat.getD_map_of_eq
        (fun row : List ℚ ↦ row.map (roundRat (RoundProgram.objectivePrecision a)))
        (RoundProgram.projection a.2.1 B) i.val (d := []) (d' := []) rfl]
      exact SoS.Solver.PDTestRat.getD_map_of_eq _ _ _ (d' := 0) (by simp [roundRat])
    have habs : |FrameAux.Linear.ent (RoundProgram.projection a.2.1 B) i j| ≤
        (2 : ℚ) ^ 0 := by
      apply Rat.cast_le (K := ℝ) |>.1
      simpa only [Rat.cast_abs, pow_zero, Rat.cast_one, hproj] using hentry i j
    have herr := (NestedProgram.rounded_coefficient p 0 _ habs).1
    change |((FrameAux.Linear.ent (RoundProgram.roundedProjection a B) i j : ℚ) : ℝ) -
      P i j| ≤ _
    rw [he, ← hproj]
    exact herr
  have hpow : 1024 * (a.2.1 + 1 : ℚ) / a.2.2.1 ^ 2 ≤ (2 : ℚ) ^ p :=
    (Nat.le_ceil _).trans (by
      dsimp only [p, RoundProgram.objectivePrecision]
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
  have hg : (0 : ℝ) < a.2.2.1 := Rat.cast_pos.2 hγ
  have hpow' : 1024 * (a.2.1 + 1 : ℝ) ≤ (2 : ℝ) ^ p * a.2.2.1 ^ 2 := by
    have h := (div_le_iff₀ (sq_pos_of_pos hγ)).1 hpow
    exact_mod_cast h
  have hδ : (a.2.1 : ℝ) / (2 : ℝ) ^ p ≤ (a.2.2.1 : ℝ) ^ 2 / 256 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc
    _ ≤ ∑ _i : Fin a.2.1, ∑ _j : Fin a.2.1, (1 / (2 : ℝ) ^ p) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hr i j) 2
    _ = ((a.2.1 : ℝ) / (2 : ℝ) ^ p) ^ 2 := by simp; ring
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (by positivity) hδ 2
      convert h using 1
      ring


end

end ABBKS26.Assembly.Exec.RoundCertificates.Reading
