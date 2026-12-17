import Mathlib
import Proofs.parametric_smooth_derivatives

set_option autoImplicit false

namespace approximation_growth_bounds.smooth_fiber_analysis

open bounded_height_finiteness.K bounded_height_finiteness.K.smoothness_algebra bounded_height_finiteness.K.bounded_function_algebra bounded_height_finiteness.K.approximation_transfer_2 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ kappa_witness μ ι : Type} [Fintype κ] [Fintype kappa_witness] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : matrix_inverse_data X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem volume_bound_estimate {b : ℕ} (hC : smooth_homogeneous C) (hb : nat_le_mul_bound C M b) (h : triple_complementary_flag C M ξ l B ψ K) (hB : IsOpen B)
    (hd : finrank ℝ X = finrank ℝ (kappa_witness ⊕ μ → ℝ)) {H : X → kappa_witness → ℝ} (hH : ∀ i, hermitian_complex_structure C M fun x => H x i) (s : kappa_witness → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim s n ∈ n_fibering_set C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b : ℕ) := by
  classical
  have c1 := cont_diff_sum_elim (vector_bounded_implies_contdiff hC (smooth_family_from_pointwise hH)) h.cd
  have op := (n_fibering_set_is_open (N := N) hd hC.1 c1).preimage (show Continuous fun p : (kappa_witness → ℝ) × (μ → ℝ) => Sum.elim p.1 p.2 from
    continuous_pi (by rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop))
  have h_coeff_bound_5 : IsOpen {n | n ∈ B ∧ Sum.elim s n ∈ n_fibering_set C.U (fun x => Sum.elim (H x) (l x)) N} :=
    hB.inter (op.preimage (Continuous.prodMk_right s))
  rw [h_coeff_bound_5.measure_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun Q => iSup_le fun q_bracket_bound => iSup_le fun pm_identity => ?_
  obtain ⟨r, height_zero_real, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (pm_identity.eventually_forall_of_forall_eventually
    (x₀ := s) (P := fun u n => Sum.elim u n ∈ n_fibering_set C.U (fun x => Sum.elim (H x) (l x)) N) fun n hn => op.mem_nhds (q_bracket_bound hn).2)
  let box : Set (μ → ℝ) → Set (kappa_witness ⊕ μ → ℝ) := fun Q =>
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ) ⁻¹' Metric.closedBall s r ×ˢ Q
  have bound_iterated : ∀ Q, volume (box Q) = volume (Metric.closedBall s r) * volume Q := fun Q =>
    ((volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ).measure_preimage_equiv _).trans (Measure.prod_prod _ _)
  have k_leq_R_bound : ∀ Q, IsClosed Q → IsClosed (box Q) := fun Q h => (Metric.isClosed_closedBall.prod h).preimage
    (show Continuous fun y : kappa_witness ⊕ μ → ℝ => ((fun i => y (.inl i), fun i => y (.inr i)) : (kappa_witness → ℝ) × (μ → ℝ)) by fun_prop)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hd.symm
  have C_r2_times_combined_plus_T_pow := hC.1.preimage e.continuous
  have ce : ∀ Ψ : X → kappa_witness ⊕ μ → ℝ, ContDiffOn ℝ 1 Ψ C.U → ContDiffOn ℝ 1 (Ψ ∘ e) (e ⁻¹' C.U) := fun Ψ h =>
    h.comp e.contDiff.contDiffOn fun _ h => h
  obtain ⟨row, r1, r2⟩ : ∃ row : (X →L[ℝ] ℝ) → kappa_witness ⊕ μ → ℝ, (∀ φ t, row φ ⬝ᵥ t = φ (e t)) ∧
      ∀ (Ψ : X → kappa_witness ⊕ μ → ℝ) y, ContDiffOn ℝ 1 Ψ C.U → e y ∈ C.U →
        (fderiv ℝ (Ψ ∘ e) y).det = (Matrix.of fun i => row (fderiv ℝ (fun x => Ψ x i) (e y))).det :=
    ⟨fun φ k => φ (e (Pi.single k 1)), fun φ t => by
      conv_rhs => rw [pi_eq_sum_univ' t]
      simp [dotProduct, mul_comm], fun Ψ y h hy => by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', e.comp_right_fderiv]
      refine congrArg _ (Matrix.ext fun i k => ?_)
      rw [LinearMap.toMatrix'_apply]
      exact fderiv_parametric_family ((h.differentiableOn one_ne_zero).differentiableAt (hC.1.mem_nhds hy)) _ i⟩
  have image_in_domain : MeasurableSet (e ⁻¹' C.U ∩ ((fun x => Sum.elim (H x) (l x)) ∘ e) ⁻¹' box Q) := by
    obtain ⟨u, u1, double_submodule_via_product⟩ := continuousOn_iff_isClosed.1 (ce _ c1).continuousOn _ (k_leq_R_bound Q pm_identity.isClosed)
    rw [inter_comm, double_submodule_via_product]
    exact u1.measurableSet.inter C_r2_times_combined_plus_T_pow.measurableSet
  have pj : ∀ (j : μ → ι) i, hermitian_complex_structure C M fun x => Sum.elim (H x) (fun a => ψ (j a) x) i := by
    rintro j (i | i); exacts [hH i, h.to_mvpolynomial _]
  have matrix_conjugate := fun j => vector_bounded_implies_contdiff hC (smooth_family_from_pointwise (pj j))
  have main := (fibering_lower_bound_integral C_r2_times_combined_plus_T_pow (ce _ c1) (k_leq_R_bound Q pm_identity.isClosed).measurableSet image_in_domain fun y hy => fibering_set_monotone_under_equiv e
    (Sum.elim_comp_inl_inr y ▸ hr hy.1 _ hy.2)).trans (setLIntegral_mono' (g := fun y => ∑ j : μ → ι,
      (K : ℝ≥0∞) ^ Fintype.card μ * ENNReal.ofReal
        |(fderiv ℝ ((fun x => Sum.elim (H x) fun a => ψ (j a) x) ∘ e) y).det|) image_in_domain fun y hy => by
    obtain ⟨j, hj⟩ := matrix_determinant_bound_by_dominance (fun i => row (fderiv ℝ (fun x => Sum.elim (H x) (l x) i) (e y)))
      (fun j => row (fderiv ℝ (ψ j) (e y))) K.cast_nonneg (Finset.univ.map Embedding.inr) fun a ha t => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
        simp only [r1]
        exact (h.extract_witness_from_existential_bounded_field_degree_framework _ hy.1 (q_bracket_bound hy.2.2).1).2 a _
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (j ∘ .inr)))
    rw [r2 _ y c1 hy.1, r2 _ y (matrix_conjugate _) hy.1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow K.cast_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hj.trans_eq ?_)
    rw [Finset.card_map, Finset.card_univ]
    congr 4
    funext i
    rcases i with i | i <;> simp [Finset.piecewise])
  have mm : ∀ Ψ : (kappa_witness ⊕ μ → ℝ) → kappa_witness ⊕ μ → ℝ, Measurable fun y =>
      (K : ℝ≥0∞) ^ Fintype.card μ * ENNReal.ofReal |(fderiv ℝ Ψ y).det| := fun Ψ =>
    (((ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Ψ)).abs).ennreal_ofReal).const_mul _
  rw [lintegral_finset_sum _ fun j _ => mm _] at main
  replace main := main.trans (Finset.sum_le_card_nsmul _ _ ((K : ℝ≥0∞) ^ Fintype.card μ *
      (b * volume (box (Metric.closedBall 0 K)))) fun j _ => by
    rw [lintegral_const_mul' _ _ (by simp)]
    refine mul_le_mul_right (fibering_upper_bound_integral C_r2_times_combined_plus_T_pow (ce _ (matrix_conjugate j)) (k_leq_R_bound _ Metric.isClosed_closedBall).measurableSet image_in_domain inter_subset_left
      (fun y hy => ⟨hy.2.1, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg K.cast_nonneg).2 fun a =>
        (h.extract_witness_from_existential_bounded_field_degree_framework _ hy.1 (q_bracket_bound hy.2.2).1).1 _)⟩) fun y n hy => ?_) _
    obtain ⟨Z, integer_matrix_one, total_scale⟩ := fibering_set_monotone_under_equiv e.symm hy
    rw [comp_assoc, e.self_comp_symm, comp_id, ← preimage_comp, e.self_comp_symm, preimage_id] at total_scale
    exact integer_matrix_one.trans (hb _ (fun x => Sum.elim (H x) (fun a => ψ (j a) x) - y) (smooth_family_from_pointwise fun i => .congr
      (fun x _ => sub_eq_add_neg _ _) (.add (pj j i) (.mono M.zero_le (.const (-y i))))) Z fun x hx =>
        ⟨(total_scale x hx).1.1, sub_eq_zero.2 (total_scale x hx).2, by rw [fderiv_sub_const]; exact injective_linear_equiv_bijective hd (total_scale x hx).1.2⟩))
  rw [bound_iterated, bound_iterated, Real.volume_pi_closedBall 0 K.cast_nonneg, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul] at main
  refine (ENNReal.mul_le_mul_iff_right (Metric.measure_closedBall_pos volume s height_zero_real).ne'
    measure_closedBall_lt_top.ne).1 ((mul_left_comm _ _ _).le.trans (main.trans_eq ?_))
  rw [show ((2 * K : ℝ)) ^ Fintype.card μ = ((2 * K) ^ Fintype.card μ : ℕ) by norm_cast, ENNReal.ofReal_natCast]
  push_cast
  simp only [mul_pow]
  ring

end approximation_growth_bounds.smooth_fiber_analysis
