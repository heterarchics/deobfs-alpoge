module

public import Proofs.step_function_energy
import Proofs.integrated_degree_energy

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

namespace term_znkbkc
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} (L : term_znkbkc M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem step_commutes_with_ev (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) (a : ℝ) :
    (L.eval_at_point_integrated_degree_energy s ξ).step a = L.ev s (ξ.step a) := rfl
theorem ev_left_inverse_of (s : K) (x : M.F) : L.eval_at_point_integrated_degree_energy s (L.lift_to_step_function x) = x := by
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => L.ev_nat_seq_eq s _)
theorem norm_of_shifted_is_zero (x : M.F) : L.integrated_degree (L.lift_to_step_function x) = 0 := by
  simp [integrated_degree, lift_to_step_function, L.norm_of_trivial_sub_zero]
private theorem shift_of_zero_is_zero (s : K) : L.eval_at_point_integrated_degree_energy s 0 = 0 := by
  exact step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ _ _
private theorem norm_of_zero_is_zero_integrated_degree_energy : L.integrated_degree 0 = 0 := by
  simp [integrated_degree, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, apply_ite L.dg, L.dg_is_bot.top, L.dg_is_bot.bot]
theorem shift_nsmul_compat (s : K) (c : ℝ≥0) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.eval_at_point_integrated_degree_energy s (c • ξ) = c • L.eval_at_point_integrated_degree_energy s ξ := by
  exact step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ c ξ
theorem shift_smul_compat (s : K) (c : ℝ) (ξ : step_function_structure_entropy_decomposition_determinant L.S) :
    L.eval_at_point_integrated_degree_energy s (ξ.translate_step c) = (L.eval_at_point_integrated_degree_energy s ξ).translate_step c := rfl
theorem shift_preserves_some_invariant (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : norm_from_origin (L.eval_at_point_integrated_degree_energy s ξ) = norm_from_origin ξ := by
  exact (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ ξ).2
private theorem shift_increases_distance_integrated_degree_energy_3 (s : K) (ξ ζ : step_function_structure_entropy_decomposition_determinant L.S) : inner_product_form ξ ζ ≤ inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) := by
  exact (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ ζ).1
theorem shift_is_nonexpansive_integrated_degree_energy_3 (s : K) (ξ ζ : step_function_structure_entropy_decomposition_determinant L.S) : dist (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) ≤ dist ξ ζ := by
  have h := (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (L.ev s) (L.elem_val_eq s) (L.ev_spec_iso_inv_eq_ring_hom s)).dist_le_mul ξ ζ
  rw [NNReal.coe_one, one_mul] at h
  exact h
theorem shift_preserves_boundedness_integrated_degree_energy (s : K) {ξ : step_function_structure_entropy_decomposition_determinant L.S} : step_function_threshold_probabilistic_independence_bounds (L.eval_at_point_integrated_degree_energy s ξ) R ↔ step_function_threshold_probabilistic_independence_bounds ξ R := by
  have top : ∀ x, L.ev s x = ⊤ ↔ x = ⊤ := fun x =>
    ⟨fun h => valued_complete_lattice.val_ge_diameter_eq_top (by
      rw [← L.elem_val_eq s x, h, L.top_val_eq_one, ← hM]; exact le_rfl),
      fun h => h ▸ L.ev_spec_iso_inv_eq_ring_hom s⟩
  have bot : ∀ x, L.ev s x = ⊥ ↔ x = ⊥ := fun x =>
    ⟨fun h => valued_complete_lattice.nonpositive_implies_bot (le_of_eq (by rw [← L.elem_val_eq s x, h, valued_complete_lattice.val_bot])),
      fun h => h ▸ L.evaluation_at_bot_is_bot s⟩
  simp only [step_function_threshold_probabilistic_independence_bounds, eval_at_point_integrated_degree_energy, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, top, bot]
theorem norm_nsmul_homogeneity (c : ℝ≥0) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.integrated_degree (c • ξ) = c * L.integrated_degree ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [normed_smul_metric_space.zero_smul', norm_of_zero_is_zero_integrated_degree_energy, ENNReal.coe_zero, zero_mul]
  · simp only [integrated_degree, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc, div_eq_inv_mul]
    rw [← lintegral_map (L.dg_is_bot.D_measurable_along_path ξ) (measurable_const_mul ((c : ℝ)⁻¹)),
      Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hc)), lintegral_smul_measure,
      inv_inv, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul]
theorem norm_smul_invariance (c : ℝ) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.integrated_degree (ξ.translate_step c) = L.integrated_degree ξ := by
  simp only [integrated_degree, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  exact lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c
theorem norm_triangle_inequality_integrated_degree_energy {ξ ζ : step_function_structure_entropy_decomposition_determinant L.S} (hξ : step_function_threshold_probabilistic_independence_bounds ξ R) (hζ : step_function_threshold_probabilistic_independence_bounds ζ R) :
    L.integrated_degree (ξ ⊞₂ ζ) ≤ L.integrated_degree ξ + L.integrated_degree ζ := by
  exact L.dg_is_bot.lintop_D_step_subadditive L.top_val_eq_one hξ hζ
private theorem shift_distance_bound_single {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hR : 0 ≤ R) (hξ : step_function_threshold_probabilistic_independence_bounds ξ R) (h₁ : L.integrated_degree ξ ≠ ∞)
    {y : L.S} (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (L.ev s y)) (L.eval_at_point_integrated_degree_energy s ξ) - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule y) ξ) ≤
      (L.integrated_degree ξ).toReal + 2 * R * (L.dg y).toReal := by
  have e : ∀ s ∈ T, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (L.ev s y)) (L.eval_at_point_integrated_degree_energy s ξ) - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule y) ξ =
      ∫ a in -R..R, L.ev_join_meet_defect s (ξ.step a) y := by
    intro s _
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (step_function_structure_entropy_decomposition_determinant.of_submodule (L.ev s y)), normed_smul_metric_space.inner_symm_normed_cone_structure (step_function_structure_entropy_decomposition_determinant.of_submodule y),
      ((L.shift_preserves_boundedness_integrated_degree_energy s).2 hξ).meet_val_sum_identity hR, hξ.meet_val_sum_identity hR, L.elem_val_eq, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (interval_integrable_meet (L.eval_at_point_integrated_degree_energy s ξ) (L.ev s y) _ _)
        (interval_integrable_meet ξ y _ _)]
    rfl
  have hl : ∀ s ∈ T, IntervalIntegrable (fun a => L.ev_join_meet_defect s (ξ.step a) y) volume (-R) R :=
    fun s _ => (interval_integrable_meet (L.eval_at_point_integrated_degree_energy s ξ) (L.ev s y) _ _).sub
      (interval_integrable_meet ξ y _ _)
  rw [Finset.sum_congr rfl e,
    ← intervalIntegral.integral_finset_sum (f := fun s a => L.ev_join_meet_defect s (ξ.step a) y) hl]
  calc _ ≤ ∫ a in -R..R, ((L.dg (ξ.step a)).toReal + (L.dg y).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hl s hs).1,
            integrable_finset_sum T fun s hs => (hl s hs).2⟩
          ((dg_step_integrable h₁).intervalIntegrable.add intervalIntegrable_const) ?_
        filter_upwards [dg_step_ae_finite_integrated_degree_energy_3 h₁] with a ha
        have := sum_distance_bound_integrated_degree_energy ha hy T
        linarith [ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊔ y)),
          ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊓ y))]
    _ = _ := by
      rw [intervalIntegral.integral_add (dg_step_integrable h₁).intervalIntegrable
        intervalIntegrable_const, integral_dg_step_eq_total hξ h₁, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
theorem shift_distance_bound_pair {ξ ζ : step_function_structure_entropy_decomposition_determinant L.S} (hR : 0 ≤ R) (hξ : step_function_threshold_probabilistic_independence_bounds ξ R) (hζ : step_function_threshold_probabilistic_independence_bounds ζ R)
    (h₁ : L.integrated_degree ξ ≠ ∞)
    (h₂ : L.integrated_degree ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form ξ ζ) ≤
      2 * R * ((L.integrated_degree ξ).toReal + (L.integrated_degree ζ).toReal) := by
  have e : ∀ s ∈ T, inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form ξ ζ = ∫ a in -R..R,
      (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((L.eval_at_point_integrated_degree_energy s ξ).step a)) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (ξ.step a)) ζ) := by
    intro s _
    have hs := (L.shift_preserves_boundedness_integrated_degree_energy s).2 hξ
    rw [step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hR hs.1 hs.2, step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hR hξ.1 hξ.2,
      intervalIntegral.integral_sub (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 _ _ _ _)
        (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 ξ ζ _ _),
      show (L.eval_at_point_integrated_degree_energy s ζ).step_mean = ζ.step_mean from step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ ζ]
    ring
  have hi : ∀ s ∈ T, IntervalIntegrable (fun a => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((L.eval_at_point_integrated_degree_energy s ξ).step a)) (L.eval_at_point_integrated_degree_energy s ζ) -
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (ξ.step a)) ζ) volume (-R) R := fun s _ =>
    (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 _ _ _ _).sub (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 _ _ _ _)
  rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finset_sum (f := fun s a =>
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((L.eval_at_point_integrated_degree_energy s ξ).step a)) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (ξ.step a)) ζ) hi]
  calc _ ≤ ∫ a in -R..R, ((L.integrated_degree ζ).toReal + 2 * R * (L.dg (ξ.step a)).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hi s hs).1,
            integrable_finset_sum T fun s hs => (hi s hs).2⟩
          (intervalIntegrable_const.add ((dg_step_integrable h₁).intervalIntegrable.const_mul _)) ?_
        filter_upwards [dg_step_ae_finite_integrated_degree_energy_3 h₁] with a ha using L.shift_distance_bound_single hR hζ h₂ ha T
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((dg_step_integrable h₁).intervalIntegrable.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_dg_step_eq_total hξ h₁, smul_eq_mul]
      ring
theorem expected_shift_distance_bound_integrated_degree_energy_3 {ξ ζ : step_function_structure_entropy_decomposition_determinant L.S} (hν : ultraproduct_transfer_framework ν π) (hR : 0 ≤ R) (hξ : step_function_threshold_probabilistic_independence_bounds ξ R)
    (hζ : step_function_threshold_probabilistic_independence_bounds ζ R)
    (h₁ : L.integrated_degree ξ ≠ ∞) (h₂ : L.integrated_degree ζ ≠ ∞) :
    (𝔼 i, (inner_product_form (L.eval_at_point_integrated_degree_energy (ν i) ξ) (L.eval_at_point_integrated_degree_energy (ν i) ζ) - inner_product_form ξ ζ)) ≤
      π * (2 * R * ((L.integrated_degree ξ).toReal + (L.integrated_degree ζ).toReal)) := by
  exact hν.expected_value_bound_probabilistic_independence_bounds_3 (f := fun s => inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form ξ ζ)
    (fun s => sub_nonneg.2 (L.shift_increases_distance_integrated_degree_energy_3 s ξ ζ)) fun T => L.shift_distance_bound_pair hR hξ hζ h₁ h₂ T
theorem shift_triangle_defect_bound (s : K) (ξ ζ : step_function_structure_entropy_decomposition_determinant L.S) : dist (L.eval_at_point_integrated_degree_energy s (ξ ⊞₂ ζ)) (L.eval_at_point_integrated_degree_energy s ξ ⊞₂ L.eval_at_point_integrated_degree_energy s ζ) ^ 2 ≤
    2 * (inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form ξ ζ) := by
  have h1 := normed_smul_metric_space.additive_pairing (L.eval_at_point_integrated_degree_energy s (ξ ⊞₂ ζ)) (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ)
  have h2 := L.shift_increases_distance_integrated_degree_energy_3 s (ξ ⊞₂ ζ) ξ
  have h3 := L.shift_increases_distance_integrated_degree_energy_3 s (ξ ⊞₂ ζ) ζ
  have h4 := normed_smul_metric_space.additive_pairing ξ ξ ζ
  have h5 := normed_smul_metric_space.additive_pairing ζ ξ ζ
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure (ξ ⊞₂ ζ)] at h2 h3
  rw [normed_smul_metric_space.norm_sq_eq_sq_norm] at h4 h5
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure ζ ξ] at h5
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, L.shift_preserves_some_invariant, normed_smul_metric_space.norm_sq_expansion, normed_smul_metric_space.norm_sq_expansion, L.shift_preserves_some_invariant, L.shift_preserves_some_invariant]
  linarith

private theorem energy_decomposition (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) :
    L.quadratic_energy_functional ν ϑ z ξ = (𝔼 i, norm_from_origin (z i) ^ 2) / 2 - L.linear_energy_functional ν ϑ z ξ + norm_from_origin ξ ^ 2 / 2 := by
  simp only [quadratic_energy_functional, linear_energy_functional, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, shift_preserves_some_invariant, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring
private theorem minimizer_iff_characterization {z : ι → M.F} {ξ : step_function_structure_entropy_decomposition_determinant L.S} : L.quadratic_energy_minimizer ν ϑ z ξ ↔ L.integrated_degree ξ ≠ ∞ ∧
    ∀ ζ, L.integrated_degree ζ ≠ ∞ → L.linear_energy_functional ν ϑ z ζ - inner_product_form ζ ξ ≤ L.linear_energy_functional ν ϑ z ξ - norm_from_origin ξ ^ 2 := by
  simp only [quadratic_energy_minimizer, energy_decomposition, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure]
  refine and_congr_right fun _ => forall_congr' fun ζ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith
private theorem eval_top_equals_norm {L : Type*} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ⊤) x = x.step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.step_top_eq_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul]
private theorem interval_integrable_dual_pairing (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => inner_product_form y (step_function_structure_entropy_decomposition_determinant.of_submodule (L.ev s (ξ.step c)))) volume a b := by
  simp only [normed_smul_metric_space.inner_symm_normed_cone_structure y]
  exact step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 (L.eval_at_point_integrated_degree_energy s ξ) y a b
omit [Nonempty ι] in
private theorem interval_integrable_energy_density (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.approximation_step_frobenius_approximation_convergence ν z (ξ.step c)) volume a b := by
  simp only [approximation_step_frobenius_approximation_convergence, Finset.expect_eq_sum_div_card]
  exact IntervalIntegrable.div_const
    ⟨integrable_finset_sum _ fun i _ => (L.interval_integrable_dual_pairing (ν i) ξ (z i) a b).1,
      integrable_finset_sum _ fun i _ => (L.interval_integrable_dual_pairing (ν i) ξ (z i) a b).2⟩ _
omit [Nonempty ι] in
private theorem energy_integral_formula (z : ι → M.F) {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hR : 0 ≤ R) (hξ : step_function_threshold_probabilistic_independence_bounds ξ R)
    (h : L.integrated_degree ξ ≠ ∞) : L.linear_energy_functional ν ϑ z ξ = -R * L.approximation_step_frobenius_approximation_convergence ν z ⊤ +
      ∫ a in -R..R, (L.approximation_step_frobenius_approximation_convergence ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have e1 : ∀ i, inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) = -R * inner_product_form (z i) (step_function_structure_entropy_decomposition_determinant.of_submodule (L.ev (ν i) ⊤)) +
      ∫ a in -R..R, inner_product_form (z i) (step_function_structure_entropy_decomposition_determinant.of_submodule (L.ev (ν i) (ξ.step a))) := fun i => by
    have hi := (L.shift_preserves_boundedness_integrated_degree_energy (ν i)).2 hξ
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ), step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hR hi.1 hi.2, L.ev_spec_iso_inv_eq_ring_hom,
      normed_smul_metric_space.inner_symm_normed_cone_structure (z i) (step_function_structure_entropy_decomposition_determinant.of_submodule ⊤), eval_top_equals_norm]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => normed_smul_metric_space.inner_symm_normed_cone_structure _ _
  have almost_every : ∫ a in -R..R, L.approximation_step_frobenius_approximation_convergence ν z (ξ.step a) =
      𝔼 i, ∫ a in -R..R, inner_product_form (z i) (step_function_structure_entropy_decomposition_determinant.of_submodule (L.ev (ν i) (ξ.step a))) := by
    simp only [approximation_step_frobenius_approximation_convergence, Finset.expect_eq_sum_div_card, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      L.interval_integrable_dual_pairing (ν i) ξ (z i) _ _]
  rw [intervalIntegral.integral_sub (L.interval_integrable_energy_density z ξ _ _)
      ((dg_step_integrable h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_dg_step_eq_total hξ h, almost_every]
  simp only [linear_energy_functional, approximation_step_frobenius_approximation_convergence, e1, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring
omit [Nonempty ι] in
private theorem energy_bound_under_hypothesis (h_threshold_pos : 0 ≤ ϑ) {z : ι → M.F} {h : step_function_structure_entropy_decomposition_determinant L.S}
    (H : ∀ (ζ : step_function_structure_entropy_decomposition_determinant L.S) (A : ℝ≥0), step_function_threshold_probabilistic_independence_bounds ζ A → L.integrated_degree ζ ≠ ∞ → L.linear_energy_functional ν ϑ z ζ ≤ inner_product_form h ζ)
    {ζ : step_function_structure_entropy_decomposition_determinant L.S}
    (hζ : L.integrated_degree ζ ≠ ∞) : L.linear_energy_functional ν ϑ z ζ ≤ inner_product_form h ζ := by
  have hc : Continuous fun x => (𝔼 i, inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) x)) - inner_product_form h x := by
    simp only [Finset.expect_eq_sum_div_card]
    exact ((continuous_finset_sum _ fun i _ => (continuous_probabilistic_independence_bounds (z i)).comp
      (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one _ _ _).continuous).div_const _).sub (continuous_probabilistic_independence_bounds h)
  have := le_of_tendsto' ((hc.tendsto ζ).comp (step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity ζ)) fun A =>
    show _ ≤ ϑ * (L.integrated_degree ζ).toReal by
      have hA := H (ζ.is_rat_trunc A) A (step_function_threshold_probabilistic_independence_bounds.is_rat_trunc A ζ) (ne_top_of_le_ne_top hζ (total_variation_truncation_bound A ζ))
      simp only [linear_energy_functional] at hA
      dsimp only [Function.comp_apply]
      nlinarith [mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (total_variation_truncation_bound A ζ)) h_threshold_pos]
  simp only [linear_energy_functional]
  linarith
theorem chain_has_minimum (hν : ultraproduct_transfer_framework ν π) (h_threshold_pos : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) R) : ∃ ξ, L.quadratic_energy_minimizer ν ϑ z ξ ∧ step_function_threshold_probabilistic_independence_bounds ξ R := by
  obtain ⟨h, hR', hle, heq⟩ := L.existence_of_optimal_step hν h_threshold_pos hR hπ hz
  have hint : IntervalIntegrable (fun a => (L.dg (h.step a)).toReal) volume (-R) R :=
    (((L.interval_integrable_energy_density z h _ _).sub (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 h h _ _)).div_const
      ϑ).congr fun a _ => by
        rw [← (heq a).2, sub_sub_cancel, mul_div_cancel_left₀ _ h_threshold_pos.ne']
  have hfin : L.integrated_degree h ≠ ∞ := total_variation_finite_of_integrable hR' (fun a => (heq a).1) hint
  have top : L.approximation_step_frobenius_approximation_convergence ν z ⊤ = h.step_mean := by
    have := (heq (-R)).2
    rwa [hR'.1, L.dg_is_bot.top, ENNReal.toReal_zero, mul_zero, sub_zero, eval_top_equals_norm] at this
  have self : L.linear_energy_functional ν ϑ z h = norm_from_origin h ^ 2 := by
    rw [L.energy_integral_formula z hR hR' hfin, ← normed_smul_metric_space.norm_sq_eq_sq_norm, step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hR hR'.1 hR'.2, top]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => (heq a).2
  refine ⟨h, L.minimizer_iff_characterization.2 ⟨hfin, fun ζ hζ => ?_⟩, hR'⟩
  rw [self, sub_self, sub_nonpos, normed_smul_metric_space.inner_symm_normed_cone_structure]
  refine L.energy_bound_under_hypothesis h_threshold_pos.le (fun ζ A hA hfA => ?_) hζ
  rw [L.energy_integral_formula z A.coe_nonneg hA hfA, normed_smul_metric_space.inner_symm_normed_cone_structure,
    step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae (neg_le_self A.coe_nonneg)
    ((L.interval_integrable_energy_density z ζ _ _).sub
      ((dg_step_integrable hfA).intervalIntegrable.const_mul ϑ))
    (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 ζ h _ _) ?_)
  filter_upwards [dg_step_ae_finite_integrated_degree_energy_3 hfA] with a ha using hle _ ha
variable {L} {z z' : ι → M.F} {ξ index_map_x : step_function_structure_entropy_decomposition_determinant L.S}

theorem quadratic_energy_minimizer.minimizer_energy_equals_norm_sq (h : L.quadratic_energy_minimizer ν ϑ z ξ) : L.linear_energy_functional ν ϑ z ξ = norm_from_origin ξ ^ 2 := by
  obtain ⟨hf, H⟩ := L.minimizer_iff_characterization.1 h
  have h0 := H 0 (by simp [norm_of_zero_is_zero_integrated_degree_energy])
  have h2 := H ((2 : ℝ≥0) • ξ) (by simp [norm_nsmul_homogeneity, ENNReal.mul_eq_top, hf])
  simp only [linear_energy_functional, shift_of_zero_is_zero, shift_nsmul_compat, norm_of_zero_is_zero_integrated_degree_energy, norm_nsmul_homogeneity, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3, normed_smul_metric_space.zero_cone_shift_subtraction_properties,
    normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.norm_sq_eq_sq_norm, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_zero, ← Finset.mul_expect, Finset.expect_const_zero, NNReal.coe_ofNat] at h0 h2 ⊢
  linarith
theorem quadratic_energy_minimizer.minimizer_energy_bound (h : L.quadratic_energy_minimizer ν ϑ z ξ) {ζ : step_function_structure_entropy_decomposition_determinant L.S} (hζ : L.integrated_degree ζ ≠ ∞) :
    L.linear_energy_functional ν ϑ z ζ ≤ inner_product_form ζ ξ := by
  have H := (L.minimizer_iff_characterization.1 h).2 ζ hζ
  rw [h.minimizer_energy_equals_norm_sq] at H
  linarith
theorem quadratic_energy_minimizer.minimizer_free_energy_bound (h : L.quadratic_energy_minimizer ν ϑ z ξ) : L.quadratic_energy_functional ν ϑ z ξ ≤ (𝔼 i, norm_from_origin (z i) ^ 2) / 2 := by
  rw [L.energy_decomposition z ξ, h.minimizer_energy_equals_norm_sq]
  linarith [sq_nonneg (norm_from_origin ξ)]
theorem quadratic_energy_minimizer.minimizer_stability (h : L.quadratic_energy_minimizer ν ϑ z ξ) (h' : L.quadratic_energy_minimizer ν ϑ z' index_map_x) :
    dist ξ index_map_x ≤ 𝔼 i, dist (z i) (z' i) := by
  have e1 := h.minimizer_energy_bound h'.1
  have e2 := h.minimizer_energy_equals_norm_sq
  have eval_rename_sum_inr_eq_aeval_map := h'.minimizer_energy_bound h.1
  have bounded_rational_projection_from_linear_map := h'.minimizer_energy_equals_norm_sq
  simp only [linear_energy_functional] at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
  have q := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    (normed_smul_metric_space.inner_mixed_difference_bound (z i) (z' i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) (L.eval_at_point_integrated_degree_energy (ν i) index_map_x)).trans
      (mul_le_mul_of_nonneg_left (L.shift_is_nonexpansive_integrated_degree_energy_3 (ν i) ξ index_map_x) dist_nonneg)
  rw [← Finset.expect_mul] at q
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib] at q
  have d := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure ξ index_map_x
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure index_map_x ξ] at e1
  have key : dist ξ index_map_x ^ 2 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ index_map_x := by linarith
  rcases (dist_nonneg : 0 ≤ dist ξ index_map_x).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.expect_nonneg fun i _ => dist_nonneg
  · nlinarith

omit [Infinite K] in
private theorem isometry_preserves_distance_integrated_degree_energy_3 (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := M) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A)
    (x y : M.F) : dist (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) = dist x y := by
  exact (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation φ hφ).dist_eq x y
private theorem induced_isometry_on_states (L : term_znkbkc M hM) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := M) (φ.app ι A) = finite_strict_complete_distance.is_pow_of_succ A) :
    ∃ Ψ : step_function_structure_entropy_decomposition_determinant L.S → step_function_structure_entropy_decomposition_determinant L.S, Isometry Ψ ∧
      (∀ ζ s, L.eval_at_point_integrated_degree_energy s (Ψ ζ) = finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (L.eval_at_point_integrated_degree_energy s ζ)) ∧
      (∀ ζ, L.integrated_degree (Ψ ζ) ≤ L.integrated_degree ζ) ∧ ∀ ζ R, step_function_threshold_probabilistic_independence_bounds ζ R → step_function_threshold_probabilistic_independence_bounds (Ψ ζ) R := by
  obtain ⟨ψ, boolean_component_weight, homogeneous_form_eval_diophantine_approximation_main_2, main_theorem_assembly_3⟩ := L.push φ hφ
  refine ⟨step_function_structure_entropy_decomposition_determinant.map_step_function ⟨ψ, OrderHomClass.mono ψ⟩ boolean_component_weight (map_top ψ),
    step_function_structure_entropy_decomposition_determinant.map_is_isometry_orthogonal_pair_lattice_steps _ _ _ (fun a b => map_inf ψ a b), fun ζ s => ?_,
    fun ζ => lintegral_mono fun a => main_theorem_assembly_3 (ζ.step a), fun ζ R hζ => ⟨?_, fun a ha => ?_⟩⟩
  · exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => homogeneous_form_eval_diophantine_approximation_main_2 s _)
  · show ψ (ζ.step (-R)) = ⊤
    simp [hζ.1]
  · show ψ (ζ.step a) = ⊥
    simp [hζ.2 a ha]
theorem equivariant_isometry_uniqueness (L : term_znkbkc M hM) (φ φ' : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := M) (φ.app ι A) = finite_strict_complete_distance.is_pow_of_succ A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := M) (φ'.app ι A) = finite_strict_complete_distance.is_pow_of_succ A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : step_function_structure_entropy_decomposition_determinant L.S → step_function_structure_entropy_decomposition_determinant L.S, Isometry Ψ ∧
      (∀ ζ s, L.eval_at_point_integrated_degree_energy s (Ψ ζ) = finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (L.eval_at_point_integrated_degree_energy s ζ)) ∧
      (∀ ζ, L.integrated_degree (Ψ ζ) ≤ L.integrated_degree ζ) ∧ (∀ ζ R, step_function_threshold_probabilistic_independence_bounds ζ R → step_function_threshold_probabilistic_independence_bounds (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : step_function_structure_entropy_decomposition_determinant L.S),
        0 ≤ ϑ →
        L.quadratic_energy_minimizer ν ϑ z ζ → L.quadratic_energy_minimizer ν ϑ (fun i => finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, m_theorem⟩ := L.induced_isometry_on_states φ hφ
  obtain ⟨ker_cod_restrict, -, eval2_vanishing_specialized, height_bound_transfer_abstract, -⟩ := L.induced_isometry_on_states φ' hφ'
  refine ⟨Ψ, iso, ev, dg, m_theorem, fun {ι} _ _ ν ϑ z ζ ζ' h_threshold_pos hζ hζ' => ?_⟩
  have d' : ∀ x y, dist x (finite_strict_complete_distance.lift_filter_from_submodule φ' (hφ' Unit) y) = dist (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) x) y :=
    fun x y => by
      rw [← isometry_preserves_distance_integrated_degree_energy_3 φ' (hφ' Unit) (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) x), show finite_strict_complete_distance.lift_filter_from_submodule φ' (hφ' Unit)
        (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) x) = x from step_function_structure_entropy_decomposition_determinant.ext (funext fun a => inv _)]
  have h1 := hζ.2 _ (ne_top_of_le_ne_top hζ'.1 (height_bound_transfer_abstract ζ'))
  have h2 := hζ'.2 _ (ne_top_of_le_ne_top hζ.1 (dg ζ))
  have h3 : L.quadratic_energy_functional ν ϑ z (ker_cod_restrict ζ') ≤ L.quadratic_energy_functional ν ϑ (fun i => finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (z i)) ζ' := by
    simp only [quadratic_energy_functional, eval2_vanishing_specialized, d']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ'.1 (height_bound_transfer_abstract ζ')) h_threshold_pos)
  have h4 : L.quadratic_energy_functional ν ϑ (fun i => finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.quadratic_energy_functional ν ϑ z ζ := by
    simp only [quadratic_energy_functional, ev, isometry_preserves_distance_integrated_degree_energy_3]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ.1 (dg ζ)) h_threshold_pos)
  exact (dist_le_zero.1 (by
    nlinarith [sq_nonneg (dist (ker_cod_restrict ζ') ζ), dist_nonneg (x := Ψ ζ) (y := ζ')])).symm
end term_znkbkc

end entropy_decomposition_determinant.probabilistic_independence_bounds
