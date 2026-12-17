module

public import Proofs.valuation_step_function_energy
import Proofs.integrated_degree_energy

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

namespace valuation_extension_structure
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} (L : valuation_extension_structure M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem step_eval_commute_integrated_degree_energy (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) (a : ℝ) : (L.eval_at_point_integrated_degree_energy s ξ).step a = L.ev s (ξ.step a) := rfl

theorem left_inverse_integrated_degree_energy (s : K) (x : M.F) : L.eval_at_point_integrated_degree_energy s (L.lift_to_step_function x) = x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => L.ev_nat_seq_eq s (x.step a))

theorem zero_integrated_degree_energy_2 (x : M.F) : L.integrated_degree (L.lift_to_step_function x) = 0 :=
  (lintegral_congr fun a => L.norm_of_trivial_submodule (x.step a)).trans lintegral_zero

private theorem zero_integrated_degree_energy_3 (s : K) : L.eval_at_point_integrated_degree_energy s 0 = 0 := by
  ext a
  rw [step_eval_commute_integrated_degree_energy, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, apply_ite (L.ev s), L.ev_spec_iso_inv_eq_ring_hom, L.ev_s_bot_is_bot]

private theorem zero_integrated_degree_energy_4 : L.integrated_degree 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, apply_ite L.dg, L.dg_is_bot.top, L.dg_is_bot.bot, ite_self]

theorem smul_integrated_degree_energy (s : K) (c : ℝ≥0) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.eval_at_point_integrated_degree_energy s (c • ξ) = c • L.eval_at_point_integrated_degree_energy s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', zero_integrated_degree_energy_3]
  · ext a
    rw [step_eval_commute_integrated_degree_energy, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc, step_eval_commute_integrated_degree_energy]

theorem shift_commutes_with_translation (s : K) (c : ℝ) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.eval_at_point_integrated_degree_energy s (ξ.is_unit_translation c) = (L.eval_at_point_integrated_degree_energy s ξ).is_unit_translation c := rfl

theorem shift_preserves_norm (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : poly_resultant (L.eval_at_point_integrated_degree_energy s ξ) = poly_resultant ξ := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ ξ).2

private theorem shift_increases_distance_integrated_degree_energy_2 (s : K) (ξ ζ : step_function_structure_entropy_decomposition_determinant L.S) : inner_product_form ξ ζ ≤ inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) :=
  (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ ζ).1

theorem shift_is_nonexpansive_integrated_degree_energy_2 (s : K) (ξ ζ : step_function_structure_entropy_decomposition_determinant L.S) : dist (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, shift_preserves_norm, shift_preserves_norm]
  linarith [L.shift_increases_distance_integrated_degree_energy_2 s ξ ζ]

theorem shift_preserves_radius_bound (s : K) {ξ : step_function_structure_entropy_decomposition_determinant L.S} : step_function_bounded_support_probabilistic_independence_bounds (L.eval_at_point_integrated_degree_energy s ξ) R ↔ step_function_bounded_support_probabilistic_independence_bounds ξ R := by
  refine ⟨fun h => ⟨valued_complete_lattice.val_ge_max_implies_top ?_, fun a ha => valued_complete_lattice.val_nonpos_implies_bot_valued_lattice_interval_properties_2 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [top_val, ← L.x1_val_eq s, ← L.x1_val_eq s, ← step_eval_commute_integrated_degree_energy, h.1, L.ev_spec_iso_inv_eq_ring_hom]
  · rw [← L.x1_val_eq s, ← step_eval_commute_integrated_degree_energy, h.2 a ha, valued_complete_lattice.val_bot]
  · rw [step_eval_commute_integrated_degree_energy, h.1, L.ev_spec_iso_inv_eq_ring_hom]
  · rw [step_eval_commute_integrated_degree_energy, h.2 a ha, L.ev_s_bot_is_bot]

theorem norm_homogeneous (c : ℝ≥0) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.integrated_degree (c • ξ) = c * L.integrated_degree ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_integrated_degree_energy_4, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.dg_is_bot.D_step_measurable ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [integrated_degree, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc, div_eq_mul_inv, h]

theorem norm_invariant_under_translation_integrated_degree_energy (c : ℝ) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.integrated_degree (ξ.is_unit_translation c) = L.integrated_degree ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem norm_subadditive_integrated_degree_energy {ξ ζ : step_function_structure_entropy_decomposition_determinant L.S} (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (hζ : step_function_bounded_support_probabilistic_independence_bounds ζ R) : L.integrated_degree (ξ ⊞₂ ζ) ≤ L.integrated_degree ξ + L.integrated_degree ζ :=
  L.dg_is_bot.lintegral_D_step_subadditive L.top_val_eq_one hξ hζ

private theorem shift_distance_sum_bound {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hR : 0 ≤ R) (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (h₁ : L.integrated_degree ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (L.ev s y)) (L.eval_at_point_integrated_degree_energy s ξ) - inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule y) ξ) ≤
      (L.integrated_degree ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.lift_scale_factor s (ξ.step a) y) volume (-R) R := fun s =>
    (meet_step_interval_integrable (L.eval_at_point_integrated_degree_energy s ξ) (L.ev s y) _ _).sub (meet_step_interval_integrable ξ y _ _)
  have approximating_set : ∀ s, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (L.ev s y)) (L.eval_at_point_integrated_degree_energy s ξ) - inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule y) ξ = ∫ a in -R..R, L.lift_scale_factor s (ξ.step a) y := by
    intro s
    rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure _ ξ, ((L.shift_preserves_radius_bound s).2 hξ).meet_sum_expansion hR, hξ.meet_sum_expansion hR, L.x1_val_eq, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (meet_step_interval_integrable _ _ _ _)
        (meet_step_interval_integrable _ _ _ _)]
    rfl
  have hD := (dg_step_toReal_integrable h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((dg_step_ae_finite_integrated_degree_energy_2 h₁).mono fun a ha => by
      have := sum_defect_bound_by_degree ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    integral_dg_step_eq_total_degree hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [approximating_set]
  linarith

theorem shift_pair_distance_sum_bound {ξ ζ : step_function_structure_entropy_decomposition_determinant L.S} (hR : 0 ≤ R) (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (hζ : step_function_bounded_support_probabilistic_independence_bounds ζ R) (h₁ : L.integrated_degree ξ ≠ ∞)
    (h₂ : L.integrated_degree ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form ξ ζ) ≤ 2 * R * ((L.integrated_degree ξ).toReal + (L.integrated_degree ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (L.ev s (ξ.step a))) (L.eval_at_point_integrated_degree_energy s ζ) -
      inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (ξ.step a)) ζ) volume (-R) R := fun s =>
    (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 (L.eval_at_point_integrated_degree_energy s ξ) _ _ _).sub (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 ξ _ _ _)
  have approximating_set : ∀ s, inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form ξ ζ =
      ∫ a in -R..R, (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (L.ev s (ξ.step a))) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (ξ.step a)) ζ) := by
    intro s
    have hs := (L.shift_preserves_radius_bound s).2 hξ
    rw [step_function_structure_entropy_decomposition_determinant.integration_by_parts_step hR hs.1 hs.2, step_function_structure_entropy_decomposition_determinant.integration_by_parts_step hR hξ.1 hξ.2, eval_at_point_integrated_degree_energy, eval_at_point_integrated_degree_energy, step_function_structure_entropy_decomposition_determinant.map_mean_preserved, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 _ _ _ _)
        (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 _ _ _ _)]
    rfl
  have hD := ((dg_step_toReal_integrable h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.integrated_degree ζ).toReal)).add hD)
    (ae_restrict_of_ae ((dg_step_ae_finite_integrated_degree_energy_2 h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.shift_distance_sum_bound hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, integral_dg_step_eq_total_degree hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [approximating_set]
  linarith

theorem expected_shift_distance_bound_integrated_degree_energy_2 {ξ ζ : step_function_structure_entropy_decomposition_determinant L.S} (hν : ultraproduct_transfer_framework ν π) (hR : 0 ≤ R) (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (hζ : step_function_bounded_support_probabilistic_independence_bounds ζ R)
    (h₁ : L.integrated_degree ξ ≠ ∞) (h₂ : L.integrated_degree ζ ≠ ∞) :
    (𝔼 i, (inner_product_form (L.eval_at_point_integrated_degree_energy (ν i) ξ) (L.eval_at_point_integrated_degree_energy (ν i) ζ) - inner_product_form ξ ζ)) ≤
      π * (2 * R * ((L.integrated_degree ξ).toReal + (L.integrated_degree ζ).toReal)) :=
  hν.expected_value_bound_probabilistic_independence_bounds_2 (f := fun s => inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form ξ ζ) (fun s => sub_nonneg.2 (L.shift_increases_distance_integrated_degree_energy_2 s ξ ζ))
    (L.shift_pair_distance_sum_bound hR hξ hζ h₁ h₂)

theorem shift_addition_error_bound (s : K) (ξ ζ : step_function_structure_entropy_decomposition_determinant L.S) : dist (L.eval_at_point_integrated_degree_energy s (ξ ⊞₂ ζ)) (L.eval_at_point_integrated_degree_energy s ξ ⊞₂ L.eval_at_point_integrated_degree_energy s ζ) ^ 2 ≤
    2 * (inner_product_form (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) - inner_product_form ξ ζ) := by
  have sup_icIci_family : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 ξ ζ ξ sup_icIci_family
  have h₂ := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 ξ ζ ζ sup_icIci_family
  have cn := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ) (L.eval_at_point_integrated_degree_energy s (katet_metric_space.mid ξ ζ)) sup_icIci_family
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.shift_is_nonexpansive_integrated_degree_energy_2 s (katet_metric_space.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.shift_is_nonexpansive_integrated_degree_energy_2 s (katet_metric_space.mid ξ ζ) ζ) 2
  have e₁ := dist_sq_formula_geodesic_square_embedding ξ ζ
  have e₂ := dist_sq_formula_geodesic_square_embedding (L.eval_at_point_integrated_degree_energy s ξ) (L.eval_at_point_integrated_degree_energy s ζ)
  rw [shift_preserves_norm, shift_preserves_norm] at e₂
  rw [dist_self, dist_comm ξ (katet_metric_space.is_isometric_embedding_convex_comb _ _ _), ← katet_metric_space.mid] at h₁
  rw [dist_self, dist_comm ζ (katet_metric_space.is_isometric_embedding_convex_comb _ _ _), dist_comm ζ ξ, ← katet_metric_space.mid] at h₂
  rw [← katet_metric_space.mid] at cn
  rw [box, box, smul_integrated_degree_energy, ultrametric_quotient_smul_dist, mul_pow, NNReal.coe_ofNat]
  linarith

private theorem loss_decomposition (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) :
    L.quadratic_energy_functional ν ϑ z ξ = (𝔼 i, poly_resultant (z i) ^ 2) / 2 - L.linear_energy_functional ν ϑ z ξ + poly_resultant ξ ^ 2 / 2 := by
  simp only [quadratic_energy_functional, linear_energy_functional, dist_sq_formula_geodesic_square_embedding, shift_preserves_norm, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem minimizer_characterization {z : ι → M.F} {ξ : step_function_structure_entropy_decomposition_determinant L.S} : L.quadratic_energy_minimizer ν ϑ z ξ ↔ L.integrated_degree ξ ≠ ∞ ∧
    ∀ ζ, L.integrated_degree ζ ≠ ∞ → L.linear_energy_functional ν ϑ z ζ - inner_product_form ζ ξ ≤ L.linear_energy_functional ν ϑ z ξ - poly_resultant ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [loss_decomposition, loss_decomposition, dist_sq_formula_geodesic_square_embedding]
  constructor <;> intro h <;> linarith

private theorem inner_top_eq {L : Type*} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ⊤) x = x.step_mean := by
  have e : (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ⊤ : step_function_structure_entropy_decomposition_determinant L) = step_function_structure_entropy_decomposition_determinant.const 1 := by
    ext a
    rw [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul]

private theorem shift_step_interval_integrable (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (L.ev s (ξ.step c))) y) volume a b :=
  step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 (L.eval_at_point_integrated_degree_energy s ξ) y a b

omit [Nonempty ι] in
private theorem interval_integrable_step_composition_integrated_degree_energy (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.approximation_step_frobenius_approximation_convergence ν z (ξ.step c)) volume a b := by
  simp only [approximation_step_frobenius_approximation_convergence, Fintype.expect_eq_sum_div_card, dist_symm_normed_cone_structure (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.shift_step_interval_integrable (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem energy_integral_decomposition (z : ι → M.F) {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hR : 0 ≤ R) (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (h : L.integrated_degree ξ ≠ ∞) :
    L.linear_energy_functional ν ϑ z ξ = -R * L.approximation_step_frobenius_approximation_convergence ν z ⊤ + ∫ a in -R..R, (L.approximation_step_frobenius_approximation_convergence ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have approximating_set : ∀ i, inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) =
      -R * inner_product_form (z i) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ⊤) + ∫ a in -R..R, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.shift_preserves_radius_bound (ν i)).2 hξ
    rw [dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.integration_by_parts_step hR hs.1 hs.2, dist_symm_normed_cone_structure (z i), inner_top_eq]
    rfl
  rw [intervalIntegral.integral_sub (L.interval_integrable_step_composition_integrated_degree_energy z ξ _ _)
    ((dg_step_toReal_integrable h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_dg_step_eq_total_degree hξ h, linear_energy_functional, ← add_sub_assoc]
  simp only [approximating_set, approximation_step_frobenius_approximation_convergence, L.ev_spec_iso_inv_eq_ring_hom, Finset.expect_add_distrib, ← Finset.mul_expect, dist_symm_normed_cone_structure (z _) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.shift_step_interval_integrable (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem energy_upper_bound_by_induction (h_threshold_pos : 0 ≤ ϑ) {z : ι → M.F} {h : step_function_structure_entropy_decomposition_determinant L.S}
    (H : ∀ (ζ : step_function_structure_entropy_decomposition_determinant L.S) (A : ℝ≥0), step_function_bounded_support_probabilistic_independence_bounds ζ A → L.integrated_degree ζ ≠ ∞ → L.linear_energy_functional ν ϑ z ζ ≤ inner_product_form h ζ) {ζ : step_function_structure_entropy_decomposition_determinant L.S}
    (hζ : L.integrated_degree ζ ≠ ∞) : L.linear_energy_functional ν ϑ z ζ ≤ inner_product_form h ζ := by
  have ev : ∀ s, Continuous (L.eval_at_point_integrated_degree_energy s) := fun s =>
    (LipschitzWith.mk_one (L.shift_is_nonexpansive_integrated_degree_energy_2 s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)) - ϑ * (L.integrated_degree ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (functional_continuous_probabilistic_independence_bounds _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (truncation_tendsto_self ζ))
    (((functional_continuous_probabilistic_independence_bounds h).tendsto ζ).comp (truncation_tendsto_self ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (step_function_bounded_support_probabilistic_independence_bounds.is_unit_dilation n ζ) (ne_top_of_le_ne_top hζ (total_degree_truncation_decreases n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (total_degree_truncation_decreases n ζ)) h_threshold_pos) _

theorem existence_of_optimal_center (hν : ultraproduct_transfer_framework ν π) (h_threshold_pos : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) R) : ∃ ξ, L.quadratic_energy_minimizer ν ϑ z ξ ∧ step_function_bounded_support_probabilistic_independence_bounds ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.exists_hull_with_potential_bound hν h_threshold_pos hR hπ hz
  have top : L.approximation_step_frobenius_approximation_convergence ν z ⊤ = h.step_mean := by
    have e := (heq (-R)).2
    rwa [hh.1, L.dg_is_bot.top, ENNReal.toReal_zero, mul_zero, sub_zero, inner_top_eq] at e
  have fin : L.integrated_degree h ≠ ∞ := by
    refine total_degree_finite_of_integrable hh (fun a => (heq a).1) ?_
    have int := ((L.interval_integrable_step_composition_integrated_degree_energy (ν := ν) z h (-R) R).sub
      (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ h_threshold_pos.ne'] using int
  have self : L.linear_energy_functional ν ϑ z h = poly_resultant h ^ 2 := by
    simp only [L.energy_integral_decomposition z hR hh fin, ← dist_self_eq_norm_sq, step_function_structure_entropy_decomposition_determinant.integration_by_parts_step hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.minimizer_characterization.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, dist_symm_normed_cone_structure]
  refine L.energy_upper_bound_by_induction h_threshold_pos.le (fun ζ A hA hζ => ?_) hζ
  rw [L.energy_integral_decomposition z A.coe_nonneg hA hζ, dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.integration_by_parts_step A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.interval_integrable_step_composition_integrated_degree_energy z ζ _ _).sub ((dg_step_toReal_integrable hζ).intervalIntegrable.const_mul ϑ))
    (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 ζ h _ _) ?_)
  exact ae_restrict_of_ae ((dg_step_ae_finite_integrated_degree_energy_2 hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ index_map_x : step_function_structure_entropy_decomposition_determinant L.S}

theorem quadratic_energy_minimizer.optimal_center_energy_equals_squared_radius (h : L.quadratic_energy_minimizer ν ϑ z ξ) : L.linear_energy_functional ν ϑ z ξ = poly_resultant ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.minimizer_characterization.1 h
  have h₀ := h 0 (by rw [zero_integrated_degree_energy_4]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [norm_homogeneous]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.linear_energy_functional ν ϑ z 0 = 0 := by simp [linear_energy_functional, zero_integrated_degree_energy_3, zero_integrated_degree_energy_4, inner_zero_left_normed_cone_structure_2]
  have e₂ : L.linear_energy_functional ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.linear_energy_functional ν ϑ z ξ := by
    simp only [linear_energy_functional, smul_integrated_degree_energy, norm_homogeneous, bregman_smul_right, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, inner_zero_right_normed_cone_structure_2] at h₀
  rw [e₂, bregman_smul_left, dist_self_eq_norm_sq, NNReal.coe_ofNat] at h₂
  linarith

theorem quadratic_energy_minimizer.optimal_center_energy_bound (h : L.quadratic_energy_minimizer ν ϑ z ξ) {ζ : step_function_structure_entropy_decomposition_determinant L.S} (hζ : L.integrated_degree ζ ≠ ∞) : L.linear_energy_functional ν ϑ z ζ ≤ inner_product_form ζ ξ := by
  linarith [(L.minimizer_characterization.1 h).2 ζ hζ, h.optimal_center_energy_equals_squared_radius]

theorem quadratic_energy_minimizer.optimal_center_energy_variance_bound (h : L.quadratic_energy_minimizer ν ϑ z ξ) : L.quadratic_energy_functional ν ϑ z ξ ≤ (𝔼 i, poly_resultant (z i) ^ 2) / 2 := by
  rw [loss_decomposition, h.optimal_center_energy_equals_squared_radius]
  linarith [sq_nonneg (poly_resultant ξ)]

theorem quadratic_energy_minimizer.realized_L_lipschitz (h : L.quadratic_energy_minimizer ν ϑ z ξ) (h' : L.quadratic_energy_minimizer ν ϑ z' index_map_x) : dist ξ index_map_x ≤ 𝔼 i, dist (z i) (z' i) := by
  have product_upper_set : (𝔼 i, (inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) - inner_product_form (z' i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) - inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) index_map_x) +
      inner_product_form (z' i) (L.eval_at_point_integrated_degree_energy (ν i) index_map_x))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ index_map_x :=
    Finset.expect_le_expect fun i _ =>
      (inner_sub_sub_le_dist_mul _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.shift_is_nonexpansive_integrated_degree_energy_2 _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at product_upper_set
  have h₁ := h.optimal_center_energy_bound h'.1
  have h₂ := h'.optimal_center_energy_bound h.1
  have h₃ := h.optimal_center_energy_equals_squared_radius
  have h₄ := h'.optimal_center_energy_equals_squared_radius
  have sq : dist ξ index_map_x * dist ξ index_map_x ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ index_map_x := by
    rw [← sq, dist_sq_formula_geodesic_square_embedding]
    rw [dist_symm_normed_cone_structure] at h₁
    simp only [linear_energy_functional] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := index_map_x)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem isometry_preserves_distance_integrated_degree_energy_2 (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
    (x y : M.F) : dist (finite_strict_complete_distance.cone_maps_to_cone φ hφ x) (finite_strict_complete_distance.cone_maps_to_cone φ hφ y) = dist x y :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_2 _ _ _ (map_inf (φ.app Unit)) x y

private theorem exists_isometry_preserving_structure (L : valuation_extension_structure M hM) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) (φ.app ι A) = finite_strict_complete_distance.log_cubed_bound A) :
    ∃ Ψ : step_function_structure_entropy_decomposition_determinant L.S → step_function_structure_entropy_decomposition_determinant L.S, Isometry Ψ ∧ (∀ ζ s, L.eval_at_point_integrated_degree_energy s (Ψ ζ) = finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (L.eval_at_point_integrated_degree_energy s ζ)) ∧
      (∀ ζ, L.integrated_degree (Ψ ζ) ≤ L.integrated_degree ζ) ∧ ∀ ζ R, step_function_bounded_support_probabilistic_independence_bounds ζ R → step_function_bounded_support_probabilistic_independence_bounds (Ψ ζ) R := by
  obtain ⟨ψ, boolean_component_weight, homogeneous_form_eval_diophantine_approximation_main_2, main_theorem_assembly_3⟩ := L.push φ hφ
  refine ⟨step_function_structure_entropy_decomposition_determinant.ball_map (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) boolean_component_weight ψ.map_top',
    Isometry.of_dist_eq (step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_2 _ _ _ (map_inf ψ)), fun ζ s => step_function_structure_entropy_decomposition_determinant.ext (funext fun a => homogeneous_form_eval_diophantine_approximation_main_2 s _),
    fun ζ => lintegral_mono fun a => main_theorem_assembly_3 _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, h.1]; exact ψ.map_top'
  · rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, h.2 a ha]; exact ψ.map_bot'

theorem unique_isometry_with_inverse (L : valuation_extension_structure M hM) (φ φ' : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) (φ.app ι A) = finite_strict_complete_distance.log_cubed_bound A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) (φ'.app ι A) = finite_strict_complete_distance.log_cubed_bound A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : step_function_structure_entropy_decomposition_determinant L.S → step_function_structure_entropy_decomposition_determinant L.S, Isometry Ψ ∧ (∀ ζ s, L.eval_at_point_integrated_degree_energy s (Ψ ζ) = finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (L.eval_at_point_integrated_degree_energy s ζ)) ∧
      (∀ ζ, L.integrated_degree (Ψ ζ) ≤ L.integrated_degree ζ) ∧ (∀ ζ R, step_function_bounded_support_probabilistic_independence_bounds ζ R → step_function_bounded_support_probabilistic_independence_bounds (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : step_function_structure_entropy_decomposition_determinant L.S), 0 ≤ ϑ →
        L.quadratic_energy_minimizer ν ϑ z ζ → L.quadratic_energy_minimizer ν ϑ (fun i => finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.exists_isometry_preserving_structure φ hφ
  obtain ⟨ker_cod_restrict, -, eval2_vanishing_specialized, height_bound_transfer_abstract, -⟩ := L.exists_isometry_preserving_structure φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' h_threshold_pos h h' => ?_⟩
  have back : ∀ x, finite_strict_complete_distance.cone_maps_to_cone φ' (hφ' Unit) (finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) x) = x := fun x =>
    step_function_structure_entropy_decomposition_determinant.ext (funext fun a => inv _)
  have h₁ : L.quadratic_energy_functional ν ϑ (fun i => finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.quadratic_energy_functional ν ϑ z ζ := by
    simp only [quadratic_energy_functional, ev, isometry_preserves_distance_integrated_degree_energy_2]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.quadratic_energy_functional ν ϑ z (ker_cod_restrict ζ') ≤ L.quadratic_energy_functional ν ϑ (fun i => finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (z i)) ζ' := by
    simp only [quadratic_energy_functional, eval2_vanishing_specialized, ← isometry_preserves_distance_integrated_degree_energy_2 φ' (hφ' Unit) (finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, height_bound_transfer_abstract ζ']
  have h₃ := h.2 (ker_cod_restrict ζ') (ne_top_of_le_ne_top h'.1 (height_bound_transfer_abstract ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (ker_cod_restrict ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end valuation_extension_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
