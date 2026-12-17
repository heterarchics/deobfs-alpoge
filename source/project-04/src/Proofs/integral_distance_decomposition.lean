module

public import Proofs.probabilistic_independence_extension
public import Proofs.equivalence_group_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space scaled_grid_lattice digit_extraction_teichmuller_units
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

section section_name_21
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem measurable_bdd_above_condition.integrable_2 (hγ : measurable_bdd_above_condition p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem measurable_bdd_above_condition.integral_difference_squared (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, measurable_bdd_above_condition p a → measurable_bdd_above_condition p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).integrable_2 hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end section_name_21

namespace admissible_data_probabilistic_independence_bounds
variable {M : finite_strict_complete_distance.{0} (alg_closure p)} (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
theorem B_F_zero {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.F_nnreal_smul (measurable_bdd_above_condition.const 0) 0 hd
include hγ hγ'
theorem dist_sq_equals_integral_sq_diff {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.integral_difference_squared B.complement_Ico_measure_zero hγ', dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, B.f_f_invariant_under_relation hγ hγ hd, B.f_f_invariant_under_relation hγ' hγ' hd,
    B.f_f_invariant_under_relation hγ hγ' hd]
private theorem f_additive_decomposition {d d' : finsupp_zmod_p p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : is_nonzero_vanishing_eventually p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.indicator_add_union hγ hγ' ne']
  refine (normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (B.H_dominates_image hγ' hφ h₁) ?_ ?_).symm
  · rw [normed_smul_metric_space.sieve_parameter_conditions, B.pairing_f_f_orthogonal hγ hγ' hd, B.pairing_f_h_zero_when_phi_vanishes hγ hγ' hφ ne h₀, add_zero]
  · rw [normed_smul_metric_space.sieve_parameter_conditions, B.f_f_invariant_under_relation hγ hγ' ne', B.f_h_cross_invariant hγ hγ' hφ h₁, add_neg_cancel]
end admissible_data_probabilistic_independence_bounds

theorem digit_extraction_teichmuller_units.single_zero_one_plus_c_linear_independent (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : finsupp_zmod_p p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem admissible_data_probabilistic_independence_bounds.f_monotone_collapse {M : finite_strict_complete_distance.{0} (alg_closure p)} (B : admissible_data_probabilistic_independence_bounds p M) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.sub_2 hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finsupp_zmod_p p), Finsupp.single 1 1] := single_linear_independent zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : finsupp_zmod_p p), Finsupp.single 1 1] := by
    simpa using single_zero_one_plus_c_linear_independent (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.complement_Ico_measure_zero] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, is_nonzero_vanishing_eventually p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.f_well_defined_ae hγ' (hγ.add hδ) split (by simp), B.f_additive_decomposition hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.f_additive_decomposition hγ hδ i₀ (fin 0) (by simp) (by simp), B.f_add_d_shifts_under_independent_pair hγ i₀]

namespace valuation_lift_structure
variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {g : transfer_structure_congruence p j}
def is_orthogonal_family (g : transfer_structure_congruence p j) (y : O.T.N.F) : Prop :=
  ∀ i, normed_smul_metric_space.sieve_parameter_conditions (O.G' (derivation_wronskian_property_transfer g i)) (O.low_on_finite_set g i) y ∧ inner_product_form (O.G' (derivation_wronskian_property_transfer g i)) y = 0
omit [W.IsDense] in
theorem limit_map_preserves_smul (c : ℝ≥0) (u : W.M.F) : O.A_is_normal (c • u) = c • O.A_is_normal u := O.T.limit_map_preserves_smul c u
include h hG
section closure_approximable_set
variable {u u' : W.M.F} (hu : u ∈ closure_approximable_set G g) (hu' : u' ∈ closure_approximable_set G g)
include hu hu'
theorem map_respects_addition : O.A_is_normal (u ⊞₂ u') = O.A_is_normal u ⊞₂ O.A_is_normal u' := (map_preserves_dist_and_structure h hG O.T hu hu').2.1
theorem map_preserves_pairing_spectral_lift_constructions : inner_product_form (O.A_is_normal u) (O.A_is_normal u') = inner_product_form u u' := (map_preserves_dist_and_structure h hG O.T hu hu').2.2
theorem map_preserves_distance_spectral_lift_constructions : dist (O.A_is_normal u) (O.A_is_normal u') = dist u u' := (map_preserves_dist_and_structure h hG O.T hu hu').1
theorem map_injective_spectral_lift_constructions (e : O.A_is_normal u = O.A_is_normal u') : u = u' := by
  rw [← dist_eq_zero, ← O.map_preserves_distance_spectral_lift_constructions h hG hu hu', e, dist_self]
end closure_approximable_set

omit O in
theorem up_self_pairing_formula {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    inner_product_form (G.up (j + 1) L) (G.up (j + 1) L) = j * eval_option_pl_u η := by
  rw [dist_self_eq_norm_sq, hG.rep_norm_squared h (hL.comp (lift_map_is_injective j.le_succ))]
omit O in
theorem single_i_maps_to_up_lift (g : transfer_structure_congruence p j) (i : ℕ) : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) :=
  have up := hG.G_up_n_properties h j.le_succ
  single_index_box_relation h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using up_self_pairing_formula h hG hL
omit O in
theorem single_i_maps_to_W_lift (g : transfer_structure_congruence p j) (i : ℕ) : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i (1 : ℝ≥0)) (kernel_quotient_path_construction W (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) :=
  single_index_box_relation h hG g i gaussian_measure_finite_type_equivalence (by simpa using le_const_map) fun L hL => by
    simpa using (hG.G_up_n_properties h j.le_succ).2.2.2.2.1 L hL
theorem G_prime_self_pairing_formula (g : transfer_structure_congruence p j) (i : ℕ) : inner_product_form (O.G' (derivation_wronskian_property_transfer g i)) (O.G' (derivation_wronskian_property_transfer g i)) = j * eval_option_pl_u η := by
  rw [O.map_preserves_pairing_spectral_lift_constructions h hG (single_i_maps_to_up_lift h hG g i).mem_2 (single_i_maps_to_up_lift h hG g i).mem_2, up_self_pairing_formula h hG (zmod_telemetry_indep g i)]

theorem g_maps_to_scaled_zf_gamma_d (g : transfer_structure_congruence p j) {γ} (hγ : measurable_bdd_above_condition p γ) {d} (hd : d ≠ 0) : O.is_orthogonal_family g (O.Z.F γ d) := fun i =>
  ⟨((O.g_i_relation_and_vanishing h hG g i).1.step_decomposition_iff _).1 (O.orbit_filtration_orthogonality h hG hγ g i hd).1,
    ((O.nonzero_elem_has_nonzero_measure h hG (eval_coeff_nonzero g i)).invariant_extends_to_all_levels hγ).1 d hd⟩
theorem set_of_g_maps_is_nonempty (g : transfer_structure_congruence p j) : cone_structure_probabilistic_independence_bounds {y | O.is_orthogonal_family g y} where
  zero i := ⟨dist_relation_zero _ _, inner_zero_left_normed_cone_structure_2 _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [bregman_smul_right, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨normed_smul_metric_space.sieve_parameter_conditions.box (O.g_i_relation_and_vanishing h hG g i).1 (hx i).1 (hy i).1, by
    rw [normed_smul_metric_space.sieve_parameter_conditions.norm_add_distrib (O.g_i_relation_and_vanishing h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem closure_under_linear_combination {y y' : O.T.N.F} (hy : O.is_orthogonal_family g y) (hy' : O.is_orthogonal_family g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ b • O.G' (derivation_wronskian_property_transfer g 1)
    let x' := a' • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ b' • O.G' (derivation_wronskian_property_transfer g 1)
    inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (orthogonal_decomposition_properties_probabilistic_independence_bounds (cone_span_is_submonoid _ _).cone_mem_cone (O.set_of_g_maps_is_nonempty h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨H_dominates_image, off⟩ := O.g_i_relation_and_vanishing h hG g 1
  have eval_with_bound := (H_dominates_image.step_decomposition_iff _).1 (off _ ((hG.G_up_n_properties h j.le_succ).1.eqv.dense_support_separation g one_ne_zero)).1
  rw [dist_symm_normed_cone_structure, normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right (dist_zero_scalar_mul H_dominates_image b) ((normed_smul_metric_space.sieve_parameter_conditions.smul eval_with_bound a).subrelation_scalar_mult b) ((hy 1).1.subrelation_scalar_mult b),
    bregman_smul_right, bregman_smul_right, dist_symm_normed_cone_structure y, dist_symm_normed_cone_structure y, (hy 0).2, (hy 1).2]
  simp
theorem bilinear_form_and_additivity_of_scaled_elements {y y' : O.T.N.F} (hy : O.is_orthogonal_family g y) (hy' : O.is_orthogonal_family g y') (a a' : ℝ≥0) :
    inner_product_form (a • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ y) (a' • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ y') = a * a' * (j * eval_option_pl_u η) + inner_product_form y y' ∧
    (a • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ y) ⊞₂ (a' • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ y') = (a + a') • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [smul_distance_invariant, O.G_prime_self_pairing_formula h hG, midpoint_smul_add] using O.closure_under_linear_combination h hG hy hy' a 0 a' 0
theorem cross_index_scaled_element_additivity {y y' : O.T.N.F} (hy : O.is_orthogonal_family g y) (hy' : O.is_orthogonal_family g y') (a b : ℝ≥0) :
    (a • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ y) ⊞₂ (b • O.G' (derivation_wronskian_property_transfer g 1) ⊞₂ y') =
      (a • O.G' (derivation_wronskian_property_transfer g 0) ⊞₂ b • O.G' (derivation_wronskian_property_transfer g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.closure_under_linear_combination h hG hy hy' a 0 0 b).2
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
