module
public import Proofs.bilinear_pairing_vojta
public import Proofs.midpoint_variance_bounds
public import Proofs.dist_scaled_projection_bound
public import Proofs.probabilistic_independence_bounds_6
public import Proofs.galois_approximation_isometry
import Proofs.step_membership_equiv
import Proofs.vojta_zmod_two_decomposition
import Proofs.finset_sum_pair_ops
import Proofs.antipodal_normed_cone
import Proofs.lattice_eval_orthogonal
import Proofs.independent_rename_partition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_lower_bound_estimate {h : masking_structure L} (hI : isometry_on_units h) (p : transcendental_witness L) {Γ type_3 h_type_param term_vfsbhz h_cover_prop type_param : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype type_3] [Fintype h_type_param] [Fintype term_vfsbhz] [Fintype h_cover_prop] [Fintype type_param]
    (m : (saturation_set → Γ) → h.W.M.F) (hm : eqv_and_measurable_structure m) {s : ℝ≥0} (hle : Le m fun E => s • gamma_condition h.W E)
    (hmp : ∀ E, proper_analytic_action_data E → field_surj_onto h (m E)) (param_index_for_constant : (saturation_set → Γ) → h.W.M.F) (h_diag_eq_pow : Eqv param_index_for_constant)
    (h_ring_int_ne_zero : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (param_index_for_constant E))
    (Z : saturation_set → Γ) (G : saturation_set → type_3) (Y₀ : saturation_set → h_type_param) (U : saturation_set → term_vfsbhz) (local_index_type : saturation_set → h_cover_prop) (W : saturation_set → type_param)
    (proper_action_3 : proper_analytic_action_data (pair_height_add Z (pair_height_add G Y₀))) (hZU : proper_analytic_action_data (pair_height_add Z (pair_height_add U (pair_height_add local_index_type W)))) (h_u_le_range_g : measurable_wrt U G)
    (h_aeval_eq_y : measurable_wrt local_index_type (pair_height_add G Y₀)) (hW : measurable_wrt W (pair_height_add G Y₀))
    {S_maps_basis_into_U e₀ equiv_element h_stab_elem h_finsupp_prop : h.W.M.F} (heU : stabilizer_of_coloring U S_maps_basis_into_U) (he₀ : stabilizer_of_coloring (pair_height_add U local_index_type) e₀) (h_stabilizer_6 : stabilizer_of_coloring local_index_type equiv_element)
    (h_e_prime_3 : stabilizer_of_coloring (pair_height_add local_index_type W) h_stab_elem) (h_stabilizer_8 : stabilizer_of_coloring G h_finsupp_prop) (h_nonneg_prod_6 : is_nonpositive_on_special_set S_maps_basis_into_U) (h_e0_pos : is_nonpositive_on_special_set e₀)
    (h_nonpos_special_2 : is_nonpositive_on_special_set equiv_element) (h_nonpos : is_nonpositive_on_special_set h_stab_elem) (h_nonpositive_set : is_nonpositive_on_special_set h_finsupp_prop)
    (κ : term_vfsbhz × h_cover_prop → Γ) (κ' : type_3 → Γ) (σ : equiv_relabeling_as_monodromy_matrix) (map_homogeneous_eq : loc_action σ Z = Z) (phi_u : loc_action σ U = U) (sigma_exists : loc_action σ W = W)
    (h_sigma_9 : σ • equiv_element = h_stab_elem) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (S_maps_basis_into_U ⊞₂ equiv_element)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (e₀ ⊞₂ equiv_element)) ≤ η)
    (h_symplectic_5 : γ₁ ≤ fin_sum_inclusion (param_index_for_constant fun ω => Z ω + κ (U ω, local_index_type ω)) ((e₀ ⊞₂ equiv_element) ⊞₂ m Z))
    (ho : dist (param_index_for_constant (loc_action σ fun ω => Z ω + κ (U ω, local_index_type ω)) ⊞₂ gamma_condition h.W W)
      (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω)) ⊞₂ gamma_condition h.W W) ≤ o)
    (ho' : dist h_stab_elem h_finsupp_prop ≤ o') (h_gamma_bound_11 : ∀ B : partition_block, B.Is W → -γ₂ ≤ fin_sum_inclusion h_stab_elem (B.neg_2 h.W))
    (h_kernel_cond : p_adic_norm_formula ((S_maps_basis_into_U ⊞₂ h_stab_elem) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - p_adic_norm_formula (param_index_for_constant fun ω => Z ω + κ (U ω, local_index_type ω)) * (η + o') - o * ϱ ≤
      (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant fun ω => Z ω + κ (U ω, local_index_type ω))
        ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((S_maps_basis_into_U ⊞₂ h_finsupp_prop) ⊞₂ s • gamma_condition h.W G))) := by
  classical
  haveI : h.W.IsDense := h.is_dense_field_ext
  have h_nonneg_prod_6 : S_maps_basis_into_U.step_mean = 0 := h_nonneg_prod_6.step_mean
  have h_e0_pos : e₀.step_mean = 0 := h_e0_pos.step_mean
  have h_nonpos_special_2 : equiv_element.step_mean = 0 := h_nonpos_special_2.step_mean
  have h_nonpos : h_stab_elem.step_mean = 0 := h_nonpos.step_mean
  have h_nonpositive_set : h_finsupp_prop.step_mean = 0 := h_nonpositive_set.step_mean
  obtain ⟨h_mem_z_2, h_product_ne_zero_2, h_ineq_bound_3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hZU
  obtain ⟨-, h_nat_degree_lt, h_indep_bound_7⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 proper_action_3
  obtain ⟨h_unipotent_radical_subgroup, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_nat_degree_lt
  have measurable_shifted_pair_4 : measurable_wrt (pair_height_add U local_index_type) (pair_height_add U (pair_height_add local_index_type W)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢; exact ⟨hh.1, hh.2.1⟩
  have indep_shifted_pair_3 : Indep Z (pair_height_add U local_index_type) := h_ineq_bound_3.mono (independent_family_measure.Z_independent_of_itself Z) measurable_shifted_pair_4
  have indep_z_g : Indep Z G := h_indep_bound_7.mono (independent_family_measure.Z_independent_of_itself Z) (independent_family_measure.array_satisfies_property_with_shift G Y₀)
  obtain ⟨-, hYW, h_prob_indep_17⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_product_ne_zero_2
  obtain ⟨-, -, h_prob_indep_bounds_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hYW
  have h_indep_19 : Indep (pair_height_add U local_index_type) W := (Indep.shift_associativity h_prob_indep_17 h_prob_indep_bounds_2).1
  have hfr : measurable_wrt (pair_height_add (pair_height_add U local_index_type) W) (pair_height_add U (pair_height_add local_index_type W)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢; exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩
  have indep_shifted_pair_8 : Indep Z (pair_height_add (pair_height_add U local_index_type) W) := h_ineq_bound_3.mono (independent_family_measure.Z_independent_of_itself Z) hfr
  have h_indep_shifted_8 : Indep (pair_height_add Z (pair_height_add U local_index_type)) W := (Indep.shift_associativity indep_shifted_pair_8 h_indep_19).1
  obtain ⟨-, h_unique, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hYW
  have h_mem_filter_8 : Indep W (pair_height_add Z (pair_height_add U local_index_type)) := h_indep_shifted_8.symm
  have h_sum_elim_eq : measurable_wrt (pair_height_add U local_index_type) (pair_height_add G Y₀) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢
    exact ⟨h_u_le_range_g ω ω' hh.1, h_aeval_eq_y ω ω' (by simp [hh.1, hh.2])⟩
  let f : type_3 × h_type_param → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, local_index_type hc.choose) else 0
  have hf : ∀ ω, κ (U ω, local_index_type ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (h_sum_elim_eq _ _ hc.choose_spec)).symm
  have h_approx_cond_3 := Indep.apply_equiv_x h_mem_z_2 h_indep_bound_7 (fun c => Equiv.addRight (f c))
  have h_mul_div_assoc : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, local_index_type ω)) := by
    funext ω; simp [hf ω]
  rw [h_mul_div_assoc] at h_approx_cond_3
  obtain ⟨h_det_unit, h_pair⟩ := h_approx_cond_3
  have indep_measure : Indep (fun ω => Z ω + κ (U ω, local_index_type ω)) G := h_pair.mono (independent_family_measure.Z_independent_of_itself (fun ω => Z ω + κ (U ω, local_index_type ω))) (independent_family_measure.array_satisfies_property_with_shift G Y₀)
  have h_upper_unip := Indep.apply_equiv_x h_mem_z_2 indep_z_g (fun c => Equiv.addRight (κ' c))
  obtain ⟨upper_unipotent_witness, h_second_component_13⟩ := h_upper_unip
  have h_19 : is_nonpositive_on_special_set (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) := h_ring_int_ne_zero (fun ω => Z ω + κ (U ω, local_index_type ω)) h_det_unit
  have hy0 : (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))).step_mean = 0 := h_19.step_mean
  have h_dist : stabilizer_of_coloring (fun ω => Z ω + κ (U ω, local_index_type ω)) (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) := h_diag_eq_pow.span_implies h_det_unit
  have witt_map_eq_2 : field_surj_onto h (m Z) := hmp Z h_mem_z_2
  have h_step_mean_zero_12 : (m Z).step_mean = 0 := witt_map_eq_2.F_map_mean_zero
  have nonpos_on_special_2 : is_nonpositive_on_special_set (m Z) := witt_map_eq_2.valid_implies_well_formed
  have h_stabilizer_4 : stabilizer_of_coloring Z (m Z) := hm.eqv.span_implies h_mem_z_2
  have h_last_mul_zero : measurable_wrt (fun ω => Z ω + κ (U ω, local_index_type ω)) (pair_height_add Z (pair_height_add U local_index_type)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh; simp [hh.1, hh.2.1, hh.2.2]
  have hvol : ∀ u0 : h.W.M.F, (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).atom_2 ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one u0) = 0 := fun u0 => ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound u0 u0).2.1
  have continuous_on_ball : ∀ a u0 : h.W.M.F, a.step_mean = 0 → u0.step_mean = 0 → fin_sum_inclusion a u0 ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b a ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one u0) := fun a u0 ha hp => by
    have := ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).inner_product_and_distance_inequality a u0).1; rwa [zero_component_implies_identity_additive_combinatorics_sieve ha, zero_component_implies_identity_additive_combinatorics_sieve hp] at this
  have exponential_inverse_for_level_two : ∀ a b : h.W.M.F, (a ⊞₂ b).step_mean = a.step_mean + b.step_mean := fun a b => step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v a b
  have zero_character_bounded_denominator : ((e₀ ⊞₂ equiv_element) ⊞₂ m Z).step_mean = 0 := by simp only [exponential_inverse_for_level_two, exponential_inverse_for_level_two, h_e0_pos, h_nonpos_special_2, h_step_mean_zero_12, add_zero, zero_add]
  have c1 : γ₁ ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((e₀ ⊞₂ equiv_element) ⊞₂ m Z)) := h_symplectic_5.trans (continuous_on_ball _ _ hy0 zero_character_bounded_denominator)
  have hp0 : (S_maps_basis_into_U ⊞₂ equiv_element).step_mean = 0 := by simp only [exponential_inverse_for_level_two, h_nonneg_prod_6, h_nonpos_special_2, add_zero, zero_add]
  have h_eq_pair : (e₀ ⊞₂ equiv_element).step_mean = 0 := by simp only [exponential_inverse_for_level_two, h_e0_pos, h_nonpos_special_2, add_zero, zero_add]
  have hpf : stabilizer_of_coloring (pair_height_add U local_index_type) (S_maps_basis_into_U ⊞₂ equiv_element) :=
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ (heU.mono (independent_family_measure.array_satisfies_property_with_shift U local_index_type)) _ (h_stabilizer_6.mono (independent_family_measure.Z_satisfies_property_with_shift U local_index_type))
  have h_stabilizer_10 : stabilizer_of_coloring (pair_height_add U local_index_type) (e₀ ⊞₂ equiv_element) :=
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ he₀ _ (h_stabilizer_6.mono (independent_family_measure.Z_satisfies_property_with_shift U local_index_type))
  obtain ⟨smul_zero_is_zero, hpz, hpz_remainder⟩ := witt_map_eq_2
  have moller_column_decomposition : codimension_irreducible_component_dimension_3 (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) (m Z) (S_maps_basis_into_U ⊞₂ equiv_element) = 0 := by
    rw [← hpz_remainder]; exact independent_pl_annihilation hI p indep_shifted_pair_3 hpz (hpz_remainder ▸ h_stabilizer_4) hpf hp0
  have modular_difference_expression_derivative : codimension_irreducible_component_dimension_3 (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) (m Z) (e₀ ⊞₂ equiv_element) = 0 := by
    rw [← hpz_remainder]; exact independent_pl_annihilation hI p indep_shifted_pair_3 hpz (hpz_remainder ▸ h_stabilizer_4) h_stabilizer_10 h_eq_pair
  have c2 : dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((S_maps_basis_into_U ⊞₂ equiv_element) ⊞₂ m Z)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((e₀ ⊞₂ equiv_element) ⊞₂ m Z)) ≤ η :=
    (dist_proj_add_sub_nonexpanding (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hp0 h_eq_pair h_step_mean_zero_12 moller_column_decomposition modular_difference_expression_derivative).trans hη
  have abs_le_one_cases : γ₁ - p_adic_norm_formula (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) * η ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((S_maps_basis_into_U ⊞₂ equiv_element) ⊞₂ m Z)) := by
    have hh := b_lipschitz_in_n_additive_combinatorics_sieve (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hy0 (hvol ((S_maps_basis_into_U ⊞₂ equiv_element) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ equiv_element) ⊞₂ m Z))
    have hn : 0 ≤ p_adic_norm_formula (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) := norm_nonneg_normed_cone_structure_3 (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 hh]
  obtain ⟨B, h_wronskian_vanish, h_field_membership_2⟩ := h_unique.dep_surjective_index h_mem_filter_8
  have h_top_eq : B.top h.W = gamma_condition h.W W := partition_block.Is.top (W := h.W) h_wronskian_vanish
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top h.W) (B.neg_2 h.W) := partition_block.weight_inverse_exists (W := h.W) B
  have hsum : B.top h.W ⊞₂ B.neg_2 h.W = 0 := h_le_two_s_minus_t
  have hsum' : B.neg_2 h.W ⊞₂ B.top h.W = 0 := by rw [op_commutativity]; exact hsum
  have h_field_surj_onto : field_surj_onto h (B.top h.W) := h_top_eq ▸ loc_implies_property h_wronskian_vanish.unit_avoidance_subset
  have bounded_transfer_neg : field_surj_onto h (B.neg_2 h.W) := element_of_type_B_satisfies_property B
  have top_nonneg : (B.top h.W).step_mean = 0 := h_field_surj_onto.F_map_mean_zero
  have h_step_mean_zero_5 : (B.neg_2 h.W).step_mean = 0 := bounded_transfer_neg.F_map_mean_zero
  have h_nonpos_special := partition_block.valid_implies_well_formed (W := h.W) B
  have hon := partition_block.top_tree_pullback_submodule (W := h.W) B
  have hoff : ∀ u0 : h.W.M.F, stabilizer_of_coloring (pair_height_add Z (pair_height_add U local_index_type)) u0 → B.bounded_prime_predicate h.W u0 := fun u0 hp => stabilizer_of_coloring.identity_lift_in_equivalence_class (W := h.W) hp h_field_membership_2
  have h_valuation_bound_4 : B.bounded_prime_predicate h.W (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) := hoff (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) (h_dist.mono h_last_mul_zero)
  have hyk := orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨h_nonpos_special.1, hon.1⟩ ⟨h_nonpos_special.2, hon.2⟩ h_valuation_bound_4
  set pt := (S_maps_basis_into_U ⊞₂ equiv_element) ⊞₂ m Z with pt_def
  have h_shifted_pair_stabilizer : stabilizer_of_coloring (pair_height_add Z (pair_height_add U local_index_type)) pt :=
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ (hpf.mono (independent_family_measure.Z_satisfies_property_with_shift Z (pair_height_add U local_index_type))) _
      (h_stabilizer_4.mono (independent_family_measure.array_satisfies_property_with_shift Z (pair_height_add U local_index_type)))
  have h_height_bound_30 : pt.step_mean = 0 := by simp only [pt_def, exponential_inverse_for_level_two, h_nonneg_prod_6, h_nonpos_special_2, h_step_mean_zero_12, add_zero, zero_add]
  have h_orth_comp_zero := orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨h_nonpos_special.1, hon.1⟩ ⟨h_nonpos_special.2, hon.2⟩ (hoff pt h_shifted_pair_stabilizer)
  have d1 : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one pt) + (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (B.top h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one pt) ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one pt) :=
    bilinear_subadditivity_from_orthogonality (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hy0 top_nonneg h_step_mean_zero_5 hsum (h_field_surj_onto.scaled_distance_on_predicate_elements hI p bounded_transfer_neg)
      (by rw [hermitian_trace_form_symmetric, hyk.2.1, hermitian_trace_form_symmetric, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (B.top h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one pt) := by
    have := continuous_on_ball _ _ top_nonneg h_height_bound_30; rwa [h_orth_comp_zero.2.1] at this
  have main_result_step_three : γ₁ - p_adic_norm_formula (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) * η ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one pt) := by linarith
  set nonvanishing_specialization_derivation_wronskian_galois_invariance := (S_maps_basis_into_U ⊞₂ h_stab_elem) ⊞₂ m Z with h_wronskian_def
  have h_trivial_membership : σ • pt = nonvanishing_specialization_derivation_wronskian_galois_invariance := by
    rw [pt_def, h_wronskian_def, smul_add_distributive, smul_add_distributive, heU σ phi_u, h_sigma_9, h_stabilizer_4 σ map_homogeneous_eq]
  have h_y_exists_2 : σ • ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) = param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W := by
    rw [smul_add_distributive, h_diag_eq_pow σ (fun ω => Z ω + κ (U ω, local_index_type ω)) h_det_unit, h_top_eq, W_equivariance (W := h.W) σ h_wronskian_vanish.unit_avoidance_subset, sigma_exists]
  have linear_bound_coefficient : γ₁ - p_adic_norm_formula (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) * η ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) := by
    have h1 := equivariant_group_action_distance.equivariant_linear_map h p σ pt
    have h2 := equivariant_group_action_distance.field_ext_b_invariant h p σ ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one pt)
    rw [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at h1
    rw [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← h1] at h2
    rw [h_trivial_membership] at h2
    rw [h_y_exists_2] at h2
    rw [h2]; exact main_result_step_three
  have h_step_mean_zero_8 : nonvanishing_specialization_derivation_wronskian_galois_invariance.step_mean = 0 := by simp only [h_wronskian_def, exponential_inverse_for_level_two, exponential_inverse_for_level_two, h_nonneg_prod_6, h_nonpos, h_step_mean_zero_12, add_zero, zero_add]
  have h_step_mean_zero_6 : (param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, local_index_type ω)))).step_mean = 0 := (h_ring_int_ne_zero _ (h_det_unit.loc_action σ)).step_mean
  have main_result_final : γ₁ - p_adic_norm_formula (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) * η - o * ϱ ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) := by
    have hh := b_lipschitz_in_y_additive_combinatorics_sieve (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) (y := param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) (y' := (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) (by simp only [exponential_inverse_for_level_two, h_step_mean_zero_6, top_nonneg, add_zero, zero_add]) (by simp only [exponential_inverse_for_level_two, hy0, top_nonneg, add_zero, zero_add]) (hvol nonvanishing_specialization_derivation_wronskian_galois_invariance)
    have hd : dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) chain_of_boxes.o = p_adic_norm_formula nonvanishing_specialization_derivation_wronskian_galois_invariance := by rw [(h.valuation_subring_from_prime_ideal_valuation_galois_descent p).dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_8]
    have h_o_nonneg : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) ≤ o := by rw [h_top_eq]; exact ho
    have := mul_le_mul hdist (hd ▸ h_kernel_cond) dist_nonneg h_o_nonneg
    linarith [abs_le.1 hh]
  have embed_extended_into_augmented : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.top h.W) (B.neg_2 h.W) (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition h_le_two_s_minus_t).1 (partition_block.implies_block_move_decomposition (W := h.W) h_valuation_bound_4)
  have h_matching : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.top h.W) (B.neg_2 h.W) ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) := normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box hsum embed_extended_into_augmented (normed_smul_metric_space.zero_mem_congruence_set_proved hsum)
  have hkx := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence h_le_two_s_minus_t ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W)).1 ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition h_le_two_s_minus_t).2 h_matching)
  have g1 : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) + (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (B.neg_2 h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) := by
    have hh := bilinear_subadditivity_from_orthogonality (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) (x := (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ⊞₂ B.top h.W) (by simp only [exponential_inverse_for_level_two, hy0, top_nonneg, add_zero, zero_add]) h_step_mean_zero_5 top_nonneg hsum' (bounded_transfer_neg.scaled_distance_on_predicate_elements hI p h_field_surj_onto)
      (by linarith) (hvol nonvanishing_specialization_derivation_wronskian_galois_invariance)
    rwa [normed_smul_metric_space.valid_params_probabilistic_independence_bounds.of_stab hsum embed_extended_into_augmented] at hh
  have stabilizer_shifted_2 : ∀ u0 : h.W.M.F, stabilizer_of_coloring U u0 → stabilizer_of_coloring (pair_height_add Z (pair_height_add U local_index_type)) u0 := fun u0 hp =>
    hp.mono (fun ω ω' hh => independent_family_measure.array_satisfies_property_with_shift U local_index_type ω ω' (independent_family_measure.Z_satisfies_property_with_shift Z (pair_height_add U local_index_type) ω ω' hh))
  have k_in_u := orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨h_nonpos_special.1, hon.1⟩ ⟨h_nonpos_special.2, hon.2⟩ (hoff S_maps_basis_into_U (stabilizer_shifted_2 S_maps_basis_into_U heU))
  have final_assembly_result := orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨h_nonpos_special.1, hon.1⟩ ⟨h_nonpos_special.2, hon.2⟩
    (hoff (m Z) (h_stabilizer_4.mono (independent_family_measure.array_satisfies_property_with_shift Z (pair_height_add U local_index_type))))
  have g2 : -γ₂ ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (B.neg_2 h.W) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) := by
    have h1 := continuous_on_ball _ _ h_step_mean_zero_5 h_step_mean_zero_8
    have h2 := additive_pairing (B.neg_2 h.W) (S_maps_basis_into_U ⊞₂ h_stab_elem) (m Z)
    have h3 := additive_pairing (B.neg_2 h.W) S_maps_basis_into_U h_stab_elem
    have h4 := h_gamma_bound_11 B h_wronskian_vanish
    rw [hermitian_trace_form_symmetric] at h4
    rw [k_in_u.2.2] at h3; rw [final_assembly_result.2.2] at h2
    linarith
  have main_classification_result : γ₁ - γ₂ - p_adic_norm_formula (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) * η - o * ϱ ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) := by linarith
  set equiv_sum := (S_maps_basis_into_U ⊞₂ h_finsupp_prop) ⊞₂ m Z with set_finsupp_sum
  have h_step_mean_zero_9 : equiv_sum.step_mean = 0 := by simp only [set_finsupp_sum, exponential_inverse_for_level_two, exponential_inverse_for_level_two, h_nonneg_prod_6, h_nonpositive_set, h_step_mean_zero_12, add_zero, zero_add]
  have secondary_classification_result : γ₁ - γ₂ - p_adic_norm_formula (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) * (η + o') - o * ϱ ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one equiv_sum) := by
    have hh := b_lipschitz_in_n_additive_combinatorics_sieve (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hy0 (hvol nonvanishing_specialization_derivation_wronskian_galois_invariance) (hvol equiv_sum)
    have hν : dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one nonvanishing_specialization_derivation_wronskian_galois_invariance) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one equiv_sum) ≤ dist nonvanishing_specialization_derivation_wronskian_galois_invariance equiv_sum := by
      have := ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound nonvanishing_specialization_derivation_wronskian_galois_invariance equiv_sum).1; rwa [zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_8, zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_9] at this
    have hd : dist nonvanishing_specialization_derivation_wronskian_galois_invariance equiv_sum ≤ o' := by
      have h1 := shift_preserves_distance_orthogonal_shift_algebra (S_maps_basis_into_U ⊞₂ h_stab_elem) (m Z) (S_maps_basis_into_U ⊞₂ h_finsupp_prop) (m Z)
      have h2 := shift_preserves_distance_orthogonal_shift_algebra S_maps_basis_into_U h_stab_elem S_maps_basis_into_U h_finsupp_prop
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (norm_nonneg_normed_cone_structure_3 (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))))
    linarith [abs_le.1 hh]
  obtain ⟨B', h_reindex_eq_one, indep_block⟩ := h_unipotent_radical_subgroup.dep_surjective_index indep_z_g.symm
  have h_top_eq_2 : B'.top h.W = gamma_condition h.W G := partition_block.Is.top (W := h.W) h_reindex_eq_one
  have sum_eq_zero_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B'.top h.W) (B'.neg_2 h.W) := partition_block.weight_inverse_exists (W := h.W) B'
  have h_sum_eq_2 : s • B'.top h.W ⊞₂ s • B'.neg_2 h.W = 0 := normed_smul_metric_space.antipodal_smul sum_eq_zero_2 s
  have field_surj : field_surj_onto h (B'.top h.W) := h_top_eq_2 ▸ loc_implies_property h_reindex_eq_one.unit_avoidance_subset
  have field_surj_onto_2 : field_surj_onto h (B'.neg_2 h.W) := element_of_type_B_satisfies_property B'
  have ha : stabilizer_of_coloring G (S_maps_basis_into_U ⊞₂ h_finsupp_prop) := (fixed_set_of_cocycle_nonempty_closed _).1.box _ (heU.mono h_u_le_range_g) _ h_stabilizer_8
  have hpa : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B'.top h.W) (B'.neg_2 h.W) (S_maps_basis_into_U ⊞₂ h_finsupp_prop) :=
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition sum_eq_zero_2).1 (partition_block.predicate_implies_measure_equality (W := h.W) (stabilizer_of_coloring.on ha (le_of_eq (Eq.symm h_reindex_eq_one))))
  have pm_intertwining : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B'.top h.W) (B'.neg_2 h.W) (m Z) :=
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition sum_eq_zero_2).1 (partition_block.implies_block_move_decomposition (W := h.W) (stabilizer_of_coloring.identity_lift_in_equivalence_class (W := h.W) h_stabilizer_4 indep_block))
  have h_orthogonal_decomp := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence sum_eq_zero_2 equiv_sum).1 ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition sum_eq_zero_2).2 (normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box sum_eq_zero_2 hpa pm_intertwining))
  have ball_bounded_prop := bilinear_inequality_via_isometry (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) h_step_mean_zero_9 (by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, field_surj.F_map_mean_zero, mul_zero])
    (by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, field_surj_onto_2.F_map_mean_zero, mul_zero]) hy0 h_sum_eq_2
    ((field_surj.smul s).scaled_distance_on_predicate_elements hI p (field_surj_onto_2.smul s))
    (by rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, ← mul_add, h_orthogonal_decomp, mul_zero])
  have eventually_near_zero_2 : fin_sum_inclusion (param_index_for_constant (fun ω => Z ω + κ (U ω, local_index_type ω))) (s • B'.top h.W) = 0 := by
    rw [inner_smul_right_normed_cone_structure, h_top_eq_2, inner_indep_families_zero indep_measure h_19 h_dist (W_Z_satisfies_predicate (W := h.W) h_reindex_eq_one.unit_avoidance_subset), mul_zero]
  have hc : stabilizer_of_coloring G (s • gamma_condition h.W G) := (fixed_set_of_cocycle_nonempty_closed _).1.smul s _ (W_Z_satisfies_predicate (W := h.W) h_reindex_eq_one.unit_avoidance_subset)
  have h_proper_action_9 : proper_analytic_action_data (fun ω => Z ω + κ' (G ω)) := upper_unipotent_witness
  have h_indep : Indep (fun ω => Z ω + κ' (G ω)) G := h_second_component_13
  have h_step_mean_zero_2 : (m fun ω => Z ω + κ' (G ω)).step_mean = 0 := (hmp _ h_proper_action_9).F_map_mean_zero
  have e1 : equiv_sum ⊞₂ s • gamma_condition h.W G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((S_maps_basis_into_U ⊞₂ h_finsupp_prop) ⊞₂ s • gamma_condition h.W G) := by
    have n1 := (dist_add_indep_eq indep_z_g nonpos_on_special_2 h_stabilizer_4 ha hc).2
    have shift_two := (dist_add_indep_eq indep_z_g nonpos_on_special_2 h_stabilizer_4 hc ha).2
    have degree_triple := (dist_add_indep_eq h_indep (hmp _ h_proper_action_9).valid_implies_well_formed (hm.eqv.span_implies h_proper_action_9) hc ha).2
    have square_cubic_bound := le_implies_shift_invariance hm.eqv hle h_mem_z_2 indep_z_g κ'
    rw [set_finsupp_sum, op_commutativity (S_maps_basis_into_U ⊞₂ h_finsupp_prop) (m Z), ← n1, op_commutativity (S_maps_basis_into_U ⊞₂ h_finsupp_prop), shift_two, ← square_cubic_bound, ← degree_triple]
  rw [h_top_eq_2, e1] at ball_bounded_prop
  rw [h_top_eq_2] at eventually_near_zero_2
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
