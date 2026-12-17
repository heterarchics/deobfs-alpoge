module

public import Proofs.independent_bilinear_bounds
public import Proofs.cat0_midpoint_bounds
public import Proofs.projection_distance_bounds
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.integral_element_isometry
import Proofs.vojta_zmod_two_decomposition
import Proofs.finset_sum_pair_ops
import Proofs.antipodal_normed_cone
import Proofs.lattice_eval_orthogonal
import Proofs.independent_rename_partition

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem field_lower_bound_estimate (hI : isometry_on_units A) (ℓ : Nat.Primes) {Γ type_3 h_type_param term_emjrib h_cover_prop type_param : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype type_3] [Fintype h_type_param] [Fintype term_emjrib] [Fintype h_cover_prop] [Fintype type_param]
    (m : (product_finite_type → Γ) → A.M.F) (hm : eqv_and_measurable_structure m) {s : ℝ≥0} (hle : Le m fun E => s • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant E)
    (hmp : ∀ E, uniform_random_variable E → field_surj_onto A (m E)) (param_index_for_constant : (product_finite_type → Γ) → A.M.F) (h_diag_eq_pow : Eqv param_index_for_constant)
    (h_ring_int_ne_zero : ∀ E, uniform_random_variable E → (param_index_for_constant E).step_mean = 0)
    (Z : product_finite_type → Γ) (G : product_finite_type → type_3) (Y₀ : product_finite_type → h_type_param) (U : product_finite_type → term_emjrib) (divisibility_witness : product_finite_type → h_cover_prop) (W : product_finite_type → type_param)
    (proper_action_4 : uniform_random_variable (shifted_pair Z (shifted_pair G Y₀))) (hZU : uniform_random_variable (shifted_pair Z (shifted_pair U (shifted_pair divisibility_witness W)))) (h_u_le_range_g : measurable_wrt U G)
    (h_aeval_eq_y : measurable_wrt divisibility_witness (shifted_pair G Y₀)) (hW : measurable_wrt W (shifted_pair G Y₀))
    {C_eps_plus_T_pow_plus_r2_term_plus_exp e₀ equiv_element h_stab_elem h_finsupp_prop : A.M.F} (heU : stabilizer_of_coloring U C_eps_plus_T_pow_plus_r2_term_plus_exp) (he₀ : stabilizer_of_coloring (shifted_pair U divisibility_witness) e₀) (h_stabilizer_16 : stabilizer_of_coloring divisibility_witness equiv_element)
    (h_e_prime_3 : stabilizer_of_coloring (shifted_pair divisibility_witness W) h_stab_elem) (h_stabilizer_23 : stabilizer_of_coloring G h_finsupp_prop) (h_nonneg_prod_7 : C_eps_plus_T_pow_plus_r2_term_plus_exp.step_mean = 0) (h_e0_pos : e₀.step_mean = 0)
    (h_nonpos_special_5 : equiv_element.step_mean = 0) (h_nonpos : h_stab_elem.step_mean = 0) (h_nonpositive_set : h_finsupp_prop.step_mean = 0)
    (κ : term_emjrib × h_cover_prop → Γ) (κ' : type_3 → Γ) (σ : equiv_relabeling_as_monodromy_matrix) (map_homogeneous_eq : loc_action σ Z = Z) (phi_u : loc_action σ U = U) (sigma_exists : loc_action σ W = W)
    (h_sigma_6 : σ • equiv_element = h_stab_elem) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((A.pl ℓ).base_point (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element)) ((A.pl ℓ).base_point (e₀ ⊞₂ equiv_element)) ≤ η)
    (h_symplectic_2 : γ₁ ≤ inner_product_form (param_index_for_constant fun ω => Z ω + κ (U ω, divisibility_witness ω)) ((e₀ ⊞₂ equiv_element) ⊞₂ m Z))
    (ho : dist (param_index_for_constant (loc_action σ fun ω => Z ω + κ (U ω, divisibility_witness ω)) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W)
      (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω)) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W) ≤ o)
    (ho' : dist h_stab_elem h_finsupp_prop ≤ o') (h_gamma_bound_7 : ∀ B : partition_block, B.Is W → -γ₂ ≤ inner_product_form h_stab_elem (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant))
    (h_kernel_cond : norm_from_origin ((C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_stab_elem) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - norm_from_origin (param_index_for_constant fun ω => Z ω + κ (U ω, divisibility_witness ω)) * (η + o') - o * ϱ ≤
      (A.pl ℓ).b (param_index_for_constant fun ω => Z ω + κ (U ω, divisibility_witness ω))
        ((A.pl ℓ).base_point (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop) ⊞₂ s • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant G))) := by
  classical
  obtain ⟨h_mem_z, h_product_ne_zero, h_ineq_bound_5⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hZU
  obtain ⟨-, h_nat_degree_lt, h_indep_bound_14⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 proper_action_4
  obtain ⟨h_unipotent_radical_subgroup, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_nat_degree_lt
  have measurable_shifted_pair_4 : measurable_wrt (shifted_pair U divisibility_witness) (shifted_pair U (shifted_pair divisibility_witness W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have indep_shifted_pair_4 : Indep Z (shifted_pair U divisibility_witness) := h_ineq_bound_5.mono (independent_family_measure.indep_self Z) measurable_shifted_pair_4
  have indep_z_g : Indep Z G := h_indep_bound_14.mono (independent_family_measure.indep_self Z) (independent_family_measure.indep_left G Y₀)
  obtain ⟨-, hYW, h_prob_indep_21⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_product_ne_zero
  obtain ⟨-, -, h_prob_indep_bounds_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hYW
  have h_indep_32 : Indep (shifted_pair U divisibility_witness) W := (Indep.associativity_x h_prob_indep_21 h_prob_indep_bounds_4).1
  have hfr : measurable_wrt (shifted_pair (shifted_pair U divisibility_witness) W) (shifted_pair U (shifted_pair divisibility_witness W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have indep_shifted_pair_9 : Indep Z (shifted_pair (shifted_pair U divisibility_witness) W) := h_ineq_bound_5.mono (independent_family_measure.indep_self Z) hfr
  have h_indep_shifted_14 : Indep (shifted_pair Z (shifted_pair U divisibility_witness)) W := (Indep.associativity_x indep_shifted_pair_9 h_indep_32).1
  obtain ⟨-, h_unique_2, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hYW
  have h_mem_filter_5 : Indep W (shifted_pair Z (shifted_pair U divisibility_witness)) := h_indep_shifted_14.symm
  have h_sum_elim_eq : measurable_wrt (shifted_pair U divisibility_witness) (shifted_pair G Y₀) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h_u_le_range_g ω ω' h.1, h_aeval_eq_y ω ω' (by simp [h.1, h.2])⟩
  let f : type_3 × h_type_param → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, divisibility_witness hc.choose) else 0
  have hf : ∀ ω, κ (U ω, divisibility_witness ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (h_sum_elim_eq _ _ hc.choose_spec)).symm
  have h_approx_cond_14 := Indep.rel_update h_mem_z h_indep_bound_14 (fun c => Equiv.addRight (f c))
  have h_mul_div_assoc : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, divisibility_witness ω)) := by
    funext ω; simp [hf ω]
  rw [h_mul_div_assoc] at h_approx_cond_14
  obtain ⟨h_det_unit, h_pair_3⟩ := h_approx_cond_14
  have indep_measure : Indep (fun ω => Z ω + κ (U ω, divisibility_witness ω)) G := h_pair_3.mono (independent_family_measure.indep_self (fun ω => Z ω + κ (U ω, divisibility_witness ω))) (independent_family_measure.indep_left G Y₀)
  have h_upper_unip_2 := Indep.rel_update h_mem_z indep_z_g (fun c => Equiv.addRight (κ' c))
  obtain ⟨upper_unipotent_witness_2, h_second_component_18⟩ := h_upper_unip_2
  have hy0 : (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))).step_mean = 0 := h_ring_int_ne_zero (fun ω => Z ω + κ (U ω, divisibility_witness ω)) h_det_unit
  have h_dist : stabilizer_of_coloring (fun ω => Z ω + κ (U ω, divisibility_witness ω)) (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) := h_diag_eq_pow.span_implies h_det_unit
  have witt_map_eq : field_surj_onto A (m Z) := hmp Z h_mem_z
  have h_step_mean_zero_18 : (m Z).step_mean = 0 := witt_map_eq.F_map_mean_zero
  have h_stabilizer_10 : stabilizer_of_coloring Z (m Z) := hm.eqv.span_implies h_mem_z
  have h_last_mul_zero : measurable_wrt (fun ω => Z ω + κ (U ω, divisibility_witness ω)) (shifted_pair Z (shifted_pair U divisibility_witness)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [h.1, h.2.1, h.2.2]
  have hvol : ∀ p : A.M.F, (A.pl ℓ).lub_value ((A.pl ℓ).base_point p) = 0 := fun p => ((A.pl ℓ).g_lipschitz_and_bilinear_bound p p).2.1
  have continuous_on_ball : ∀ a p : A.M.F, a.step_mean = 0 → p.step_mean = 0 → inner_product_form a p ≤ (A.pl ℓ).b a ((A.pl ℓ).base_point p) := fun a p ha hp => by
    have := ((A.pl ℓ).inner_product_and_distance_inequality a p).1; rwa [zero_component_implies_identity_additive_combinatorics_sieve ha, zero_component_implies_identity_additive_combinatorics_sieve hp] at this
  have exponential_inverse_for_level_two : ∀ a b : A.M.F, (a ⊞₂ b).step_mean = a.step_mean + b.step_mean := fun a b => step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v a b
  have zero_character_bounded_denominator : ((e₀ ⊞₂ equiv_element) ⊞₂ m Z).step_mean = 0 := by simp only [exponential_inverse_for_level_two, exponential_inverse_for_level_two, h_e0_pos, h_nonpos_special_5, h_step_mean_zero_18, add_zero, zero_add]
  have c1 : γ₁ ≤ (A.pl ℓ).b (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ((A.pl ℓ).base_point ((e₀ ⊞₂ equiv_element) ⊞₂ m Z)) := h_symplectic_2.trans (continuous_on_ball _ _ hy0 zero_character_bounded_denominator)
  have hp0 : (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element).step_mean = 0 := by simp only [exponential_inverse_for_level_two, h_nonneg_prod_7, h_nonpos_special_5, add_zero, zero_add]
  have h_eq_pair : (e₀ ⊞₂ equiv_element).step_mean = 0 := by simp only [exponential_inverse_for_level_two, h_e0_pos, h_nonpos_special_5, add_zero, zero_add]
  have hpf : stabilizer_of_coloring (shifted_pair U divisibility_witness) (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element) :=
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ (heU.mono (independent_family_measure.indep_left U divisibility_witness)) _ (h_stabilizer_16.mono (independent_family_measure.indep_right U divisibility_witness))
  have h_stabilizer_29 : stabilizer_of_coloring (shifted_pair U divisibility_witness) (e₀ ⊞₂ equiv_element) :=
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ he₀ _ (h_stabilizer_16.mono (independent_family_measure.indep_right U divisibility_witness))
  obtain ⟨smul_zero_is_zero, hpz, hpz_remainder⟩ := witt_map_eq
  have moller_column_decomposition : negative_inner_sum (A.pl ℓ) (m Z) (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element) = 0 := by
    rw [← hpz_remainder]; exact independent_pl_annihilation hI ℓ indep_shifted_pair_4 hpz (hpz_remainder ▸ h_stabilizer_10) hpf hp0
  have modular_difference_expression_derivative : negative_inner_sum (A.pl ℓ) (m Z) (e₀ ⊞₂ equiv_element) = 0 := by
    rw [← hpz_remainder]; exact independent_pl_annihilation hI ℓ indep_shifted_pair_4 hpz (hpz_remainder ▸ h_stabilizer_10) h_stabilizer_29 h_eq_pair
  have c2 : dist ((A.pl ℓ).base_point ((C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element) ⊞₂ m Z)) ((A.pl ℓ).base_point ((e₀ ⊞₂ equiv_element) ⊞₂ m Z)) ≤ η :=
    (dist_proj_add_sub_nonexpanding (A.pl ℓ) hp0 h_eq_pair h_step_mean_zero_18 moller_column_decomposition modular_difference_expression_derivative).trans hη
  have matrix_divisibility_implies_subspace_preservation : γ₁ - norm_from_origin (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) * η ≤ (A.pl ℓ).b (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ((A.pl ℓ).base_point ((C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element) ⊞₂ m Z)) := by
    have h := b_lipschitz_in_n_additive_combinatorics_sieve (A.pl ℓ) hy0 (hvol ((C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ equiv_element) ⊞₂ m Z))
    have hn : 0 ≤ norm_from_origin (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) := norm_nonneg_normed_cone_structure_3 (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 h]
  obtain ⟨B, h_wronskian_vanish, h_field_membership_2⟩ := h_unique_2.indep_implies_exists_basis h_mem_filter_5
  have h_top_eq : B.top A.toadmissible_structure_entropy_decomposition_determinant = kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W := partition_block.Is.top (W := A.toadmissible_structure_entropy_decomposition_determinant) h_wronskian_vanish
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top A.toadmissible_structure_entropy_decomposition_determinant) (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) := partition_block.top_relation (W := A.toadmissible_structure_entropy_decomposition_determinant) B
  have hsum : B.top A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant = 0 := h_le_two_s_minus_t
  have hsum' : B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant = 0 := by rw [op_commutativity]; exact hsum
  have h_field_surj_onto : field_surj_onto A (B.top A.toadmissible_structure_entropy_decomposition_determinant) := h_top_eq ▸ to_is_integral h_wronskian_vanish.depends_on
  have bounded_transfer_neg : field_surj_onto A (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) := element_of_type_B_satisfies_property B
  have top_nonneg : (B.top A.toadmissible_structure_entropy_decomposition_determinant).step_mean = 0 := h_field_surj_onto.F_map_mean_zero
  have h_step_mean_zero_8 : (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant).step_mean = 0 := bounded_transfer_neg.F_map_mean_zero
  have h_nonpos_special := partition_block.apply_satisfies (W := A.toadmissible_structure_entropy_decomposition_determinant) B
  have hon := partition_block.top_tree_pullback_submodule (W := A.toadmissible_structure_entropy_decomposition_determinant) B
  have hoff : ∀ p : A.M.F, stabilizer_of_coloring (shifted_pair Z (shifted_pair U divisibility_witness)) p → B.twisted_all_steps_in_complement A.toadmissible_structure_entropy_decomposition_determinant p := fun p hp => stabilizer_of_coloring.sqrt_2 (W := A.toadmissible_structure_entropy_decomposition_determinant) hp h_field_membership_2
  have h_valuation_bound_4 : B.twisted_all_steps_in_complement A.toadmissible_structure_entropy_decomposition_determinant (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) := hoff (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) (h_dist.mono h_last_mul_zero)
  have hyk := orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨h_nonpos_special.1, hon.1⟩ ⟨h_nonpos_special.2, hon.2⟩ h_valuation_bound_4
  set pt := (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element) ⊞₂ m Z with pt_def
  have h_shifted_pair_stabilizer : stabilizer_of_coloring (shifted_pair Z (shifted_pair U divisibility_witness)) pt :=
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ (hpf.mono (independent_family_measure.indep_right Z (shifted_pair U divisibility_witness))) _
      (h_stabilizer_10.mono (independent_family_measure.indep_left Z (shifted_pair U divisibility_witness)))
  have h_height_bound_15 : pt.step_mean = 0 := by simp only [pt_def, exponential_inverse_for_level_two, h_nonneg_prod_7, h_nonpos_special_5, h_step_mean_zero_18, add_zero, zero_add]
  have h_orth_comp_zero := orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨h_nonpos_special.1, hon.1⟩ ⟨h_nonpos_special.2, hon.2⟩ (hoff pt h_shifted_pair_stabilizer)
  have d1 : (A.pl ℓ).b (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ((A.pl ℓ).base_point pt) + (A.pl ℓ).b (B.top A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point pt) ≤ (A.pl ℓ).b ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point pt) :=
    coboundary_measure_closed_under_box_sum (A.pl ℓ) hy0 top_nonneg h_step_mean_zero_8 hsum (h_field_surj_onto.pl_scaled_distance_identity hI ℓ bounded_transfer_neg)
      (by rw [inner_symm_normed_cone_structure, hyk.2.1, inner_symm_normed_cone_structure, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (A.pl ℓ).b (B.top A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point pt) := by
    have := continuous_on_ball _ _ top_nonneg h_height_bound_15; rwa [h_orth_comp_zero.2.1] at this
  have four_element_fin_vector : γ₁ - norm_from_origin (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) * η ≤ (A.pl ℓ).b ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point pt) := by linarith
  set nonvanishing_specialization_derivation_wronskian_galois_invarian := (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_stab_elem) ⊞₂ m Z with h_wronskian_def
  have h_trivial_membership : σ • pt = nonvanishing_specialization_derivation_wronskian_galois_invarian := by
    rw [pt_def, h_wronskian_def, smul_add_distributive, smul_add_distributive, heU σ phi_u, h_sigma_6, h_stabilizer_10 σ map_homogeneous_eq]
  have h_y_exists_2 : σ • ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) = param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant := by
    rw [smul_add_distributive, h_diag_eq_pow σ (fun ω => Z ω + κ (U ω, divisibility_witness ω)) h_det_unit, h_top_eq, W_equivariance (W := A.toadmissible_structure_entropy_decomposition_determinant) σ h_wronskian_vanish.depends_on, sigma_exists]
  have linear_bound_coefficient : γ₁ - norm_from_origin (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) * η ≤ (A.pl ℓ).b (param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) := by
    have h := A.pl_action_and_bilinear_form ℓ σ pt ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point pt)
    rw [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, h_trivial_membership, h_y_exists_2] at h
    rw [h.1, h.2]; exact four_element_fin_vector
  have h_step_mean_zero_13 : nonvanishing_specialization_derivation_wronskian_galois_invarian.step_mean = 0 := by simp only [h_wronskian_def, exponential_inverse_for_level_two, exponential_inverse_for_level_two, h_nonneg_prod_7, h_nonpos, h_step_mean_zero_18, add_zero, zero_add]
  have h_step_mean_zero_9 : (param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, divisibility_witness ω)))).step_mean = 0 := h_ring_int_ne_zero _ (h_det_unit.loc_action σ)
  have main_result_9 : γ₁ - norm_from_origin (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) * η - o * ϱ ≤ (A.pl ℓ).b ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) := by
    have h := b_lipschitz_in_y_additive_combinatorics_sieve (A.pl ℓ) (y := param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) (y' := (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) (by simp only [exponential_inverse_for_level_two, h_step_mean_zero_9, top_nonneg, add_zero, zero_add]) (by simp only [exponential_inverse_for_level_two, hy0, top_nonneg, add_zero, zero_add]) (hvol nonvanishing_specialization_derivation_wronskian_galois_invarian)
    have hd : dist ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) filtration_data_field_galois_approximation.o = norm_from_origin nonvanishing_specialization_derivation_wronskian_galois_invarian := by rw [(A.pl ℓ).dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_13]
    have h_o_nonneg : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (param_index_for_constant (loc_action σ (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) ≤ o := by rw [h_top_eq]; exact ho
    have := mul_le_mul hdist (hd ▸ h_kernel_cond) dist_nonneg h_o_nonneg
    linarith [abs_le.1 h]
  have embed_extended_into_augmented : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.top A.toadmissible_structure_entropy_decomposition_determinant) (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition h_le_two_s_minus_t).1 (partition_block.separation_under_open_subset (W := A.toadmissible_structure_entropy_decomposition_determinant) h_valuation_bound_4)
  have h_matching : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.top A.toadmissible_structure_entropy_decomposition_determinant) (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) := normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box hsum embed_extended_into_augmented (normed_smul_metric_space.xor_zero_implies_opposite_elements hsum)
  have hkx := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization h_le_two_s_minus_t ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant)).1 ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition h_le_two_s_minus_t).2 h_matching)
  have g1 : (A.pl ℓ).b ((param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) + (A.pl ℓ).b (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) ≤ (A.pl ℓ).b (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) := by
    have h := coboundary_measure_closed_under_box_sum (A.pl ℓ) (x := (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ⊞₂ B.top A.toadmissible_structure_entropy_decomposition_determinant) (by simp only [exponential_inverse_for_level_two, hy0, top_nonneg, add_zero, zero_add]) h_step_mean_zero_8 top_nonneg hsum' (bounded_transfer_neg.pl_scaled_distance_identity hI ℓ h_field_surj_onto)
      (by linarith) (hvol nonvanishing_specialization_derivation_wronskian_galois_invarian)
    rwa [normed_smul_metric_space.valid_params_probabilistic_independence_bounds.of_stab hsum embed_extended_into_augmented] at h
  have stabilizer_shifted_2 : ∀ p : A.M.F, stabilizer_of_coloring U p → stabilizer_of_coloring (shifted_pair Z (shifted_pair U divisibility_witness)) p := fun p hp =>
    hp.mono (fun ω ω' h => independent_family_measure.indep_left U divisibility_witness ω ω' (independent_family_measure.indep_right Z (shifted_pair U divisibility_witness) ω ω' h))
  have k_in_u := orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨h_nonpos_special.1, hon.1⟩ ⟨h_nonpos_special.2, hon.2⟩ (hoff C_eps_plus_T_pow_plus_r2_term_plus_exp (stabilizer_shifted_2 C_eps_plus_T_pow_plus_r2_term_plus_exp heU))
  have final_assembly_result := orthogonal_in_cone_inner_product_zero h_le_two_s_minus_t ⟨h_nonpos_special.1, hon.1⟩ ⟨h_nonpos_special.2, hon.2⟩
    (hoff (m Z) (h_stabilizer_10.mono (independent_family_measure.indep_left Z (shifted_pair U divisibility_witness))))
  have g2 : -γ₂ ≤ (A.pl ℓ).b (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) := by
    have h1 := continuous_on_ball _ _ h_step_mean_zero_8 h_step_mean_zero_13
    have h2 := additive_pairing (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_stab_elem) (m Z)
    have h3 := additive_pairing (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) C_eps_plus_T_pow_plus_r2_term_plus_exp h_stab_elem
    have h4 := h_gamma_bound_7 B h_wronskian_vanish
    rw [inner_symm_normed_cone_structure] at h4
    rw [k_in_u.2.2] at h3; rw [final_assembly_result.2.2] at h2
    linarith
  have main_classification_result : γ₁ - γ₂ - norm_from_origin (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) * η - o * ϱ ≤ (A.pl ℓ).b (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) := by linarith
  set equiv_sum := (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop) ⊞₂ m Z with set_finsupp_sum
  have h_step_mean_zero_14 : equiv_sum.step_mean = 0 := by simp only [set_finsupp_sum, exponential_inverse_for_level_two, exponential_inverse_for_level_two, h_nonneg_prod_7, h_nonpositive_set, h_step_mean_zero_18, add_zero, zero_add]
  have secondary_classification_result : γ₁ - γ₂ - norm_from_origin (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) * (η + o') - o * ϱ ≤ (A.pl ℓ).b (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) ((A.pl ℓ).base_point equiv_sum) := by
    have h := b_lipschitz_in_n_additive_combinatorics_sieve (A.pl ℓ) hy0 (hvol nonvanishing_specialization_derivation_wronskian_galois_invarian) (hvol equiv_sum)
    have hν : dist ((A.pl ℓ).base_point nonvanishing_specialization_derivation_wronskian_galois_invarian) ((A.pl ℓ).base_point equiv_sum) ≤ dist nonvanishing_specialization_derivation_wronskian_galois_invarian equiv_sum := by
      have := ((A.pl ℓ).g_lipschitz_and_bilinear_bound nonvanishing_specialization_derivation_wronskian_galois_invarian equiv_sum).1; rwa [zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_13, zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_14] at this
    have hd : dist nonvanishing_specialization_derivation_wronskian_galois_invarian equiv_sum ≤ o' := by
      have h1 := op_lipschitz (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_stab_elem) (m Z) (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop) (m Z)
      have h2 := op_lipschitz C_eps_plus_T_pow_plus_r2_term_plus_exp h_stab_elem C_eps_plus_T_pow_plus_r2_term_plus_exp h_finsupp_prop
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (norm_nonneg_normed_cone_structure_3 (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))))
    linarith [abs_le.1 h]
  obtain ⟨B', h_reindex_eq_one, indep_block⟩ := h_unipotent_radical_subgroup.indep_implies_exists_basis indep_z_g.symm
  have h_top_eq_2 : B'.top A.toadmissible_structure_entropy_decomposition_determinant = kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant G := partition_block.Is.top (W := A.toadmissible_structure_entropy_decomposition_determinant) h_reindex_eq_one
  have sum_eq_zero_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B'.top A.toadmissible_structure_entropy_decomposition_determinant) (B'.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) := partition_block.top_relation (W := A.toadmissible_structure_entropy_decomposition_determinant) B'
  have h_sum_eq_3 : s • B'.top A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ s • B'.tag_negate A.toadmissible_structure_entropy_decomposition_determinant = 0 := normed_smul_metric_space.antipodal_smul sum_eq_zero_2 s
  have field_surj : field_surj_onto A (B'.top A.toadmissible_structure_entropy_decomposition_determinant) := h_top_eq_2 ▸ to_is_integral h_reindex_eq_one.depends_on
  have field_surj_onto_3 : field_surj_onto A (B'.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) := element_of_type_B_satisfies_property B'
  have ha : stabilizer_of_coloring G (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop) := (fixed_set_of_cocycle_nonempty_closed _).1.box _ (heU.mono h_u_le_range_g) _ h_stabilizer_23
  have hpa : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B'.top A.toadmissible_structure_entropy_decomposition_determinant) (B'.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop) :=
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition sum_eq_zero_2).1 (partition_block.predicate_implies_measure_equality (W := A.toadmissible_structure_entropy_decomposition_determinant) (stabilizer_of_coloring.on ha (le_of_eq (Eq.symm h_reindex_eq_one))))
  have pm_intertwining : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B'.top A.toadmissible_structure_entropy_decomposition_determinant) (B'.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) (m Z) :=
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition sum_eq_zero_2).1 (partition_block.separation_under_open_subset (W := A.toadmissible_structure_entropy_decomposition_determinant) (stabilizer_of_coloring.sqrt_2 (W := A.toadmissible_structure_entropy_decomposition_determinant) h_stabilizer_10 indep_block))
  have h_orthogonal_decomp := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization sum_eq_zero_2 equiv_sum).1 ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition sum_eq_zero_2).2 (normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box sum_eq_zero_2 hpa pm_intertwining))
  have ball_bounded_prop := bilinear_shift_identity (A.pl ℓ) h_step_mean_zero_14 (by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, field_surj.F_map_mean_zero, mul_zero])
    (by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, field_surj_onto_3.F_map_mean_zero, mul_zero]) hy0 h_sum_eq_3
    ((field_surj.smul s).pl_scaled_distance_identity hI ℓ (field_surj_onto_3.smul s))
    (by rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, ← mul_add, h_orthogonal_decomp, mul_zero])
  have eventually_near_zero : inner_product_form (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω))) (s • B'.top A.toadmissible_structure_entropy_decomposition_determinant) = 0 := by
    rw [inner_smul_right_normed_cone_structure, h_top_eq_2, inner_indep_families_zero indep_measure (zero_norm_implies_special_property hy0) h_dist (W_Z_satisfies_predicate (W := A.toadmissible_structure_entropy_decomposition_determinant) h_reindex_eq_one.depends_on), mul_zero]
  have hc : stabilizer_of_coloring G (s • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant G) := (fixed_set_of_cocycle_nonempty_closed _).1.smul s _ (W_Z_satisfies_predicate (W := A.toadmissible_structure_entropy_decomposition_determinant) h_reindex_eq_one.depends_on)
  have h_proper_action_22 : uniform_random_variable (fun ω => Z ω + κ' (G ω)) := upper_unipotent_witness_2
  have h_indep_7 : Indep (fun ω => Z ω + κ' (G ω)) G := h_second_component_18
  have nonpos_on_special_6 : is_nonpositive_on_special_set (m Z) := zero_norm_implies_special_property h_step_mean_zero_18
  have h_step_mean_zero_4 : (m fun ω => Z ω + κ' (G ω)).step_mean = 0 := (hmp _ h_proper_action_22).F_map_mean_zero
  have e1 : equiv_sum ⊞₂ s • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop) ⊞₂ s • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant G) := by
    have n1 := (dist_add_indep_eq indep_z_g nonpos_on_special_6 h_stabilizer_10 ha hc).2
    have composite_ceil := (dist_add_indep_eq indep_z_g nonpos_on_special_6 h_stabilizer_10 hc ha).2
    have degree_triple := (dist_add_indep_eq h_indep_7 (zero_norm_implies_special_property h_step_mean_zero_4) (hm.eqv.span_implies h_proper_action_22) hc ha).2
    have square_cubic_bound := le_implies_shift_invariance hm.eqv hle h_mem_z indep_z_g κ'
    rw [set_finsupp_sum, op_commutativity (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop) (m Z), ← n1, op_commutativity (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop), composite_ceil, ← square_cubic_bound, ← degree_triple]
  rw [h_top_eq_2, e1] at ball_bounded_prop
  rw [h_top_eq_2] at eventually_near_zero
  linarith

end additive_combinatorics_sieve
