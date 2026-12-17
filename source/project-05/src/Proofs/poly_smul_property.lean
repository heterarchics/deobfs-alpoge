module
public import Proofs.integral_valuation_orbit
public import Proofs.galois_weight_localization
public import Proofs.law_polynomial_perturbation
public import Proofs.adjoin_finite_dim_bound
public import Proofs.aeval_torsion_membership

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace master_implication_to

theorem poly_property_smul_galois_valuation_integral_bounds {Φ : Polynomial ℤ} (h : unit_sum_condition Φ) {c : ℕ} (hc : c ≠ 0) :
    unit_sum_condition (c • Φ) := by
  intro j hj
  obtain ⟨a, b, r, hr, hab⟩ := h j hj
  refine ⟨a, (c : Polynomial ℤ) * b, c * r, mul_ne_zero (by exact_mod_cast hc) hr, ?_⟩
  rw [nsmul_eq_mul, Polynomial.C_mul, ← hab, Polynomial.C_eq_natCast]
  ring

theorem poly_property_smul_level {Φ : Polynomial ℤ} {e e' c : ℕ} (h : poly_valuation_lift e Φ) (he : e ≤ e')
    (hc : c * e ≤ e') :
    poly_valuation_lift e' (c • Φ) := by
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans (h.1.trans he), fun i => ?_⟩
  rw [Polynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (h.2 i)).trans hc

end master_implication_to

theorem poly_property_instance : master_implication_to := by
  intro h_smul_collinear h_reg_cond mid_bound G G' left_kernel_of_one_minus_eps hT h_ring hTS h_dim_bound_4 h_meromorphic_entries h_le_smul_symm h_intro_var_27 S g θ hA Ω _ _ _ _ _ _ P o ξ T Ψ F h_extra_9
      h_approx_5
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hL : Lift G G' := left_kernel_of_one_minus_eps.lift
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  have hS : S.setup_satisfies_conditions g θ := hA.1
  obtain ⟨V₁, hV₁, deriv_bound⟩ := h_dim_bound_4 S g θ hA
  obtain ⟨o', b', T', hδ⟩ := Ψ.approximation_closed_under_subtraction
  obtain ⟨ideal_O_mul_vec_closed, e, he, h_result_4⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (0 : S.G.pointed_stalk_hom S.E)
  obtain ⟨n, f, V₂, hn, hng, hV₂, h_v2_prop, hfe, hf⟩ := h_intro_var_27 S g θ hA Ω
      (P - Ψ.Q) o' b' T' Ψ.H hδ Ψ.frobenius_twisted_eq ideal_O_mul_vec_closed e he h_result_4
  set seq_E2_toM := G g + G g with seq_eq_def
  obtain ⟨p, O, hp, hgp, h_left_inverse, h_selector_def, h_subring_refinement, hPl⟩ := h_meromorphic_entries seq_E2_toM S.k S.E (V₁ ∪ V₂) (hV₁.stab_union hV₂)
  have cone_satisfaction : S.nonarchimedean_absolute_value_condition O := deriv_bound O fun t ht => h_subring_refinement t (Finset.mem_union_left _ ht)
  have v2_subset_o : ∀ t ∈ V₂, t ∈ O := fun t ht => h_subring_refinement t (Finset.mem_union_right _ ht)
  set g₃ := G seq_E2_toM ^ 2 with g3_def
  have g_le_g3 : g ≤ g₃ := by
    have h1 := hG.lower_tail_sup g
    have h2 := hG.lower_tail_sup seq_E2_toM
    have h3 : G seq_E2_toM ≤ G seq_E2_toM ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have h_sq_le_g3 : p ^ 2 ≤ g₃ := Nat.pow_le_pow_left h_left_inverse 2
  obtain ⟨V₃, hV₃, h_submodule_existence⟩ := hTS S g₃ θ (hA.mono g_le_g3)
  set V : Finset S.E := Ψ.V ∪ (V₁ ∪ V₂) ∪ V₃ with h_eval_3
  set g_in_v := g + seq_E2_toM + G g₃ with h_def_sum
  have hV : bounded_finset_derivation_height_main g_in_v V := (Ψ.constants.1.stab_union (hV₁.stab_union hV₂)).stab_union hV₃
  obtain ⟨h_adjoin_dim_bound, h_total_degree_le_2⟩ := master_implication_to.adjoin_finite_dimensional_bound_galois_valuation_integral_bounds (k := S.k) hV
  have := h_extra_9
  let F₁ : IntermediateField S.k S.E := F ⊔ IntermediateField.adjoin S.k (V : Set S.E)
  obtain ⟨h_finite_bound, h_sup_bound_2⟩ := master_implication_to.sup_finite_dimensional_product_bound F (IntermediateField.adjoin S.k
      (V : Set S.E))
  obtain ⟨⟨σ, h_sigma, q, norm_inv_two_rat_le_one, hqp, q_map_sigma_eq⟩, h_factorization_7⟩ := hPl F₁ h_finite_bound
  set d := finrank ℚ S.k * finrank S.k F₁ with h_diff_def
  obtain ⟨Φ₀, phi_zero_exists, h_phi_8, frac_ring_lift⟩ := h_ring S (g + p ^ d) θ (hA.mono
      (Nat.le_add_right _ _)) O cone_satisfaction q σ norm_inv_two_rat_le_one
    (hqp.trans (Nat.le_add_left _ _)) q_map_sigma_eq
  have h_fixing_subgroup_2 : F₁.fixingSubgroup ≤ F.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le le_sup_left
  have h_fixing_subgroup_fixes : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ V, τ t = t := by
    intro τ hτ t ht
    have h := (mem_fixingSubgroup_iff _).1 hτ t
      ((le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
        (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 ht)))
    rwa [AlgEquiv.smul_def] at h
  have fixing_subgroup_fixes_points : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ Ψ.V, τ t = t := fun τ hτ t ht =>
    h_fixing_subgroup_fixes τ hτ t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have hp2 : ∀ τ ∈ F₁.fixingSubgroup, ∀ u : S.G.pointed_stalk_hom S.E, p ^ 2 • u = 0 → S.base_tag_true τ u = u := by
    intro τ hτ u hu
    refine galois_valuation_integrality_preservation.fixing_subgroup_fixes_character S F₁ (fun y c hy hc l => ?_) hτ
    exact (le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
      (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (h_submodule_existence (p ^ 2) u y c (pow_ne_zero 2 hp.ne_zero) h_sq_le_g3 hu hy hc l))))
  set A : Set (S.G.pointed_stalk_hom S.E) := {z | ∃ w, z.compatibility_condition_extension_data_boundedness w ∧ not_algebraically_independent_wrt_bound (G' g) ξ T w ∧
    ∃ m : ℕ, m ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, S.base_tag_true τ (m • z) = m • z} with ha_def_2
  have h_fixing_subgroup_stability : ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ Ψ.V, τ t = t) → ∀ z ∈ A, S.base_tag_true τ z ∈ A := by
    rintro τ hτ h_bound_63 z ⟨w, hw, hgen, m, hm, h_convolution_2⟩
    obtain ⟨h1, h2⟩ := master_implication_to.galois_equiv_preserves_weight S Ψ.sized (fun x =>
        (Ψ.basis_decomposition_implies_property τ h_bound_63 x).1) hw hgen
    refine ⟨_, h1, h2, m, hm, fun τ' hτ' => ?_⟩
    rw [← map_nsmul, h_convolution_2 τ hτ]
    exact h_convolution_2 τ' hτ'
  have h_finite_order : ∀ τ ∈ F.fixingSubgroup, ∀ z ∈ A, IsOfFinAddOrder (S.base_tag_true τ z - z) := by
    rintro τ hτ z ⟨-, -, -, m, hm, h_convolution_2⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero hm, by
      rw [smul_sub, ← map_nsmul, h_convolution_2 τ hτ, sub_self]⟩
  have h_pos_zero_two : G^[6] (G g₃) ≤ G' g := by
    have h1 : seq_E2_toM ≤ G^[2] g := hG.c_plus_8_le_C (i := 1) le_rfl le_rfl
    have h2 : G g₃ ≤ G^[5] g := hG.iterate_bound_apply_g (hG.two_pow_q_le_C (i := 3) (hG.iterate_bound_apply_g h1)
      ((hG.thousand_le_double_iterate g).trans' (by norm_num) |>.trans (hG.lift_iterate_monotone (by norm_num) le_rfl)))
    exact hL.le (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 6 h2) (by norm_num)
  have hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.pointed_stalk_hom S.E, p • u = 0 → x' - x - u ∈ Ψ.H → u ∈ Ψ.H := by
    rintro x ⟨w, hw, hgen, -⟩ x' ⟨w', hw', h_ratio_well_def, -⟩ u hpu hxu
    have h_in_localization := master_implication_to.element_in_localization S Ψ.sized hw' h_ratio_well_def
    have hloc : x + u ∈ S.frobenius_twisted_vector P := by
      have h := (S.mem_iff_shift P _).1 (Ψ.le (neg_mem hxu)) x' h_in_localization
      convert h using 1
      abel
    obtain ⟨tower_function_growth_tower_construction, -, h_place_height_2⟩ := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation u).representative_satisfies_nonvanishing_condition
    have hc := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation u).smul (inv_ne_zero h_place_height_2)
    have hcb : ((u.1.rep tower_function_growth_tower_construction)⁻¹ • u.1.rep) tower_function_growth_tower_construction = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h_place_height_2]
    have hpg : p ≤ g₃ := (Nat.le_self_pow two_ne_zero p).trans h_sq_le_g3
    have c_in_span := h_submodule_existence p u _ tower_function_growth_tower_construction hp.ne_zero hpg hpu hc hcb
    have hstab := master_implication_to.perturbation_in_ideal S hG hT h_le_smul_symm hS
      (g_le_g3.trans (hG.lower_tail_sup g₃).le) Ψ.sized hw (hgen.mono h_pos_zero_two) hc (fun l => hV₃.2 _ (c_in_span l)) hloc
    obtain ⟨quadratic_form_real_part_nonnegativity, index_property, index_component⟩ := Ψ.index
    have hcop : Nat.Coprime p Ψ.n := by
      have := hG.lower_tail_sup g
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt quadratic_form_real_part_nonnegativity (by omega))
    obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have key : u = a • (p • u) + c • (Ψ.n • u) := by
      conv_lhs => rw [← one_smul ℤ u, ← hac]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [key, hpu, smul_zero, zero_add]
    exact Ψ.H.zsmul_mem (index_component u hstab) c
  set I : Set (S.E ≃ₐ[S.k] S.E) := {τ | τ ∈ F₁.fixingSubgroup ∧ is_frobenius_approx O 1 τ} with eq_i_def
  have opaque_X_property_from_group_data : ∀ τ ∈ I, ∀ z ∈ A, S.base_tag_true τ z - z ∈ Ψ.H := by
    rintro τ ⟨h_tau_mem, h_k_bound_5⟩
    exact master_implication_to.tau_orbit_difference_in_subgroup S h_smul_collinear h_reg_cond mid_bound hΛ cone_satisfaction hp h_selector_def
        Ψ.exists_mth_root_in_idele_group h_k_bound_5
      (fun b => (Ψ.basis_decomposition_implies_property τ (fixing_subgroup_fixes_points τ h_tau_mem) b).2) (hp2 τ h_tau_mem) (h_fixing_subgroup_stability τ (h_fixing_subgroup_2 h_tau_mem) (fixing_subgroup_fixes_points τ h_tau_mem))
      (h_finite_order τ (h_fixing_subgroup_2 h_tau_mem)) hsep
  have h_set_eq_singleton : {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I,
      τ a = a) ∧ O.valuation a = γ} =
      {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F₁.fixingSubgroup,
          is_frobenius_approx O 1 τ → τ a = a) ∧
        O.valuation a = γ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ h_k_bound_5 => ha τ ⟨hτ, h_k_bound_5⟩, h3⟩
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ => ha τ hτ.1 hτ.2, h3⟩
  have h_card_avoidance : fixed_value_set_finite O p I := by
    unfold fixed_value_set_finite
    rw [h_set_eq_singleton]
    exact Set.finite_of_encard_le_coe h_factorization_7
  have h_val_equiv : h_card_avoidance.toFinset.card ≤ d + 1 :=
    master_implication_to.finite_set_card_bound h_card_avoidance (by rw [h_set_eq_singleton]; exact h_factorization_7)
  have h_derivation_4 : ∀ l, e l ∈ O := fun l => v2_subset_o _ (h_v2_prop l).1
  let C : valuation_subring_approximation_4.filtration_data_structure_submodule_filtration_floor_decomposition S O :=
    { o := ideal_O_mul_vec_closed, e, rename_to_expanded_vars_extension_existence_and_growth_bounds := he, compat_bound := h_result_4, integral := h_derivation_4, add :=
        (h_reg_cond S O cone_satisfaction).1 ideal_O_mul_vec_closed e he h_result_4 h_derivation_4 }
  let R : valuation_subring_approximation_4.integral_retraction_data_structure S O :=
    ⟨C, n, f, Ψ.H, ⊤, hn, hfe, fun l α => v2_subset_o _ ((h_v2_prop l).2 α), le_top, fun p' _ => hf p'⟩
  have hnp : n < p := by have := hG.lower_tail_sup g; omega
  have hunit : O.valuation (R.n : S.E) = 1 :=
    galois_valuation_integrality_preservation.valuation_of_coprime_natural_number_is_one O hp h_selector_def (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hn) hnp)
  have hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    rintro τ ⟨hτ, -⟩
    have h_v2_subset_v : ∀ t ∈ V₂, t ∈ V := fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ ht))
    exact ⟨fun l m => h_fixing_subgroup_fixes τ hτ _ (h_v2_subset_v _ ((h_v2_prop l).2 m)), fun l => h_fixing_subgroup_fixes τ hτ _ (h_v2_subset_v _
        (h_v2_prop l).1)⟩
  have finrank_bound : finrank S.k F₁ ≤ g * g_in_v ^ g_in_v := h_sup_bound_2.trans (Nat.mul_le_mul h_approx_5 h_total_degree_le_2)
  have h_moller_cond : d ≤ g * (g * g_in_v ^ g_in_v) :=
    Nat.mul_le_mul (master_implication_to.finrank_bound_from_condition hS) finrank_bound
  have exponential_size_bound : seq_E2_toM ≤ G^[2] g := hG.c_plus_8_le_C (i := 1) le_rfl le_rfl
  have product_le_exponential : G seq_E2_toM ≤ G^[3] g := hG.iterate_bound_apply_g exponential_size_bound
  have card_le_two_pow_threshold : g₃ ≤ G^[4] g := hG.two_pow_q_le_C (i := 3) product_le_exponential
    ((hG.thousand_le_double_iterate g).trans' (by norm_num) |>.trans (hG.lift_iterate_monotone (by norm_num) le_rfl))
  have complex_expression_le_bound : G g₃ ≤ G^[5] g := hG.iterate_bound_apply_g card_le_two_pow_threshold
  have bound_le_two_pow_threshold : g + seq_E2_toM ≤ G^[5] g := hG.up (hG.c_plus_8_le_C (i := 2) (hG.le_iterate_self 2 g) exponential_size_bound) (by norm_num)
  have poly_struct_invariance : g_in_v ≤ G^[6] g := hG.c_plus_8_le_C bound_le_two_pow_threshold complex_expression_le_bound
  have p_adic_quotient_comp : g_in_v ^ g_in_v ≤ G^[7] g := hG.two_pow_q_le_C poly_struct_invariance poly_struct_invariance
  have h_bound_le_threshold : g * g_in_v ^ g_in_v ≤ G^[8] g := hG.entropy_subadditive (hG.up (hG.le_iterate_self 7 g) le_rfl) p_adic_quotient_comp
  have implies_nine_le : d ≤ G^[9] g := h_moller_cond.trans (hG.entropy_subadditive (hG.le_iterate_self 8 g) h_bound_le_threshold)
  have nine_le_witness : p ^ d ≤ G^[10] g := hG.two_pow_q_le_C (hG.up (h_left_inverse.trans product_le_exponential) (by norm_num)) implies_nine_le
  have c_coeff : G (g + p ^ d) ≤ G^[12] g := hG.iterate_bound_apply_g (hG.c_plus_8_le_C (hG.le_iterate_self 10 g) nine_le_witness)
  have ad_grade_one_times_grade_two_is_zero : p ^ h_card_avoidance.toFinset.card ≤ G^[11] g := by
    have h1 : 1 ≤ G^[9] g := by have := hG.iterate_growth_bound_growing_function_iteration_bounds 9 g; omega
    exact (Nat.pow_le_pow_right hp.pos h_val_equiv).trans
      (hG.two_pow_q_le_C (i := 10) (hG.up (h_left_inverse.trans product_le_exponential) (by norm_num)) (hG.c_plus_8_le_C implies_nine_le h1))
  have matrix_offdiag_left : n * p ^ h_card_avoidance.toFinset.card ≤ G^[12] g :=
    hG.entropy_subadditive (hG.up (show n ≤ G^[1] g from hng) (by norm_num)) (hG.up ad_grade_one_times_grade_two_is_zero (by norm_num))
  refine ⟨V, σ, (R.n * p ^ h_card_avoidance.toFinset.card) • Φ₀, hV.mono (hL.le poly_struct_invariance (by norm_num)),
    fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht), h_fixing_subgroup_2 h_sigma, h_fixing_subgroup_fixes σ h_sigma, ?_,
        ?_, ?_⟩
  · exact master_implication_to.poly_property_smul_galois_valuation_integral_bounds phi_zero_exists (mul_ne_zero hn
      (pow_ne_zero _ hp.ne_zero))
  · exact master_implication_to.poly_property_smul_level h_phi_8 (hL.le c_coeff (by norm_num)) (hL.le
      (hG.entropy_subadditive matrix_offdiag_left c_coeff) (by norm_num))
  · intro x w m hxw hgen hm hfix τ tau_fixes_f h_bound_63
    have hx : x ∈ A := ⟨w, hxw, hgen, m, hm, hfix⟩
    have h_tau_fixes : ∀ t ∈ Ψ.V, τ t = t := fun t ht => h_bound_63 t (Finset.mem_union_left _
        (Finset.mem_union_left _ ht))
    exact master_implication_to.aeval_torsion_membership S h_smul_collinear h_reg_cond cone_satisfaction hp h_selector_def R rfl hunit I hI h_card_avoidance σ Φ₀
        frac_ring_lift
      (h_fixing_subgroup_stability σ (h_fixing_subgroup_2 h_sigma) (fixing_subgroup_fixes_points σ h_sigma)) opaque_X_property_from_group_data hx (h_fixing_subgroup_stability τ tau_fixes_f h_tau_fixes x hx) (h_finite_order τ tau_fixes_f x hx)

end valuation_height_bounds_4.derivation_height_main
