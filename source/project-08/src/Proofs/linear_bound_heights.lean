module
public import Proofs.nonarchimedean_height_estimates
import Proofs.mv_poly_coeff_bounds_2

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds Finset

private lemma combined_linear_bound_heights_valuations_kahler {a d g e elliptic_curve_polynomial_map Uc : ℕ} (hΦ : elliptic_curve_polynomial_map ≤ a * (4 * d + 1) + (2 * g + 1) + g + e)
    (hU : Uc ≤ g * (a * (4 * d + 1)) + g * (2 * g + 1) + g * g + 2 + g) :
    elliptic_curve_polynomial_map + Uc ≤ (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) + g ^ 2 + 2 := by
  have h1 : (g + 1) * (a * (4 * d + 1)) ≤ (3 * g + 3) * (a * (4 * d + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h2 : (2 * g + 2) * 2 ≤ (2 * g + 2) * (4 * d + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2' : 3 * g ^ 2 + 5 * g + 3 ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) := by
    have : (3 * g + 3) * ((2 * g + 2) * 2) ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) :=
      Nat.mul_le_mul_left _ h2
    nlinarith
  have h3 : e ≤ (3 * g + 3) * e := Nat.le_mul_of_pos_left _ (by omega)
  have exp_nilpotent_intertiner : (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) = (3 * g + 3) * (a * (4 * d + 2)) +
      (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) + (3 * g + 3) * e := by ring
  have hsum : elliptic_curve_polynomial_map + Uc ≤ (g + 1) * (a * (4 * d + 1)) + (3 * g ^ 2 + 5 * g + 3) + e := by
    have : (g + 1) * (a * (4 * d + 1)) = g * (a * (4 * d + 1)) + a * (4 * d + 1) := by ring
    have : g * (2 * g + 1) + g * g = 3 * g ^ 2 + g := by ring
    omega
  omega

open nonarchimedean_height_estimates in
public theorem opaque_implication_prop_b : implication_prop_b_heights_valuations_kahler := by
  unfold implication_prop_b_heights_valuations_kahler main_implication_chain_heights_valuations_kahler_2 main_theorem_implication_heights_valuations_kahler
  intro hInv derivation_bound h_aux_inequality auxiliary_inequality_main_result h_coeff h_theta_transform_2 h_auxiliary_hypothesis hPow h_pow_bound_8 h_intro_17 h_dual_derivations h_intro_param_6 h_intro_10
  intro hPG h_pg h_alg_indep_basis h_one_le_prod h_idempotent h_tl_upper_bound formally_smooth h_cast_nonneg h_log_height_5 galois_equivariance G G' h_inj_result h_mem_4 h_intro_12 h_extra_54 hFH h_height_axiom h_e_three
  unfold schwarz_lemma_type_heights_valuations_kahler
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j h_intro_56 hH hq h_intro_68 hIdx hM
  classical
  have h_field_ext_data : basis_structure 𝓑 P₀ y g H := sat_mono_in_g h_intro_56 hH
  have h_bounded_2 : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  obtain ⟨hlt, -, -, -, -, -⟩ := h_alg_indep_basis G h_bounded_2
  obtain ⟨fixed_point_automorphism⟩ := h_one_le_prod F K h_intro_56.to_multilinear_map 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)
  obtain ⟨integer_matrix_norm_bound, h_z_eq_neg_sum⟩ := h_idempotent F K 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty) fixed_point_automorphism (Sum.elim q Empty.elim) (by
    rintro (b | e) f hf
    · exact (hq b).1 f hf
    · exact e.elim)
  set k' : ℕ := 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * (k + 1) - 1 with hk'
  set D₀ : ℕ := G (g + k') with h_eventually_2
  set D₁ : ℕ := G (g + D₀) with obtain_extra
  have h_d_pos : 1 ≤ D₀ := Nat.one_le_iff_ne_zero.2 (by
    have := hlt (g + k'); omega)
  have h_intro_36 : invariant_ideal_zeros_condition ⊥ (D₁.factorial ^ 2) (auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁) :=
    h_auxiliary_hypothesis h_tl_upper_bound G h_extra_54 F K 𝓑 P₀ y g D₀ H q fixed_point_automorphism integer_matrix_norm_bound h_field_ext_data hq h_intro_68 h_z_eq_neg_sum h_d_pos
  obtain ⟨Γ, gamma_exists, h_gamma, h_gamma_exists_4⟩ := h_height_axiom F K 𝓑 P₀ y g H q fixed_point_automorphism integer_matrix_norm_bound h_field_ext_data hq h_intro_68 h_z_eq_neg_sum
  obtain ⟨e₀, he₀, D, derivation_bound_2, term_xnbiud, hφ⟩ :=
    h_aux_inequality auxiliary_inequality_main_result h_tl_upper_bound G h_extra_54 F K 𝓑 P₀ y g D₀ H q fixed_point_automorphism integer_matrix_norm_bound h_field_ext_data hq h_intro_68 h_z_eq_neg_sum hIdx h_d_pos
  set partial_sum_of_derivative_norms : MvPolynomial 𝓑.witt_polynomial_data_index_type F := one_point_to_dual integer_matrix_norm_bound (normalized_derivation_polynomial fixed_point_automorphism e₀ D) with h_def_x
  set φ : K := MvPolynomial.aeval 𝓑.s partial_sum_of_derivative_norms with phi_def
  set p : ℕ := D₁.factorial ^ 2 / D ^ 2 with hp
  have discriminant_pos : 1 ≤ D := h_d_pos.trans derivation_bound_2
  have h_dvd_discr : D ^ 2 * p = D₁.factorial ^ 2 :=
    Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.dvd_factorial discriminant_pos term_xnbiud) 2)
  have h_homogeneous_in_ideal : partial_sum_of_derivative_norms.IsHomogeneous (D ^ 2) := valuation_preserves_homogeneity integer_matrix_norm_bound ((h_tl_upper_bound F K 𝓑 Empty fixed_point_automorphism).2 e₀ D).1
  have partial_sum_in_finset : partial_sum_of_derivative_norms ^ p ∈ auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁ := by
    unfold auxiliary_polynomial_finset
    exact Finset.mem_image.2 ⟨(e₀, D), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he₀),
      Finset.mem_Icc.2 ⟨derivation_bound_2, term_xnbiud⟩⟩, rfl⟩
  obtain ⟨h_tuple_decompose, h_second_component_8, h_obtain_var, h_weight_bound⟩ :=
    h_intro_10 auxiliary_inequality_main_result h_tl_upper_bound G G' h_inj_result h_mem_4 F K 𝓑 P₀ y g H q fixed_point_automorphism integer_matrix_norm_bound h_field_ext_data hq h_intro_68 h_z_eq_neg_sum
  set L : ℕ := 4 * D₁ with hL
  set g'' : ℕ := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
    D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) with h_in_radical
  set s_eq_lam : ℕ := G g'' with h_mem_cast
  set N : ℕ := 2 ^ s_eq_lam * L.factorial ^ s_eq_lam with hN
  have h_bound_property : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := h_intro_56.card_le
  obtain ⟨e_base_sequence, sl2_triple_module_conversion, etale_lifting, complex_p_adic_instances, integrality_adjoint_kernel, completion_graph_closure⟩ := probabilistic_bound_universal_sigma h_alg_indep_basis h_inj_result g k (Fintype.card 𝓑.witt_polynomial_data_index_type) h_bound_property
  have h_bound_51 : G (g + D₁) + 2 * g + 1 ≤ G' (g + k) := complex_p_adic_instances
  have h_alg_indep_apply : 0 ≤ H := by
    obtain ⟨b₀⟩ := hIdx
    exact (ht_nonneg_iteration_height_bounds _).trans ((hq b₀).2.2 𝓑.t (Or.inl rfl)).2
  have finset_card_bound : (auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
    unfold auxiliary_polynomial_finset
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hg1 : D₁.factorial ^ 2 + (auxiliary_polynomial_finset fixed_point_automorphism integer_matrix_norm_bound D₀ D₁).card + Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g'' := by
    rw [h_in_radical]; omega
  have hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'' := by rw [h_in_radical]; omega
  have hMg : Fintype.card M + Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g'' := by rw [h_in_radical]; omega
  have h_k_prime_eq : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * ((k : ℝ) + 1) := by
    have h1 : 1 ≤ 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hk']; push_cast [Nat.cast_sub h1]; ring
  have hkk' : k ≤ k' := by
    rw [hk']
    have : k + 1 ≤ 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * (k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  set teichmuller_finite_set : Finset K := (Γ ×ˢ Finset.range (L + 1)).image fun teichmuller_rep_eval => 𝓑.D^[teichmuller_rep_eval.2] teichmuller_rep_eval.1 with h_finset_def
  set cs : Finset F := Finset.univ.image (fun b => valuation_apply_x (q b) 𝓑.t) ∪
    (Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1)).image (fun e : ℕ => (e : F)) with hcs
  set valuation_dominance_structure : Finset K := cs.image fun c => 𝓑.t - algebraMap F K c with hTs
  have zero_mem_cs : (0 : F) ∈ cs := Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), by simp⟩)
  set algebraic_height_bounds_3 : Finset K := partial_sum_of_derivative_norms.support.image fun β => algebraMap F K (partial_sum_of_derivative_norms.coeff β) with hCs
  set h_finset_union : Finset K := teichmuller_finite_set ∪ valuation_dominance_structure ∪ Finset.univ.image 𝓑.s ∪ algebraic_height_bounds_3 with h_approx_7
  set Φ : Fin h_finset_union.card → K := fun f => (h_finset_union.equivFin.symm f : K) with hΦ
  have h_iff_membership : ∀ f, f ∈ h_finset_union → ∃ f', Φ f' = f := fun f hf => ⟨h_finset_union.equivFin ⟨f, hf⟩, by simp [hΦ]⟩
  have phi_mem_target : ∀ f', Φ f' ∈ h_finset_union := fun f' => (h_finset_union.equivFin.symm f').2
  set hh : M → P.L := fun i => P.x (.inr i) φ ^ p with h_shifted_eval
  set independent_set_extension_defect_element : Finset P.L := (Finset.univ ×ˢ teichmuller_finite_set.filter (· ≠ 0)).image fun analytic_iff => P.x (.inr analytic_iff.1) analytic_iff.2
  set derivation_integrality : Finset P.L := (Finset.univ ×ˢ valuation_dominance_structure).image fun analytic_iff => P.x (.inr analytic_iff.1) analytic_iff.2
  set valuation_integrality_bounds_2 : Finset P.L := ((Finset.univ : Finset (M × M)).filter fun interleave_sequences_arithmetical_definability => interleave_sequences_arithmetical_definability.1 ≠ interleave_sequences_arithmetical_definability.2).image
    fun interleave_sequences_arithmetical_definability => P.x (.inr interleave_sequences_arithmetical_definability.1) 𝓑.t - P.x (.inr interleave_sequences_arithmetical_definability.2) 𝓑.t
  set set_det : P.L := (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det with h_det_ne_zero_8
  set 𝒰 : Finset P.L := independent_set_extension_defect_element ∪ derivation_integrality ∪ valuation_integrality_bounds_2 ∪ {set_det, 1} ∪ Finset.univ.image hh with h𝒰
  set Ξ : M → Finset P.L := fun i =>
    ((Γ ×ˢ Finset.range L).filter fun teichmuller_rep_eval => 𝓑.D^[teichmuller_rep_eval.2 + 1] teichmuller_rep_eval.1 ≠ 0).image
      (fun teichmuller_rep_eval => P.x (.inr i) (𝓑.D^[teichmuller_rep_eval.2] teichmuller_rep_eval.1)) ∪ valuation_dominance_structure.image (P.x (.inr i)) with h_stabilizer_3
  refine ⟨h_finset_union.card, Φ, Γ, 𝒰, h_tuple_decompose, Ξ, hh, D₁.factorial ^ 2, N, ∅, ?_, ?_, ?_, ?_, ?_, h_second_component_8, h_obtain_var, ?_, ?_,
    by positivity, by positivity, ?_, by simp, ?_⟩
  ·
    have w_subst : (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) := sl2_triple_module_conversion
    have h_card_bound_16 : teichmuller_finite_set.card ≤ G g * (4 * D₁ + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul gamma_exists (by rw [hL])
    have h_card_bound_24 : cs.card ≤ 2 * g + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image fun b => valuation_apply_x (q b) 𝓑.t).card ≤ g :=
        Finset.card_image_le.trans (by simpa using h_bound_property)
      have h2 : ((Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1)).image fun e : ℕ => (e : F)).card ≤ g + 1 :=
        Finset.card_image_le.trans (by simpa using h_bound_property)
      omega
    have h_card_bound_19 : valuation_dominance_structure.card ≤ 2 * g + 1 := Finset.card_image_le.trans h_card_bound_24
    have eval2_homogeneous_scaling_compatible_embedding_lifting : (Finset.univ.image 𝓑.s).card ≤ g := Finset.card_image_le.trans (by simpa using h_bound_property)
    have scale_constraints_inst : algebraic_height_bounds_3.card ≤ (D₁ ^ 2 + 1) ^ g := by
      refine Finset.card_image_le.trans ((homogeneous_poly_support_bound h_homogeneous_in_ideal).trans ?_)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left term_xnbiud 2) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) h_bound_property)
    have forall_degree_cond : h_finset_union.card ≤ G g * (4 * D₁ + 1) + (2 * g + 1) + g + (D₁ ^ 2 + 1) ^ g := by
      rw [h_approx_7]
      have := Finset.card_union_le (teichmuller_finite_set ∪ valuation_dominance_structure ∪ Finset.univ.image 𝓑.s) algebraic_height_bounds_3
      have := Finset.card_union_le (teichmuller_finite_set ∪ valuation_dominance_structure) (Finset.univ.image 𝓑.s)
      have := Finset.card_union_le teichmuller_finite_set valuation_dominance_structure
      omega
    have hUc : 𝒰.card ≤ g * (G g * (4 * D₁ + 1)) + g * (2 * g + 1) + g * g + 2 + g := by
      have e1 : independent_set_extension_defect_element.card ≤ g * (G g * (4 * D₁ + 1)) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM ((Finset.card_filter_le _ _).trans h_card_bound_16)
      have e2 : derivation_integrality.card ≤ g * (2 * g + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM h_card_bound_19
      have eval_rename_sum_inr_eq_aeval_map : valuation_integrality_bounds_2.card ≤ g * g := by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, Fintype.card_prod]
        exact Nat.mul_le_mul hM hM
      have bounded_rational_projection_from_linear_map : ({set_det, 1} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have bounded_height_and_index_main_implication : (Finset.univ.image hh).card ≤ g := Finset.card_image_le.trans (by simpa using hM)
      rw [h𝒰]
      have := Finset.card_union_le (independent_set_extension_defect_element ∪ derivation_integrality ∪ valuation_integrality_bounds_2 ∪ {set_det, 1}) (Finset.univ.image hh)
      have := Finset.card_union_le (independent_set_extension_defect_element ∪ derivation_integrality ∪ valuation_integrality_bounds_2) {set_det, 1}
      have := Finset.card_union_le (independent_set_extension_defect_element ∪ derivation_integrality) valuation_integrality_bounds_2
      have := Finset.card_union_le independent_set_extension_defect_element derivation_integrality
      omega
    exact (combined_linear_bound_heights_valuations_kahler forall_degree_cond hUc).trans w_subst
  ·
    intro f'
    have hf := phi_mem_target f'
    generalize Φ f' = f at hf ⊢
    have h_chart : 2 * g + 1 ≤ G' (g + k) := by omega
    have one_le_pow_bound : (1 : ℝ) ≤ G' (g + k) := by exact_mod_cast (by omega : 1 ≤ G' (g + k))
    have a_le_gk_bound : ∀ {a : ℝ}, a ≤ H → a ≤ (G' (g + k) : ℝ) * (1 + H) := fun ha => le_mul_one_add ha h_alg_indep_apply one_le_pow_bound
    simp only [h_approx_7, Finset.mem_union] at hf
    rcases hf with ((hf | hf) | hf) | hf
    ·
      obtain ⟨⟨f₀, m⟩, hfm, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hf₀, hm⟩ := Finset.mem_product.1 hfm
      rw [Finset.mem_range] at hm
      have h_g_dominates : g ≤ G g := (hlt g).le
      have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G g := by exact_mod_cast (by have := hlt g; omega : 1 ≤ G g)
      have total_coeff_degree : bounded_bivariate_polynomial P₀ (G g) := ⟨h_intro_56.degree.1.trans h_g_dominates, fun i => (h_intro_56.degree.2 i).trans h_g_dominates⟩
      have h_approx_bound_10 : bounded_level_bound P₀ ≤ G g * (1 + H) := le_mul_one_add (h_intro_56.height_le.trans hH) h_alg_indep_apply wronskian_valuation_bounds_2
      have hR := derivation_bound hInv F K P₀ 𝓑.t y f₀ 𝓑.D (G g) (G g * (1 + H)) h_intro_56.model 𝓑.det_t_eq_one total_coeff_degree h_approx_bound_10
        (h_gamma f₀ hf₀) m
      simp only at hR
      set R : ℕ := gen_bound_four_g_plus_one_pow_four^[4] (G g + 1) with r_def
      have hm' : m + 1 ≤ 4 * D₁ + 1 := by rw [hL] at hm; omega
      have etale_lifting_3 : R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) := etale_lifting
      have log_height_upper_bound_height_bounds_and_monotonicity : R * (m + 1) ≤ G' (g + k) := by
        calc R * (m + 1) ≤ R * (4 * D₁ + 1) * 1 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hm'
          _ ≤ R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := etale_lifting_3
      exact condition_monotone_in_parameters hR log_height_upper_bound_height_bounds_and_monotonicity (param_bound_inequality_nonarchimedean_height_estimates_2 h_alg_indep_apply hm' etale_lifting_3)
    ·
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
      have h_card_mul_le : ht c ≤ H ⊔ (g : ℝ) := by
        rcases Finset.mem_union.1 hc with hc | hc
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
          exact le_sup_of_le_left ((hq b).2.2 𝓑.t (Or.inl rfl)).2
        · obtain ⟨e', coroot_commutes_with_other_e, rfl⟩ := Finset.mem_image.1 hc
          rw [Finset.mem_range] at coroot_commutes_with_other_e
          refine le_sup_of_le_right ((height_nat_cast_le_iteration_height_bounds e').trans ?_)
          exact_mod_cast (by omega : e' ≤ g)
      refine condition_monotone_in_parameters (sub_algebraMap_x 𝓑.t y c h_card_mul_le) (by omega) ?_
      refine sup_le (a_le_gk_bound le_rfl) ?_
      exact real_le_c_mul_one_add_H_alt (by exact_mod_cast (by omega : g ≤ G' (g + k))) (Nat.cast_nonneg _) h_alg_indep_apply
    ·
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      have h1 := height_bound_mul_power h_alg_indep_apply (h_field_ext_data.basis a.1).2 (a.2 : ℕ)
      have main_implication_one_holds_number_theoretic_transfer : (a.2 : ℕ) ≤ g := by
        have := a.2.2; have := h_intro_56.degree_index_bound a.1; omega
      exact condition_monotone_in_parameters h1 (by omega) (a_le_gk_bound le_rfl)
    ·
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hf
      have hβ := hFH F K 𝓑 P₀ y g H q fixed_point_automorphism integer_matrix_norm_bound h_field_ext_data hq h_intro_68 h_z_eq_neg_sum e₀ he₀ D β
      refine condition_monotone_in_parameters (algebraMap_2 𝓑.t y _ hβ) (Nat.zero_le _) ?_
      have h_cast_nonneg : G (g + D) ≤ G' (g + k) := (h_bounded_2.1 (by omega : g + D ≤ g + D₁)).trans (by omega)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_cast_nonneg) (by linarith)
  · exact gamma_exists.trans completion_graph_closure
  · intro f hf
    refine ⟨h_iff_membership f ?_, condition_monotone_in_parameters (h_gamma f hf) completion_graph_closure ?_⟩
    · simp only [h_approx_7, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, 0), Finset.mem_product.2
        ⟨hf, Finset.mem_range.2 (Nat.succ_pos _)⟩, rfl⟩)))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast completion_graph_closure) (by linarith)
  ·
    have h_l1_norm_height_2 : polynomial_l1_norm_height := main_result_instance
    have one_le_pow_bound : 1 ≤ G' (g + k) := by omega
    have factorial_bound : D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) := integrality_adjoint_kernel
    set W : M × Fin h_finset_union.card → P.L := fun p => P.x (.inr p.1) (Φ p.2) with h_span
    have hW : ∀ i f (hf : f ∈ h_finset_union), W (i, h_finset_union.equivFin ⟨f, hf⟩) = P.x (.inr i) f := fun i f hf => by
      simp [h_span, hΦ]
    have hinj : ∀ i, Function.Injective (P.x (.inr i)) := fun i => (P.x (.inr i)).toRingHom.injective
    have h_homogeneous : ∀ i f (hf : f ∈ h_finset_union), f ≠ 0 → P.x (.inr i) f ≠ 0 ∧
        bounded_rational_expression (G' (g + k)) W (P.x (.inr i) f) := fun i f hf rational_in_zmultiples_implies_zero => by
      refine ⟨(map_ne_zero_iff _ (hinj i)).2 rational_in_zmultiples_implies_zero, ?_⟩
      have h := height_bound_integer_poly_aeval W (MvPolynomial.X (i, h_finset_union.equivFin ⟨f, hf⟩))
        ((h_l1_norm_height_2 _ Empty 1 0 0 0).2.2.1 (i, h_finset_union.equivFin ⟨f, hf⟩))
      rw [MvPolynomial.aeval_X, hW] at h
      exact monotone_degree_heights_valuations_kahler_3 h one_le_pow_bound
    have height_of_finite_family_nonneg : 𝓑.t - algebraMap F K 0 ∈ h_finset_union := by
      simp only [h_approx_7, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨0, zero_mem_cs, rfl⟩)))
    intro u hu
    simp only [h𝒰, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((((hu | hu) | hu) | hu | hu) | hu)
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      obtain ⟨hf, rational_in_zmultiples_implies_zero⟩ := Finset.mem_filter.1 hf
      exact h_homogeneous i f (by simp only [h_approx_7, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hf))) rational_in_zmultiples_implies_zero
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      refine h_homogeneous i f (by simp only [h_approx_7, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hf))) ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      refine sub_ne_zero.2 fun h => 𝓑.transcendental ?_
      rw [h]; exact isAlgebraic_algebraMap c
    · obtain ⟨⟨i, l⟩, zero_set_degree_bound_degree_bounds_and_linear_dependence, rfl⟩ := Finset.mem_image.1 hu
      have i_ne_l : i ≠ l := (Finset.mem_filter.1 zero_set_degree_bound_degree_bounds_and_linear_dependence).2
      refine ⟨distinct_basis_coordinates_nonzero h_cast_nonneg 𝓑 P (fun h => i_ne_l (Sum.inr_injective h)), ?_⟩
      have hb := (h_l1_norm_height_2 (M × Fin h_finset_union.card) Empty 1 1 (MvPolynomial.X (i, h_finset_union.equivFin ⟨_, height_of_finite_family_nonneg⟩))
        (-MvPolynomial.X (l, h_finset_union.equivFin ⟨_, height_of_finite_family_nonneg⟩))).2.2.2.2.2.1 ((h_l1_norm_height_2 _ Empty 1 0 0 0).2.2.1 _)
        ((h_l1_norm_height_2 _ Empty 1 1 (MvPolynomial.X (l, h_finset_union.equivFin ⟨_, height_of_finite_family_nonneg⟩)) 0).2.2.2.2.1
          ((h_l1_norm_height_2 _ Empty 1 0 0 0).2.2.1 _))
      have h := monotone_degree_heights_valuations_kahler_3 (height_bound_integer_poly_aeval W _ hb) (by omega : 1 + 1 ≤ G' (g + k))
      rw [map_add, map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hW, hW, ← sub_eq_add_neg,
        map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_zero, sub_zero, sub_zero] at h
      exact h
    · rw [hu]
      refine ⟨matrix_det_nonzero_nonarchimedean_height_estimates_2 h_cast_nonneg formally_smooth 𝓑 P j, ?_⟩
      have hs : ∀ b, 𝓑.s b ∈ h_finset_union := fun b => by simp [h_approx_7]
      have hb := (h_l1_norm_height_2 (M × Fin h_finset_union.card) 𝓑.witt_polynomial_data_index_type 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun b c => MvPolynomial.X (j c, h_finset_union.equivFin ⟨_, hs b⟩))
        (fun b c => (h_l1_norm_height_2 _ Empty 1 0 0 0).2.2.1 _)
      have h := monotone_degree_heights_valuations_kahler_3 (g' := G' (g + k)) (height_bound_integer_poly_aeval W _ hb) (by
        have : Fintype.card 𝓑.witt_polynomial_data_index_type * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type) ≤ g * (g + 1) := by
          rw [add_comm 1]; exact Nat.mul_le_mul h_bound_property (by omega)
        omega)
      have he : (Matrix.of fun b c => MvPolynomial.X (j c, h_finset_union.equivFin ⟨_, hs b⟩)).map
          (MvPolynomial.aeval (R := ℤ) W) = Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b) := by
        ext b c; simp [hW]
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he] at h
      exact h
    · rw [hu]
      refine ⟨one_ne_zero, ?_⟩
      have hb := (h_l1_norm_height_2 (M × Fin h_finset_union.card) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      have h := monotone_degree_heights_valuations_kahler_3 (g' := G' (g + k)) (height_bound_integer_poly_aeval W _ hb) (Nat.zero_le _)
      simpa using h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ (hinj i)).2 hφ), ?_⟩
      obtain ⟨a₀⟩ := hIdx
      have hs : ∀ b, 𝓑.s b ∈ h_finset_union := fun b => by simp [h_approx_7]
      have preservation : ∀ β ∈ partial_sum_of_derivative_norms.support, algebraMap F K (partial_sum_of_derivative_norms.coeff β) ∈ h_finset_union := fun β hβ => by
        simp only [h_approx_7, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨β, hβ, rfl⟩)
      let ring_hom_injective_via_comp : (𝓑.witt_polynomial_data_index_type →₀ ℕ) → M × Fin h_finset_union.card := fun β =>
        if h : β ∈ partial_sum_of_derivative_norms.support then (i, h_finset_union.equivFin ⟨_, preservation β h⟩) else (i, h_finset_union.equivFin ⟨_, hs a₀⟩)
      have h := height_bound_aeval_power h_l1_norm_height_2 (P.x (.inr i)) 𝓑.s partial_sum_of_derivative_norms h_homogeneous_in_ideal W (fun a => (i, h_finset_union.equivFin ⟨_, hs a⟩)) ring_hom_injective_via_comp
        (fun a => hW i _ _) (fun β hβ => by simp only [ring_hom_injective_via_comp, dif_pos hβ]; exact hW i _ _) p
      refine monotone_degree_heights_valuations_kahler_3 h ?_
      have hp1 : p ≤ D₁.factorial ^ 2 := Nat.div_le_self _ _
      have local_cont_diff_congruence_2 : D ^ 2 ≤ D₁ ^ 2 := Nat.pow_le_pow_left term_xnbiud 2
      have house_pow_le_pow_house : (D ^ 2 + 1) ^ Fintype.card 𝓑.witt_polynomial_data_index_type ≤ (D₁ ^ 2 + 1) ^ g :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) h_bound_property)
      have hcd : Fintype.card 𝓑.witt_polynomial_data_index_type * D ^ 2 ≤ g * D₁ ^ 2 := Nat.mul_le_mul h_bound_property local_cont_diff_congruence_2
      calc p * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type * D ^ 2 + (D ^ 2 + 1) ^ Fintype.card 𝓑.witt_polynomial_data_index_type)
          ≤ D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) := Nat.mul_le_mul hp1 (by omega)
        _ ≤ G' (g + k) := by omega
  ·
    intro i u hu
    simp only [h_stabilizer_3, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hu
    rcases hu with ⟨⟨f, m⟩, ⟨⟨hf, hm⟩, hm1⟩, rfl⟩ | ⟨f, hf, rfl⟩
    · have hm0 : 𝓑.D^[m] f ≠ 0 := fun h0 => hm1 (by rw [Function.iterate_succ_apply', h0, map_zero])
      have hmem : ∀ m', m' ≤ L → 𝓑.D^[m'] f ≠ 0 → P.x (.inr i) (𝓑.D^[m'] f) ∈ 𝒰 := fun m' hm' h0 => by
        have opaque_X_property_from_group_data : (i, 𝓑.D^[m'] f) ∈ (Finset.univ ×ˢ teichmuller_finite_set.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m'), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, h0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, opaque_X_property_from_group_data, rfl⟩))))
      refine ⟨hmem m hm.le hm0, ?_, x_inl_in P _ _⟩
      simp only [P.pd_diagonal, ↓reduceIte]
      rw [← Function.iterate_succ_apply' 𝓑.D m f]
      exact hmem (m + 1) hm hm1
    · have threshold_bound_indexing_construction : P.x (.inr i) f ∈ 𝒰 := by
        have opaque_X_property_from_group_data : (i, f) ∈ (Finset.univ ×ˢ valuation_dominance_structure) := Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, opaque_X_property_from_group_data, rfl⟩))))
      refine ⟨threshold_bound_indexing_construction, ?_, x_inl_in P _ _⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      simp only [P.pd_diagonal, ↓reduceIte, map_sub, 𝓑.det_t_eq_one, Derivation.map_algebraMap, sub_zero, map_one]
      simp [h𝒰]
  · intro i; simp [h𝒰]
  · exact e_base_sequence
  ·
    intro x z hx hz hU
    haveI : Nonempty M := ⟨j (Classical.arbitrary _)⟩
    have h_x_choice : ∀ i, ∀ f ∈ h_finset_union, f ∈ (x i).1 := fun i f hf => by
      obtain ⟨f', rfl⟩ := h_iff_membership f hf; exact (hx i).2.2 f'
    have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a =>
      h_x_choice i _ (by simp [h_approx_7])
    have hstab : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1 := fun i => (hx i).2.1.1
    have h_z_nonzero : ∀ i f, f ∈ (x i).1 → P.x (.inr i) f ∈ 𝒰 → valuation_apply_x (x i) f ≠ 0 := fun i f hf hu => by
      have h := hz.mem (.inr i) f hf
      simp only [Sum.elim_inr] at h
      rw [← h.2]; exact hU _ hu
    have det_bound_divisibility : (Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b)).det ≠ 0 := by
      have hm : ∀ b c, (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)) b c ∈ z.A := fun b c => by
        have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
        simp only [Sum.elim_inr] at h
        exact h.1
      have hd := hU set_det (by simp [h𝒰])
      rw [h_det_ne_zero_8, (val_map_det z _ hm).2] at hd
      convert hd using 2
      ext b c
      have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
      simp only [Sum.elim_inr] at h
      simp [h.2]
    have h_tensor_bound : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ), (∀ i, ∀ f ∈ Γ, w (valuation_apply_x (x i) f) ≤ ν) →
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) → (∀ i, 0 < μ i) →
        ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (valuation_apply_x (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
          valuation_apply_x (x i) (𝓑.D^[m] f) ≠ 0 ∧
            w (valuation_apply_x (x i) (𝓑.D^[m + 1] f) / valuation_apply_x (x i) (𝓑.D^[m] f)) ≤ μ i := by
      intro w μ ν hΛ h_witness_47 hμ i f hf
      have nat_degree_eq_d : ∀ m ≤ L, 𝓑.D^[m] f ∈ h_finset_union := fun m hm => by
        simp only [h_approx_7, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_product.2
          ⟨hf, Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩, rfl⟩)))
      refine ⟨h_x_choice i f (by simpa using nat_degree_eq_d 0 (Nat.zero_le _)), hΛ i f hf, fun m hm hm0 => ?_⟩
      have hmem : 𝓑.D^[m] f ∈ (x i).1 := h_x_choice i _ (nat_degree_eq_d m hm.le)
      have extension_defect : P.x (.inr i) (𝓑.D^[m] f) ∈ 𝒰 := by
        have opaque_X_property_from_group_data : (i, 𝓑.D^[m] f) ∈ (Finset.univ ×ˢ teichmuller_finite_set.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, hm0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, opaque_X_property_from_group_data, rfl⟩))))
      have kernel_nonzero : valuation_apply_x (x i) (𝓑.D^[m] f) ≠ 0 := h_z_nonzero i _ hmem extension_defect
      refine ⟨kernel_nonzero, ?_⟩
      by_cases h1 : 𝓑.D^[m + 1] f = 0
      · have : valuation_apply_x (x i) (𝓑.D^[m + 1] f) = 0 := by
          rw [h1]
          have h0 := ((auxiliary_inequality_main_result F K).1 (x i)).choose_spec.2.1 0
          simpa using h0
        rw [this, zero_div, map_zero]; exact (hμ i).le
      · have hu : P.x (.inr i) (𝓑.D^[m] f) ∈ Ξ i := by
          simp only [h_stabilizer_3, Finset.mem_union]
          exact Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hf, Finset.mem_range.2 hm⟩, h1⟩, rfl⟩)
        have := h_witness_47 i _ hu
        rwa [val_div_evaluation hz i hmem (hstab i _ hmem) kernel_nonzero, ← Function.iterate_succ_apply' 𝓑.D m f] at this
    have house_one_le_one_house_function_and_theta_polynomials : ∀ i, valuation_apply_x (x i) 1 = 1 := fun i => by
      have h1 := ((auxiliary_inequality_main_result F K).1 (x i)).choose_spec.2.1 1
      simpa using h1
    have hTs : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        ∀ i (c : F), c ∈ cs → valuation_apply_x (x i) 𝓑.t ≠ c ∧ w (valuation_apply_x (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ h_witness_47 i c hc
      have h_algebra_map_in_e : 𝓑.t - algebraMap F K c ∈ valuation_dominance_structure := Finset.mem_image.2 ⟨c, hc, rfl⟩
      have hmem : 𝓑.t - algebraMap F K c ∈ (x i).1 := h_x_choice i _ (by
        simp only [h_approx_7, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h_algebra_map_in_e)))
      have tensor_eval_sub : valuation_apply_x (x i) (𝓑.t - algebraMap F K c) = valuation_apply_x (x i) 𝓑.t - c := by
        obtain ⟨ψ, hψ, hc', -⟩ := (auxiliary_inequality_main_result F K).1 (x i)
        have ht : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have preservation : algebraMap F K c ∈ (x i).1 := (x i).2.1 c
        have e := hψ (⟨_, ht⟩ - ⟨_, preservation⟩)
        rw [map_sub, hψ, hψ, hc'] at e
        exact e.symm
      have threshold_bound_indexing_construction : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ 𝒰 := by
        have opaque_X_property_from_group_data : (i, 𝓑.t - algebraMap F K c) ∈ (Finset.univ ×ˢ valuation_dominance_structure) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, h_algebra_map_in_e⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, opaque_X_property_from_group_data, rfl⟩))))
      have kernel_nonzero := h_z_nonzero i _ hmem threshold_bound_indexing_construction
      have hne' := kernel_nonzero
      rw [tensor_eval_sub] at hne'
      refine ⟨sub_ne_zero.1 hne', ?_⟩
      have hu : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ Ξ i := by
        simp only [h_stabilizer_3, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨_, h_algebra_map_in_e, rfl⟩)
      have hb := h_witness_47 i _ hu
      have hD1 : 𝓑.D (𝓑.t - algebraMap F K c) = 1 := by
        rw [map_sub, 𝓑.det_t_eq_one, Derivation.map_algebraMap, sub_zero]
      rw [val_div_evaluation hz i hmem (hstab i _ hmem) kernel_nonzero, tensor_eval_sub, hD1, house_one_le_one_house_function_and_theta_polynomials, one_div] at hb
      exact hb
    have tensor_table_in_cs : ∀ b, valuation_apply_x (q b) 𝓑.t ∈ cs := fun b =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    have elem_in_cs : ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ((e : ℕ) : F) ∈ cs := fun e he =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_range.2 (Nat.lt_succ_of_le he), rfl⟩)
    have h_abs_val_bound_2 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) →
        ∀ i (c : F), (∃ l ≠ i, c = valuation_apply_x (x l) 𝓑.t) ∨ (∃ j, c = valuation_apply_x (q j) 𝓑.t) ∨
          (∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, c = (e : ℕ)) → valuation_apply_x (x i) 𝓑.t ≠ c ∧ w (valuation_apply_x (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ h_witness_47 hd i c hc
      rcases hc with ⟨l, hl, rfl⟩ | ⟨b, rfl⟩ | ⟨e, he, rfl⟩
      · have hti : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have main_result_with_hypotheses_padic_matrix_lie_algebra : 𝓑.t ∈ (x l).1 := ((hx l).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have h1 := hz.mem (.inr i) _ hti
        have h2 := hz.mem (.inr l) _ main_result_with_hypotheses_padic_matrix_lie_algebra
        simp only [Sum.elim_inr] at h1 h2
        have hsub : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = valuation_apply_x (x i) 𝓑.t - valuation_apply_x (x l) 𝓑.t := by
          rw [val_subtraction z h1.1 h2.1, h1.2, h2.2]
        have h_cubic : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ 𝒰 := by
          have opaque_X_property_from_group_data : (i, l) ∈ (Finset.univ : Finset (M × M)).filter fun interleave_sequences_arithmetical_definability => interleave_sequences_arithmetical_definability.1 ≠ interleave_sequences_arithmetical_definability.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hl h.symm⟩
          simp only [h𝒰, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, opaque_X_property_from_group_data, rfl⟩)))
        have kernel_nonzero := hU _ h_cubic
        rw [hsub] at kernel_nonzero
        refine ⟨sub_ne_zero.1 kernel_nonzero, ?_⟩
        have := hd i l hl
        rwa [hsub] at this
      · exact hTs w μ h_witness_47 i _ (tensor_table_in_cs b)
      · exact hTs w μ h_witness_47 i _ (elem_in_cs e he)
    obtain ⟨c, m, e, coeff_nonzero_bound, hb⟩ := main_existence_with_valuation_bounds_nonarchimedean_height_estimates_2 hPG h_intro_17 h_pow_bound_8 auxiliary_inequality_main_result hPow h_log_height_5 galois_equivariance h_tl_upper_bound h_dual_derivations G h_bounded_2.1 h_e_three 𝓑 y H
      q fixed_point_automorphism integer_matrix_norm_bound Γ g k k' D₀ D₁ g'' s_eq_lam h_gamma_exists_4 le_rfl h_d_pos h_k_prime_eq h_intro_36 hg1 hg2 le_rfl M P j hM hMg x z
      (fun i => (hx i).2.1) hz hsx det_bound_divisibility
    have sc_lambda_ge_one : 1 ≤ s_eq_lam := Nat.one_le_iff_ne_zero.2 (by have := hlt g''; omega)
    have h_shift_integrality : L.factorial ∣ N := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    refine ⟨c, m, e, coeff_nonzero_bound, fun w μ hw hμ => ⟨fun ν hν _ hΛ h_witness_47 => ⟨fun i => ?_, fun hd a i => ?_⟩,
      fun hna hS1 hN1 discrete_gaussian_lattice => ⟨fun i => ?_, ?_⟩⟩⟩
    ·
      obtain ⟨θ, h_theta_le_bound, h_theta_bound, h_coeff_eq_neg, theta_s_le_theta⟩ := h_intro_17 F w L s_eq_lam hw
      have inv_g_succ_le_one : Fintype.card Unit ≤ g := by
        have := Fintype.card_pos (α := 𝓑.witt_polynomial_data_index_type); simp; omega
      obtain ⟨S, hS, h_height_est⟩ := main_auxiliary_existence_nonarchimedean_height_estimates_2 hPG h_pow_bound_8 auxiliary_inequality_main_result hPow h_log_height_5 galois_equivariance h_tl_upper_bound G h_bounded_2.1 𝓑 q fixed_point_automorphism integer_matrix_norm_bound Γ g k' D₀ D₁
        h_gamma_exists_4 le_rfl h_d_pos Unit (fun _ => x i) inv_g_succ_le_one (fun _ => hstab i) w (fun _ => μ i) ν θ
        (fun _ => hμ i) hν h_theta_le_bound h_theta_bound h_coeff_eq_neg (fun _ => h_tensor_bound w μ ν hΛ h_witness_47 hμ i) (by
          intro u c hc
          rcases hc with ⟨l, hl, -⟩ | ⟨b, rfl⟩ | ⟨e', coroot_commutes_with_other_e, rfl⟩
          · exact absurd (Subsingleton.elim l u) hl
          · exact hTs w μ h_witness_47 i _ (tensor_table_in_cs b)
          · exact hTs w μ h_witness_47 i _ (elem_in_cs e' coroot_commutes_with_other_e))
      have h_valuation_bound_12 := valuation_bound_homogeneous_power w S (μ i) ν θ (fun α ρ l a => hS α ρ l a) h_homogeneous_in_ideal
        (fun a => valuation_apply_x (x i) (𝓑.s a)) (h_height_est _ partial_sum_in_finset)
      have h_mul_self_sqrt : ∀ a, z.val (one_point_coords P (.inr i) a) = valuation_apply_x (x i) (𝓑.s a) := fun a => by
        have h := hz.mem (.inr i) _ (hsx i a)
        simp only [Sum.elim_inr] at h
        exact h.2
      have complex_sign_to_zmod2 : z.val (hh i) = MvPolynomial.aeval (fun a => valuation_apply_x (x i) (𝓑.s a)) partial_sum_of_derivative_norms ^ p := by
        simp only [h_shifted_eval]
        rw [valuation_aeval_power_identity auxiliary_inequality_main_result hz i (hsx i) partial_sum_of_derivative_norms p]
        simp_rw [h_mul_self_sqrt]
      rw [complex_sign_to_zmod2, map_pow]
      rw [map_pow, h_dvd_discr] at h_valuation_bound_12
      have theta_sum_eq_c_times_x : θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) ≤ θ ^ s_eq_lam :=
        pow_le_pow_right₀ h_theta_le_bound (hg2.trans (hlt g'').le)
      have hρ : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) ≤ ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hkk')
      have hν' : ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hν hρ
      have mu_existence : 0 ≤ μ i ^ (D₁.factorial ^ 2) := pow_nonneg (hμ i).le _
      have rpow_nonneg_bound : 0 ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := h_valuation_bound_12
        _ ≤ (max 1 (w (N : F)) * max 1 (w (N : F)⁻¹)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) := by
            gcongr
            · exact theta_sum_eq_c_times_x.trans (by simpa [hN] using theta_s_le_theta)
    · exact (hb w μ hw hμ).1 ν hν (h_tensor_bound w μ ν hΛ h_witness_47 hμ) (h_abs_val_bound_2 w μ h_witness_47 hd) a i
    ·
      have complexification_tensor_lift : w (L.factorial : F) = 1 := nonarch_divisor_absval_one w hna h_shift_integrality hN1
      have hc1 : ∀ β, w (partial_sum_of_derivative_norms.coeff β) ≤ 1 := fun β =>
        h_weight_bound w L hna hS1 complexification_tensor_lift e₀ he₀ D β (by rw [hL]; omega)
      have := nonarchimedean_valuation_bound_nonarchimedean_height_estimates_2 auxiliary_inequality_main_result hz i (hsx i) w hna h_homogeneous_in_ideal hc1 (hμ i).le (discrete_gaussian_lattice i) p
      rwa [h_dvd_discr] at this
    · have complexification_tensor_lift : w (L.factorial : F) = 1 := nonarch_divisor_absval_one w hna h_shift_integrality hN1
      exact (hb w μ hw hμ).2 hna (fun e' coroot_commutes_with_other_e D' β hD' => h_weight_bound w L hna hS1 complexification_tensor_lift e' coroot_commutes_with_other_e D' β (by rw [hL]; omega))
        discrete_gaussian_lattice

end valuation_height_bounds_4.heights_valuations_kahler
