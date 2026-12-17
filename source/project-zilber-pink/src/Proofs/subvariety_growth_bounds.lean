import Proofs.subvariety_filtration
import Proofs.cross_ratio_derivation
import Proofs.ackermann_approximation_bounds

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial group_action_lie_algebra
variable {g M : ℕ}

theorem main_growth_bound_subvariety_transcendence_framework (f : symplectic_structure) {𝒯} {𝔉 : triplet_structure g → Prop} {c : ℝ} {b δ ω : ℕ} {C : ℕ → ℕ → ℕ} (hl : filtration_pair g M 𝒯) (hG : galois_conjugation_condition g M)
    (hA : lie_algebra_analytic_bound g M) (hb : 16 ≤ b) (hM : M ≤ b) (hm : M ^ (2 * g) ≤ b) (h_main_bound_2 : ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, 𝔉 (multiplicative_action_instance γ.1 τ))
    (h_hermite_cond : ∀ τ, 𝔉 τ → hermite_reduction_conditions c τ) (hS : lie_lattice_approximation_property g c b) (hX : subalgebra_existence_property g M b) (hC : dense_point_existence g M 𝔉 C)
    (hω : (iterated_power_tower_bounded_height_finiteness 3 b * (C (δ + 1) (16 * b * 1) + 1)) ^ 8 ≤ ω) : bounded_subvariety_property has_rational_scaling g M δ ω := by
  intro V hV
  have infimum_related_value := f.exists_reduction g M 𝒯 hl
  have exists_integer_valued_element_sharing_kernel := f.linearization_hypotheses g M 𝒯 hl hG
  have h_k_g_snd : definable_set_via_polynomials (symm_implies g) (rational_theta_series M) (⊥ : Subfield ℂ) δ V := hV.imp fun 𝒢 h => ⟨fun P hP => ⟨(h.1 P hP).1, fun m => by
    obtain ⟨q, hq⟩ := (h.1 P hP).2 m
    exact hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) q⟩, h.2⟩
  have hK : transcendence_degree.has_transcendence_degree_transcendence_degree 1 ⊥ := ⟨0, Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0, ⊥, inferInstance,
    IntermediateField.finrank_bot.le, (bot_le : (⊥ : Subfield ℂ) ≤ IntermediateField.toSubfield ⊥)⟩
  have omega1_relation := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : epsilon_M M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast omega1_relation.ne'
    rw [epsilon_M, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ symm_implies g, F.bounded_field_degree ⊥ d (rational_theta_series M p) → ∃ N ≤ b * d ^ b, def_is_adelic_cover M (neighborhood_set_construction M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.spec_condition_b_2 g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (separating_model_data g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound, h_inv_pow6_lower⟩ := power_inequality_bounds_2.flatten_syntax_tree hb hM hm
  have corollary_Q : 0 < b := by omega
  obtain ⟨d₀, n₀, a1, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := power_inequality_bounds_2.theta_ratio_finset (C := (lift_matrix_invariance g M).index * C (δ + 1) (2 * (8 * 1 * b)) * b)
    (c := C (δ + 1) (16 * b * 1) + 1) corollary_Q one_pos one_pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * 1 * b) = 16 * b * 1 by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((nR_le_nb f.diff_order_2 f.gram_det_bounds hl).trans u1) double_submodule_via_product) (Nat.le_succ _)) triple_product_of_t_minus_one_is_zero u4 h_snd_bound
  have hO := counting_density_bound (δ := δ + 1) (n := 8 * 1 * b) f hl hA h_main_bound_2 h_hermite_cond hS corollary_Q (by positivity) hC
  have fiber_count_indexed := transcendence_degree.cardinality_bound_finite_family_K f infimum_related_value exists_integer_valued_element_sharing_kernel hz hζ hK h_k_g_snd corollary_Q hX' hO a3 a1 a_le_t_minus_invR_times_J_with_Q
  rw [hcard] at fiber_count_indexed
  rw [pow_one, pow_one, mul_one (_ * _ ^ 5)] at ackermann_bound_by_A
  have iterate_ack_four_le_ack_six := (ackermann_bound_by_A.trans (power_inequality_bounds_2.power_inequality_u16c5 h_inv_pow6_lower (Nat.succ_pos _))).trans hω
  have hfin : {W | good_pair_relation M V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := fiber_count_indexed s fun W hW => h1 hW
    omega
  refine ⟨hfin, ?_, fun W hW j => ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact ((fiber_count_indexed _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans iterate_ack_four_le_ack_six
  · obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := (transcendence_degree.auxiliary_polynomial_and_height_bound f infimum_related_value exists_integer_valued_element_sharing_kernel hz hζ hK h_k_g_snd corollary_Q hX' hO a3 hW rfl).1 j
    rw [hcard] at p2
    exact ⟨_, P, Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (fiber_count_indexed {W} fun W' h => Finset.mem_singleton.1 h ▸ hW)).trans iterate_ack_four_le_ack_six),
      p1, ⟨p2.1, fun _ => trivial⟩, two_pow_le_ack_three⟩

theorem square_growth_bound (f : symplectic_structure) {C : ℕ → ℕ} (hl : OpSubgroupStructure g M) (h : ∀ δ, bounded_subvariety_property Set.univ g M δ (C δ)) : bounded_finiteness_of_irreducible_components g M fun δ => C δ ^ 2 := by
  intro Γ hΓ V hV δ h_k_g_snd
  classical
  obtain ⟨hl, hG⟩ := hl
  obtain ⟨hfin, hn, hd⟩ := h δ V h_k_g_snd
  have infimum_related_value := f.exists_reduction g M _ hl
  obtain ⟨-, -, hidx, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, hinv, -, -⟩ := f.diff_order_2 g M _ hl
  have hq := fun W' => orbit_closure_filter.orbit_quotient_minimal_set_correspondence (a := fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) (W' := W') (f.analytic_class_char_2 g M _ hl Γ hΓ) f.height_bound_implies_2
    (f.dimension_equals_height _ _ _ _ _ infimum_related_value).1
    (fun τ hτ => ⟨group_action_identity_group_action_lie_algebra_3 f.gram_det_bounds τ, fun γ _ => ⟨group_action_preserves_subset f.gram_det_bounds γ hτ, fun δ _ => group_action_mul_compat_group_action_lie_algebra f.gram_det_bounds δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_index_orbit_finiteness f.gram_det_bounds hidx hinv Γ hW, fun γ _ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation γ W hW⟩)
    (fun S hS γ _ => (f.spec_condition_b_2 g M _ hl).2.1 S hS γ) (orbit_equiv_characterization f.gram_det_bounds hl hΓ)
    (f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ infimum_related_value (f.linearization_hypotheses g M _ hl hG)).1 hV
  have hsub : {W | is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W} ⊆ jet_universe_contains_special_set Γ '' {W | good_pair_relation M V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans
    hn).trans (Nat.le_self_pow two_ne_zero _), fun W' hW' j => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Set (triplet_structure g)), ∀ W, W ∈ s ↔ good_pair_relation M V W ∧ good_dim M W = dim (eval_family_on_support Γ) W' :=
    ⟨hfin.toFinset.filter fun W => good_dim M W = dim (eval_family_on_support Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ s, sparse_generator_exists Set.univ M (dim (eval_family_on_support Γ) W') (C δ) W := fun W hW => ((hs W).1 hW).2 ▸ hd W ((hs W).1 hW).1
  choose! e P p0 p1 p2 two_pow_le_ack_three using fun W hW => hd' W hW j
  choose! k matrix_right_inverse matrix_left_inverse using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ s, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k matrix_left_inverse⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (matrix_right_inverse W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hs W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (two_pow_le_ack_three W ((hs W).2 ⟨h1, h3⟩) τ h2)

theorem main_conclusion_subvariety_transcendence_framework (f : symplectic_structure) (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) (good : base_data_existence_prop) (existence_of_bounded_coefficients_bounded_approximation_properties_3 : analytic_bound_hypothesis) (property_theta_series_analytic_framework : main_implication_approximation_growth_bounds) (complex_analytic_bound : carlson_prop)
    (finsupp_of_tuple : property_with_bound) (modular_form_norm_estimates : combined_conditions_hold_approximation_growth_bounds) (eqn : main_estimate_from_conditions) (ht : large_radius_conclusion) (cast_to_complex : final_estimate) : lattice_element_comparison_property := by
  refine ⟨fun g M δ hM hd => ?_, fun g M C => square_growth_bound f⟩
  have h_mu_property := good g M hM hd
  generalize hb : E 20 M = b at h_mu_property
  have f_preserves_bound := h_mu_property.tower_one_lower_bound
  obtain ⟨e1, e2⟩ := modular_form_norm_estimates g M b h_mu_property
  have lv : number_theoretic_transfer.OpSubgroupStructure g M := ⟨dvd_trans ⟨4, rfl⟩ h_mu_property.dvd, ⟨_, h_mu_property.compatible_structure_canonical_family, hq g M hM⟩, h_mu_property.p_adic_main_theorem, _, e1⟩
  have h := ht g M _ lv ⟨h_mu_property.mono (E_geq_R_monotone_lower_bound 30 b), e1, (eqn g M b h_mu_property lv).mono (up le_rfl)⟩
  rw [E_add_cancel] at h
  have c := cast_to_complex g M _ (f_preserves_bound.E _) (le_R_implies_le_E _ h_mu_property.g_le_b) hM (le_R_implies_le_E _ h_mu_property.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_add_cancel] at c
  have lo := h_mu_property.low.trans h_mu_property.le.1
  have t := complex_analytic_bound g M _ (le_R_implies_le_E _ lo) (property_theta_series_analytic_framework g M b h_mu_property)
  rw [E_add_cancel] at t
  have ad_scaling_real_extended : (0 : ℝ) < N.truncated_composition_in_kernel g := by exact_mod_cast N.positivity_siegel_theta_bound_2 g
  have k : E 74 b ≤ entropy_bound_function M := by
    rw [← hb, E_add_cancel]
    exact (E_ackermann5_bound (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine ⟨⟨h_mu_property.compatible_structure_canonical_family, h_mu_property.p_adic_main_theorem⟩, (eqn g M b h_mu_property lv).mono ((up le_rfl).trans k), main_growth_bound_subvariety_transcendence_framework f h_mu_property.compatible_structure_canonical_family h_mu_property.p_adic_main_theorem h_mu_property.as
    (le_trans (by norm_num) (f_preserves_bound.E _)) (le_R_implies_le_E _ h_mu_property.le.1) (le_R_implies_le_E _ h_mu_property.le.2) h_mu_property.red.1 h_mu_property.red.2.1
    ((existence_of_bounded_coefficients_bounded_approximation_properties_3 g _ b f_preserves_bound h_mu_property.g_le_b (one_div_pos.2 ad_scaling_real_extended) (by rw [one_div, inv_inv]; exact_mod_cast h_mu_property.red.2.2)).mono (le_E_up_real le_rfl))
    c (finsupp_of_tuple g M _ hM (le_R_implies_le_E _ lo) t) ?_⟩
  unfold saturation_set
  generalize entropy_bound_function M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + 1 + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have c0_prime_bound : E (1 + 2) b ≤ δ + 1 + κ := (up le_rfl).trans x1
  have n0_times_c0_cubed_bound : δ ≤ δ + 1 + κ := by omega
  have delta_le_v0_times_two_pow_T : 1 ≤ δ + 1 + κ := by omega
  exact product_bound_approximation_growth_bounds _ ((f_preserves_bound.E _).mono x1) x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T

end approximation_growth_bounds.U
