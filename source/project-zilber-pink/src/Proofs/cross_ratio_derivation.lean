import Proofs.transcendence_degree_subfield
import Proofs.delta_bound_existence
import Proofs.orbit_closure_finite_action
import Proofs.power_tower_growth_bounds

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial group_action_lie_algebra
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem param_matrix (f : symplectic_structure) : reduction_exists := by
  intro g M 𝒯 𝔉 c b C hl hG hA hb hM hm hc h_main_bound_2 h_hermite_cond hS hX hC Γ hΓ V hV
  classical
  have infimum_related_value := f.exists_reduction g M 𝒯 hl
  have exists_integer_valued_element_sharing_kernel := f.linearization_hypotheses g M 𝒯 hl hG
  have hno := (f.dimension_equals_height _ _ _ _ _ infimum_related_value).1
  refine ⟨exists_approximation_with_small_disagreement hno ((f.analytic_class_char_2 g M 𝒯 hl Γ hΓ V).1 hV).1, fun δ D e K he hK h_k_g_snd => ?_⟩
  have hK' : transcendence_degree.has_transcendence_degree_transcendence_degree D K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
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
  have hnum := fun e (he : 0 < e) => power_inequality_bounds_2.theta_ratio_finset (C := (lift_matrix_invariance g M).index * C (δ + 1) (2 * (8 * e * b)) * b)
    (c := C (δ + 1) (16 * b * e) + 1) corollary_Q he hK'.to_nat_primrec hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((nR_le_nb f.diff_order_2 f.gram_det_bounds hl).trans u1) double_submodule_via_product) (Nat.le_succ _)) triple_product_of_t_minus_one_is_zero u4 h_snd_bound
  have hO := fun e (he : 0 < e) => counting_density_bound (δ := δ + 1) (n := 8 * e * b) f hl hA h_main_bound_2 h_hermite_cond hS corollary_Q (by positivity) hC
  obtain ⟨d₀, n₀, a1, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := hnum e he
  obtain ⟨d₁, -, -, k_leq_R_bound, card_le_two_pow_T, -⟩ := hnum 1 one_pos
  have fiber_count_indexed := transcendence_degree.cardinality_bound_finite_family_K f infimum_related_value exists_integer_valued_element_sharing_kernel hz hζ hK' h_k_g_snd corollary_Q hX' (hO e he) a3 a1 a_le_t_minus_invR_times_J_with_Q
  rw [hcard] at fiber_count_indexed
  have hω := power_inequality_bounds_2.real_kth_root_bound he (ackermann_bound_by_A.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (power_inequality_bounds_2.power_inequality_u16c5 h_inv_pow6_lower (Nat.succ_pos _)) _)))
  have hfin : {W | F.is_maximal_irreducible_in (symm_implies g) (F.theta_specialization (rational_theta_series M)) (schneider_transcendence_height (lift_matrix_invariance g M)) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := fiber_count_indexed s fun W hW => h1 hW
    omega
  obtain ⟨-, -, hidx, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, hinv, -, -⟩ := f.diff_order_2 g M 𝒯 hl
  have hq := fun W' => orbit_closure_filter.orbit_quotient_minimal_set_correspondence (a := fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) (W' := W') (f.analytic_class_char_2 g M 𝒯 hl Γ hΓ) f.height_bound_implies_2 hno
    (fun τ hτ => ⟨group_action_identity_group_action_lie_algebra_3 f.gram_det_bounds τ, fun γ _ => ⟨group_action_preserves_subset f.gram_det_bounds γ hτ, fun δ _ => group_action_mul_compat_group_action_lie_algebra f.gram_det_bounds δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_index_orbit_finiteness f.gram_det_bounds hidx hinv Γ hW, fun γ _ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation γ W hW⟩)
    (fun S hS γ _ => (f.spec_condition_b_2 g M 𝒯 hl).2.1 S hS γ) (orbit_equiv_characterization f.gram_det_bounds hl hΓ)
    (f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ infimum_related_value exists_integer_valued_element_sharing_kernel).1 hV
  have hsub : {W | is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W} ⊆ jet_universe_contains_special_set Γ '' {W | F.is_maximal_irreducible_in (symm_implies g) (F.theta_specialization (rational_theta_series M)) (schneider_transcendence_height (lift_matrix_invariance g M)) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, le_trans (Nat.cast_le.2 ?_) hω, fun W' hW' => ⟨fun j => ?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (fiber_count_indexed _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (triplet_structure g)), ∀ W, W ∈ s ↔ F.is_maximal_irreducible_in (symm_implies g) (F.theta_specialization (rational_theta_series M)) (schneider_transcendence_height (lift_matrix_invariance g M)) V W ∧
        F.dim (symm_implies g) (F.theta_specialization (rational_theta_series M)) W = dim (eval_family_on_support Γ) W' :=
      ⟨hfin.toFinset.filter fun W => F.dim (symm_implies g) (F.theta_specialization (rational_theta_series M)) W = dim (eval_family_on_support Γ) W', fun W =>
        Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose! P p1 p2 two_pow_le_ack_three using fun W hW =>
      (transcendence_degree.auxiliary_polynomial_and_height_bound f infimum_related_value exists_integer_valued_element_sharing_kernel hz hζ hK' h_k_g_snd corollary_Q hX' (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
    choose! k matrix_right_inverse matrix_left_inverse using fun W hW => (p2 W hW).1
    refine ⟨_, ∏ W ∈ s, P W, hω, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k matrix_left_inverse⟩,
      bounded_lattice_approximation.coeff_prod_in_subfield (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
    · rw [hcard] at matrix_right_inverse
      exact (Finset.sum_le_card_nsmul _ _ _ matrix_right_inverse).trans (Nat.mul_le_mul_right _ (fiber_count_indexed s fun W hW => ((hs W).1 hW).1))
    · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (two_pow_le_ack_three W ((hs W).2 ⟨h1, h3⟩) τ h2)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, reduction_coordinate_height_dichotomy⟩ := (transcendence_degree.auxiliary_polynomial_and_height_bound f infimum_related_value exists_integer_valued_element_sharing_kernel hz hζ hK' h_k_g_snd corollary_Q hX' (hO 1 one_pos) card_le_two_pow_T h1 rfl).2
    refine ⟨_, h3 _ h4, main_bound f hl hΓ (fun τ hτ => (h_main_bound_2 τ hτ).imp fun _ => h_hermite_cond _) hS reduction_coordinate_height_dichotomy ?_⟩
    exact_mod_cast (power_inequality_bounds_2.bound_bN_squared corollary_Q hK'.to_nat_primrec (Nat.succ_pos _) double_submodule_via_product triple_product_of_t_minus_one_is_zero k_leq_R_bound h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (power_inequality_bounds_2.power_inequality_u16c5 h_inv_pow6_lower (Nat.succ_pos _))) _)

end approximation_growth_bounds
