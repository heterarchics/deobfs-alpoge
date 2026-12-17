import Proofs.siegel_parabolic_stabilizer
import Proofs.conditional_proposition
import Proofs.block_matrix_projections

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (multiplicative_submultiplicative g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

def zero_set_characterization_siegel_parabolic_covering (H : derivation_basis_structure) : Prop := ∀ g n M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ (D : cell_lifting_data g (n + 1) M (sub_zero_one n)) (Γ : Subgroup (multiplicative_submultiplicative g)),
  ∀ h ∈ D.theta_specialization, ∃ f ∈ jacobi_forms_set Γ n, ∀ p ∈ convex_set_univ g n, f p = 0 ↔ ∃ γ ∈ tower_fixed_subgroup H Γ n, h (reindexed_product_function (twisted_action_on_triple γ p)) = 0

variable (H : derivation_basis_structure) {γ : multiplicative_submultiplicative (g + (n + 1))} {p q : parameter_triple g n}
include H
theorem image_measure_invariance {r : ℕ} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {γ : multiplicative_submultiplicative (g + r)} (a : fixes_low_vectors γ) {Z : Set (triplet_structure (g + r))} (one_point_weighted_sum_probabilistic_independence_bounds : Z ⊆ extended_siegel_domain g r) :
    jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (multiplicative_action_instance γ.1 '' Z) = multiplicative_action_instance γ.1 '' jet_universe_contains_special_set (star_preserves_lie_bracket g r M) Z := by
  obtain ⟨S, nm⟩ := graded_alg_hom_iterated.fin
  have fin_sum_inclusion := fun δ h => ((graded_alg_hom_iterated.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, h, _, ⟨z, hz, rfl⟩, rfl⟩
    have k := (nm _ (fixes_low_vectors.action_preserves_membership a)).1 δ h
    refine ⟨_, ⟨_, k, z, hz, rfl⟩, ?_⟩
    rw [← H.bounded_mul_F (fin_sum_inclusion _ k) a (one_point_weighted_sum_probabilistic_independence_bounds hz), ← H.bounded_mul_F a (fin_sum_inclusion δ h) (one_point_weighted_sum_probabilistic_independence_bounds hz)]
    congr 2
    group
  · rintro ⟨_, ⟨δ, h, z, hz, rfl⟩, rfl⟩
    have k := (nm γ a).1 δ h
    refine ⟨_, k, _, ⟨z, hz, rfl⟩, ?_⟩
    rw [← H.bounded_mul_F a (fin_sum_inclusion _ k) (one_point_weighted_sum_probabilistic_independence_bounds hz), ← H.bounded_mul_F (fin_sum_inclusion δ h) a (one_point_weighted_sum_probabilistic_independence_bounds hz), inv_mul_cancel_right]

variable (decomposition_preserved_under_polynomial_op : automorphic_form_characterization)
include decomposition_preserved_under_polynomial_op
theorem galois_twist_preserves_zeros {f : parameter_triple g n → ℂ} (hf : f ∈ jacobi_forms_set Γ n) (a : γ ∈ tower_fixed_subgroup H Γ n) (h : p ∈ convex_set_univ g n) (z : f p = 0) :
    f (twisted_action_on_triple γ p) = 0 := by
  obtain ⟨k, m, s, u, hu, rfl⟩ := hf
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := element_triple_decomposition decomposition_preserved_under_polynomial_op h
  obtain ⟨γ₀, b, l, x, d⟩ := unit_approximation_set H a
  rw [under_relation H d hτ]
  have e : ∀ α ∈ s, alg_hom_rename m (u α) (multiplicative_action_instance γ₀.1 τ) (toR (omega_is_good γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = _ * (_ * alg_hom_rename m (u α) τ v) :=
    fun α hα => by
      obtain ⟨-, delta_x_expansion_sum, delta_eq_difference, -⟩ := ((decomposition_preserved_under_polynomial_op g).2 Γ k m (u α)).1 (hu α hα)
      exact (delta_eq_difference _ (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ) _ l).trans (congrArg _ (delta_x_expansion_sum γ₀ b τ hτ v))
  simp only [alg_hom_rename] at e z ⊢
  generalize (toR (omega_is_good γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = w at e ⊢
  have e0 : exp_decay_factor (-(m * bounded_mem (multiplicative_action_instance γ₀.1 τ) w)) ≠ 0 := exp_ne_zero _
  refine (mul_eq_zero.1 ?_).resolve_right e0
  rw [Finset.sum_mul, ← mul_zero (exp_decay_factor (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ toR (omega_is_good γ₀.1) *ᵥ v : ℝ)) *
    (den γ₀.1 τ).det ^ k * exp_decay_factor (-(m * bounded_mem τ v))), ← z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => by linear_combination (∏ j, y j ^ α j) * e α hα

variable (transfer_integral_closure : orbit_stabilizer_axioms) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g (n + 1) M 𝒯) (D : cell_lifting_data g (n + 1) M (sub_zero_one n))
include transfer_integral_closure graded_alg_hom_iterated
theorem up_computation_formula {Y : Set (parameter_triple g n)} (hY : Y ⊆ convex_set_univ g n) : up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y =
    jet_universe_contains_special_set (star_preserves_lie_bracket g (n + 1) M) {T | ∃ p ∈ Y, ∃ t, T = reindexed_product_function p + e_is g n t} := by
  ext T
  constructor
  · rintro ⟨h, p, hp, e⟩
    obtain ⟨δ, a, t, e⟩ := (theta_equivalence_via_translation H transfer_integral_closure D (projection_reconstruction_property H decomposition_preserved_under_polynomial_op (hY hp)).1 h).1 e
    exact ⟨δ, a, _, ⟨p, hp, t, rfl⟩, e⟩
  · rintro ⟨δ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
    have m := (projection_reconstruction_property H decomposition_preserved_under_polynomial_op (hY hp)).1
    have m' := H.action_preserves_parabolic ((graded_alg_hom_iterated.mem δ).1 a).1 (shift_preserves_siegel_parabolic_covering H m t)
    exact ⟨m', p, hp, (theta_equivalence_via_translation H transfer_integral_closure D m m').2 ⟨δ, a, t, rfl⟩⟩

theorem up_succ_commutes_with_translation (a : γ ∈ tower_fixed_subgroup H Γ n) {Y : Set (parameter_triple g n)} (hY : Y ⊆ convex_set_univ g n) :
    up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function (twisted_action_on_triple γ '' Y) = multiplicative_action_instance γ.1 '' up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y := by
  rw [up_computation_formula H decomposition_preserved_under_polynomial_op transfer_integral_closure graded_alg_hom_iterated D hY, up_computation_formula H decomposition_preserved_under_polynomial_op transfer_integral_closure graded_alg_hom_iterated D (by rintro _ ⟨p, hp, rfl⟩; exact (hat_predicate H decomposition_preserved_under_polynomial_op a (hY hp)).1),
    ← image_measure_invariance H graded_alg_hom_iterated a.1.1 (by rintro _ ⟨p, hp, t, rfl⟩; exact shift_preserves_siegel_parabolic_covering H (projection_reconstruction_property H decomposition_preserved_under_polynomial_op (hY hp)).1 t)]
  have k : ∀ p ∈ Y, ∃ u, ∀ t, reindexed_product_function (twisted_action_on_triple γ p) + e_is g n t = multiplicative_action_instance γ.1 (reindexed_product_function p + e_is g n (u + t)) := fun p hp => by
    have m := (projection_reconstruction_property H decomposition_preserved_under_polynomial_op (hY hp)).1
    exact (hat_predicate H decomposition_preserved_under_polynomial_op a (hY hp)).2.imp fun u e t => by rw [e, ← shift_additive_siegel_parabolic_covering_2 H a.1.1 (shift_preserves_siegel_parabolic_covering H m u), shift_additive_siegel_parabolic_covering_3 H m]
  congr 1
  ext T
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, _, rfl⟩, (e t).symm⟩
  · rintro ⟨_, ⟨p, hp, t, rfl⟩, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, rfl⟩, t - u, by rw [e, add_sub_cancel]⟩

theorem equal_theta_implies_group_translation (bound_iterated : germ_valuation_axioms) (hΓ : ∀ γ₀ : multiplicative_submultiplicative g, approx_mod_integer (2 * M) γ₀.1 1 → γ₀ ∈ Γ) (hp : p ∈ convex_set_univ g n) (hq : q ∈ convex_set_univ g n)
    (h : valid_params_probabilistic_independence_bounds (D.θ (reindexed_product_function p)) (D.θ (reindexed_product_function q))) : ∃ γ ∈ tower_fixed_subgroup H Γ n, q = twisted_action_on_triple γ p := by
  obtain ⟨δ, a, t, e⟩ := (theta_equivalence_via_translation H transfer_integral_closure D (projection_reconstruction_property H decomposition_preserved_under_polynomial_op hp).1 (projection_reconstruction_property H decomposition_preserved_under_polynomial_op hq).1).1 h
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := element_triple_decomposition decomposition_preserved_under_polynomial_op hp
  obtain ⟨τ', hτ', v', y', hy', rfl⟩ := element_triple_decomposition decomposition_preserved_under_polynomial_op hq
  obtain ⟨fin_sum_inclusion, pr⟩ := (graded_alg_hom_iterated.mem δ).1 a
  obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element fin_sum_inclusion
  rw [theta_shift_identity_siegel_parabolic_covering, theta_shift_identity_siegel_parabolic_covering, e_is, ← H.additive_in_weights hτ _ (shifted_single_is_symm y _), add_assoc, ← add_smul] at e
  obtain ⟨s, -, hs⟩ := pr _ (H.lift_zero_mem hτ (matrix_map_subtype n v) (shifted_single_is_symm y (bounded_mem τ v + t)))
  rw [← e] at hs
  obtain ⟨x, hx⟩ := (graded_alg_hom_iterated.off _ (H.lift_zero_mem hτ' (matrix_map_subtype n v') (shifted_single_is_symm y' (bounded_mem τ' v')))).2 none
  obtain rfl : y' = y := funext fun j => mul_left_cancel₀ hx (by
    rw [← co_ratio_equals_yj H bound_iterated hτ' v' hy', hs, Pi.smul_apply, Pi.smul_apply, co_ratio_equals_yj H bound_iterated hτ v hy, smul_mul_assoc])
  rw [H.action_preserves_structure hτ _ (shifted_single_is_symm y' _) d] at e
  have witt_trunc_lift := (shifted_single_is_symm y' (bounded_mem τ v + t)).add (preserves_symmetry_siegel_parabolic_covering (H.quadratic_form_symmetry_parabolic_decomposition (omega_is_good γ₀.1) (nat_matrix_to_int b) d.witt_trunc_lift (matrix_map_subtype n v)))
  have e1 := congrArg delta_i e
  have e2 := congrArg abs_ev e
  rw [H.proj_left_inverse hτ' _ (shifted_single_is_symm y' _), H.proj_left_inverse (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ) _ witt_trunc_lift] at e1
  rw [H.representative_v_projection hτ' _ (shifted_single_is_symm y' _), H.representative_v_projection (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ) _ witt_trunc_lift, hankel_matrix_mul_vector] at e2
  obtain ⟨γ, u, w⟩ := adjoin_set_from_b (n := n) H (hΓ γ₀ (H.top_left_block_equals_original d ▸ (graded_alg_hom_iterated.gamma_component_divisibility δ a).1.resolve_right fun c => n.succ_ne_zero c.1))
    fun i => b i 0
  refine ⟨γ, u, ?_⟩
  rw [under_relation H w hτ, e1, show v' = toR (omega_is_good γ₀.1) *ᵥ v + fun i => (b i 0 : ℝ) from funext fun i => by
    simpa [matrix_map_subtype, map_to_real_x, nat_matrix_to_int] using congrFun (congrFun e2 i) 0]

omit graded_alg_hom_iterated in
theorem main_construction_conditional (f_i_nonzero : height_machine_full_bundle) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (tr : transfer_principle_theta_series_lie_algebra) (bound_iterated : germ_valuation_axioms) (go : base_data_existence_prop) (hb : measurable_bounded_measurable_bounded_integrability) (mu' : symmetric_sub_algebra_nonempty) (weighted_matrix_sum : transcendence_rank_stratification_properties) (al : spectral_dimension_formula)
    (main_bounded_result : main_conjecture_unfolded) (main_result_conclusion_3 : theta_level_inductive_condition) (f2 : zero_set_characterization_siegel_parabolic_covering H) : conditional_proposition := by
  rintro z g n Γ ⟨N, triangular_action_conditions, hN⟩
  obtain ⟨M₀, p₀, h⟩ := (((go g).tower_le_prod (mu' g)).tower_le_prod (al g)).tower_le_prod (z g)
  have dvd_map : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ (Nat.mul_pos p₀ triangular_action_conditions) (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  obtain ⟨D⟩ := mu' (n + 1) (sub_zero_one n) elements_symmetric
  have graded_alg_hom_iterated := hb g (n + 1) M c 𝒯 G
  obtain ⟨sp, good_dim⟩ := al _ _ D
  obtain ⟨u1, 𝔥, T, v1, v2, v3, bound_g_by_beta_J⟩ := main_result_conclusion_3 g n M c 𝒯 G D
  have submatrix_2 := fun p (h : p ∈ convex_set_univ g n) => (projection_reconstruction_property H decomposition_preserved_under_polynomial_op h).1
  have property_embedding_monotone_in_R := fun p (a : p ∈ convex_set_univ g n) q (b : q ∈ convex_set_univ g n) =>
    equal_theta_implies_group_translation (Γ := Γ) H decomposition_preserved_under_polynomial_op transfer_integral_closure graded_alg_hom_iterated D bound_iterated (fun γ₀ h => hN γ₀ (poly_q.rel_dvd_of_dvd (dvd_map.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ convex_set_univ g n, ∀ Y' ⊆ convex_set_univ g n, up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y = up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y' →
      relation_image_theta_series_lie_algebra (group_orbit_relation Γ) Y ⊆ relation_image_theta_series_lie_algebra (group_orbit_relation Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (relation_characterized_by_group_action H decomposition_preserved_under_polynomial_op (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨submatrix_2 p (a hp), p, hp, frac_ring_poly_reflexive _⟩
    obtain ⟨δ, y, rfl⟩ := property_embedding_monotone_in_R p' (b hp') p (a hp) k
    exact ⟨p', hp', (relation_characterized_by_group_action H decomposition_preserved_under_polynomial_op (b hp')).2 ⟨_, mul_mem x y, (group_action_compatibility_siegel_parabolic_covering H decomposition_preserved_under_polynomial_op y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, exists_decomposition 𝔥 B v₀ L w₀ ⊆ convex_set_univ g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine fin f_i_nonzero.height_bound_implies_2 f_i_nonzero.integral_closure_trace f_i_nonzero.valuation_bounds_3 f_i_nonzero.group_action_dim_transfer tr (a := twisted_action_on_triple) (Γ := tower_fixed_subgroup H Γ n) (σ := reindexed_product_function) (θ := D.θ)
    (f_i_nonzero.dimension_equals_height _ _ _ _ _ D.model).1 (f_i_nonzero.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ D.model sp).1 (fun V h => z _ _ D V h trivial) D.model.ne
    submatrix_2 ⟨𝔥, T, v1, v2, v3⟩ ?_
    (fun p a => ⟨by rw [twisted_action_on_triple, poly_q.gl_rep_one H.choice_q_H_pi_bound, (projection_reconstruction_property H decomposition_preserved_under_polynomial_op a).2], fun γ b => ⟨(hat_predicate H decomposition_preserved_under_polynomial_op b a).1,
      fun δ d => group_action_compatibility_siegel_parabolic_covering H decomposition_preserved_under_polynomial_op b d a⟩⟩) (fun p a q => relation_characterized_by_group_action H decomposition_preserved_under_polynomial_op a) (fun γ a W cl => ?_) ?_ property_embedding_monotone_in_R
    (fun f hf => ⟨vanishing_measure_bound H f_i_nonzero.power_existence_subgroups transfer_integral_closure bound_iterated main_bounded_result weighted_matrix_sum decomposition_preserved_under_polynomial_op G graded_alg_hom_iterated D triangular_action_conditions hN dvd_map hf, fun γ a p b => galois_twist_preserves_zeros H decomposition_preserved_under_polynomial_op hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ convex_set_univ g n ∧ D.is_toric_image_set (up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have := good_dim 𝔥 T v1 v2
    rw [show Module.finrank ℚ (sub_zero_one n) = 1 from finrank_span_singleton fun e => by
      simpa using congrFun (congrFun e 0) 0, bound_g_by_beta_J, ← v3] at this
    exact Nat.succ_injective this
  · have k : F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) D.theta_specialization {T ∈ extended_siegel_domain g (n + 1) | multiplicative_action_instance γ.1 T ∈ W} :=
      separation_sufficient_condition (fun _ h => h.1) fun T t twisted_coeval_term => by
        obtain ⟨f', x, y, w⟩ := separation_elimination cl (H.action_preserves_parabolic a.1.1 t) fun c => twisted_coeval_term ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((weighted_matrix_sum g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert teichmuller_downward submatrix_2 k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := hat_predicate H decomposition_preserved_under_polynomial_op a hp
    have m := H.action_preserves_parabolic a.1.1 (submatrix_2 p hp)
    exact (F_equivalence_transfer cl m (submatrix_2 _ x) ((theta_equivalence_via_translation H transfer_integral_closure D m (submatrix_2 _ x)).2 ⟨1, one_mem _, t, by
      rw [poly_q.gl_rep_one H.choice_q_H_pi_bound, e, shift_additive_siegel_parabolic_covering_2 H a.1.1 (submatrix_2 p hp)]⟩)).trans (and_iff_right (submatrix_2 p hp)).symm
  · obtain ⟨S, nm⟩ := graded_alg_hom_iterated.fin
    obtain ⟨S', x, y⟩ := finite_coset_selection (Γ := tower_fixed_subgroup H Γ n) (Γ₁ := star_preserves_lie_bracket g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := hat_predicate H decomposition_preserved_under_polynomial_op (mul_mem (inv_mem h.2.1) a) hp
    exact (theta_equivalence_via_translation H transfer_integral_closure D (submatrix_2 p hp) (submatrix_2 _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hat_predicate H decomposition_preserved_under_polynomial_op x (hY hp)).1, ?_⟩⟩
    have of_symm_c := ((H.double_poly_map g _).2.2.1 γ x.1.1).1
    obtain ⟨h_finite_sub, j⟩ := pade_approximation_main.lie_correspondence_total (pade_approximation_main.positive_definite_implies_invertible_det of_symm_c) 𝔨
    obtain ⟨-, matrix_right_inverse, -, matrix_left_inverse⟩ := galois_analytic_div g _ _ of_symm_c
    obtain ⟨-, unit_shift_lemma, pair_four_eq_neg_2, -⟩ := (matrix_left_inverse 𝔨 h_finite_sub j).2.2 T' a.1
    refine ⟨h_finite_sub, _, unit_shift_lemma a, (pade_approximation_main.lie_correspondence_preserves_order (pade_approximation_main.positive_definite_implies_invertible_det of_symm_c) (matrix_right_inverse _) j).1 b, ?_⟩
    rw [up_succ_commutes_with_translation H decomposition_preserved_under_polynomial_op transfer_integral_closure graded_alg_hom_iterated D x hY, e, ← image_measure_invariance H graded_alg_hom_iterated x.1.1 fun _ h => h.1, ← pair_four_eq_neg_2,
      show multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) from funext (action_via_norm _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨exists_decomposition 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := up_surjective_on_subset submatrix_2 (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end theta_series_lie_algebra.siegel_parabolic_covering
