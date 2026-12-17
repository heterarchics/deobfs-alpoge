import Proofs.automorphic_cocycle_det
set_option autoImplicit false
namespace automorphic_forms.complex_factorization
open Matrix Set automorphic_forms.sl2_triple_structure_analytic_structural_axioms automorphic_forms.prop_canonical_bound automorphic_forms.is_regular_zero
open matrix_quadratic_form_bounds (triplet_structure matrix_over Lie h_omega_set symm_implies lift_matrix_invariance product_height minimal_sub_object jet_universe_contains_special_set unrestricted_homogeneous_eval_set)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem lie_group_countable (g : ℕ) : Countable (Lie g) := by
  have : Countable (matrix_over g ℚ) := inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
  have : Countable (Submodule ℚ (matrix_over g ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (matrix_over g ℚ) => Submodule.span ℚ (s : Set (matrix_over g ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem proper_subgroup_existence (o : Top.symplectic_structure) (hF : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (H : automorphic_form_factorization.good_element_structure_graded_factorization_step) (mod : matrix_quadratic_form_bounds.m_property) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (del : galois_coercion_approximation) (cl : prop_canonical_bound) (dom : weight_inclusion)
    (main : field_galois_approximation) (g : ℕ) (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) (j : G → triplet_structure g → ℂ) (w : ℕ)
    (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (Λ : Subgroup G) (fin : Λ.FiniteIndex) : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) ∧
    ∀ τ ∈ h_omega_set 𝔥, small_leading_coefficient (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) (schneider_transcendence_height 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (product_height 𝔥 τ) := by
  obtain ⟨M, m0, hM⟩ := (o.zp g).tower_le_prod (Top.existence_of_G0_under_T o.l1 o.choice_q_H_pi_bound del d)
  obtain ⟨⟨𝒯, l, hN, hS, -⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨Λ₀, le, Δ, P⟩ := one_point_case_split_teichmuller_lift_aggregation st fin
  have zp := fun τ t => main g 𝔥 G a j w d τ t _ ((((o.l1 g).1 τ t.1).2.2.2.2 _).2 rfl)
  obtain ⟨τ₀, t₀⟩ := d.ne
  have inv := (o.a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨col_dot_symm, combined_gauge_map⟩ := teichmuller_downward (D := h_omega_set 𝔥) (S := jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥)) (𝓕' := eval_family_on_support 𝔥 a j w ⊤) o.n1 hN
    (theta_generates_filter p2 (mod g M 𝒯 l)) (hS.1 _ ⟨𝔥, d.ne, rfl⟩).1 (fun x u => ⟨1, one_mem _, x, u, gl_rep_one.symm⟩)
    (fun _ ⟨s, u, y, v, e⟩ => ⟨y, v, fun Z z => ⟨fun b => (inv Z z).subset ⟨s⁻¹, inv_mem u, _, b, by
      rw [e, is_regular_zero.action_inverse_cancels_orbit_closure_filter _ v.1]⟩, fun b => (inv Z z).subset ⟨s, u, y, b, e⟩⟩⟩)
    empty_set_is_invariant union_of_invariant_sets_is_invariant fun W h => ((cl g 𝔥 G a j w G₀ M 𝒯 st ⊤ le_top W).1 h).1
  have c := diophantine_union d P.top_divides_y0 P.fin
  have n := c.bdd_above_implies col_dot_symm (zp τ₀ t₀).1.2.2.2.1.bddAbove
  have := lie_group_countable g
  have cancellation_mod_three : matrix_quadratic_form_bounds.F.least_witness_exists (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ₀) (schneider_transcendence_height 𝔥 a Λ₀) := orbit_is_least_element (c.gen o.n1 n combined_gauge_map)
    ((countable_range fun 𝔨 : Lie g => theta_image_set a Λ₀ (h_omega_set 𝔨)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨𝔨, matrix_right_inverse, ⟨x, matrix_left_inverse⟩, rfl⟩
      obtain ⟨h_finite_sub, bound_iterated, k_leq_R_bound⟩ := (o.lie_algebra_decomp g x).1 𝔨 matrix_left_inverse
      obtain ⟨card_le_two_pow_T, block_matrix_assembly, -⟩ := (o.lie_algebra_decomp g x).2.1 h_finite_sub bound_iterated
      have le_two_pow_T := Top.monotonicity_in_bound matrix_right_inverse
      rw [← k_leq_R_bound, block_matrix_assembly] at le_two_pow_T ⊢
      exact main_existence_with_rank hF H st P card_le_two_pow_T le_two_pow_T) fun p u => by
      obtain ⟨m1, double_poly_map⟩ := (o.choice_cp_log_q_bound g).2.2.2.2 p u.1
      have ad_J_is_idempotent_cubed : ∀ 𝔨 : Lie g, p ∈ h_omega_set 𝔨 → minimal_sub_object p ≤ 𝔨 := fun 𝔨 ⟨_, Y, v, y⟩ =>
        double_poly_map 𝔨 ((((o.l1 g).1 p u.1).2.2.2.2 Y).1 y ▸ v)
      have galois_division_valuation := (((o.lie_algebra_decomp g p).2.1 _ m1).2.2.2.1 p).2 m1
      refine ⟨theta_image_set a Λ₀ (h_omega_set (minimal_sub_object p)), ⟨⟨_, ad_J_is_idempotent_cubed 𝔥 u, ⟨p, galois_division_valuation⟩, rfl⟩, 1, one_mem _, p, galois_division_valuation, (d.mul p u).1.symm⟩, ?_⟩
      rintro _ ⟨⟨𝔨, matrix_right_inverse, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨h_finite_sub, -, b⟩ := dom g 𝔥 G a j w d γ 𝔨 matrix_right_inverse
      obtain ⟨z, t'', rfl⟩ := b.ge (Top.monotonicity_in_bound (ad_J_is_idempotent_cubed h_finite_sub (b.le ⟨x, t, e.symm⟩)) t')
      exact ⟨δ * γ, mul_mem v' v, z, t'', (map_mul_distrib d _ _ (Top.monotonicity_in_bound matrix_right_inverse t'')).symm⟩
  have op := c.opt o.n1 n (fun S h γ _ => measurable_set_image_under_group_element d dom P.top_divides_y0 h γ) (dense_set_propagation d le_top) cancellation_mod_three (zp τ₀ t₀).2.1
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := o.q _ G a Λ (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ₀) (eval_family_on_support 𝔥 a j w Λ) _ (schneider_transcendence_height 𝔥 a Λ) n
    (action_is_measurable_on_subgroup d Λ) (fun W h => ⟨(c.box_projection_property W h).1.subset fun _ ⟨γ, _, e⟩ => ⟨γ, trivial, e⟩, fun γ _ => c.mv W h γ⟩)
    (separating_set_monotone d P.top_divides_y0 P.fin le) (fun S h γ _ => measurable_set_image_under_group_element d dom P.top_divides_y0 h γ) (dense_set_propagation d le) cancellation_mod_three
  have hu : ∀ W, relation_image_theta_series_lie_algebra (fun p q => ∃ γ ∈ Λ, q = a γ p) W = theta_image_set a Λ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩
  refine ⟨q_bracket_bound, fun τ t => ⟨⟨fun x u => ?_, fun W h => (hu W).trans ((separating_set_monotone d P.top_divides_y0 P.fin le W).1 h).2, four_arg_typed_product.1, ?_, four_arg_typed_product.2⟩,
    field_extension_rational_function_closure op, o.shift_two _ _ _ _ q_bracket_bound four_arg_typed_product (field_extension_rational_function_closure op)⟩⟩
  · obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (o.lie_algebra_decomp g x).2.2.2 u.1
    have s := singleton_subset_iff.2 u
    rw [hu, ← extreme_closure_le d le s, ← k_leq_R_bound]
    exact pm_identity _ (main_existence_with_rank hF H st P bound_iterated (k_leq_R_bound.le.trans s))
  · rw [show irreducible_chain_indices _ _ _ = _ from ev_negation_identity.trans
      (dim_invariant_under_gamma_closure c.cl o.n1 n c.act c.box_projection_property (orbit_closure_subset_of_invariant c.act subset_rfl)).symm]
    exact (zp τ t).1.2.2.2.1

end automorphic_forms.complex_factorization
