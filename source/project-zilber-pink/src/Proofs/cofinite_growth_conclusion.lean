import Proofs.ring_hom_action_compat
import Proofs.group_action_composition
import Proofs.zero_set_separation

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers
open Matrix almost_complex_lattice_automorphic Set theta_series_lie_algebra.siegel_parabolic_covering
open augmented_filter_structure hiding up
open matrix_quadratic_form_bounds.F (theta_specialization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem tag_of {P Q : ℕ → Prop} (h : matrix_quadratic_form_bounds.chain_threshold_structure P) (k : matrix_quadratic_form_bounds.chain_threshold_structure Q) : matrix_quadratic_form_bounds.chain_threshold_structure fun M => P M ∧ Q M :=
  let ⟨a, a0, h⟩ := h; let ⟨b, index_three, k⟩ := k
  ⟨a * b, mul_pos a0 index_three, fun M m d => ⟨h M m (dvd_of_mul_right_dvd d), k M m (dvd_of_mul_left_dvd d)⟩⟩
theorem approx_star (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (shift_two : matrix_quadratic_form_bounds.F.range_el_three_inr) (rational_units_to_U_map : matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (tr : theta_series_lie_algebra.transfer_principle_theta_series_lie_algebra) (mu : theta_series_lie_algebra.symmetric_sub_algebra_nonempty) : main_conclusion_conjunction := by
  rintro - - l1 w_is_grade_zero emb h_dim_eval aut embed_to_r_vector grp measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup main_existence_with_rank algebraic_dependence_or_transfer mod alg ⟨S, zp⟩ n D μ₀ Γ p a
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := tag_of (tag_of (tag_of (w_is_grade_zero g) (grp n D μ₀ p g r B 𝔲 e)) (tag_of (measurable_set_inclusion_from_theta_theta_operator_algebra_3 g) (weight_ker_subgroup g)))
    (tag_of (tag_of (tag_of (algebraic_dependence_or_transfer S g) (mod g)) (tag_of (alg g) (zp g))) (mu g))
  have ad_J_is_idempotent_cubed := dvd_mul_right 3 M
  obtain ⟨⟨⟨w_is_grade_zero, Γ₀, gp⟩, measurable_set_inclusion_from_theta_theta_operator_algebra_3, weight_ker_subgroup⟩, ⟨⟨algebraic_dependence_or_transfer, mod⟩, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.witt_trunc_lift.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) ad_J_is_idempotent_cubed).1
  have gen := (w_is_grade_zero r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs).2
  replace measurable_set_inclusion_from_theta_theta_operator_algebra_3 := measurable_set_inclusion_from_theta_theta_operator_algebra_3 r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace weight_ker_subgroup := weight_ker_subgroup r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨_, -, algebraic_dependence_or_transfer⟩ := algebraic_dependence_or_transfer r 𝔲 𝒟 ad_J_is_idempotent_cubed B
  obtain ⟨⟨𝒯, product_height⟩, par⟩ := mod r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 ad_J_is_idempotent_cubed B
  beta_reduce at measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup alg zp
  generalize slice_by_index 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup algebraic_dependence_or_transfer product_height par alg zp
  clear w_is_grade_zero mod mu bs h
  obtain ⟨l1, choice_q_H_pi_bound⟩ := l1 g r B
  replace l1 := l1 𝔲 e.witt_trunc_lift.1
  obtain ⟨d1, d2, d3, D4_vec_mul_injective⟩ := h_dim_eval n D μ₀ p g r B 𝔲 e
  have no := (proj_second_component _ _ _ _ _ product_height).1
  have m : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have perm_cond_apply : ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have variable_in_iterated_poly_has_degree_one : ∀ 𝓕, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) 𝓕 (affine_set D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((embed_to_r_vector _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (theta_specialization fun μ => θ (e.σ μ)) W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀) W := fun W c =>
    ((embed_to_r_vector _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨measurable_set_inclusion_from_theta_theta_operator_algebra_3 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (variable_in_iterated_poly_has_degree_one _)).le ⟨x, v_subset_x c u, q⟩
      (F_equivalence_transfer c (v_subset_x c u) v ((perm_cond_apply _ (v_subset_x c u) _ v).2 q)).2 u) fun x u => ⟨x, u, equiv_reflexive_equivariant_group_action_invariance x⟩⟩
  have ul : ∀ {W Z}, W ⊆ affine_set D μ₀ → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (F_equivalence_transfer c (m x (s u)) t q).2 (h x u)
  have units_map_matrix : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  have scaled_composite_construction : ∀ U, braid_structure D U → ∀ μ ∈ h_omega_set D μ₀ U, up (B.X r) θ e.σ (h_omega_set D μ₀ U) = jet_universe_contains_special_set (3 * M) (shifted_set (e.lie_subalgebra_from_embedding U) (e.σ μ)) := fun U u μ v => by
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := d3 U u.1 μ v
    have c := (algebraic_dependence_or_transfer.sub _ ⟨_, _, matrix_right_inverse, matrix_left_inverse u.2, rfl⟩).1.1
    refine Subset.antisymm (ul (fun _ x => x.1) c fun x t => element_in_closure (unit_shift_lemma.ge ⟨x, t, rfl⟩)) fun T t => ?_
    obtain ⟨γ, b, δ, b', _, z, q⟩ := id t
    obtain ⟨x, y, rfl⟩ := unit_shift_lemma.le z
    exact ⟨v_subset_x c t, x, y, (par _ (m x y.1) _ (v_subset_x c t)).2 ⟨γ, b, δ, b', _, ((choice_q_H_pi_bound _ _).2 (l1 _ (m x y.1)).2.1).1, q⟩⟩
  have sU : ∀ U, braid_structure D U → (h_omega_set D μ₀ U).Nonempty → is_toric_image_set (3 * M) 𝔲 (up (B.X r) θ e.σ (h_omega_set D μ₀ U)) := fun U u ⟨μ, v⟩ =>
    ⟨_, _, (d3 U u.1 μ v).1, (d3 U u.1 μ v).2.1 u.2, scaled_composite_construction U u μ v⟩
  have top_level_sigma_equals_base : h_omega_set D μ₀ ⊤ = affine_set D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun _ => trivial
  have subspace_family_trivial : braid_structure D ⊤ := ⟨fun _ _ _ _ => trivial, le_top⟩
  have m0 : μ₀ ∈ h_omega_set D μ₀ ⊤ := top_level_sigma_equals_base.ge (mem_connectedComponentIn p)
  have sY := top_level_sigma_equals_base ▸ sU ⊤ subspace_family_trivial ⟨_, m0⟩
  have nonunit_shift_preserves_nonunit := fun {W} c => separation_pushforward_via_up (algebraic_dependence_or_transfer.sub _ sY).1.1 (weight_ker_subgroup W c)
  have mu := fun {W} c {x} => mem_up_iff m (weight_ker_subgroup W c) (p := x)
  have is_unit_det_of_is_unit : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ₀) W → {x ∈ affine_set D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨v_subset_x c h, (mu c (v_subset_x c h)).2 h⟩⟩
  have := @finsupp_of_tuple
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (matrix_quadratic_form_bounds.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  obtain ⟨q_bracket_bound, -, ev_negation_identity, four_arg_typed_product⟩ := tr _ _ _ (eval_family_on_support D μ₀ Γ₀) (schneider_transcendence_height D μ₀ Γ₀) _ _ _ (up (B.X r) θ e.σ) no
    (automorphic_forms.complex_factorization.orbit_is_least_element (is_toric_image_set := is_toric_image_set (3 * M) 𝔲) (fun V v 𝒵 => gen V 𝒵 v) ((countable_range fun l : B.L r => jet_universe_contains_special_set (3 * M) {z | good_sequence_properties l z}).mono (by
      rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((choice_q_H_pi_bound l x).1 h).2).symm⟩)) (fun S h => (algebraic_dependence_or_transfer.sub S h).1) fun x u => ⟨_, algebraic_dependence_or_transfer.least x u⟩)
    ⟨⊤, subspace_family_trivial.1, le_top, ⟨_, m0⟩, by rw [top_level_sigma_equals_base, hl _ (variable_in_iterated_poly_has_degree_one _)]⟩
    (fun W W₁ => by ext T; simp only [theta_series_lie_algebra.siegel_parabolic_covering.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [theta_series_lie_algebra.siegel_parabolic_covering.up]) ⟨fun W c => ⟨nonunit_shift_preserves_nonunit c, units_map_matrix (v_subset_x c)⟩, fun W c W₁ c₁ e => by rw [← is_unit_det_of_is_unit W c, e, is_unit_det_of_is_unit W₁ c₁],
      fun W' c => ⟨_, cl _ (teichmuller_downward m c.1), up_surjective_on_subset m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (teichmuller_downward m (no.union _ _ (nonunit_shift_preserves_nonunit c) (nonunit_shift_preserves_nonunit c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [is_unit_det_of_is_unit W c, is_unit_det_of_is_unit W₁ c₁] at this)
    (by simpa using cl _ (teichmuller_downward m no.empty)) fun Z => ⟨fun h => ⟨(main_existence_with_rank _ D μ₀ p Γ₀ Z gp.1 h).1, by
      have c := v_subset_x (main_existence_with_rank _ D μ₀ p Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      have s := sU U ⟨u, u'⟩ t
      rwa [Subset.antisymm (ul c (algebraic_dependence_or_transfer.sub _ s).1.1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (perm_cond_apply _ q.1.1 _ (c v)).2 q.2⟩)
        (units_map_matrix fun x v => ⟨x, v, equiv_reflexive_equivariant_group_action_invariance x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (h_omega_set D μ₀ U)) ''
        {U | braid_structure D U ∧ (h_omega_set D μ₀ U).Nonempty ∧ h_omega_set D μ₀ U ⊆ Z}) (algebraic_dependence_or_transfer.sub _ s).1 ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (algebraic_dependence_or_transfer.sub _ (sU U u.1 u.2.1)).1.1) fun T ⟨t, x, v, q⟩ => by
          have w := l1 _ (m x (v_subset_x c v))
          obtain ⟨U, u, u', k⟩ := D4_vec_mul_injective _ x (v_subset_x c v) w.1 le_sup_right
          have i := k.ge ⟨v_subset_x c v, (((choice_q_H_pi_bound _ _).1 w.1).2 _).2 w.1⟩
          exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, i⟩, fun y z => (mu c z.1).1 ((algebraic_dependence_or_transfer.least _ (m x (v_subset_x c v))).2 ⟨s, (mu c (v_subset_x c v)).2 v⟩
            (element_in_closure (k.le z).2))⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t, Subset.antisymm (fun x v => (q ((mu c (v_subset_x c v)).2 v)).2.imp fun y z => ⟨z.1, (perm_cond_apply _ z.1.1 _ (v_subset_x c v)).1 z.2⟩)
        fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine fin aut embed_to_r_vector p n1 shift_two rational_units_to_U_map main_existence_with_rank gp.1 a q_bracket_bound (fun V v 𝒵 integer_matrix_one total_scale u => ?_) (four_arg_typed_product fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨nonunit_shift_preserves_nonunit v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (v_subset_x v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (teichmuller_downward m y)) (cl _ (teichmuller_downward m y')) fun x t => (s ((mu v.1 (v_subset_x v.1 t)).2 t)).imp
        (And.intro (v_subset_x v.1 t)) (And.intro (v_subset_x v.1 t))).imp (fun h => ul (v_subset_x v.1) y fun x t => (h t).2)
        fun h => ul (v_subset_x v.1) y' fun x t => (h t).2⟩ (integer_matrix_one.image _) (forall_mem_image.2 fun Z z => nonunit_shift_preserves_nonunit (total_scale Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (total_scale Z z) (v_subset_x v.1 t)).1 (q ((mu v.1 (v_subset_x v.1 t)).2 t))⟩
  · have := (alg _ _ ((choice_q_H_pi_bound _ _).1 (d3 ⊤ subspace_family_trivial.1 _ m0).1).1 ((d3 ⊤ subspace_family_trivial.1 _ m0).2.1 le_top)).2
    rw [← scaled_composite_construction ⊤ subspace_family_trivial _ m0, top_level_sigma_equals_base, d1, d2] at this
    rw [ev_negation_identity, ← this, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ (algebraic_dependence_or_transfer.sub _ sY).1).1
theorem conclusion_from_hypotheses_bundle (a : main_hypotheses_bundle_automorphic_transfer_framework_3) : main_conclusion_conjunction := approx_star a.G.f.height_bound_implies_2 a.G.f.integral_closure_trace a.G.f.group_action_dim_transfer a.G.f.dimension_equals_height a.k.transfer_theta a.b.sym_sub_nonempty

end automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers
