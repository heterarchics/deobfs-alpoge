import Proofs.cofinite_growth_conclusion
import Proofs.lie_subalgebra_fiber_membership

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.truncation_cone_approximation
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework Set Module
open automorphic_transfer_framework.augmented_filter_structure hiding up
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization presentation_data_descent_data_frobenius_lifting filter_structure_irreducible_component_dimension_3 unit_avoidance_subset)
open theta_series_lie_algebra.siegel_parabolic_covering (v_subset_x F_equivalence_transfer)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r M : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {Γ : Subgroup (gl_int n)}

theorem lt_def_2 {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} (e : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓖) :
    matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 = matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓖 ∧ matrix_quadratic_form_bounds.F.dim X 𝓕 = matrix_quadratic_form_bounds.F.dim X 𝓖 ∧ (filter_structure_irreducible_component_dimension_3 X 𝓖 → filter_structure_irreducible_component_dimension_3 X 𝓕) := by
  have e1 : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 = matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓖 := by unfold matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3; rw [e]
  have e2 : matrix_quadratic_form_bounds.F.irreducible_chain_indices X 𝓕 = matrix_quadratic_form_bounds.F.irreducible_chain_indices X 𝓖 := by unfold matrix_quadratic_form_bounds.F.irreducible_chain_indices; rw [e1]
  exact ⟨e1, by unfold matrix_quadratic_form_bounds.F.dim; rw [e2], fun n => ⟨by rw [e]; exact n.empty, by rw [e]; exact n.union, by rw [e]; exact n.wf,
    by rw [e2]; exact n.bdd⟩⟩
theorem sigma_maps_into_ball (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) : ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
theorem top_level_sigma_equals_base : automorphic_transfer_framework.h_omega_set D μ₀ ⊤ = automorphic_transfer_framework.affine_set D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun _ => trivial
theorem mem_open_map_mul (embed_to_r_vector : separation_and_eigenvalue_conditions) (p : μ₀ ∈ automorphic_transfer_framework.special_mu_set D) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (gp : e.arithmetic_group_condition_automorphic_transfer_framework M Γ) {κ : Type} [Fintype κ] {θ : B.P r → κ → ℂ} {𝒯}
    (product_height : presentation_data_descent_data_frobenius_lifting (B.X r) θ 𝒯) (par : ∀ x ∈ B.X r, ∀ z ∈ B.X r, valid_params_probabilistic_independence_bounds (θ x) (θ z) ↔ z ∈ augmented_filter_structure.jet_universe_contains_special_set M (shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) x))
    (sf : ∀ x ∈ B.X r, x ∈ shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) x) (cS : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization θ) (augmented_filter_structure.jet_universe_contains_special_set M (e.σ '' automorphic_transfer_framework.affine_set D μ₀)))
    (measurable_set_inclusion_from_theta_theta_operator_algebra_3 : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (theta_specialization fun μ => θ (e.σ μ)) W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (tempered_analytic_functions D μ₀) W)
    (weight_ker_subgroup : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (theta_specialization fun μ => θ (e.σ μ)) W) :
    presentation_data_descent_data_frobenius_lifting (automorphic_transfer_framework.affine_set D μ₀) (fun μ => θ (e.σ μ)) 𝒯 ∧
      matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (theta_specialization fun μ => θ (e.σ μ)) := by
  have m := sigma_maps_into_ball e
  have hl := (((embed_to_r_vector _ D μ₀ p Γ gp.1).1 (automorphic_transfer_framework.affine_set D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2
  refine ⟨⟨fun μ u => product_height.ne _ (m μ u), fun μ u => product_height.Z_F_family _ (m μ u), fun x x0 x1 c0_prime_bound => ?_⟩, funext fun W => propext ⟨weight_ker_subgroup W, fun c =>
    ((embed_to_r_vector _ D μ₀ p Γ gp.1).1 W).2 ⟨measurable_set_inclusion_from_theta_theta_operator_algebra_3 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := hl.le ⟨x, v_subset_x c u, q⟩
      (F_equivalence_transfer c (v_subset_x c u) v ((par _ (m x (v_subset_x c u)) _ (m y v)).2 ((gp.2.2 x (v_subset_x c u) y v).2.2 q))).2 u)
        fun x u => ⟨x, u, good_tuple_structure_polynomial_representation_and_determinant_solvers.equiv_reflexive_equivariant_group_action_invariance x⟩⟩⟩⟩
  obtain ⟨τ, t, s, s0, rfl⟩ := product_height.image x x0 x1 fun k P h z => c0_prime_bound k P h fun μ u => z _ (m μ u)
  obtain ⟨T, T1, iterated_tower_bounds⟩ := cS
  have o : τ ∈ augmented_filter_structure.jet_universe_contains_special_set M (e.σ '' automorphic_transfer_framework.affine_set D μ₀) := iterated_tower_bounds.ge ⟨t, fun f v => by
    obtain ⟨k, P, h, -, rfl⟩ := T1 v
    have := c0_prime_bound k P h fun μ u => (iterated_tower_bounds.le (element_in_closure ⟨μ, u, rfl⟩)).2 _ v
    rwa [theta_series_lie_algebra.hom_preserves_smul h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)] at this⟩
  obtain ⟨γ, b, δ, b', _, ⟨μ, u, rfl⟩, q⟩ := o
  obtain ⟨s', h_coefficient_update, e'⟩ := (par _ (m μ u) _ t).2 ⟨γ, b, δ, b', _, sf _ (m μ u), q⟩
  exact ⟨μ, u, s * s', mul_ne_zero s0 h_coefficient_update, by rw [e', mul_smul]⟩
theorem sub_bot_is_bot : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds (⊥ : theta_series_lie_algebra.Sub r) := fun S u => by rw [show S = 0 from u]; exact isSymm_zero
def extend_to_bot_rep (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) : embedding_data_automorphic_transfer_framework D.bot_2 μ₀ r B ⊥ :=
  ⟨e.ρ, e.α, e.σ, ⟨sub_bot_is_bot, fun _ => ⟨fun h => ⟨0, zero_mem _, ((LieSubalgebra.mem_bot _).1 (bot_le_lie_ideal a ⊥ h)).trans (map_zero _).symm⟩,
    fun ⟨x, u, h⟩ => by rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.commutator_x, e.inj, e.pt, e.col, e.energy_vector⟩
theorem orbit_triviality (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) {x z : B.P r} (hp : x ∈ B.X r) (v : z ∈ shifted_set (theta_series_lie_algebra.pair_well_formed g (⊥ : theta_series_lie_algebra.Sub r), ⊥) x) : z = x := by
  obtain ⟨v1, v2⟩ := (orbit_under_symmetric_subspace a from_a sub_bot_is_bot hp).1 v
  obtain ⟨S, s1, s2⟩ := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ hp.1).2.2.2.2.2 _ sub_bot_is_bot).2.2.2.le v1
  have : S = 0 := by simpa [theta_series_lie_algebra.extend_scalars_submodule_theta_series_lie_algebra] using s1
  exact Prod.ext (by rw [s2, this]; simp [theta_series_lie_algebra.corner_pair]) v2

theorem dimension_shift_under_extension (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) (mul_e2_eq_self : divisibility_base_property) (l1 : dimension_and_lattice_properties) (emb : embedding_existence_automorphic_transfer_framework) (h_dim_eval : weight_inclusion) (embed_to_r_vector : separation_and_eigenvalue_conditions) (grp : ring_structure_axiom) (measurable_set_inclusion_from_theta_theta_operator_algebra_3 : theta_function_space_inclusion) (weight_ker_subgroup : gamma_function_space_inclusion)
    (mod : property_existence_and_separation) (alg : property_dimension_bound) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (p : μ₀ ∈ automorphic_transfer_framework.special_mu_set D) : ∃ Γ₀, automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ₀ ∧
      filter_structure_irreducible_component_dimension_3 (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ₀) ∧ filter_structure_irreducible_component_dimension_3 (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ₀) ∧ ∃ c, ∀ W,
        matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ₀) W → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ₀) W →
          matrix_quadratic_form_bounds.F.dim (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ₀) W = matrix_quadratic_form_bounds.F.dim (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ₀) W + c := by
  classical
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.tag_of (good_tuple_structure_polynomial_representation_and_determinant_solvers.tag_of (good_tuple_structure_polynomial_representation_and_determinant_solvers.tag_of (weighted_matrix_sum g) (grp n D μ₀ p g r B 𝔲 e)) (good_tuple_structure_polynomial_representation_and_determinant_solvers.tag_of (measurable_set_inclusion_from_theta_theta_operator_algebra_3 g) (weight_ker_subgroup g)))
    (good_tuple_structure_polynomial_representation_and_determinant_solvers.tag_of (good_tuple_structure_polynomial_representation_and_determinant_solvers.tag_of (mod g) (alg g)) (a.b.sym_sub_nonempty g))
  have ad_J_is_idempotent_cubed := dvd_mul_right 3 M
  obtain ⟨⟨⟨weighted_matrix_sum, Γ₀, gp⟩, measurable_set_inclusion_from_theta_theta_operator_algebra_3, weight_ker_subgroup⟩, ⟨mod, alg⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨_, θ, 𝒯, bs⟩ := mul_e2_eq_self B.D _ (mul_pos three_pos M0) ad_J_is_idempotent_cubed
  obtain ⟨l1, choice_q_H_pi_bound⟩ := l1 g r B
  have sf := fun 𝔲 y x h => ((choice_q_H_pi_bound _ _).2 (l1 𝔲 y x h).2.1).1
  have K : ∀ (D : theta_structure_torus_fourier_theta_series n) 𝔲 (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (𝒟 : theta_series_lie_algebra.cell_lifting_data g r (3 * M) 𝔲), μ₀ ∈ automorphic_transfer_framework.special_mu_set D → e.arithmetic_group_condition_automorphic_transfer_framework (3 * M) Γ₀ →
      ((∃ 𝒯, presentation_data_descent_data_frobenius_lifting (automorphic_transfer_framework.affine_set D μ₀) (fun μ => slice_by_index 𝒟.θ θ (e.σ μ)) 𝒯) ∧
        matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ₀) = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (theta_specialization fun μ => slice_by_index 𝒟.θ θ (e.σ μ))) ∧
      ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀, shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) (e.σ μ) ⊆ e.σ '' automorphic_transfer_framework.affine_set D μ₀ := fun D 𝔲 e 𝒟 p gp => by
    obtain ⟨⟨hl_bound, product_height⟩, par⟩ := mod r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs
    have d3 := (h_dim_eval n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ fun _ _ _ _ => trivial
    rw [top_level_sigma_equals_base] at d3
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := d3 μ₀ (mem_connectedComponentIn p)
    have cS := (alg r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs _ _ ((choice_q_H_pi_bound _ _).1 matrix_right_inverse).1 (matrix_left_inverse le_top)).1.1
    rw [unit_shift_lemma] at cS
    obtain ⟨q_bracket_bound, pm_identity⟩ := mem_open_map_mul embed_to_r_vector p e gp product_height par (sf 𝔲 e.witt_trunc_lift.1) cS (measurable_set_inclusion_from_theta_theta_operator_algebra_3 r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs n D μ₀ e Γ₀ p gp)
      (weight_ker_subgroup r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs n D μ₀ e Γ₀ p gp)
    refine ⟨⟨⟨_, q_bracket_bound⟩, pm_identity⟩, fun μ u => ?_⟩
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := d3 μ u
    have := (((choice_q_H_pi_bound _ _).2 (l1 𝔲 e.witt_trunc_lift.1 _ (sigma_maps_into_ball e μ u)).2.1).2.2.2 _ ((choice_q_H_pi_bound _ _).1 matrix_right_inverse).1).2.1
    rw [inf_eq_left.2 (show (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) ≤ e.lie_subalgebra_from_embedding ⊤ from ⟨matrix_left_inverse le_top, bot_le⟩)] at this
    exact this.le.trans (inter_subset_right.trans unit_shift_lemma.le)
  have m := sigma_maps_into_ball e
  obtain ⟨𝒟⟩ := mu r 𝔲 e.witt_trunc_lift.1
  obtain ⟨ball_data⟩ := mu r ⊥ sub_bot_is_bot
  obtain ⟨⟨⟨h_main_conditions, m₁⟩, e₁⟩, w₁⟩ := K D 𝔲 e 𝒟 p gp
  obtain ⟨⟨⟨h_homogeneous_6, m₀⟩, e₀⟩, -⟩ := K D.bot_2 ⊥ (extend_to_bot_rep a e) ball_data p ⟨gp.1, gp.2.1, fun μ u μ' u' => ⟨(gp.2.2 μ u μ' u').1,
    (Eq.to_iff (congrArg (fun Z => e.σ μ' ∈ augmented_filter_structure.jet_universe_contains_special_set (3 * M) Z) (eq_singleton_iff_unique_mem.2
      ⟨sf ⊥ sub_bot_is_bot _ (m μ u), fun z v => orbit_triviality a from_a (m μ u) v⟩))).trans (gp.2.2 μ u μ' u').1⟩⟩
  change presentation_data_descent_data_frobenius_lifting (automorphic_transfer_framework.affine_set D μ₀) (fun μ => slice_by_index ball_data.θ θ (e.σ μ)) h_homogeneous_6 at m₀
  change matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ₀) = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (theta_specialization fun μ => slice_by_index ball_data.θ θ (e.σ μ)) at e₀
  refine ⟨Γ₀, gp.1, (lt_def_2 e₁).2.2 (a.G.f.dimension_equals_height _ _ _ _ _ m₁).1, (lt_def_2 e₀).2.2 (a.G.f.dimension_equals_height _ _ _ _ _ m₀).1, finrank ℚ 𝔲, fun W c w => ?_⟩
  have hl := (((embed_to_r_vector _ D μ₀ p Γ₀ gp.1).1 W).1 c).2
  rw [(lt_def_2 e₀).1] at w
  rw [e₁] at c
  rw [(lt_def_2 e₀).2.1, (lt_def_2 e₁).2.1]
  obtain ⟨t₀, g₀⟩ := finite_index_covering_point a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := finite_index_covering_point a.G a.k m₁
  obtain ⟨s, c'⟩ := ((a.G.f.valuation_bounds_3 _ _ _ _).1 W c).1
  obtain ⟨_, _, K, -, matrix_left_inverse, unit_shift_lemma, -, -, bounded_isotropic_set_cardinality⟩ := theta_series_lie_algebra.alg_closed_countable_extension (s ∪ (t₀ ∪ t₁))
  simp only [Finset.coe_union, Set.union_subset_iff] at bounded_isotropic_set_cardinality
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := (a.G.f.lie_adjoint_bilinear_forms _ _ _ _ _ m₀).1 W K w (Set.countable_coe_iff.1 unit_shift_lemma)
  have hq := (pm_identity q_bracket_bound).1
  obtain ⟨bad_prime_condition, matrix_auxiliary_linear_relation_existence⟩ := (weighted_matrix_sum r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ bs).2.1 K
  obtain ⟨bounded_rational_combination, wirtinger_coefficients⟩ := (weighted_matrix_sum r ⊥ ball_data ad_J_is_idempotent_cubed B _ _ _ bs).2.1 K
  have lo : ∀ {κ : Type} (Θ : B.P r → κ → ℂ), ∀ μ ∈ automorphic_transfer_framework.affine_set D μ₀,
      μ ∈ unit_avoidance_subset (automorphic_transfer_framework.affine_set D μ₀) (fun μ => Θ (e.σ μ)) K q ↔ e.σ μ ∈ unit_avoidance_subset (B.X r) Θ K (e.σ q) := fun Θ μ u =>
    ⟨fun h => ⟨m μ u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩,
      fun h => ⟨u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩⟩
  have i0 := theta_series_lie_algebra.trunc_sub_x ((bounded_rational_combination _).2 ⟨theta_series_lie_algebra.fiber_is_in_equivalence_class _ _ _ (e.σ q), fun x u z v => (orbit_triviality a from_a u.1 v).symm ▸ u⟩) (theta_series_lie_algebra.element_in_own_fiber _ _ (m q hq))
  have i_two_ge_one := theta_series_lie_algebra.trunc_sub_x ((bad_prime_condition _).1 (theta_series_lie_algebra.fiber_is_in_equivalence_class _ _ _ (e.σ q))).1 (theta_series_lie_algebra.element_in_own_fiber _ _ (m q hq))
  have j : unit_avoidance_subset (automorphic_transfer_framework.affine_set D μ₀) (fun μ => slice_by_index ball_data.θ θ (e.σ μ)) K q ⊆ unit_avoidance_subset (automorphic_transfer_framework.affine_set D μ₀) (fun μ => slice_by_index 𝒟.θ θ (e.σ μ)) K q :=
    fun μ u => (lo _ μ u.1).2 (i_two_ge_one (i0 ((lo _ μ u.1).1 u)))
  have j' := theta_series_lie_algebra.trunc_sub_x (theta_series_lie_algebra.uniform_eqicontinuity_widen_family (Subfield.closure_le.2 bounded_isotropic_set_cardinality.1) c') q_bracket_bound
  have r1 := (matrix_auxiliary_linear_relation_existence _ (m q hq)).2.2 fun z v => by
    obtain ⟨μ, u, rfl⟩ := w₁ q hq v
    exact i0 ((lo _ μ u).1 (pm_identity (hl.le ⟨q, q_bracket_bound, (gp.2.2 q hq μ u).2.1 (element_in_closure v)⟩)))
  have height_zero_real := wirtinger_coefficients _ (m q hq)
  have d0 := (g₀ K matrix_left_inverse bounded_isotropic_set_cardinality.2.1 q hq).2
  have d1 := (g₁ K matrix_left_inverse bounded_isotropic_set_cardinality.2.2 q hq).2
  rw [← pm_identity.antisymm (j.trans j')] at d0
  rw [← (pm_identity.trans j).antisymm j'] at d1
  rw [finrank_bot, add_zero] at height_zero_real
  exact d0.trans ((height_zero_real.1.antisymm height_zero_real.2.1).trans (r1.trans (congrArg (· + _) d1.symm)))

end diophantine_approximation_bounds_7.truncation_cone_approximation
