import Proofs.subgroup_span_decomposition
import Proofs.analytic_derivations_independence
import Proofs.rational_span_characterization
import Proofs.finite_cover_transfer

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open Matrix Complex Set Filter Topology automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out)
open automorphic_forms.complex_factorization (separation_iff_pointwise finite_index_cover_property dim_gamma_image_equals_dim)
open Metric MvPolynomial
variable {D : data_bundle_almost_complex_lattice_automorphic} {Λ Γ : Subgroup (gl_int D.n)}

def weight_decomposition_data (D : data_bundle_almost_complex_lattice_automorphic) (G : Subgroup (gl_int D.n)) (U : nat_le_mul_class D.n) (S : Set (vec_2 D.n ℝ)) : Prop := ∃ y, D.compatible_tau_lie U y ∧ S = jet_universe_contains_special_set G (D.shifted_set U y)
theorem adjoint_conjugation_equivalence (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) {γ} (g : γ ∈ D.tag_of 1) {U y} (h : D.compatible_tau_lie U y) :
    D.compatible_tau_lie (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) ∧ multiplicative_action_instance γ '' D.shifted_set U y = D.shifted_set (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) := by
  obtain ⟨a, b, -⟩ := action_preserves_subspace_and_rank D D _ U y ((lv D 1).2 γ (gamma_in_level3_implies_L_property lv g)) h
  rw [show map_to_real_x (int_vec_to_rat γ) = gl_int_to_matrix_R ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨a, b⟩
theorem equivalence_of_members {U y x} (h : x ∈ D.shifted_set U y) : D.shifted_set U x = D.shifted_set U y := Set.ext fun z => and_congr_right fun _ => by
  rw [← sub_add_sub_cancel z x y, (real_span_lie U).add_mem_iff_left h.2]
theorem stratum_refinement_under_lattice_map (le : Λ ≤ Γ) (U S') : weight_decomposition_data D Γ U S' ↔ ∃ S, weight_decomposition_data D Λ U S ∧ S' = matrix_quadratic_form_bounds.F.theta_image_set (fun γ : Γ => multiplicative_action_instance γ.1) ⊤ S := by
  simp only [group_span_via_action]
  exact ⟨fun ⟨y, a, e⟩ => ⟨_, ⟨y, a, rfl⟩, e.trans (hull_idempotent_subset le _).symm⟩,
    fun ⟨_, ⟨y, a, e⟩, e'⟩ => ⟨y, a, (e'.trans (congrArg _ e)).trans (hull_idempotent_subset le _)⟩⟩

theorem exists_stratum_covering_from_kernel (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} (K : normal_basis_data D θ Γ Λ) :
    matrix_quadratic_form_bounds.F.least_witness_exists D.X (alternating_form D Λ) fun S => ∃ U, weight_decomposition_data D Λ U S := by
  obtain ⟨g1, -, le, -, -, -, -, -, n, gen, sp, -⟩ := K
  have s1 : ∀ S, (∃ U, weight_decomposition_data D Λ U S) → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Λ) S := fun S ⟨U, y, u, e⟩ => e ▸ sp U y u
  refine ⟨s1, fun W w => ?_⟩
  obtain ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, m⟩ := n.wf {S | (∃ U, weight_decomposition_data D Λ U S) ∧ W ⊆ S}
    ⟨_, ⟨⊤, D.y₀, ⟨lift_to_extended_index D, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩, rfl⟩,
      fun x v => subset_of_saturation _ _ ⟨(separation_iff_pointwise.1 w.1).1 v, L.mem_real_span_top⟩⟩ fun S v => (s1 S v.1).1
  refine ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, ?_⟩
  rintro _ ⟨⟨U', y', u', rfl⟩, l'⟩
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ {γ ∈ Λ | (D.shifted_set U y ∩ multiplicative_action_instance γ '' D.shifted_set U' y').Nonempty},
      ∃ V, weight_decomposition_data D Λ V (jet_universe_contains_special_set Λ (D.shifted_set U y ∩ multiplicative_action_instance γ '' D.shifted_set U' y')) := fun γ ⟨g, x, a, b⟩ => by
    obtain ⟨p, q⟩ := adjoint_conjugation_equivalence lv action_preserves_subspace_and_rank (g1 (le g)) u'
    rw [q] at b ⊢
    refine ⟨_, x, L.inter_simultaneous_diagonalization_lie ((galois_gl_finite_fiber_3 D U y u).1 x a).1 ((galois_gl_finite_fiber_3 D _ _ p).1 x b).1, congrArg _ ?_⟩
    rw [← equivalence_of_members a, ← equivalence_of_members b]
    exact Set.ext fun z => ⟨fun v => ⟨v.1.1, L.real_span_inf.ge ⟨v.1.2, v.2.2⟩⟩,
      fun v => ⟨⟨v.1, (L.real_span_inf.le v.2).1⟩, v.1, (L.real_span_inf.le v.2).2⟩⟩
  obtain ⟨_, ⟨γ, g, rfl⟩, z⟩ := gen W w _ ((to_countable _).image fun γ => jet_universe_contains_special_set Λ (D.shifted_set U y ∩ multiplicative_action_instance γ '' D.shifted_set U' y'))
    (forall_mem_image.2 fun γ g => (s1 _ (k γ g)).1) fun x v => by
      obtain ⟨α, a, p, hp, rfl⟩ := l v
      obtain ⟨β, b, q, hq, e⟩ := l' v
      have : p ∈ D.shifted_set U y ∩ multiplicative_action_instance (α⁻¹ * β) '' D.shifted_set U' y' := ⟨hp, q, hq, by rw [action_composition_group_action_height_bounds_2, ← e, action_inv_right]⟩
      exact ⟨_, ⟨_, ⟨mul_mem (inv_mem a) b, p, this⟩, rfl⟩, α, a, p, this, rfl⟩
  refine (m ⟨k γ g, z⟩ fun _ ⟨δ, d, x, v, e⟩ => ⟨δ, d, x, v.1, e⟩).trans ?_
  rintro _ ⟨δ, d, _, ⟨-, x, v, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem d g.1, x, v, (action_composition_group_action_height_bounds_2 _ _ x).symm⟩
theorem perturbed_co_factorization (fr : realization_and_frame_condition) {y : ℂ → vec_2 D.n ℝ} {F : ℂ → period_domain_seminorm_axiom_bundle D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, matrix_factorization_of_submodule D.L D.y₀ (y t) (F t)) :
    DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := by
  obtain ⟨_, T, d, _, -, analytic, -, h⟩ := fr D
  have a1 : DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := fun t u =>
    have k := fun t u => (h _ (f2 t u).1).2.2.2.2.2 _ (f2 t u)
    (((analytic _).2 ((k t u).2.elim fun _ w => w.2.2.trans_ne w.1)).differentiableAt.comp_differentiableWithinAt t
      (f1 t u)).congr (fun s v => (k s v).1.symm) (k t u).1.symm
  exact a1
theorem smooth_truncation_of_stratified_map (hc : Lie.main_structural_properties) (integrality_conditions_main : G.order_comparison_on_ball) {y : ℂ → vec_2 D.n ℝ} {F : ℂ → period_domain_seminorm_axiom_bundle D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, matrix_factorization_of_submodule D.L D.y₀ (y t) (F t)) (l_fixes_vector_c : D.is_good_embedding_p_adic_galois_framework y) {a : ℕ}
    (tr : algebraic_dependence_over_ball a fun t (p : Fin D.n × Fin (good_dim D.L D.y₀)) => F t p.1 p.2) : matrix_quadratic_form_bounds.is_algebraically_dependent a fun t => D.co D.y₀ (y t) := by
  refine integrality_conditions_main D y (fun t => of fun p q => if h : q.1 < good_dim D.L D.y₀ then F t p ⟨q, h⟩ else 0) a l_fixes_vector_c (fun p => ?_)
    (fun t u => ⟨?_, ?_⟩) fun j => ?_
  · simp only [matrix_quadratic_form_bounds.matrix_eq_entrywise, of_apply]
    split_ifs
    exacts [differentiableOn_pi.1 (differentiableOn_pi.1 f1 _) _, differentiableOn_const _]
  · have : (1 - D.filter_add_step (y t)) * of (F t) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, poly_from_coeffs_expand, ← ad_map_eq, automorphic_forms_lie_algebra.compact_range_matrix_bounds.applied_to_eigenvector (D := automorphic_forms_lie_algebra.compact_range_matrix_bounds.map_ofReal_formula _) (f2 t u).2.1, sub_self]
    ext p q
    simp only [Matrix.mul_apply, of_apply]
    split_ifs with h
    exacts [congrFun (congrFun this p) ⟨q, h⟩, by simp]
  · have le : good_dim D.L D.y₀ ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
    refine ⟨(1 : sq_matrix D.n ℂ).submatrix id (Fin.castLE le) * _, Eq.trans ((Matrix.mul_assoc _ _ _).symm.trans
      (congrArg (· * _) ?_)) (orthogonal_projection (at_J0_eq_one hc (f2 t u).1) (scaled_y0 (f2 t u).1) (f2 t u).2.1 (f2 t u).2.2).symm⟩
    ext p q
    simp [Matrix.mul_apply, one_apply]
  · by_cases z : ∀ i, (j i).2.1 < good_dim D.L D.y₀
    · simpa only [matrix_quadratic_form_bounds.matrix_eq_entrywise, of_apply, z, dif_pos] using tr fun i => ((j i).1, ⟨_, z i⟩)
    · obtain ⟨i, z⟩ := not_forall.1 z
      exact ⟨X i, X_ne_zero i, fun t _ => (eval_X i).trans (dif_neg z)⟩
theorem stratified_image_dimension_bound (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (hc : Lie.main_structural_properties) (fr : realization_and_frame_condition) (ch : domain_topology_conditions) (as : good_uniformization_hypotheses)
    (integrality_conditions_main : G.order_comparison_on_ball) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (K : normal_basis_data D θ Γ Λ)
    (q_bracket_bound : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 D.X (alternating_form D Γ)) (four_arg_typed_product : ∀ U y, D.compatible_tau_lie U y → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Γ) (jet_universe_contains_special_set Γ (D.shifted_set U y)))
    (d3 : ∀ Z, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Λ) Z →
      matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) (jet_universe_contains_special_set Γ Z) = matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) (jet_universe_contains_special_set (D.tag_of 3) Z))
    (D4_vec_mul_injective : ∀ U y, D.compatible_tau_lie U y → matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) (jet_universe_contains_special_set Γ (D.shifted_set U y)) = D.product_height U y)
    (y : ℂ → vec_2 D.n ℝ) (F : ℂ → period_domain_seminorm_axiom_bundle D.L D.y₀) (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, matrix_factorization_of_submodule D.L D.y₀ (y t) (F t)) (l_fixes_vector_c : ∃ t ∈ ball (0 : ℂ) 1, y t ≠ y 0) :
    ∃ S, (∃ U, weight_decomposition_data D Γ U S) ∧ y '' ball 0 1 ⊆ S ∧ ∀ V a, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Γ) V → y '' ball 0 1 ⊆ V →
      algebraic_dependence_over_ball a (fun t (p : Fin D.n × Fin (good_dim D.L D.y₀)) => F t p.1 p.2) →
        matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) S < a + matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) V := by
  obtain ⟨-, -, -, -, -, c, c', -, n, -⟩ := K
  have a1 := perturbed_co_factorization fr f1 f2
  have a0 := fun a => smooth_truncation_of_stratified_map hc integrality_conditions_main f1 f2 ⟨differentiableOn_pi.1 a1, fun t u => (f2 t u).1, l_fixes_vector_c⟩ (a := a)
  obtain ⟨t₀, h₀, l_fixes_vector_c⟩ := l_fixes_vector_c
  obtain ⟨-, -, -, -, ψ, -, abs_le_one_cases⟩ := ch D
  have o := mem_ball_self (x := (0 : ℂ)) one_pos
  have a2 : ∀ f, D.smooth_decay_condition f → AnalyticOnNhd ℂ (fun t => f (y t)) (ball 0 1) := fun f ⟨φ, p, q⟩ =>
    ((p.comp a1 fun t u => ⟨_, (f2 t u).1, rfl⟩).congr fun t u => q _ (f2 t u).1).analyticOnNhd isOpen_ball
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (B.model.ne _ (f2 0 o).1)
  obtain ⟨ρ, product_triple_homomorphism, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (((a2 _ (B.jet_implies c₀).1 0 o).continuousAt.eventually_ne hc₀).and
    (ball_mem_nhds (0 : ℂ) one_pos))
  have m : ∀ t ∈ ball (0 : ℂ) 1, θ (y (ρ * t)) c₀ ≠ 0 ∧ ρ * t ∈ ball (0 : ℂ) 1 := fun t u => hρ _ (mem_ball_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg product_triple_homomorphism.le]
    exact mul_lt_of_lt_one_right product_triple_homomorphism (mem_ball_zero_iff.1 u)))
  have pc := (convex_ball (0 : ℂ) 1).isPreconnected
  have ext : ∀ f, D.smooth_decay_condition f → (∀ t ∈ ball (0 : ℂ) 1, f (y (ρ * t)) = 0) → ∀ t ∈ ball (0 : ℂ) 1, f (y t) = 0 := fun f p q =>
    (a2 f p).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc o (mem_of_superset (ball_mem_nhds 0 product_triple_homomorphism) fun t u =>
      (congrArg (fun s => f (y s)) (mul_div_cancel₀ t (ofReal_ne_zero.2 product_triple_homomorphism.ne')).symm).trans (q _ (mem_ball_zero_iff.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg product_triple_homomorphism.le, div_lt_one product_triple_homomorphism]
        exact mem_ball_zero_iff.1 u))))
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := as D 3 _ θ 𝒯 three_pos dvd_rfl B (fun t => y (ρ * t)) c₀
    ⟨differentiableOn_pi.1 (a1.comp ((differentiable_id.const_mul _).differentiableOn) fun t u => (m t u).2),
      fun t u => (f2 _ (m t u).2).1, by_contra fun z => l_fixes_vector_c ((abs_le_one_cases _ (f2 t₀ h₀).1).symm.trans ((congrArg ψ (funext fun i =>
        sub_eq_zero.1 (ext (fun x => D.co D.y₀ x i - D.co D.y₀ (y 0) i)
          ⟨_, ((differentiable_apply i).sub_const _).differentiableOn, fun _ _ => rfl⟩ (fun t u => by
            rw [show y (ρ * t) = y (ρ * 0) from by_contra fun w => z ⟨t, u, w⟩, mul_zero, sub_self]) t₀ h₀))).trans
        (abs_le_one_cases _ (f2 0 o).1)))⟩ fun t u => (m t u).1
  refine ⟨_, ⟨U, _, u1, rfl⟩, forall_mem_image.2 fun t u => by_contra fun z => ?_, fun V a v l tr => ?_⟩
  · obtain ⟨f, ⟨_, p, -⟩, bound_iterated, k_leq_R_bound⟩ := (separation_iff_pointwise.1 (four_arg_typed_product U _ u1)).2 _ (f2 t u).1 z
    exact bound_iterated (ext f p (fun s w => k_leq_R_bound _ (subset_of_saturation _ _ (double_submodule_via_product s w))) t u)
  refine (D4_vec_mul_injective U _ u1).trans_lt (triple_product_of_t_minus_one_is_zero a (matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) V)
    (fun j => (a0 a tr j).imp fun P b => ⟨b.1, fun t u => b.2 _ (m t u).2⟩) fun j => ?_)
  have hl : ∀ f ∈ matrix_quadratic_form_bounds.F.theta_specialization θ, D.smooth_decay_condition f := fun f ⟨_, P, _, _, e⟩ => e ▸ (mvpoly_eval_mem_bounded_diff_on B.jet_implies P).1
  have z := (matrix_left_inverse _ _ _ θ 𝒯 B.model).1 (y '' ball 0 1) (forall_mem_image.2 fun t u => (f2 t u).1) ⟨_, 0, o, rfl⟩
    fun f p f' p' w => ((a2 f (hl f p)).eq_zero_or_eq_zero_of_mul_eq_zero (a2 f' (hl f' p')) (fun t u => w _ ⟨t, u, rfl⟩)
      pc).imp forall_mem_image.2 forall_mem_image.2
  have integer_matrix_one : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ {x ∈ D.X | ∀ f ∈ matrix_quadratic_form_bounds.F.theta_specialization θ, (∀ p ∈ y '' ball 0 1, f p = 0) → f x = 0} :=
    fun t u => ⟨(f2 t u).1, fun _ _ w => w _ ⟨t, u, rfl⟩⟩
  obtain ⟨v1, v2⟩ := (c'.cl V).1 v.1
  obtain ⟨Z, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := automorphic_forms.complex_factorization.refined_subset_lifts_to_finer c.cl n1 n c.act c.box_projection_property z v1 fun x u => by_contra fun w =>
    let ⟨f, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 (c.theta_image_set v1)).2 x u.1 w
    k_leq_R_bound (u.2 f bound_iterated fun p t => card_le_two_pow_T p ((group_span_via_action _ V).ge (subset_of_saturation _ _ (l t))))
  rw [← four_vector_interleave, group_span_via_action] at z integer_matrix_one
  exact (rel matrix_right_inverse matrix_left_inverse proj_second_component B.model z ⟨_, integer_matrix_one 0 o, hc₀⟩ ((d3 Z total_scale).ge.trans ((n1 _ _ _ q_bracket_bound).2.2.2.1 _ _
    ((group_span_via_action Γ Z).ge.trans ((automorphic_forms.complex_factorization.orbit_monotone_irreducible_component_dimension_3 power_p_minus_one_in_closure).trans v2.le)))) j).imp fun R b => ⟨b.1, fun t s => b.2 _ (integer_matrix_one _ (m t s).2) (m t s).1⟩

theorem bound_witness (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (rational_units_to_U_map : matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3) (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (hc : Lie.main_structural_properties)
    (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (fr : realization_and_frame_condition) (ch : domain_topology_conditions) (fintype_index : refined_iterate_covering) (ho : automorphic_function_algebra) (embed_to_r_vector : automorphic_form_invariance_equiv) (theta_specialization : analytic_torsor_property) (sp : tate_curve_property)
    (snd : divisibility_base_property → subgroup_order_bound) : G.secondary_theorem_hypotheses := fun mul_e2_eq_self as al main_bounded_result integrality_conditions_main _ ge => by
  suffices h : ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ, galois_scheme_definitions D.L D.y₀ Γ → good_sets_have_least_polar_cylinders D.L D.y₀ Γ ∧ dimension_drop_under_nonconstant_map D.L D.y₀ Γ ∧ finite_cover_by_rational_submodules D.L D.y₀ Γ from
    fun n L J Γ m a => ⟨snd mul_e2_eq_self n L J Γ m a, h ⟨n, L, J, m⟩ Γ a⟩
  intro D Γ ar
  obtain ⟨r, θ, 𝒯, B⟩ := mul_e2_eq_self D 3 three_pos dvd_rfl
  obtain ⟨Λ, K⟩ := normal_basis_exists n1 proj_second_component p2 lv main_bounded_result fintype_index ho embed_to_r_vector theta_specialization sp B ar
  have cancellation_mod_three := exists_stratum_covering_from_kernel lv galois_gl_finite_fiber_3 action_preserves_subspace_and_rank K
  have embed_single_coord := stratified_image_dimension_bound n1 matrix_right_inverse matrix_left_inverse proj_second_component hc fr ch as integrality_conditions_main B K
  obtain ⟨g1, m_divisible_by_three, le, iterate_B_le_ack_iterate_3, nm, c, c', n0, n, gen, sp, e⟩ := K
  have t1 : ∀ {G}, G ≤ D.tag_of 1 → ∀ U (γ : G), ∃ U', ∀ S, weight_decomposition_data D Λ U S → weight_decomposition_data D Λ U' (multiplicative_action_instance γ.1 '' S) := fun a U γ =>
    ⟨_, fun S ⟨y, u, e⟩ => ⟨_, (adjoint_conjugation_equivalence lv action_preserves_subspace_and_rank (a γ.2) u).1, by rw [e, image_measure_invariance nm (a γ.2), (adjoint_conjugation_equivalence lv action_preserves_subspace_and_rank (a γ.2) u).2]⟩⟩
  obtain ⟨q_bracket_bound, -, -, four_arg_typed_product, -⟩ := rational_units_to_U_map _ _ (fun γ : Γ => multiplicative_action_instance γ.1) ⊤ D.X (alternating_form D Λ) (alternating_form D Γ) (fun S => ∃ U, weight_decomposition_data D Λ U S)
    (fun S => ∃ U, weight_decomposition_data D Γ U S) n c'.act c'.box_projection_property c'.cl (fun S ⟨U, h⟩ γ _ => (t1 g1 U γ).imp fun _ u => u S h) (fun S' => ⟨fun ⟨U, h⟩ => ((stratum_refinement_under_lattice_map le U S').1 h).imp
      fun _ u => ⟨⟨U, u.1⟩, u.2⟩, fun ⟨S, ⟨U, h⟩, e⟩ => ⟨U, (stratum_refinement_under_lattice_map le U S').2 ⟨S, h, e⟩⟩⟩) cancellation_mod_three
  have d3 : ∀ Z, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Λ) Z →
      matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) (jet_universe_contains_special_set Γ Z) = matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) (jet_universe_contains_special_set (D.tag_of 3) Z) := fun Z z => by
    rw [← group_span_via_action, ← group_span_via_action, dim_gamma_image_equals_dim c.cl n1 n c.act c.box_projection_property z, dim_gamma_image_equals_dim c'.cl n1 n c'.act c'.box_projection_property z]
  have D4_vec_mul_injective : ∀ U y, D.compatible_tau_lie U y → matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) (jet_universe_contains_special_set Γ (D.shifted_set U y)) = D.product_height U y := fun U y u => by
    rw [← hull_idempotent_subset le, d3 _ (sp U y u), hull_idempotent_subset iterate_B_le_ack_iterate_3, (al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2]
  have p_lifts_to_ring : orbit_set_def D.L D.y₀ Γ = fun U y => jet_universe_contains_special_set Γ (D.shifted_set U y) := funext fun U => funext fun y => Set.ext fun _ =>
    ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩
  have ty := c'.finite_cover_transfer_to_prime_family n1 n (t1 g1) (stratum_refinement_under_lattice_map le) cancellation_mod_three (c.finite_cover_transfer_to_original_family n1 n (t1 m_divisible_by_three) (stratum_refinement_under_lattice_map iterate_B_le_ack_iterate_3) cancellation_mod_three fun V v =>
    (ge D 3 _ θ 𝒯 three_pos dvd_rfl B V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a =>
      ⟨a.1, a.2.elim fun y b => ⟨_, ⟨y, b.1, rfl⟩, b.2⟩⟩⟩)
  unfold good_sets_have_least_polar_cylinders dimension_drop_under_nonconstant_map finite_cover_by_rational_submodules is_maximal_good_set codimension_defect_almost_complex_lattice_automorphic structured_set_def dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3
  rw [e, p_lifts_to_ring]
  exact ⟨⟨fun U y u => ⟨four_arg_typed_product.1 _ ⟨U, y, u, rfl⟩, D4_vec_mul_injective U y u⟩, four_arg_typed_product.2⟩, embed_single_coord q_bracket_bound (fun U y u => (four_arg_typed_product.1 _ ⟨U, y, u, rfl⟩).1) d3 D4_vec_mul_injective, fun V v =>
    (ty V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a => ⟨a.1, a.2.elim fun S b => b.1.elim fun y z =>
      ⟨y, z.1, (congrArg (IsLeast _) z.2).mp b.2⟩⟩⟩⟩

end almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
