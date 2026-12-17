import Proofs.automorphic_approximation_transfer
import Proofs.coprod_block_matrix
import Proofs.equivariance_antisymmetric_forms
import Proofs.coproduct_map_properties
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace automorphic_transfer_framework.D
open Matrix Module almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L
open almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups (threshold_count good_config_implies_basis main_structure_graded_algebra_evaluation_complex lie_algebra_basis_structure structure_equiv_lift coord_rat_to_real coord_int_to_rat int_to_real_matrix_map matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates)
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J anti_commuting_with_J symm_implies cast_to_complex omega_is_good toR approx_mod_integer compatible_data p_adic_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem from_y (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : existence_of_structure_for_D := fun g D =>
  let ⟨transfer_structure_transfer_structure_and_integral_closure, ρ, π, s⟩ := y.zero_is_symplectic g
  let ⟨E, e, p⟩ := y.pd transfer_structure_transfer_structure_and_integral_closure D
  ⟨⟨D, transfer_structure_transfer_structure_and_integral_closure, E, ρ, π, e, s, p⟩, rfl⟩

theorem from_a (a : main_hypotheses_bundle_automorphic_transfer_framework_3) : submodule_correspondence_property := by
  rintro g D _ π s
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  have i : Function.Injective (threshold_count ℝ b) := h.coord_injective
  have ex : ∀ U, D.Sub U → ∃ 𝔥 : matrix_quadratic_form_bounds.Lie g, anti_commuting_with_J 𝔥 ∧ U = 𝔥.toSubmodule.comap (threshold_count ℚ b) := fun U u =>
    ⟨⟨U.map (threshold_count ℚ b), by rintro _ _ ⟨x, p, rfl⟩ ⟨x', p', rfl⟩; exact ⟨_, u x p x' p', h.commutator_x x x'⟩⟩,
      by rintro _ ⟨x, -, rfl⟩; exact h.coord_is_special x, (Submodule.comap_map_eq_of_injective h.coord_injective U).symm⟩
  have sub : ∀ 𝔥 : matrix_quadratic_form_bounds.Lie g, D.Sub (𝔥.toSubmodule.comap (threshold_count ℚ b)) := fun 𝔥 x p x' p' => by
    show threshold_count ℚ b _ ∈ 𝔥
    rw [h.commutator_x]; exact 𝔥.lie_mem p p'
  have mp : ∀ 𝔥 : matrix_quadratic_form_bounds.Lie g, anti_commuting_with_J 𝔥 → (real_span_lie (𝔥.toSubmodule.comap (threshold_count ℚ b))).map (threshold_count ℝ b) = matrix_quadratic_form_bounds.real_span_lie 𝔥 := fun 𝔥 q => by
    rw [real_span_lie, Submodule.map_span, Set.image_image]
    refine congrArg _ (Set.ext fun Y => ⟨?_, ?_⟩)
    · rintro ⟨x, p, rfl⟩; exact ⟨_, p, coord_rat_to_real x⟩
    · rintro ⟨A, p, rfl⟩
      obtain ⟨x, rfl⟩ := h.coord_surjective_onto_special (q A p)
      exact ⟨x, p, (coord_rat_to_real x).symm⟩
  have m : ∀ 𝔥 : matrix_quadratic_form_bounds.Lie g, anti_commuting_with_J 𝔥 → ∀ y, (2 : ℝ) • threshold_count ℝ b y ∈ matrix_quadratic_form_bounds.real_span_lie 𝔥 ↔ y ∈ real_span_lie (𝔥.toSubmodule.comap (threshold_count ℚ b)) := fun 𝔥 q y => by
    rw [Submodule.smul_mem_iff _ two_ne_zero, ← mp 𝔥 q]
    exact ⟨fun ⟨z, p, e⟩ => i e ▸ p, fun p => ⟨y, p, rfl⟩⟩
  refine ⟨ex, fun τ t => ⟨?_, fun 𝔥 q => ⟨?_, Set.ext fun y => ⟨?_, fun u => ?_⟩, ?_⟩⟩⟩
  · obtain ⟨l, l'⟩ := (a.G.f.analytic_coord_subalg_2 g).2.2.2.2 τ t
    refine le_antisymm (sInf_le ⟨sub _, (m _ l.2.1 _).1 (h.cast_to_complex τ t ▸ l.2.2)⟩) ?_
    obtain ⟨-, u, v⟩ := projection_satisfies_relation (h.bij.1 t)
    obtain ⟨𝔥, q, e⟩ := ex _ u
    rw [e] at v ⊢
    exact Submodule.comap_mono (l' 𝔥 (h.cast_to_complex τ t ▸ (m _ q _).2 v))
  · have e : ∀ x, cast_to_complex τ * toR (threshold_count ℚ b x) - toR (threshold_count ℚ b x) * cast_to_complex τ = (2 : ℝ) • threshold_count ℝ b (ad D.L ℝ (π τ) *ᵥ int_to_rat_coe x) := fun x => by
      rw [h.commutator_x, coord_rat_to_real, h.cast_to_complex τ t, smul_sub, smul_mul_assoc, mul_smul_comm]
    refine ⟨fun n => ⟨h.bij.1 t, sub _, fun x p => (m _ q _).1 (e x ▸ n.2.2 _ p)⟩, fun n => ⟨t, q, fun A p => ?_⟩⟩
    obtain ⟨x, rfl⟩ := h.coord_surjective_onto_special (q A p)
    exact e x ▸ (m _ q _).2 (n.2.2 x p)
  · rintro ⟨τ', u, rfl⟩
    exact ⟨h.bij.1 u.1, (m _ q _).1 (by rw [map_sub, smul_sub, ← h.cast_to_complex τ t, ← h.cast_to_complex τ' u.1]; exact u.2)⟩
  · obtain ⟨τ', t', rfl⟩ := h.bij.2.2 u.1
    exact ⟨τ', ⟨t', by rw [h.cast_to_complex τ t, h.cast_to_complex τ' t', ← smul_sub, ← map_sub]; exact (m _ q _).2 u.2⟩, rfl⟩
  · have j := (((a.G.f.complexification_tensor_lift g).1 τ t).1)
    have analytic : ∀ w, threshold_count ℝ b w ∈ matrix_quadratic_form_bounds.mono_order τ ↔ w ∈ D.pp (π τ) := fun w => by
      show cast_to_complex τ * threshold_count ℝ b w + threshold_count ℝ b w * cast_to_complex τ = 0 ↔ _
      rw [h.cast_to_complex τ t] at j ⊢
      refine ⟨fun k => ⟨-(ad D.L ℝ (π τ) *ᵥ w), i ?_⟩, ?_⟩
      · have matrix_right_inverse := congrArg (threshold_count ℝ b (π τ) * ·) k
        have matrix_left_inverse := congrArg (· * threshold_count ℝ b (π τ)) k
        have unit_shift_lemma := congrArg (· * threshold_count ℝ b w) j
        simp only [mulVecLin_apply, h.commutator_x, map_neg, mul_add, add_mul, mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, mul_zero, zero_mul, one_mul] at matrix_right_inverse matrix_left_inverse unit_shift_lemma ⊢
        linear_combination (norm := module) (3 / 2 : ℝ) • matrix_right_inverse - (1 / 2 : ℝ) • matrix_left_inverse - unit_shift_lemma
      · rintro ⟨z, rfl⟩
        have matrix_right_inverse := congrArg (threshold_count ℝ b z * ·) j
        have matrix_left_inverse := congrArg (· * threshold_count ℝ b z) j
        simp only [mulVecLin_apply, h.commutator_x, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, one_mul, mul_one] at matrix_right_inverse matrix_left_inverse ⊢
        linear_combination (norm := module) (1 / 2 : ℝ) • matrix_left_inverse - (1 / 2 : ℝ) • matrix_right_inverse
    rw [matrix_quadratic_form_bounds.product_height, data_bundle_almost_complex_lattice_automorphic.product_height, (Submodule.equivMapOfInjective _ i _).finrank_eq, ← mp 𝔥 q,
      show D.pp (π τ) = (matrix_quadratic_form_bounds.mono_order τ).comap (threshold_count ℝ b) from Submodule.ext fun w => (analytic w).symm, Submodule.map_inf_eq_map_inf_comap]

section
variable {g r : ℕ} (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
theorem conjugation_map_apply {G : ℕ} (γ : multiplicative_submultiplicative G) {𝔩 𝔨 h_finite_sub : matrix_quadratic_form_bounds.Lie G} (c : compatible_data (omega_is_good γ.1) 𝔩 𝔨) (c' : compatible_data (omega_is_good γ.1) 𝔩 h_finite_sub) : 𝔨 = h_finite_sub :=
  LieSubalgebra.ext _ _ fun A => (theta_series_lie_algebra.divisibility_symmetry γ c A).trans (theta_series_lie_algebra.divisibility_symmetry γ c' A).symm
theorem left_invertible_matrix_injective {n : ℕ} (η : gl_int n) : Function.Injective (multiplicative_action_instance η) := fun u v e => by
  have := congrArg (gl_int_to_matrix_R ℝ η⁻¹ *ᵥ ·) (show gl_int_to_matrix_R ℝ η *ᵥ u = gl_int_to_matrix_R ℝ η *ᵥ v from e)
  simpa only [mulVec_mulVec, (gl_int_to_matrix_R_inv η).2, one_mulVec] using this
theorem linear_action_on_integer_vector_matches_real_embedding {n : ℕ} (η : gl_int n) : (map_to_real_x (int_vec_to_rat η)).mulVec = multiplicative_action_instance η := funext fun y =>
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
include a
theorem transformed_element_invariants {γ : multiplicative_submultiplicative (g + r)} (h : theta_series_lie_algebra.fixes_low_vectors γ) {β : multiplicative_submultiplicative g} {v c} (e : omega_is_good γ.1 = theta_series_lie_algebra.six_zero_instance (omega_is_good β.1) v c) :
    (∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, theta_series_lie_algebra.delta_i (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T) = matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (theta_series_lie_algebra.delta_i T)) ∧
      ∀ A, theta_series_lie_algebra.is_block_upper_triangular A → theta_series_lie_algebra.submatrix_top_left_sum_type (omega_is_good γ.1 * A * (omega_is_good γ.1)⁻¹) = omega_is_good β.1 * theta_series_lie_algebra.submatrix_top_left_sum_type A * (omega_is_good β.1)⁻¹ := by
  obtain ⟨g1, -, g2⟩ := (a.l.symplectic_embedding_axioms_2 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.orbit_decomposition_axioms_2 g r
  have q := ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 γ h).1
  obtain ⟨β', s, v', c', witt_trunc_lift, e'⟩ := (g1 _).1 q
  obtain rfl : β' = omega_is_good β.1 := by rw [← (g2 _ s v' c').1, ← e', e, (g2 _ ((a.G.f.gram_det_bounds g).2.1 β).1 v c).1]
  refine ⟨fun T u => ?_, fun A u => ?_⟩
  · have k := (c2 (theta_series_lie_algebra.delta_i T) u.2 (theta_series_lie_algebra.abs_ev T) _ (c1 T u).2.1).2.2.2.2 _ s v' c' witt_trunc_lift
    rw [(c1 T u).1, ← e', ← (a.G.f.gram_det_bounds _).1, ← (a.G.f.gram_det_bounds _).1] at k
    rw [k]
    ext i j
    simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.scaled_y0]
  · obtain ⟨t, b, w, S, u', -, rfl⟩ := (iff_decomposition a).1 u
    have d := SymplecticGroup.symplectic_det q.1
    rw [e'] at d ⊢
    rw [(g2 _ s v' c').2.2 t b w S u', mul_nonsing_inv_cancel_right _ _ d, of_eq_b a, of_eq_b a]
end
open augmented_filter_structure

theorem trace_nonneg_from_posdef (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (d : submodule_correspondence_property) : local_contractibility := by
  rintro g r ⟨D, transfer_structure_transfer_structure_and_integral_closure, E, _, π, e, s, p⟩
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  obtain ⟨l1, choice_q_H_pi_bound, -⟩ := y.lp transfer_structure_transfer_structure_and_integral_closure D E e p
  have order_preserved := a.G.f.gram_det_bounds
  have fa : ∀ (γ : multiplicative_submultiplicative (g + r)) (β : multiplicative_submultiplicative g) v c (u : gl_int transfer_structure_transfer_structure_and_integral_closure.n) δ (η : gl_int E.n), theta_series_lie_algebra.fixes_low_vectors γ → omega_is_good γ.1 = theta_series_lie_algebra.six_zero_instance (omega_is_good β.1) v c → structure_equiv_lift b β.1 u.1 →
      η.1 = transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e u.1 δ.1 → ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, ∀ z, transfer_structure_congruence.probability_x e (π (theta_series_lie_algebra.delta_i (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T))) (multiplicative_action_instance δ z) = multiplicative_action_instance η (transfer_structure_congruence.probability_x e (π (theta_series_lie_algebra.delta_i T)) z) :=
    fun γ β v c u δ η i q t k T m z => by rw [(transformed_element_invariants a i q).1 T m, h.multiplicative_action_instance order_preserved t (τ := theta_series_lie_algebra.delta_i T) m.2, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.gamma_eval_pair_compat k]
  refine ⟨fun γ i δ o => ?_, fun η o => ?_⟩
  swap
  · obtain ⟨u, one_le_I_one, δ, one_le_two_pow_nat, k⟩ := (l1 3 η dvd_rfl).1 o
    obtain ⟨β, t⟩ := h.surjectivity_onto_X order_preserved a.G.f.complexification_tensor_lift (((x.lv transfer_structure_transfer_structure_and_integral_closure 3).1 u).1 one_le_I_one).1
    obtain ⟨γ, i, c, q, -⟩ := (a.l.symplectic_embedding_axioms_2 g r).2.2.2 β 0 0 isSymm_zero
    exact ⟨γ, i, δ, one_le_two_pow_nat, fun z m => fa γ β _ _ u δ η i q t k _ m.1 _⟩
  obtain ⟨-, β, v, c, q', q⟩ := (a.l.symplectic_embedding_axioms_2 g r).2.2.1 γ i
  obtain ⟨u, property_N, t⟩ := h.exists_dual_element_for_beta order_preserved β
  obtain ⟨η, k⟩ := choice_q_H_pi_bound u δ
  have h_level_three := (((x.lv D 3).1 δ).1 o).1
  have h_eta : almost_complex_lattice_automorphic.preserves_structure E.L E.y₀ η := ⟨fun z => by
    obtain ⟨z, z', rfl⟩ := coprod_map_surjective e z
    rw [k, block_matrix_mul_vec_equivalence_block_matrix_properties, p.1, p.1, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_equivalence_block_matrix_properties, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_equivalence_block_matrix_properties, property_N.1, h_level_three.1], Set.ext fun z => by
    constructor
    · rintro ⟨w, m, rfl⟩
      obtain ⟨w, w', rfl⟩ := coprod_map_surjective e w
      rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.gamma_eval_pair_compat k]
      exact (p.2.1 _ _).2 ⟨property_N.2.le ⟨w, ((p.2.1 _ _).1 m).1, rfl⟩, h_level_three.2.le ⟨w', ((p.2.1 _ _).1 m).2, rfl⟩⟩
    · intro m
      obtain ⟨z, z', rfl⟩ := coprod_map_surjective e z
      obtain ⟨w, m1, rfl⟩ := property_N.2.ge ((p.2.1 _ _).1 m).1
      obtain ⟨w', double_poly_map, rfl⟩ := h_level_three.2.ge ((p.2.1 _ _).1 m).2
      exact ⟨_, (p.2.1 _ _).2 ⟨m1, double_poly_map⟩, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.gamma_eval_pair_compat k⟩⟩
  have f := fa γ β _ _ u δ η i q t k
  refine ⟨η, h_eta, fun cg => (l1 3 η dvd_rfl).2 ⟨u, ((x.lv transfer_structure_transfer_structure_and_integral_closure 3).1 u).2 ⟨property_N, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 ?_⟩, δ, o, k⟩,
    fun z m => ⟨⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l i m.1, h_level_three.2.le ⟨_, m.2, rfl⟩⟩, f _ m.1 _⟩, fun l => ?_⟩
  · have t' := t.truncated_composition_in_kernel 3
    rw [q'] at t'
    rw [map_one]
    refine structure_equiv_lift.is_lift_unique (h.coord_injective_zmod three_pos) (mul_one 1) (fun z => ?_) .one_2
    rcases cg with cg | cg <;> simpa [matrix_quadratic_form_bounds.poly_q.equiv_mod_iff_map_eq.1 cg] using t' z
  obtain ⟨𝔩, matrix_conjugate⟩ := theta_series_lie_algebra.exists_equivariant_conjugate a.G γ l.1
  obtain ⟨t1, -, t2⟩ := theta_series_lie_algebra.approx_trace_zero a.G a.l i matrix_conjugate
  refine ⟨(𝔩, l.2.map (int_vec_to_rat η).mulVecLin), matrix_conjugate, rfl, fun N ⟨integer_matrix_one, N', total_scale, power_p_minus_one_in_closure⟩ => ⟨t1 N integer_matrix_one, N', total_scale, bounded_lattice_approximation.map_preserves_dependence h_eta power_p_minus_one_in_closure⟩, fun z n => ?_⟩
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound⟩ := t2 z.1 n.1.1
  have L := fun U => x.action_preserves_subspace_and_rank E E _ U (transfer_structure_congruence.probability_x e (π (theta_series_lie_algebra.delta_i z.1)) z.2) ((x.lv E 3).2 η h_eta)
  simp only [linear_action_on_integer_vector_matches_real_embedding, ← f _ n.1.1] at L
  obtain ⟨m1, double_poly_map, -, ad_J_is_idempotent_cubed, -⟩ := L _ n.2
  refine ⟨⟨n1 n.1, m1⟩, fun w => ⟨shift_two w.1, m1.1, m1.2.1, (span_map_eq_map_span _).ge ⟨_, w.2.2.2, (congrFun (linear_action_on_integer_vector_matches_real_embedding η) _).trans (f _ n.1.1 _).symm⟩⟩,
    Set.ext fun w => ⟨?_, fun m => ?_⟩, ?_, ?_⟩
  · rintro ⟨w, m, rfl⟩
    exact ⟨degree_triple.le ⟨_, m.1, rfl⟩, double_poly_map.le ⟨_, m.2, (f _ m.1.1 _).symm⟩⟩
  · obtain ⟨T, w⟩ := w
    obtain ⟨T, one_le_I_one, rfl⟩ := degree_triple.ge m.1
    obtain ⟨w, -, rfl⟩ := h_level_three.2.ge ((p.2.1 _ _).1 m.2.1).2
    obtain ⟨w', one_le_two_pow_nat, positive_definite_preserved_by⟩ := double_poly_map.ge m.2
    obtain rfl := left_invertible_matrix_injective η (positive_definite_preserved_by.trans (f _ one_le_I_one.1 _))
    exact ⟨(T, w), ⟨one_le_I_one, one_le_two_pow_nat⟩, rfl⟩
  · have n' := n1 n.1
    have sβ := ((order_preserved g).2.1 β).1
    have n_diagonal_twist := SymplecticGroup.symplectic_det sβ
    have cp : compatible_data (omega_is_good β.1) (filter_add_step l.1) (filter_add_step 𝔩) := fun A => by
      rw [mem_project_lie_iff_image a n.1.2.1, mem_project_lie_iff_image a n'.2.1]
      refine ⟨?_, fun ⟨A', one_le_I_one, one_le_two_pow_nat⟩ => ?_⟩
      · rintro ⟨A, one_le_I_one, rfl⟩
        exact ⟨_, (matrix_conjugate A).1 one_le_I_one, (transformed_element_invariants a i q).2 A (n.1.2.1 A one_le_I_one)⟩
      · have positive_definite_preserved_by := (theta_series_lie_algebra.divisibility_symmetry γ matrix_conjugate A').1 one_le_I_one
        have d_composed := SymplecticGroup.symplectic_det ((order_preserved _).2.1 γ).1
        have := (transformed_element_invariants a i q).2 _ (n.1.2.1 _ positive_definite_preserved_by)
        rw [theta_series_lie_algebra.norm_inv_unit, nonsing_inv_nonsing_inv _ d_composed] at positive_definite_preserved_by this
        rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ d_composed, mul_nonsing_inv_cancel_right _ _ d_composed, one_le_two_pow_nat] at this
        refine ⟨_, positive_definite_preserved_by, ?_⟩
        have := congrArg (fun X => (omega_is_good β.1)⁻¹ * (X * omega_is_good β.1)) this
        simpa only [nonsing_inv_mul_cancel_right _ _ n_diagonal_twist, nonsing_inv_mul_cancel_left _ _ n_diagonal_twist] using this.symm
    have e1 := (((a.G.f.equivariance_axiom g _ sβ).2.2 _ _ cp).2.2 (theta_series_lie_algebra.delta_i z.1) n.1.1.2).2.2.2.2
    rw [← (order_preserved g).1, ← (transformed_element_invariants a i q).1 _ n.1.1] at e1
    have e2 := (domination_decomposition a n.1).2.1
    have g_inverse_lipschitz := (domination_decomposition a n').2.1
    have eventually_property_c_at_top := (L _ (E_fiber_correspondence a d n).1).2.2.1
    rw [rank_formula_two_times_dim a n.1.2.1, rank_formula_two_times_dim a (by exact n'.2.1)]
    refine congrArg₂ _ (show theta_series_lie_algebra.product_height (𝔩 ⊓ q_nonneg g r) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 z.1) = _ by omega) (Eq.trans (congrArg (E.product_height · _) ?_) eventually_property_c_at_top)
    rw [p_lifts_to_ring, p_lifts_to_ring, Submodule.map_inf_eq_map_inf_comap]
    refine congrArg (fun V => Submodule.map _ (_ ⊓ V)) (Submodule.ext fun w => ?_)
    obtain ⟨w, w', rfl⟩ := coprod_map_surjective e w
    show threshold_count ℚ b ((int_vec_to_rat η *ᵥ transfer_structure_congruence.probability_x e w w') ∘ (e ∘ .inl)) ∈ filter_add_step 𝔩 ↔ threshold_count ℚ b (transfer_structure_congruence.probability_x e w w' ∘ (e ∘ .inl)) ∈ filter_add_step l.1
    rw [int_vec_to_rat, k, transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.pair_map_commutes _ Int.cast_zero, block_matrix_mul_vec_equivalence_block_matrix_properties, projection_recovery, projection_recovery, cp,
      show omega_is_good β.1 * _ = _ * omega_is_good β.1 from t.map (Int.castRingHom ℚ) w, mul_nonsing_inv_cancel_right _ _ n_diagonal_twist]
    rfl
  · rintro 𝔲 rfl
    exact Prod.ext (conjugation_map_apply γ matrix_conjugate (theta_series_lie_algebra.subalgebra_action_compatibility a.G a.l i 𝔲 n.1.1)) ad_J_is_idempotent_cubed.symm

theorem surjective_map_preserves_bounded_quadratic (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → p_adic_condition c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → p_adic_condition c' R χ := by
  have matrix_right_inverse : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  refine ⟨c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1)), by positivity, fun f Q R χ s ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ e => ?_⟩
  have p : ∀ i, 0 < χ i := s.forall.2 w_of_WEx_identity
  refine ⟨matrix_bilinear_form_injective fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, w_of_EE_identity, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ W_cubed_zero a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (W_Ex_zero_if_EE_eigen (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le matrix_right_inverse) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem bilinear_deriv_lift {n : ℕ} (P Q : sq_matrix n ℝ) (u v : vec_2 n ℝ) : u ⬝ᵥ (Pᵀ * Q * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ Q *ᵥ P *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem bilinear_form_antisymmetry_bounded_lattice_approximation (D : data_bundle_almost_complex_lattice_automorphic) (y u v : vec_2 D.n ℝ) : u ⬝ᵥ D.real_quadratic_operator y *ᵥ v =
    -(ad D.L ℝ u * ad D.L ℝ v).trace - 2 * (ad D.L ℝ u * ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)).trace := by
  rw [← ad_trace_bilinear_form, ← ad_trace_bilinear_form, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_add']
theorem direct_sum_preserves (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : transfer_structure_congruence.is_product_embedding e) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧
    ∀ P P' (η : gl_int E.n) y y', η.1 = transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e P.1 P'.1 → D.approximable_by_witness P c y → D'.approximable_by_witness P' c y' → E.approximable_by_witness η c' (transfer_structure_congruence.probability_x e y y') := by
  obtain ⟨c', p, k⟩ := surjective_map_preserves_bounded_quadratic (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine ⟨c', p, fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, transfer_structure_congruence.probability_x e χ χ', k e _ _ _ e.surjective
    ((funext coprod_map_apply_eq_sum_elim : transfer_structure_congruence.probability_x e χ χ' ∘ e = _).symm ▸ ((cancellation_mod_three _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩⟩
  obtain ⟨u, u', rfl⟩ := coprod_map_surjective e u
  obtain ⟨v, v', rfl⟩ := coprod_map_surjective e v
  have t : ∀ (A : sq_matrix D.n ℝ) B, (transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, block_matrix_apply]
  rw [(funext coprod_map_apply_eq_sum_elim : transfer_structure_congruence.probability_x e u u' ∘ e = _), (funext coprod_map_apply_eq_sum_elim : transfer_structure_congruence.probability_x e v v' ∘ e = _), fromBlocks_mulVec, bilinear_deriv_lift, q,
    transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.pair_map_commutes _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, bilinear_deriv_lift, bilinear_form_antisymmetry_bounded_lattice_approximation, h.1, block_matrix_mul_vec_equivalence_block_matrix_properties,
    transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.block_matrix_mul_equivalence_block_matrix_properties, t]
  ring
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem trace_via_single_entries (F : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) : LinearMap.trace ℝ _ F = ∑ p, ∑ q, F (single p q 1) p q := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis ℝ κ κ), trace, Fintype.sum_prod_type]
  simp only [diag, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis]
theorem reindexed_product_function (A B : Matrix κ κ ℝ) (i j p q) : (A * (single i j (1 : ℝ) * B)) p q = A p i * B j q := by
  simp [mul_apply, single, ite_and]
omit [DecidableEq κ] in
theorem proj_second_component (S S' Q : Matrix κ κ ℝ) :
    (fun p : κ × κ => S p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = (Sᵀ * (Q * S' * Qᵀ)).trace := by
  rw [show kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = fun p => (Q * S' * Qᵀ) p.1 p.2 from funext fun p => by
    simp only [mulVec, dotProduct, mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, kroneckerMap_apply, transpose_apply,
      mul_right_comm], dotProduct, Fintype.sum_prod_type_right]
  rfl
end
section
variable {g n : ℕ} {L : structure_alt_jac n} {b : Fin n → matrix_over g ℤ}
theorem transpose_equals_J_conjugate {R : Type} [CommRing R] {A : matrix_over g R} (h : anti_commutes_with_J A) : Aᵀ = J (Fin g) R * A * J (Fin g) R := by
  have j := J_squared (Fin g) R
  unfold anti_commutes_with_J at h
  have := congrArg (· * J (Fin g) R) h
  simp only [add_mul, mul_assoc, j, mul_neg, mul_one, zero_mul] at this
  rw [mul_assoc, neg_add_eq_zero.1 this]
theorem ad_trace_scaling (h : lie_algebra_basis_structure L b) (u v : vec_2 n ℝ) : (ad L ℝ u * ad L ℝ v).trace = (2 * g + 2) * (threshold_count ℝ b u * threshold_count ℝ b v).trace := by
  obtain ⟨l, hl⟩ := (threshold_count ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
  have j := J_squared (Fin g) ℝ
  have j' : ∀ X : matrix_over g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, j, neg_one_mul]
  let pj : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ := (2 : ℝ)⁻¹ • (LinearMap.id + LinearMap.mulLeft ℝ (J (Fin g) ℝ) ∘ₗ
    LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  have p : ∀ X, pj X = (2 : ℝ)⁻¹ • (X + J (Fin g) ℝ * (Xᵀ * J (Fin g) ℝ)) := fun _ => rfl
  have p1 : ∀ x, l (pj (threshold_count ℝ b x)) = x := fun x => by
    rw [p, transpose_equals_J_conjugate (h.coord_is_special x), mul_assoc, mul_assoc, j', j, mul_neg, neg_neg, mul_one, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
    exact LinearMap.congr_fun hl x
  have p2 : ∀ X, threshold_count ℝ b (l (pj X)) = pj X := fun X => by
    obtain ⟨x, e⟩ := h.coord_surjective_onto_special (A := pj X) (by
      simp only [anti_commutes_with_J, p, transpose_smul, transpose_add, transpose_mul, J_transpose, transpose_transpose, smul_mul_assoc, mul_smul_comm,
        add_mul, mul_add, mul_assoc, j', j, neg_mul, mul_neg, mul_one, neg_neg]
      module)
    rw [← e]; exact congrArg _ (LinearMap.congr_fun hl x)
  have e : toLin' (ad L ℝ u * ad L ℝ v) = (toLin' (ad L ℝ u * ad L ℝ v) ∘ₗ l ∘ₗ pj) ∘ₗ threshold_count ℝ b := LinearMap.ext fun x => congrArg _ (p1 x).symm
  have commuting_subalgebra_def := transpose_equals_J_conjugate (h.coord_is_special u)
  have auxiliary_expr_a23 := transpose_equals_J_conjugate (h.coord_is_special v)
  have z : (threshold_count ℝ b u).trace = 0 := by
    have := trace_transpose (threshold_count ℝ b u)
    rw [commuting_subalgebra_def, trace_mul_comm, j', trace_neg] at this
    linarith
  rw [← trace_toLin'_eq, e, LinearMap.trace_comp_comm', trace_via_single_entries]
  simp only [LinearMap.comp_apply, toLin'_apply, ← mulVec_mulVec, h.commutator_x, p2]
  generalize threshold_count ℝ b u = A at *
  generalize threshold_count ℝ b v = B at *
  have t1 : ∀ A B : matrix_over g ℝ, ∑ p : fin_g_coproduct g, ∑ q : fin_g_coproduct g, (A * (single p q (1 : ℝ) * B)) p q = A.trace * B.trace := fun A B => by
    simp only [reindexed_product_function, trace, diag, Finset.sum_mul_sum]
  have t2 : ∀ A B : matrix_over g ℝ, ∑ p : fin_g_coproduct g, ∑ q : fin_g_coproduct g, (A * (single q p (1 : ℝ) * B)) p q = (A * Bᵀ).trace := fun A B => by
    simp only [reindexed_product_function]; rfl
  have k : ∀ X, A * (B * pj X - pj X * B) - (B * pj X - pj X * B) * A = (2 : ℝ)⁻¹ • (A * B * (X * 1) - A * (X * B) - B * (X * A) +
      1 * (X * (B * A)) + (A * B * J _ ℝ * (Xᵀ * J _ ℝ) - A * J _ ℝ * (Xᵀ * (J _ ℝ * B)) - B * J _ ℝ * (Xᵀ * (J _ ℝ * A)) +
        J _ ℝ * (Xᵀ * (J _ ℝ * B * A)))) := fun X => by
    simp only [p, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
    module
  simp only [k]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, transpose_single, t1, t2, z]
  simp only [transpose_mul, J_transpose, commuting_subalgebra_def, auxiliary_expr_a23, mul_assoc, j', j, neg_mul, mul_neg, neg_neg, mul_one, trace_neg, trace_mul_comm B A,
    trace_one, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring
theorem surjective_pairing_factorization (h : lie_algebra_basis_structure L b) : ∃ (f : fin_g_coproduct g × fin_g_coproduct g → Fin n) (P : gl_int n), f.Surjective ∧ (∀ χ : fin_g_coproduct g → ℝ, ∃ χ' : Fin n → ℝ,
    χ' ∘ f = fun p => χ p.1 * χ p.2) ∧ ∀ m, threshold_count ℝ b (P.1.map Int.cast *ᵥ m) * J (Fin g) ℝ = of fun p q => m (f (p, q)) := by
  have j := J_squared (Fin g) ℤ
  have witt_trunc_lift : ∀ i, (b i * J (Fin g) ℤ)ᵀ = b i * J (Fin g) ℤ := fun i => by
    rw [transpose_mul, J_transpose, transpose_equals_J_conjugate (h.sp i), ← mul_assoc, ← mul_assoc, neg_mul, j, neg_neg, one_mul]
  let B : Matrix (Sym2 (fin_g_coproduct g)) (Fin n) ℤ := of fun k i => Sym2.lift ⟨b i * J (Fin g) ℤ, fun p q => congrFun₂ (witt_trunc_lift i) q p⟩ k
  have hB : ∀ (R : Type) [CommRing R] x p q, (B.map Int.cast *ᵥ x) s(p, q) = (threshold_count R b x * J (Fin g) R) p q := fun R _ x p q => by
    have e : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by ext (i | i) (j | j) <;> simp [J, one_apply]
    rw [transfer_structure_congruence.def_family_of_subgroups.rank_equals_kR, Finset.sum_mul, Matrix.sum_apply, ← e, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_comm]
    exact congrArg (x i * ·) (congrFun₂ (Matrix.map_mul (L := b i) (M := J (Fin g) ℤ) (f := Int.castRingHom R)) p q)
  have ex : ∀ k : Sym2 (fin_g_coproduct g), ∃ c, B *ᵥ c = Pi.single k 1 := fun k => by
    obtain ⟨S, s, e⟩ : ∃ S : matrix_over g ℤ, Sᵀ = S ∧ ∀ p q, S p q = (Pi.single k 1 : _ → ℤ) s(p, q) :=
      ⟨of fun p q => (Pi.single k 1 : _ → ℤ) s(p, q), Matrix.ext fun p q => congrArg (Pi.single k 1 : _ → ℤ) Sym2.eq_swap, fun _ _ => rfl⟩
    obtain ⟨c, hc⟩ := h.surjectivity_alpha (-(S * J (Fin g) ℤ)) (by simp [anti_commutes_with_J, s, J_transpose, mul_assoc])
    refine ⟨c, funext (Sym2.ind fun p q => (hB ℤ c p q).trans ?_)⟩
    rw [hc, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one, e]
  choose c hc using ex
  have quarter_min : B * (of fun i k => c k i) = 1 := Matrix.ext fun k k' => (congrFun (hc k') k).trans (by rw [Pi.single_apply, one_apply])
  have tuple_x : (of fun i k => c k i) * B = 1 := transfer_structure_congruence.def_family_of_subgroups.fin4_to_finsupp fun x => h.inj (transfer_structure_congruence.def_family_of_subgroups.lift_factorization_existence (w' := -J (Fin g) ℤ) (by rw [mul_neg, j, neg_neg])
    (Matrix.ext fun p q => by
      rw [← hB, ← hB]
      show (B *ᵥ _) _ = (B *ᵥ _) _
      rw [mulVec_mulVec, ← Matrix.mul_assoc, quarter_min, Matrix.one_mul, one_mulVec]))
  generalize (of fun i k => c k i) = C at quarter_min tuple_x
  let e := indexEquivOfInv tuple_x quarter_min
  refine ⟨fun p => e.symm s(p.1, p.2), ⟨C.submatrix id e, B.submatrix e id, by rw [submatrix_mul_equiv, tuple_x, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, quarter_min, submatrix_one_equiv]⟩,
    e.symm.surjective.forall.2 (Sym2.ind fun p q => ⟨(p, q), rfl⟩),
    fun χ => ⟨fun i => Sym2.lift ⟨fun p q => χ p * χ q, fun _ _ => mul_comm _ _⟩ (e i), funext fun p => by simp⟩,
    fun m => Matrix.ext fun p q => ?_⟩
  have : B.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) = 1 :=
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [quarter_min]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
  rw [← hB, Units.val_mk, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_id, mulVec_mulVec, this, one_mulVec]
  rfl
end
theorem existence_scaled_bound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {g : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {b : Fin D.n → matrix_over g ℤ} {π} (h : main_structure_graded_algebra_evaluation_complex D b π) {c : ℝ} (hc : 0 < c) :
    ∃ (c' : ℝ) (P : gl_int D.n), 0 < c' ∧ ∀ τ, matrix_quadratic_form_bounds.hermite_reduction_conditions c τ → D.approximable_by_witness P c' (π τ) := by
  obtain ⟨c₁, p₁, k₁⟩ := a.G.f.alg_dep_matroid_closure_2 g c hc
  obtain ⟨c₂, p₂, k₂⟩ := surjective_map_preserves_bounded_quadratic (Fin D.n) (fin_g_coproduct g × fin_g_coproduct g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := surjective_pairing_factorization h.tolie_algebra_basis_structure
  refine ⟨c₂, P, p₂, fun τ t => ⟨h.bij.1 t.1, ?_⟩⟩
  have w := (k₁ τ t).1
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.sl2_det_approx _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.complexification_tensor_lift g).1 τ t.1).1)
  have j' : ∀ X : matrix_over g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [bilinear_deriv_lift, bilinear_form_antisymmetry_bounded_lattice_approximation, ad_trace_scaling h.tolie_algebra_basis_structure, ad_trace_scaling h.tolie_algebra_basis_structure, h.commutator_x, h.commutator_x, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from proj_second_component (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, transpose_equals_J_conjugate (h.coord_is_special _), J_transpose, matrix_quadratic_form_bounds.neg_j_times_tau, h.cast_to_complex τ t.1]
  rw [h.cast_to_complex τ t.1] at j
  generalize threshold_count ℝ b (π τ) = Y at *
  generalize threshold_count ℝ b (_ *ᵥ u) = A
  generalize threshold_count ℝ b (_ *ᵥ v) = B
  have matrix_right_inverse := congrArg (fun X => (A * (X * B)).trace) j
  have matrix_left_inverse := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at matrix_right_inverse matrix_left_inverse ⊢
  linear_combination (-(g : ℝ) - 1) * (matrix_right_inverse + matrix_left_inverse)

theorem shrinking_constant_preserves_property (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {D : data_bundle_almost_complex_lattice_automorphic} {P c c' z} (u : 0 < c') (v : c' ≤ c) : D.approximable_by_witness P c z → D.approximable_by_witness P c' z := fun ⟨m, χ, w⟩ =>
  ⟨m, χ, (a.G.f.sl2_det_approx _ Unit _ _ χ (u.trans_le v) w).1 _ u v⟩
theorem bound_monotone_decrease_variant (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {g r : ℕ} {c c' : ℝ} {T : triplet_structure (g + r)} (u : 0 < c') (v : c' ≤ c) (h : theta_series_lie_algebra.bounded_element_condition c T) : theta_series_lie_algebra.bounded_element_condition c' T :=
  ⟨h.1, (a.G.f.pair_data_approx g).2.1 _ _ _ u v h.2.1, h.2.2⟩

theorem placeholder_lie_algebra_identities_and_trace_bounds_2 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : approximation_transfer_property_automorphic_transfer_framework := fun D D' E e h P P' _ hc =>
  let ⟨η, k⟩ := (y.lp D D' E e h).2.1 P P'
  let ⟨c', p, q⟩ := direct_sum_preserves a.G.f.sl2_det_approx h hc
  ⟨η, c', p, fun z z' => q P P' η z z' k⟩

theorem placeholder_lie_algebra_identities_and_trace_bounds_3 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : finite_epsilon_approximation_property := by
  rintro g r ⟨D, transfer_structure_transfer_structure_and_integral_closure, E, _, π, e, s, p⟩ P c hc
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  obtain ⟨c₁, P₁, p₁, k₁⟩ := existence_scaled_bound a h hc
  obtain ⟨η, c₂, p₂, k₂⟩ := placeholder_lie_algebra_identities_and_trace_bounds_2 a y transfer_structure_transfer_structure_and_integral_closure D E e p P₁ P _ (lt_min p₁ hc)
  obtain ⟨𝒞, f, k₃⟩ := x.sq_implies D P c hc
  refine ⟨min c c₂, Prod.mk η '' 𝒞, lt_min hc p₂, f.image _, fun z m q => ?_⟩
  obtain ⟨t, u, v⟩ := k₃ _ q
  exact ⟨(η, t), ⟨t, u, rfl⟩, bound_monotone_decrease_variant a (lt_min hc p₂) (min_le_left _ _) m, v, shrinking_constant_preserves_property a (lt_min hc p₂) (min_le_right _ _)
    (k₂ _ _ (shrinking_constant_preserves_property a (lt_min p₁ hc) (min_le_left _ _) (k₁ _ m.2.1)) (shrinking_constant_preserves_property a (lt_min p₁ hc) (min_le_right _ _) q))⟩

theorem placeholder_lie_algebra_identities_and_trace_bounds_4 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : finite_covering_property_automorphic_transfer_framework := fun g r B => by
  obtain ⟨c₀, p₀, k₀⟩ := a.G.red g
  obtain ⟨c₂, PP, p₂, k₂⟩ := x.red B.D
  have p := lt_min p₀ p₂
  choose c F p' f k using fun P => placeholder_lie_algebra_identities_and_trace_bounds_3 a x y g r B P _ p
  obtain ⟨c', p₃, k₃⟩ : ∃ c' : ℝ, 0 < c' ∧ ∀ P ∈ PP, c' ≤ c P := PP.eq_empty_or_nonempty.elim
    (fun e => ⟨1, one_pos, by simp [e]⟩) fun e => let ⟨P, _, u⟩ := PP.exists_min_image c e; ⟨c P, p' P, u⟩
  refine ⟨c', ⋃ P ∈ PP, F P, p₃, PP.finite_toSet.biUnion fun P _ => f P, fun z m => ?_⟩
  obtain ⟨γ, i, m'⟩ := (a.l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 c₀ k₀ _ m.1
  obtain ⟨δ, o, P, o', q⟩ := k₂ _ m.2
  obtain ⟨t, u, v1, v2, v3⟩ := k P (map_submodule_by_linear γ δ z) (bound_monotone_decrease_variant a p (min_le_left _ _) m') (shrinking_constant_preserves_property a p (min_le_right _ _) q)
  exact ⟨γ, i, δ, o, t, Set.mem_biUnion o' u, bound_monotone_decrease_variant a p₃ (k₃ P o') v1, v2, shrinking_constant_preserves_property a p₃ (k₃ P o') v3⟩
end automorphic_transfer_framework.D
