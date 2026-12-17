import Proofs.analytic_weight_functions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.transcendental_witness
open Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property)
variable {s : ℕ} {w : algebraic_element s} {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {C : D.galois_descent_data_approximation_admissibility} {k : ℕ}

variable (D) in
def summable_bound_condition (Ψ : vec_2 D.n ℝ → ℝ) (e : ℕ) (u : D.tag_of 3 → ℝ) : Prop := (∀ y, 0 ≤ Ψ y) ∧ Summable u ∧ (∀ γ, 0 ≤ u γ) ∧ ∀ y ∈ D.X,
  (∀ γ : D.tag_of 3, Ψ (multiplicative_action_instance γ.1 y) ≤ (1 + ‖y‖) ^ e * u γ) ∧ ∃ δ : D.tag_of 3, ∀ γ : D.tag_of 3, Ψ (multiplicative_action_instance γ.1 y) ≤ u (γ * δ)
lemma three_p_pow_j_pos (cn : image_density_property) (mult : prop_holds_diophantine_approximation_and_covering_11) (norm_determinant_invariance_under_action : polynomial_growth_in_theta) (theta_specialization : ∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) : ∃ e, ∀ (n : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    ∃ u, summable_bound_condition D (fun y => C₀ * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (C.θ 3) (C.𝒯 3) k n y * inner_product_of_Z_up D y ^ e) e u := by
  obtain ⟨e, u, trace_zero_sl2_subalgebra, hu⟩ := mult D
  refine ⟨e, fun n C₀ C0 => ?_⟩
  obtain ⟨C₁, h⟩ := norm_determinant_invariance_under_action D _ _ _ k (card_le_two_pow_T C) theta_specialization (e + n)
  have g_at_base : ∀ y, 0 ≤ inner_product_of_Z_up D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((g_at_base _).trans (hu _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (weight_function_nonneg_analytic_sections_and_group_actions n)) (g_at_base y), trace_zero_sl2_subalgebra.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have one_le_I_one := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 (multiplicative_action_instance δ y)
  have one_le_two_pow_nat : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * inner_product_of_Z_up D y ^ k := le_add_of_nonneg_right (by unfold matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up; positivity)
  have bound_iterated : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (C.θ 3) (C.𝒯 3) k n y * (1 + ‖multiplicative_action_instance δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ one_le_I_one (e.le_add_right n)) (pow_le_pow_right₀ one_le_two_pow_nat (n.le_add_left e))
      (by positivity) (by positivity)) covering_condition_weight_decomposition_proximity.finset_product_norm_ratio_nonneg
  have k_leq_R_bound := (le_mul_of_one_le_right (weight_function_nonneg_analytic_sections_and_group_actions n) (one_le_pow₀ one_le_I_one)).trans bound_iterated
  simp only [fun γ : D.tag_of 3 => weight_function_invariance_analytic_sections_and_group_actions cn (card_le_two_pow_T C) theta_specialization γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left k_leq_R_bound C0) (hu y m γ) (g_at_base _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.tag_of 3)⁻¹, fun γ => ?_⟩
  have := hu _ (scaled_sum_in_lattice d m) (γ * (⟨δ, d⟩ : D.tag_of 3)⁻¹)
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, show (γ * (⟨δ, d⟩ : D.tag_of 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (weight_function_nonneg_analytic_sections_and_group_actions n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound_iterated C0) (u0 _)

variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {β : algebraic_element s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ} {F : (algebraic_element s → algebraic_element c.N) → algebraic_element s → ℂ} {Ψ : vec_2 D.n ℝ → ℝ}
  {u : D.tag_of 3 → ℝ} {p : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {z : algebraic_element s → algebraic_element c.N} (K : adjoin_set_from_b (C.θ 3) i c₁ (D.shifted_set U p) F q m e' Ψ) (J : summable_bound_condition D Ψ e u)
  (L : filtration_pair M 𝒜) (mem_A_zero_iff : 𝒜 0 = 1) (block_to_move_alt : ∀ α, character_span_and_polynomial_separation D q α → ∃ i, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L mem_A_zero_iff block_to_move_alt p1
lemma system_action_property (h : poly_degree_bound_structure (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (l : morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w) :
    ∃ v : D.tag_of M → ℝ, Summable v ∧ ∀ᶠ w' in 𝓝 w, ∀ γ : D.tag_of M, ‖cutoff_function_def c (D.shifted_set U p) F (lift_vector_action c γ z) w'‖ ≤ v γ := by
  obtain ⟨x, x1, symplectic_block_from_XZ⟩ := analytic_coefficient_bound_analytic_sections_and_group_actions h.1 i
  obtain ⟨a1, a2, -⟩ := l.self_of_nhds
  have trace_zero_sl2_subalgebra : Summable fun γ : D.tag_of M => u ⟨γ, set_antitone_in_M (scaled_cardinality L) γ.2⟩ := J.2.1.comp_injective
    (i := fun γ : D.tag_of M => (⟨γ, set_antitone_in_M (scaled_cardinality L) γ.2⟩ : D.tag_of 3)) fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ᶠ w' in 𝓝 w, 1 + ‖c.pt (z w')‖ ≤ 1 + ‖c.pt (z w)‖ + 1 := (continuousAt_const.add ((c.analytic.1 _ a2).continuousAt.comp
    a1.continuousAt).norm).eventually_le_const (lt_add_one _)
  refine ⟨_, (trace_zero_sl2_subalgebra.mul_left ((1 + ‖c.pt (z w)‖ + 1) ^ e)).mul_left (x ^ e'), ?_⟩
  filter_upwards [symplectic_block_from_XZ, l.eventually_nhds, h.2, extract_witness_from_existential_bounded_field_degree_framework] with w' symplectic_block_from_XZ l y r γ
  have := slice_u K J.1 L mem_A_zero_iff block_to_move_alt l (A := constant_direction_field s) analyticAt_const x1 (fun j _ => symplectic_block_from_XZ j) c₁ γ.2
  have o := zariski_closure_rational_polynomial_vanishing y.1 (X (.inr (0, c₁, c₁)) - 1) (by
    rw [map_sub, aeval_X, map_one, show inv_sq C M 𝒜 c₀ p _ = _ from congrFun (embedding_composition_identity_analytic_sections_and_group_actions mem_A_zero_iff c₁ p) c₁, proportional_entries_from, div_self p1, sub_self])
  rw [map_sub, aeval_X, map_one, sub_eq_zero] at o
  rw [o, show of (constant_direction_field s w') = 1 from Matrix.ext fun a b => by simp [constant_direction_field, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
    one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (((J.2.2.2 _ (pt_maps_omega_to_X l.self_of_nhds.2.1)).1 ⟨γ, set_antitone_in_M (scaled_cardinality L) γ.2⟩).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r e) (J.2.2.1 _))) (by positivity))
lemma nonvanishing_series_implies_property (complement_mul_mu : strong_lift_property) (tag_of : subring_containment_property) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, special_point_condition c (C.θ 3) c₁ p I z →
      ∑' γ : D.tag_of M, cutoff_function_def c (D.shifted_set U p) F (lift_vector_action c γ z) (proportional_entries_from (C.θ 3) c₁ p ∘ I) ≠ 0) :
    analytic_extension_bound_condition (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (base_instance_from_chart L C).model.Z_F_family p hp
  obtain ⟨Ξ, h_stabilizer_15⟩ : ∃ Ξ : (algebraic_element s → _) → algebraic_element s → ℂ, ∀ β w z, morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.tag_of M, cutoff_function_def c (D.shifted_set U p) F (lift_vector_action c γ z) w :=
    ⟨fun β w => ∑' γ : D.tag_of M, cutoff_function_def c (D.shifted_set U p) F (lift_vector_action c γ (Classical.epsilon fun z => morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.is_lift_unique L complement_mul_mu (Classical.epsilon_spec (p := fun z => morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        sum_invariant_under_group_action f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (tag_of D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L complement_mul_mu tag_of hp p0 hT h n m x0 e
    refine ⟨fun β' k => (h_stabilizer_15 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (h_stabilizer_15 β w z l).symm, ?_, fun A x A_monotone_in_k_bounded_matrix_rational_approximation x1 symplectic_block_from_XZ j => ?_⟩
    · obtain ⟨v, e2_matrix_product, boolean_component_weight⟩ := system_action_property K J L mem_A_zero_iff block_to_move_alt p1 h l
      obtain ⟨r, height_zero_real, hr⟩ := Metric.eventually_nhds_iff_ball.1 (boolean_component_weight.and l)
      exact (analytic_of_summable_series_analytic_sections_and_group_actions height_zero_real e2_matrix_product (fun γ => differentiable_on_ball f2 fun w' k => ⟨lifted_action_analytic γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (lifted_action_preserves_omega γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (h_stabilizer_15 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (pt_maps_omega_to_X l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.tag_of M => (⟨γ, set_antitone_in_M (scaled_cardinality L) γ.2⟩ : D.tag_of 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [h_stabilizer_15 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (slice_u K J.1 L mem_A_zero_iff block_to_move_alt l A_monotone_in_k_bounded_matrix_rational_approximation x1 symplectic_block_from_XZ j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, set_antitone_in_M (scaled_cardinality L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := section_existence_from_embedding (c := c) complement_mul_mu tag_of L mem_A_zero_iff hp p0 h e
  rw [h_stabilizer_15 β _ z l, e1]
  exact nz z b

omit K J L mem_A_zero_iff block_to_move_alt p1
theorem interpolation_data_existence_analytic_sections_and_group_actions : main_theorem_hypotheses_to_conclusion := by
  intro determinant_power_analytic_identity_instance lie_algebra_result sec chart_data_nonempty product_height cn _ _ _ mult analytic_det_one_holds tb norm_determinant_invariance_under_action cons_vector_def complement_mul_mu main_result_placeholder_analytic_dependence_and_polynomial_lifts eventual_multiplication_by_coordinates_transfer tag_of D C p hp c₁ p1
  obtain ⟨c, -⟩ := chart_data_nonempty D
  obtain ⟨k, -, hk⟩ := (card_le_two_pow_T C).full
  have theta_specialization : ∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i := fun i =>
    mul_one k ▸ (hk 1 _).2 ⟨X i, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩
  obtain ⟨s, I, bas⟩ := exists_finite_indexing (proportional_entries_from (C.θ 3) c₁ p)
  have ex : ∀ {M a} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ}, filtration_pair M 𝒜 → 𝒜 0 = 1 → ∃ c₀, C.θ M p c₀ ≠ 0 ∧
      analytic_set_structure (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧ ∃ β z, poly_degree_bound_structure (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β
        (proportional_entries_from (C.θ 3) c₁ p ∘ I) ∧ morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β (proportional_entries_from (C.θ 3) c₁ p ∘ I) ∧ special_point_condition c (C.θ 3) c₁ p I z := fun {M a 𝒜} L mem_A_zero_iff => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((base_instance_from_chart L C).model.ne p hp)
    have b : analytic_set_structure (inv_sq C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [analytic_set_structure, show (inv_sq C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (embedding_composition_identity_analytic_sections_and_group_actions mem_A_zero_iff c₁ p)]
      exact ⟨bas.1, fun j => ((tag_of D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, f_i_nonzero, hf⟩ := sec s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ eta_in_zariski_closure f_i_nonzero
    obtain ⟨e, z, l, r⟩ := section_existence_from_embedding (c := c) complement_mul_mu tag_of L mem_A_zero_iff hp p0 h (v.self_of_nhds eta_in_zariski_closure).symm
    rw [e] at h l
    exact ⟨c₀, p0, b, β, z, h, l, r⟩
  obtain ⟨_, M₁, 𝒜₁, m1, a1, l1, -⟩ := eventual_multiplication_by_coordinates_transfer D 1 one_pos
  obtain ⟨-, -, -, -, z, -, -, commutator_x⟩ := ex (l1 _ m1 dvd_rfl) a1
  obtain ⟨v1, v2, -⟩ := c.bij.2 p hp
  have matrix_int_cast : z (proportional_entries_from (C.θ 3) c₁ p ∘ I) ∈ c.Ω := commutator_x.2.1 ▸ v1
  obtain ⟨U, top_divides_y0, h_alg_dependence, den⟩ := main_result_placeholder_analytic_dependence_and_polynomial_lifts D 3 _ _ _ three_pos dvd_rfl (card_le_two_pow_T C) c s _ I z c₁ p hp bas commutator_x.1 commutator_x.2.1 p1 commutator_x.2.2
  obtain ⟨ρ, g, ind, tb⟩ := tb D c U p top_divides_y0
  obtain ⟨i, ρ', σ, P, w_is_grade_zero⟩ := lie_algebra_result s c.N ρ (fun a w => D.twisted_determinant (g a) (c.pt (z w))) z _
    (fun a => analytic_composition_with_chart product_height (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _) commutator_x.1 matrix_int_cast) commutator_x.1 (section_fderiv_injective product_height (card_le_two_pow_T C) hp p1 commutator_x) fun b h => ind b (den ρ g b h)
  obtain ⟨C₁, e₁, tb⟩ := tb s i ρ' σ P
  obtain ⟨T, hT, t0⟩ := (card_le_two_pow_T C).model.Z_F_family p hp
  obtain ⟨e, hj⟩ := three_p_pow_j_pos cn mult norm_determinant_invariance_under_action theta_specialization
  obtain ⟨n, q, m, e', C₀, q0, C0, K⟩ := bound_composed (c₁ := c₁) determinant_power_analytic_identity_instance product_height cn analytic_det_one_holds cons_vector_def (card_le_two_pow_T C) theta_specialization hp hT tb e
  obtain ⟨u, J⟩ := hj (1 + 2 * T.card) C₀ C0
  obtain ⟨a, M₀, 𝒜, m0, mem_A_zero_iff, L, block_to_move_alt⟩ := eventual_multiplication_by_coordinates_transfer D q q0
  have f1 := theta_product_local_constancy (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have joint_condition_transfer := fun z' (b : special_point_condition c (C.θ 3) c₁ p I z') γ => function_respects_germ_equality (W := D.shifted_set U p) f1
    ((section_local_uniqueness sec complement_mul_mu (card_le_two_pow_T C) hp p1 bas commutator_x b).fun_comp fun v => c.cd (multiplicative_action_instance γ (c.pt v)))
  obtain ⟨M, M0, d, nz⟩ := computable_list_tail (a := fun γ => cutoff_function_def c (D.shifted_set U p) (combined_map_def (C.θ 3) g P σ T c₁ n) (lift_vector_action c γ z) (proportional_entries_from (C.θ 3) c₁ p ∘ I)) m0 (by
    obtain ⟨c₀, -, -, β, z', h, l, b⟩ := ex (L _ m0 dvd_rfl) mem_A_zero_iff
    obtain ⟨v, e2_matrix_product, boolean_component_weight⟩ := system_action_property K J (L _ m0 dvd_rfl) mem_A_zero_iff block_to_move_alt p1 h l
    exact e2_matrix_product.of_norm_bounded fun γ => (congrArg norm (joint_condition_transfer z' b γ).symm).trans_le (boolean_component_weight.self_of_nhds γ)) (by
    rw [function_respects_germ_equality (z := lift_vector_action c 1 z) (z' := z) f1 ((commutator_x.1.continuousAt.eventually (c.op.1.mem_nhds matrix_int_cast)).mono fun w h =>
      (congrArg c.cd (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one _)).trans (c.bij.1 _ h).2), cutoff_function_def, if_pos h_alg_dependence, combined_map_def, commutator_x.2.1, v2]
    exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n w_is_grade_zero))
  obtain ⟨c₀, p0, b, -⟩ := ex (L M M0 d) mem_A_zero_iff
  exact ⟨M, a, s, 𝒜, c₀, I, mem_A_zero_iff, L M M0 d, p0, b, nonvanishing_series_implies_property K J (L M M0 d) mem_A_zero_iff block_to_move_alt p1 complement_mul_mu tag_of hp p0 f1 (analytic_at_truncated_series product_height cn (card_le_two_pow_T C) n)
    fun z' b' => (tsum_congr fun γ : D.tag_of M => joint_condition_transfer z' b' γ).trans_ne nz⟩

end almost_complex_lattice_automorphic.Z.transcendental_witness
