import Proofs.trace_bilinear_form_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem linear_map_preserves_generated_submodule {𝔩 : Lie g} (f : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ) (U : Submodule ℝ (matrix_over g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ real_span_lie 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem ad_L_bracket_in_submodule {𝔩 : Lie g} {x : matrix_over g ℝ} {U : Submodule ℝ (matrix_over g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ real_span_lie 𝔩, x * Y - Y * x ∈ U := linear_map_preserves_generated_submodule (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem rational_to_real_lie_span_mapping {α : multiplicative_submultiplicative g} {𝔩 coset_elem : Lie g} (h : ∀ A ∈ 𝔩, conjugate_by_gamma_group_action_analytic_solution ℚ α A ∈ coset_elem) : ∀ Y ∈ real_span_lie 𝔩, conjugate_by_gamma_group_action_analytic_solution ℝ α Y ∈ real_span_lie coset_elem :=
  linear_map_preserves_generated_submodule (LinearMap.mulRight ℝ (coord_is_special ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (coord_is_special ℝ α)) _ fun A hA => by
    have := toR_maps_lie_into_integral_form (h A hA)
    have e : ∀ β : multiplicative_submultiplicative g, toR (coord_is_special ℚ β) = coord_is_special ℝ β := fun β => toR_jacobian_eq β.1
    rwa [conjugate_by_gamma_group_action_analytic_solution, toR_preserves_matrix_mul, toR_preserves_matrix_mul, e, e] at this
theorem commutator_of_antisymmetric {R : Type} [CommRing R] {x y : matrix_over g R} (h : anti_commutes_with_J x) (k : anti_commutes_with_J y) : anti_commutes_with_J (x * y - y * x) := by
  simp only [anti_commutes_with_J, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem twisted_discriminant {𝔫 K : Lie g} {x : matrix_over g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem index_type_constructor (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : pade_approximation_main) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (action_preserves_subspace_and_rank : axiom_equivariance) {G : Type} [Group G] {ρ : Bool → G →* multiplicative_submultiplicative g} {𝒯}
    (F : compatible_family_truncated_gauge_approximation ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : cast_to_complex (s false) ∈ real_span_lie 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ real_span_lie 𝔫 ↔ anti_commutes_with_J Y ∧ ∀ γ, conjugate_by_gamma_group_action_analytic_solution ℝ (ρ false γ) Y ∈ real_span_lie 𝔪) ∧ ∀ t ∈ 𝒯, compatible_tau_lie 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ real_span_lie 𝔩 ↔ conjugate_by_gamma_group_action_analytic_solution ℝ (ρ false γ) Y ∈ real_span_lie 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (action_preserves_subspace_and_rank g _ ((choice_q_H_pi_bound g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨rational_to_real_lie_span_mapping (fun A hA => (mem_lie_iff_algebra_map h _).2 (by rwa [group_action_inv_right])) Y, fun hY => ?_⟩⟩
    have := rational_to_real_lie_span_mapping (fun A hA => (mem_lie_iff_algebra_map h A).1 hA) _ hY
    rwa [group_action_inv_right] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (choice_cp_log_q_bound g).2.1
  have mem : ∀ Y, Y ∈ real_span_lie (sInf (insert 𝔰 (Set.range f))) ↔ anti_commutes_with_J Y ∧ ∀ γ, conjugate_by_gamma_group_action_analytic_solution ℝ (ρ false γ) Y ∈ real_span_lie 𝔪 := fun Y => by
    rw [(choice_cp_log_q_bound g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ real_span_lie 𝔫, conjugate_by_gamma_group_action_analytic_solution ℝ (ρ false γ) x ∈ real_span_lie 𝔫 := fun γ x hx =>
    (mem _).2 ⟨action_preserves_isotropic _ _ ((mem x).1 hx).1, fun δ => by rw [← mul_right_mul, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ real_span_lie 𝔫, x ∈ real_span_lie 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, mul_right_one] at this
  have e : ∀ x, Z * x - x * Z = (cast_to_complex (s false) * x - x * cast_to_complex (s false)) -
      ((cast_to_complex (s false) - Z) * x - x * (cast_to_complex (s false) - Z)) := fun x => by noncomm_ring
  have hx := toR_maps_lie_into_integral_form hA
  have one_point_weighted_sum_probabilistic_independence_bounds : Z * toR A - toR A * Z ∈ real_span_lie 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact sub_preserves_isotropic (commutator_of_antisymmetric ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (total_scale _ st s hs _ hx)).1,
    fun γ => by
    rw [group_action_sub, group_action_mul_linear, group_action_mul_linear, integer_matrix_one, e]
    exact sub_mem (((m_divisible_by_three g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (total_scale _ st s hs _ (st γ _ hx)))⟩
  convert add_mem one_point_weighted_sum_probabilistic_independence_bounds (total_scale _ st t ht _ hx) using 1
  noncomm_ring

theorem main_theorem_implication_chain_one_group_action_estimates (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : pade_approximation_main) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (field_descent_valuation_3 : field_descent_valuation) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) (witt_ideal : lie_ideal_nerette_bound) :
    uniqueness_claim := fun g => by
  obtain ⟨c, witt_ideal⟩ := witt_ideal g
  refine ⟨c, fun G _ ρ 𝒯 𝔥 witness_lie N F s hs τ hτ ha ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, top_divides_y0⟩ := index_type_constructor l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound action_preserves_subspace_and_rank F 𝔥.normalizer hs (integral_form_monotone 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := (field_descent_valuation_3 g 𝔫 _).1 (top_divides_y0 s hs)
  have pf := ((field_descent_valuation_3 g 𝔨 _).2 matrix_left_inverse).2.1
  have left_kernel_of_one_minus_eps := ((l1 g).1 _ hn.1).1
  have analytic : ∀ Y, Y ∈ mono_order (s false) ↔ cast_to_complex (s false) * Y + Y * cast_to_complex (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ minimal_sub_object (s false) := matrix_left_inverse.2 _ fun Y ⟨one_le_y_x, y2⟩ => by
    have h_zero_set_cover := ((mem Y).1 (integral_form_monotone matrix_right_inverse one_le_y_x)).2 1
    rw [map_one, mul_right_one] at h_zero_set_cover
    have def_delta_weighted_term := ad_L_bracket_in_submodule (((choice_cp_log_q_bound g).2.2.1 𝔥 Y).1 h_zero_set_cover) _ ha.1.2.2
    have h_self_of_nhds_2 := ad_L_bracket_in_submodule (x := cast_to_complex (s false)) (U := real_span_lie (minimal_sub_object (s false))) (fun A hA => by
      have := ad_L_bracket_in_submodule (x := toR A) (U := real_span_lie (minimal_sub_object (s false))) (fun B hB => by
        have := toR_maps_lie_into_integral_form (ha.2 A hA B hB)
        rwa [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ def_delta_weighted_term
    have h_pred := (analytic Y).1 y2
    refine ((real_span_lie (minimal_sub_object (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert h_self_of_nhds_2 using 1
    linear_combination (norm := noncomm_ring) left_kernel_of_one_minus_eps * Y + 3 * Y * left_kernel_of_one_minus_eps - 2 * h_pred * cast_to_complex (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (lie_algebra_decomp g _).2.1 witness_lie ha'.1
  have double_poly_map : 𝔨 ≤ witness_lie := m1.trans (((choice_cp_log_q_bound g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have ad_J_is_idempotent_cubed : minimal_sub_object (τ false) ≤ 𝔫.normalizer :=
    ((choice_cp_log_q_bound g).2.2.2.2 _ ha'.1.1).2 _ (((choice_cp_log_q_bound g).2.2.1 𝔫 _).2 (top_divides_y0 τ hτ).2.2)
  obtain ⟨N', n1, shift_two⟩ := witt_ideal witness_lie 𝔨 _ N hn matrix_left_inverse.1 double_poly_map (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (twisted_discriminant pf (fun a h => pair_four_eq_neg_2 (twisted_discriminant pf (fun a h => ad_J_is_idempotent_cubed (ha'.2 y hy a (double_poly_map h))) matrix_right_inverse a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => n0_times_c0_cubed_bound ?_, matrix_left_inverse, m1, shift_two, by exact_mod_cast n1⟩
  have := (((galois_gl_finite_fiber_3 g 𝔫 _ (top_divides_y0 s hs)).2.2.2.1 𝔨 matrix_left_inverse.1).1.1 unit_shift_lemma.symm.subset)
    ⟨ad_L_bracket_in_submodule (top_divides_y0 s hs).2.2 x ((mem x).2 ⟨x1, c0_prime_bound⟩), (analytic _).2 (by linear_combination (norm := noncomm_ring) left_kernel_of_one_minus_eps * x - x * left_kernel_of_one_minus_eps)⟩
  have z := linear_map_preserves_generated_submodule (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm

theorem main_theorem_implication_chain_one_restated : conditional_core_propagation := fun l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound _ galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp action_preserves_subspace_and_rank witt_ideal => main_theorem_implication_chain_one_group_action_estimates l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp action_preserves_subspace_and_rank witt_ideal

end matrix_quadratic_form_bounds.number_theoretic_transfer.G
