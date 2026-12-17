import Proofs.ackermann_tower_properties
import Proofs.summable_majorant_interpolation
import Proofs.analytic_jacobian_determinant
import Proofs.analytic_poly_lift

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.transcendental_witness
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.transcendental_witness Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property)
variable {s : ℕ} {w : algebraic_element s} {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {k : ℕ}
section
variable {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i ρ ρ' : ℕ} {g : Fin ρ → sq_matrix D.n ℂ}
  {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i ≃ Fin ρ ⊕ Fin ρ'} {T : Finset κ} {c₁ : κ} {p : vec_2 D.n ℝ} {W : Set (vec_2 D.n ℝ)}
lemma bound_composed (product_height : group_action_analytic_solution.m_property) (cn : image_density_property) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C C' : ℝ} {e e₀ e' m q : ℕ}
    (hm : ∀ (A : algebraic_element s → Fin s → algebraic_element s) (h : algebraic_element s → ℂ) (f : matrix_entries_in_subring_factorization_bound_matrix_iterates s i → algebraic_element s → ℂ) p, AnalyticAt ℂ A p → AnalyticAt ℂ h p →
      (∀ μ, AnalyticAt ℂ (f μ) p) → taylor_determinant A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) * taylor_determinant (constant_direction_field s) f p)
    (tb : ∀ y ∈ W, ∃ t, uniformly_expressible_family D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, iterated_derivative_norm_bound A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖taylor_determinant A (row_at_label c g P σ z) w‖ ^ 2 ≤ C * inner_product_of_Z_up D y * x ^ e)
    (hj : ∀ t, uniformly_expressible_family D t → ∃ (α : sq_matrix D.n ℚ) (i₀ : κ), character_span_and_polynomial_separation D q α ∧ (∀ j, ‖proportional_entries_from θ i₀ (map_submodule_by_linear D α (t *ᵥ c.pt (c.cd p))) j‖ ≤ 1) ∧
      ∀ s (A : algebraic_element s → Fin s → algebraic_element s) (v : algebraic_element s → algebraic_element c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = c.cd p → 1 ≤ x →
        (∀ j, iterated_derivative_norm_bound A i (fun w' => proportional_entries_from θ i₀ (map_submodule_by_linear D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧ (∀ j, iterated_derivative_norm_bound A i (fun w' => v w' j - c.cd p j) w x') ∧
          product_norm_ratio_sum D θ 𝒯 (t *ᵥ c.pt (c.cd p)) * x' ^ (e * (k * (1 + 2 * T.card) + e₀)) ≤ C' * x ^ e') :
    adjoin_set_from_b θ i c₁ W (combined_map_def θ g P σ T c₁ (c := c) (2 * (k * (1 + 2 * T.card) + e₀))) q (m * (2 * (k * (1 + 2 * T.card) + e₀))) e'
      fun y => |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'| * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition θ 𝒯 k (1 + 2 * T.card) y * inner_product_of_Z_up D y ^ e₀ := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨_, _, to_onnf_abbrev, -⟩ := (cn D).2.2.2.2
  have analytic_det_one_holds := ultraproduct_germs_and_hyperfilter.analytic_det_one_holds
  intro z w a h v
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x A_monotone_in_k_bounded_matrix_rational_approximation x1 symplectic_block_from_XZ j => ?_⟩
  obtain ⟨x', h_measure_of_cell, triangle_ineq_3, extract_witness_from_existential_bounded_field_degree_framework⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x A_monotone_in_k_bounded_matrix_rational_approximation ((analytic_det_one_holds D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (symplectic_block_from_XZ j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (pt_maps_omega_to_X h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w A_monotone_in_k_bounded_matrix_rational_approximation analyticAt_const (analytic_at_section_map_analytic_sections_and_group_actions (g := g) (P := P) (σ := σ) product_height cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (pt_maps_omega_to_X h))) T.card
  have := stabilizer_is_valid (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * proportional_entries_from θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [proportional_entries_from, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq covering_condition_weight_decomposition_proximity.finset_product_norm_ratio_alt_form.symm))
    (to_onnf_abbrev _ (pt_maps_omega_to_X h)).1.le (to_onnf_abbrev _ (pt_maps_omega_to_X h)).2.1 covering_condition_weight_decomposition_proximity.finset_product_norm_ratio_nonneg (zero_le_one.trans x1) (zero_le_one.trans h_measure_of_cell)
    (tb z w A x' a A_monotone_in_k_bounded_matrix_rational_approximation (c.bij.1 _ h).2.symm v h_measure_of_cell triangle_ineq_3) extract_witness_from_existential_bounded_field_degree_framework
  refine (Eq.trans_le ?_ this).trans_eq (by unfold approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition; change _ * (product_norm_ratio_sum D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show taylor_determinant A (row_at_label c g P σ z) w = _ from e1, combined_map_def, mul_pow, ← pow_mul]
  congr 1; ring

lemma power_bound_propagation {F : (algebraic_element s → algebraic_element c.N) → algebraic_element s → ℂ} {q m e : ℕ} {Ψ Ψ₁ : vec_2 D.n ℝ → ℝ} (K : adjoin_set_from_b θ i c₁ W F q m e Ψ) {ν : vec_2 D.n ℝ → ℂ} {U : ℝ}
    (h : ∀ y ∈ D.X, Ψ y * ‖ν y‖ = Ψ₁ y ∧ 0 ≤ Ψ₁ y ∧ Ψ₁ y ≤ U) (j : ℕ) :
    adjoin_set_from_b θ i c₁ W (fun z w => (F z w * ν (c.pt (z w))) ^ (j + 1)) q (m * (j + 1)) (e * (j + 1)) fun y => U ^ j * Ψ₁ y := fun z w a o v => by
  obtain ⟨α, i₀, dq, le, extract_witness_from_existential_bounded_field_degree_framework⟩ := K z w a o v
  refine ⟨α, i₀, dq, le, fun A x A_monotone_in_k_bounded_matrix_rational_approximation x1 symplectic_block_from_XZ l => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h _ (pt_maps_omega_to_X o)
  have := h2.trans h3
  by_cases n : θ (c.pt (z w)) c₁ = 0
  · rw [proportional_entries_from, n, div_zero, mul_zero, norm_zero]; positivity
  have bound_iterated := mul_le_mul_of_nonneg_right (extract_witness_from_existential_bounded_field_degree_framework A x A_monotone_in_k_bounded_matrix_rational_approximation x1 symplectic_block_from_XZ c₁) (norm_nonneg (ν (c.pt (z w))))
  have k_leq_R_bound := mul_le_mul_of_nonneg_right (extract_witness_from_existential_bounded_field_degree_framework A x A_monotone_in_k_bounded_matrix_rational_approximation x1 symplectic_block_from_XZ l) (norm_nonneg (ν (c.pt (z w))))
  rw [mul_assoc (x ^ e), h1, ← norm_mul] at bound_iterated k_leq_R_bound
  rw [proportional_entries_from, div_self n, mul_one] at bound_iterated
  refine (Eq.trans_le ?_ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (bound_iterated.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) j) k_leq_R_bound
    (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [← norm_pow, ← norm_mul]
  congr 1; ring
end
lemma real_cast_bound_at_level (pow : adjoin_power_membership) {Γ : Type} [Group Γ] {a : Γ → ℂ} {g : Γ → ℝ} {μ : Γ → Γ → ℂ} {B : ℝ} {S : ℕ} (g_at_base : ∀ γ, 0 < g γ)
    (b : ∀ γ, ‖a γ‖ ≤ B * g γ) (a1 : a 1 ≠ 0) (h : ∀ δ γ, g γ * ‖μ δ γ‖ = g (δ⁻¹ * γ)) (trace_zero_sl2_subalgebra : Summable g) (l : 2 * ∑' γ, g γ ≤ S * g 1) :
    ∃ δ j, j + 1 ≤ 8 * S ^ 2 ∧ ∑' γ, (a γ * μ δ γ) ^ (j + 1) ≠ 0 := by
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove (Set.range fun γ => ‖a γ‖ / g γ) := ⟨B, Set.forall_mem_range.2 fun γ => (div_le_iff₀ (g_at_base γ)).2 (b γ)⟩
  have p := (div_pos (norm_pos_iff.2 a1) (g_at_base 1)).trans_le (le_ciSup extract_witness_from_existential_bounded_field_degree_framework 1)
  obtain ⟨δ, d⟩ := exists_lt_of_lt_ciSup (half_lt_self p)
  have e : ∀ γ, ‖a γ * μ δ γ‖ = ‖a γ‖ / g γ * g (δ⁻¹ * γ) := fun γ => by rw [← h, ← mul_assoc, div_mul_cancel₀ _ (g_at_base γ).ne', norm_mul]
  have k : ∀ γ, ‖a γ * μ δ γ‖ ≤ 2 * (‖a δ‖ / g δ) * g (δ⁻¹ * γ) := fun γ =>
    (e γ).trans_le (mul_le_mul_of_nonneg_right ((le_ciSup extract_witness_from_existential_bounded_field_degree_framework γ).trans (by linarith)) (g_at_base _).le)
  have s1 := ((Equiv.mulLeft δ⁻¹).hasSum_iff.2 trace_zero_sl2_subalgebra.hasSum).mul_left (2 * (‖a δ‖ / g δ))
  have s2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) k s1.summable
  have q := (half_pos p).trans d
  obtain ⟨j, ring_int_embedding, delta_x_expansion_sum, delta_eq_difference⟩ := pow _ (fun γ => a γ * μ δ γ) δ S s2.of_norm (norm_pos_iff.1 ((mul_pos q (g_at_base _)).trans_eq (e δ).symm))
    ((hasSum_le k s2.hasSum s1).trans (by rw [e, inv_mul_cancel]; nlinarith))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ring_int_embedding.ne'
  exact ⟨δ, j, delta_x_expansion_sum, delta_eq_difference⟩
variable {C : D.galois_descent_data_approximation_admissibility}
lemma three_p_pow_j_pos (cn : image_density_property) (norm_determinant_invariance_under_action : polynomial_growth_in_theta) (theta_specialization : ∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) {e : ℕ} {u : D.tag_of 3 → ℝ} (trace_zero_sl2_subalgebra : Summable u)
    (hu : ∀ y ∈ D.X, ∀ γ : D.tag_of 3, inner_product_of_Z_up D (multiplicative_action_instance γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ) (n : ℕ) (C₀ : ℝ) (C0 : 0 ≤ C₀) :
    ∃ u, summable_bound_condition D (fun y => C₀ * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (C.θ 3) (C.𝒯 3) k n y * inner_product_of_Z_up D y ^ e) e u := by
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

lemma preservation_of_dominated_bound_under_translation {Ψ : vec_2 D.n ℝ → ℝ} {e : ℕ} {u : D.tag_of 3 → ℝ} (J : summable_bound_condition D Ψ e u) (δ : D.tag_of 3) {V : ℝ} (v : 0 ≤ V) :
    (summable_bound_condition D (fun y => V * Ψ (multiplicative_action_instance δ.1 y)) e fun γ => V * u (δ * γ)) ∧ ∀ y ∈ D.X, Ψ (multiplicative_action_instance δ.1 y) ≤ ∑' γ, u γ := by
  obtain ⟨a, b, d, h⟩ := J
  refine ⟨⟨fun y => mul_nonneg v (a _), ((Equiv.mulLeft δ).summable_iff.2 b).mul_left V, fun γ => mul_nonneg v (d _), fun y m => ?_⟩,
    fun y m => (h y m).2.elim fun ε k => (k δ).trans (b.le_tsum _ fun _ _ => d _)⟩
  simp only [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2]
  exact ⟨fun γ => (mul_le_mul_of_nonneg_left ((h y m).1 (δ * γ)) v).trans_eq (by ring),
    (h y m).2.imp fun ε k γ => mul_le_mul_of_nonneg_left ((k (δ * γ)).trans_eq (by rw [mul_assoc])) v⟩
section
variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {F : (algebraic_element s → algebraic_element c.N) → algebraic_element s → ℂ} {Ψ : vec_2 D.n ℝ → ℝ}
  {u : D.tag_of 3 → ℝ} {p : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} (K : adjoin_set_from_b (C.θ 3) i c₁ (D.shifted_set U p) F q m e' Ψ) (J : summable_bound_condition D Ψ e u)
  (L : filtration_pair M 𝒜) (mem_A_zero_iff : 𝒜 0 = 1) (block_to_move_alt : ∀ α, character_span_and_polynomial_separation D q α → ∃ i, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L mem_A_zero_iff block_to_move_alt p1
lemma nonvanishing_series_implies_property {R : ℕ} (hR : m + i + e' ≤ R) (complement_mul_mu : strong_lift_property) (tag_of : subring_containment_property) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, special_point_condition c (C.θ 3) c₁ p I z →
      ∑' γ : D.tag_of M, cutoff_function_def c (D.shifted_set U p) F (lift_vector_action c γ z) (proportional_entries_from (C.θ 3) c₁ p ∘ I) ≠ 0) :
    analytic_bound_condition R (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (base_instance_from_chart L C).model.Z_F_family p hp
  obtain ⟨Ξ, h_stabilizer_15⟩ : ∃ Ξ : (algebraic_element s → _) → algebraic_element s → ℂ, ∀ β w z, morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.tag_of M, cutoff_function_def c (D.shifted_set U p) F (lift_vector_action c γ z) w :=
    ⟨fun β w => ∑' γ : D.tag_of M, cutoff_function_def c (D.shifted_set U p) F (lift_vector_action c γ (Classical.epsilon fun z => morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.is_lift_unique L complement_mul_mu (Classical.epsilon_spec (p := fun z => morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        sum_invariant_under_group_action f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, hR, ?_, fun β w h n => ?_, fun β h e => ?_⟩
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

end
end fast_growing_bounds_algebraic.Z.transcendental_witness
