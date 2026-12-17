import Proofs.summable_majorant_bound
import Proofs.growth_bound_predicates_2
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.braid_structure
open Matrix Filter Topology Metric automorphic_forms.integer_matrix_properties
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (group_action_preserves_subset gl_rep_one action_composition_group_action_height_bounds_2 int_matrix_mul_compat_complex vector_x lam_ge_1)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
theorem summable_inverse_power_rho {G ι : Type} [Fintype ι] (z : G → ι → ℤ) (hz : Function.Injective z) (ρ : G → ℝ) (C : ℝ) (c : ℕ)
    (h1 : ∀ γ, 1 ≤ ρ γ) (h : ∀ γ i, |(z γ i : ℝ)| ≤ C * ρ γ ^ c) : Summable fun γ => (ρ γ)⁻¹ ^ (c * (Fintype.card ι + 2)) := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Option ι)))
  let w : G → L := fun γ => ⟨fun i => ((i.elim 1 (z γ) : ℤ) : ℝ),
    ((Pi.basisFun ℝ (Option ι)).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨_, rfl⟩⟩
  have hw : Function.Injective w := fun γ δ e => hz (funext fun i =>
    Int.cast_injective (α := ℝ) (congrFun (congrArg Subtype.val e) (some i)))
  have hr : Module.finrank ℤ L < Fintype.card ι + 2 :=
    lt_of_le_of_lt (finrank_range_le_card (R := ℤ) (Pi.basisFun ℝ (Option ι))) (by rw [Fintype.card_option]; omega)
  have hs := ((ZLattice.summable_norm_pow_inv (L := L) _ hr).comp_injective hw).mul_left ((1 + |C|) ^ (Fintype.card ι + 2))
  refine hs.of_nonneg_of_le (fun γ => by have := h1 γ; positivity) fun γ => ?_
  have a1 := h1 γ
  have a2 := one_le_pow₀ (n := c) a1
  have a3 : 1 ≤ ‖w γ‖ := le_trans (by simp [w]) (norm_le_pi_norm (w γ).1 none)
  have a_le_t_minus_invR_times_J_with_Q : ‖w γ‖ ≤ (1 + |C|) * ρ γ ^ c := (pi_norm_le_iff_of_nonneg (x := (w γ).1) (by positivity)).2 (by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans a2)
    rintro (_ | i)
    · exact le_trans (by simp [w]) (one_le_mul_of_one_le_of_one_le (by simp) a2)
    · exact (h γ i).trans (by linarith))
  rw [pow_mul, Function.comp, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rwa [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
theorem matrix_entry_summability (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (m : ℕ) => ∀ d ≤ n, Summable fun A : sq_matrix d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : sq_matrix d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  have h := fun d => summable_inverse_power_rho (fun (A : sq_matrix d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨n * n + 2, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (by rw [one_mul, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul l l) 2)⟩
theorem filtration_decomposition_implies_hypothesis_e (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : hypothesis_e_matrix_determinant_diophantine_approximation := fun n => by
  obtain ⟨m, matrix_entry_summability⟩ := matrix_entry_summability n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b derivation_vanishes_on_k0 => ?_⟩
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.galois_coefficient_uniform_bound (D := D) L.lie_algebra_property_instance
  obtain ⟨u, hu, h1⟩ : ∃ u : D.tag_of M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖multiplicative_action_instance γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((matrix_entry_summability _ l).comp_injective (i := fun γ : D.tag_of M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (lam_ge_1 _) (lam_ge_1 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (membership_implies_condition γ.2) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : automorphic_data_axioms D.X (fun γ : D.tag_of M => multiplicative_action_instance γ.1) (fun γ => D.twisted_determinant (integer_cast_bound_at_level D γ.1)) (fun y => √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => group_action_preserves_subset (membership_implies_condition γ.2) u, fun y _ => gl_rep_one y, fun γ δ y u => ⟨action_composition_group_action_height_bounds_2 _ _ y,
      (congrArg (D.twisted_determinant · y) (int_matrix_mul_compat_complex γ.1 δ.1)).trans ((vector_x cn (membership_implies_condition δ.2) u).2.1 _)⟩, fun γ y u => by
        rw [← (vector_x cn (membership_implies_condition γ.2) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, lam_ge_1 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, mu_prime_at_base, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) (show 2 * (a + 2 * m) ≤ k by nlinarith))
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : D.tag_of M, D.smooth_decay_condition (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ.1 k h) := fun γ => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_invariant_under_group c (membership_implies_condition γ.2) ⟨hh, C, a, b⟩).1
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _).1 (fun y hy => (vector_x cn (membership_implies_condition γ.2) hy).1) k
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ γ : D.tag_of M, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)), fun y hy => by
      obtain ⟨g_at_base, g1, -, g2, -⟩ := g y hy
      have matrix_right_inverse := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (lam_ge_1 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (lam_ge_1 y)) m)))) mu_prime_at_base))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one g_at_base.le g1 two_ne_zero)) g_at_base.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left matrix_right_inverse (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  obtain ⟨B, hB⟩ := bounded_on K hu h1 mu_prime_at_base hE
  exact ⟨⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.summable_family_analytic_membership c ho (hu.mul_left _) extract_witness_from_existential_bounded_field_degree_framework).1, fun γ i y hy => K.measure_m_equals_opaque_constant k ⟨γ, i⟩ hy⟩, ⟨B ^ 2, fun y hy => by
    rw [← Real.sq_sqrt (g y hy).1.le, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB y hy) 2⟩, fun y hy v e => l2_distance_squared c ho (hu.mul_left _) extract_witness_from_existential_bounded_field_degree_framework hy e⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.braid_structure
