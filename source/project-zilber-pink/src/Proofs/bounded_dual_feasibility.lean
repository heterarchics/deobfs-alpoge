import Proofs.diophantine_approx_bound_4
import Proofs.ackermann_growth_bounds
import Proofs.ominimal_definability
import Proofs.bounded_complex_properties_2
import Proofs.operator_norm_bounds

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds.polynomial_growth_bounds_4
open almost_complex_lattice_automorphic Matrix Filter fast_growing_bounds_algebraic.K almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds
def approx_pair_polynomial_approximation_bounds_2 (D : data_bundle_almost_complex_lattice_automorphic) (u : ℝ) : Prop := (∀ i, |D.y₀ i| ≤ u) ∧ ∀ x ∈ D.X, ∀ e : vec_2 D.n ℝ, (∀ i, |e i| ≤ 1) →
  0 ≤ -((u • D.y₀ + e) ⬝ᵥ transpose_relation D.L ℝ *ᵥ x) ∧ ∀ i, |x i| ≤ -((u • D.y₀ + e) ⬝ᵥ transpose_relation D.L ℝ *ᵥ x)
theorem tail_span (D : data_bundle_almost_complex_lattice_automorphic) : ∀ᶠ u in atTop, approx_pair_polynomial_approximation_bounds_2 D u := by
  obtain ⟨C, C0, h⟩ := norm_bound_via_negative_inner_product D.mem
  obtain ⟨K, K0, k⟩ := matrix_operator_norm_bound_adjoint_kernel_and_exponential_coordinate_bounds (transpose_relation D.L ℝ)
  filter_upwards [eventually_ge_atTop ‖D.y₀‖, eventually_ge_atTop ((D.n * K + 1) * C)] with u a b
  refine ⟨fun i => (norm_le_pi_norm D.y₀ i).trans a, fun x m e l => ?_⟩
  have c : e ⬝ᵥ transpose_relation D.L ℝ *ᵥ x ≤ D.n * (K * ‖x‖) :=
    (Finset.sum_le_card_nsmul Finset.univ (fun i => e i * (transpose_relation D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (l i)).trans ((norm_le_pi_norm (transpose_relation D.L ℝ *ᵥ x) i).trans (k x)))).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])
  have h1 := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right b (nonneg_of_mul_nonneg_right ((norm_nonneg x).trans (h x m)) C0)
  have : ‖x‖ ≤ -((u • D.y₀ + e) ⬝ᵥ transpose_relation D.L ℝ *ᵥ x) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  exact ⟨(norm_nonneg x).trans this, fun i => (norm_le_pi_norm x i).trans this⟩
theorem approximation_at_150 {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (h : bounded_integral_element_bounded_integrality D R) : derivation_eval_structure (A 150 R) (approx_pair_polynomial_approximation_bounds_2 D) := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two h.1
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  unfold approx_pair_polynomial_approximation_bounds_2
  exact predicate_approximation_truncation (sc_from_ack_two h.1) 150
theorem bound_at_153 {D : data_bundle_almost_complex_lattice_automorphic} {R b : ℕ} (h : bounded_integral_element_bounded_integrality D R) (l : A 153 R ≤ b) : bounded_approximation_properties_2.bounded_integer_vector_property_bounded_approximation_properties_2 D b := by
  obtain ⟨a, c⟩ := (holds_free_lattice_evaluation.zero_t _ (gl_scaling_invariance.tower_one_lower_bound h.1)).1 _ (approximation_at_150 h) (tail_span D).frequently _ le_rfl
  have u : A 1 (A 150 R) * A 1 (A 150 R) + 1 ≤ b :=
    (gl_scaling_invariance.ad h.1 (gl_scaling_invariance.filter_mul_step h.1 gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements h.1 (by decide))).trans l
  generalize A 1 (A 150 R) = N at a c u
  have e : ∀ i, |(round (N * D.y₀ i) : ℝ) - N * D.y₀ i| ≤ 1 := fun i => (abs_sub_comm _ _).trans_le ((abs_sub_round _).trans (by norm_num))
  refine ⟨fun i => round (N * D.y₀ i), fun i => ?_, fun x m => ?_⟩
  · have v := abs_add_le (N * D.y₀ i) ((round (N * D.y₀ i) : ℝ) - N * D.y₀ i)
    rw [add_sub_cancel, abs_mul, Nat.abs_cast] at v
    have w : |(round (N * D.y₀ i) : ℝ)| ≤ b :=
      (v.trans (add_le_add (mul_le_mul_of_nonneg_left (a i) N.cast_nonneg) (e i))).trans (by exact_mod_cast u)
    exact_mod_cast w
  · have v := c x m _ e
    rw [show ((N : ℝ) • D.y₀ + fun i => (round (N * D.y₀ i) : ℝ) - N * D.y₀ i) = int_to_rat_coe (cast_vec_int_to_rat fun i => round (N * D.y₀ i)) from
      funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat]] at v
    exact (pi_norm_le_iff_of_nonneg v.1).2 v.2
theorem global_property_holds_instance : prop_field_property_two := fun _ g _ _ R _ h l => bound_at_153 h ((infl_bound_via_A g (n := 99) (by omega) R).trans l)
end fast_growing_bounds_algebraic.approximation_valuation_bounds.polynomial_growth_bounds_4
