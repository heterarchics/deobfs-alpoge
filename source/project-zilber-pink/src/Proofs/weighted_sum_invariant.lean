import Proofs.solution_transfer_bound
import Proofs.coprime_matrix_submodule
import Proofs.sieve_mass_height_bound

open scoped NNReal BigOperators

namespace bounded_height_framework.E.implication_chain_framework.polynomial_function_family.weighted_sum_invariant_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m bounded_height_framework.E.implication_chain_framework

theorem scalar_mul_preserves_l1_bound (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, tag_of a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold measure_minkowski_constructions.tag_of
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem val_eq_M_val (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    lift_sum_formula n κ a = κ * ∑ l ∈ Finset.range n, (tag_of a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (scalar_mul_preserves_l1_bound n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h
  rw [h, measure_minkowski_constructions.lift_sum_formula, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem difference_bound_for_m_invariant : prop_difference_bound := by
  intro n κ a a' hκ rel_index_multiplicative_formula
  simp only [val_eq_M_val]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (tag_of a l : ℝ) - tag_of a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (rel_index_multiplicative_formula l).1)
  have h1 : ∀ l ∈ Finset.range n, (tag_of a l : ℝ) - tag_of a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (rel_index_multiplicative_formula l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((tag_of a l : ℝ) - tag_of a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

theorem solution_element_property_implies_height_degree_control (hoff : solution_element_property_implication_chain_framework) : implication_chains_a_b := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.bounded_prime_predicate (imag_det_def s) := hoff F s hs
  have is_real_vector : F.E.is_real_vector = k * ρ := by
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.field_element_property F.E.tomatrix_step_function_data_structure F.E.fin (imag_det_def s), ?_, ?_, ?_⟩
  · have h := euclidean_step_telescoping_bounds.bound_at_infinity F.E off
    rw [is_real_vector] at h
    exact h
  · show (F.E.box_sum_over_finite_set (imag_det_def s)).step_mean = k * y.step_mean
    rw [euclidean_step_telescoping_bounds.equals_sum F.E off]
    have e : ∀ v, (F.E.z v).step_mean = y.step_mean := fun v => by
      rw [F.scaled_ker_projection v]
      exact admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2 A.toadmissible_structure_entropy_decomposition_determinant (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.elliptic_height F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.scaled_ker_projection v]
      exact d.degree_invariant_under_torsor (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, is_real_vector, F.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3] at h
    show d.D (F.E.box_sum_over_finite_set (imag_det_def s)) ≤ _
    unfold theta_structure_torus_fourier_theta_series.step_integral
    push_cast at h ⊢
    linarith

end bounded_height_framework.E.implication_chain_framework.polynomial_function_family.weighted_sum_invariant_bounds
