import Proofs.weighted_submodule_membership

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework (bound_q_s_l_m global_bound_constant power_sum_coefficient_sequence bound_with_kappa bound_q_m)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (twisted_gl_map)

namespace degree_bound_frobenius_twist

theorem eval_bounded_by_degree {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] (f : MvPolynomial (move_type r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : map_stab p (ring_dim r m) K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  rw [mem_valuation_set_iff_val_eq.1 (algebra_map_homogeneous_degree_bound (p := p) (fun _ => Nat.succ_pos m) (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem eval_mul_in_submodule {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] {S : Submodule K (computable_with_exp_bound K (ring_dim r m))}
    {x f : MvPolynomial (move_type r) K} {n : ℕ} (hx : map_stab p (ring_dim r m) K x ∈ S) (hf : f.totalDegree ≤ n) :
    map_stab p (ring_dim r m) K (x * f) ∈ S * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (eval_bounded_by_degree f hf)

theorem total_degree_mul_le_add_degree_bound_frobenius_twist {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem quantity_identities (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    recursive_sequence_base_and_step q s l m κ 1 = 8 * bound_with_kappa q s l m κ ∧ 24 * bound_with_kappa q s l m κ ≤ global_bound_constant 1 q r s l m κ / 2 := by
  refine ⟨by simp [recursive_sequence_base_and_step, power_sum_coefficient_sequence], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold global_bound_constant
  simp only [power_sum_coefficient_sequence]
  set T := bound_q_m q m + height_bound_framework.bound_m_times_base s l m + bound_q_s_l_m q s l m
  set S := bound_with_kappa q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end degree_bound_frobenius_twist

open degree_bound_frobenius_twist in
theorem main_result_witt_vector_decomposition : degree_bound_frobenius_twist := by
  intro polynomial_evaluation_main_result l_pos q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := quantity_identities q s l m κ r hq hr
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
  set coefficient_with_base := bound_q_s_l_m q s l m with h_in_annihilator
  set B := bound_with_kappa q s l m κ with hB
  set G := recursive_sequence_base_and_step q s l m κ 1
  set N := global_bound_constant 1 q r s l m κ / 2
  set c := twisted_gl_map p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 m M
  have hc : c ≠ 0 := (hM.map (twisted_gl_map p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := l_pos algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r h δ G c h0 hh hc
  set a := (X move_type.index_zero_index_type_constructors_3 : MvPolynomial (move_type r) algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
  set u := (C c⁻¹ ^ G : MvPolynomial (move_type r) algebraic_closure_zmod_p_probabilistic_independence_bounds_2) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (coefficient_with_base + δ) = a ^ coefficient_with_base * aeval ![a, X move_type.index_one_index_type_constructors_3] h * (u * Q₁) + a ^ G * (u * a ^ coefficient_with_base * Q₂) +
      (X move_type.eta_index * a + X move_type.theta_index * X move_type.index_one_index_type_constructors_3 - C c) * (u * a ^ coefficient_with_base * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ coefficient_with_base) * hE - (a ^ δ * a ^ coefficient_with_base) * hu1
  have hB1 : coefficient_with_base + κ + 1 ≤ B := by rw [h_in_annihilator, hB, bound_with_kappa]
  have from_membership : 1 ≤ k := by omega
  have h_bezout : map_stab p (ring_dim r m) algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (X move_type.eta_index * a + X move_type.theta_index * X move_type.index_one_index_type_constructors_3 - C c) ∈
      submodule_from_polys p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r m k (polynomial_from_product p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r (bound_q_m q m) g₀ θ s₀ n₀ M) := by
    have e : (X move_type.eta_index * a + X move_type.theta_index * X move_type.index_one_index_type_constructors_3 - C c : MvPolynomial (move_type r) algebraic_closure_zmod_p_probabilistic_independence_bounds_2) =
        map (twisted_gl_map p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 m) (polynomial_from_product p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r (bound_q_m q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, polynomial_from_product, constraint_system_algebraic_number_theory_minkowski]
    rw [e]
    exact polynomial_evaluation_main_result p algebraic_closure_zmod_p_probabilistic_independence_bounds_2 r m k _ 4 from_membership
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ coefficient_with_base).totalDegree ≤ coefficient_with_base := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (eval_mul_in_submodule ?_ ?_) (eval_mul_in_submodule ?_ ?_)) (eval_mul_in_submodule ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := total_degree_mul_le_add_degree_bound_frobenius_twist hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := total_degree_mul_le_add_degree_bound_frobenius_twist (total_degree_mul_le_add_degree_bound_frobenius_twist hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right h_bezout)
  · have := total_degree_mul_le_add_degree_bound_frobenius_twist (total_degree_mul_le_add_degree_bound_frobenius_twist hu0 haK) h3
    omega

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
