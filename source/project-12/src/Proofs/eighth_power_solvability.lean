import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace eighth_power_solvability

theorem H_sq_root {k M : Type} [Field k] [IsAlgClosed k] [Field M] (ψ : k →+* M) {n : ℕ} (hn : 0 < n)
    (s : k) (x c : M) (h : x ^ n = ψ s * c ^ n) : ∃ ζ : k, ζ ^ n = s ∧ x = ψ ζ * c := by
  by_cases hc : c = 0
  · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq s hn
    refine ⟨ζ, hζ, ?_⟩
    subst hc
    rw [zero_pow hn.ne', mul_zero] at h
    rw [mul_zero]
    exact (pow_eq_zero_iff hn.ne').mp h
  · have hp : (Polynomial.X ^ n - Polynomial.C s : Polynomial k) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hn s
    have derivation_valuation_transfer_from_hypotheses : c ^ n ≠ 0 := pow_ne_zero _ hc
    have hr : ((Polynomial.X ^ n - Polynomial.C s).map ψ).IsRoot (x / c) := by
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, div_pow, h]
      field_simp
      ring
    obtain ⟨ζ, hζ⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits _).mem_range_of_isRoot hp hr)
    refine ⟨ζ, ?_, ?_⟩
    · apply ψ.injective
      rw [map_pow, hζ, div_pow, h]
      field_simp
    · rw [hζ]
      field_simp

theorem product_upper_set {k L : Type} [Field k] [Field L] [Algebra k L] (y : Fin 4 → L) (z0 derivation_pair_in_closure total_scale logHeight_ratio_bound_triple α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : derivation_pair_in_closure ^ 8 = 1) (h2 : total_scale ^ 8 = -1) (h3 : logHeight_ratio_bound_triple ^ 8 = -1)
    (e1 : (algebraMap k L z0 * y 0) ^ 2 + (algebraMap k L derivation_pair_in_closure * y 1) ^ 2 =
      algebraMap k L α * (algebraMap k L total_scale * y 2) * (algebraMap k L logHeight_ratio_bound_triple * y 3))
    (e2 : (algebraMap k L total_scale * y 2) ^ 2 + (algebraMap k L logHeight_ratio_bound_triple * y 3) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * y 0) * (algebraMap k L derivation_pair_in_closure * y 1)) :
    ∃ δ β γ : k, δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ quadratic_pair_relation δ β γ y := by
  refine ⟨α ^ 2 * total_scale ^ 4 * z0 ^ 4, α * total_scale * logHeight_ratio_bound_triple * z0 ^ 6, -(α * z0 * derivation_pair_in_closure * total_scale ^ 6),
    ?_, ?_, ?_, ?_⟩
  · rw [show (α ^ 2 * total_scale ^ 4 * z0 ^ 4) ^ 2 = α ^ 4 * total_scale ^ 8 * z0 ^ 8 by ring, hα, h2, h0]
    norm_num
  · rw [show (α * total_scale * logHeight_ratio_bound_triple * z0 ^ 6) ^ 8 = (α ^ 4) ^ 2 * total_scale ^ 8 * logHeight_ratio_bound_triple ^ 8 * (z0 ^ 8) ^ 6 by ring,
      hα, h2, h3, h0]
    norm_num
  · rw [show (-(α * z0 * derivation_pair_in_closure * total_scale ^ 6)) ^ 8 = (α ^ 4) ^ 2 * z0 ^ 8 * derivation_pair_in_closure ^ 8 * (total_scale ^ 8) ^ 6 by ring,
      hα, h0, h1, h2]
    norm_num
  · have H0 : (algebraMap k L z0) ^ 8 = 1 := by rw [← map_pow, h0, map_one]
    have H2 : (algebraMap k L total_scale) ^ 8 = -1 := by rw [← map_pow, h2, map_neg, map_one]
    simp only [quadratic_pair_relation, Algebra.smul_def, map_mul, map_pow, map_neg]
    set a := algebraMap k L α
    set base_valuation := algebraMap k L z0
    set period_matrix_col0 := algebraMap k L derivation_pair_in_closure
    set between_points_inequality := algebraMap k L total_scale
    set weight_vector_root_height_bounds_3_3 := algebraMap k L logHeight_ratio_bound_triple
    constructor
    · linear_combination (a ^ 2 * between_points_inequality ^ 4 * base_valuation ^ 4) * base_valuation ^ 6 * e1
        + (-(a ^ 2 * between_points_inequality ^ 4 * base_valuation ^ 4 * y 0 ^ 2) - a ^ 2 * base_valuation ^ 2 * period_matrix_col0 ^ 2 * between_points_inequality ^ 4 * y 1 ^ 2) * H0
        + (-(a ^ 2 * base_valuation ^ 2 * period_matrix_col0 ^ 2 * between_points_inequality ^ 4 * y 1 ^ 2)) * H2
    · linear_combination (-(a ^ 2 * between_points_inequality ^ 4 * base_valuation ^ 4) * between_points_inequality ^ 6) * e2
        + (a ^ 2 * between_points_inequality ^ 2 * weight_vector_root_height_bounds_3_3 ^ 2 * base_valuation ^ 4 * y 3 ^ 2) * H0
        + (a ^ 2 * between_points_inequality ^ 4 * base_valuation ^ 4 * y 2 ^ 2 + a ^ 2 * between_points_inequality ^ 2 * weight_vector_root_height_bounds_3_3 ^ 2 * base_valuation ^ 4 * y 3 ^ 2) * H2

end eighth_power_solvability

namespace eighth_power_solvability

theorem combined_construction {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 → L) (p1 p2 two_pow_le_ack_three : Fin 4)
    (n1 : p1 ≠ 0) (norm_of_two_eq_half : p2 ≠ 0) (degree_triple : two_pow_le_ack_three ≠ 0) (h_pow_ne_zero_7 : p1 ≠ p2) (h_cubic_bound_5 : p1 ≠ two_pow_le_ack_three) (u_sum_ne_zero : p2 ≠ two_pow_le_ack_three)
    (z0 derivation_pair_in_closure total_scale logHeight_ratio_bound_triple α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : derivation_pair_in_closure ^ 8 = 1) (h2 : total_scale ^ 8 = -1) (h3 : logHeight_ratio_bound_triple ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a 0) ^ 2 + (algebraMap k L derivation_pair_in_closure * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L total_scale * a p2) * (algebraMap k L logHeight_ratio_bound_triple * a two_pow_le_ack_three))
    (e2 : (algebraMap k L total_scale * a p2) ^ 2 + (algebraMap k L logHeight_ratio_bound_triple * a two_pow_le_ack_three) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a 0) * (algebraMap k L derivation_pair_in_closure * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      quadratic_pair_relation δ β γ (a ∘ swap_properties j) := by
  have c1 : p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
  have c2 : p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
  have matrix_divisibility_implies_subspace_preservation : two_pow_le_ack_three = 1 ∨ two_pow_le_ack_three = 2 ∨ two_pow_le_ack_three = 3 := by omega
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    rcases matrix_divisibility_implies_subspace_preservation with rfl | rfl | rfl
  all_goals first
    | (exfalso; revert n1 norm_of_two_eq_half degree_triple h_pow_ne_zero_7 h_cubic_bound_5 u_sum_ne_zero; decide)
    | (refine ⟨0, product_upper_set _ z0 derivation_pair_in_closure total_scale logHeight_ratio_bound_triple α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [swap_properties, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨0, product_upper_set _ z0 derivation_pair_in_closure logHeight_ratio_bound_triple total_scale α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [swap_properties, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, product_upper_set _ z0 derivation_pair_in_closure total_scale logHeight_ratio_bound_triple α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [swap_properties, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, product_upper_set _ z0 derivation_pair_in_closure logHeight_ratio_bound_triple total_scale α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [swap_properties, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, product_upper_set _ z0 derivation_pair_in_closure total_scale logHeight_ratio_bound_triple α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [swap_properties, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, product_upper_set _ z0 derivation_pair_in_closure logHeight_ratio_bound_triple total_scale α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [swap_properties, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)

theorem sym {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L)
    (p0 p1 p2 two_pow_le_ack_three : Fin 4) (h_u0_u1_ne_zero : p0 ≠ p1) (h_neq_p0_p2 : p0 ≠ p2) (p0_ne_p3 : p0 ≠ two_pow_le_ack_three) (h_pow_ne_zero_7 : p1 ≠ p2)
    (h_cubic_bound_5 : p1 ≠ two_pow_le_ack_three) (u_sum_ne_zero : p2 ≠ two_pow_le_ack_three) (z0 derivation_pair_in_closure total_scale logHeight_ratio_bound_triple α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : derivation_pair_in_closure ^ 8 = 1) (h2 : total_scale ^ 8 = -1) (h3 : logHeight_ratio_bound_triple ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a p0) ^ 2 + (algebraMap k L derivation_pair_in_closure * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L total_scale * a p2) * (algebraMap k L logHeight_ratio_bound_triple * a two_pow_le_ack_three))
    (e2 : (algebraMap k L total_scale * a p2) ^ 2 + (algebraMap k L logHeight_ratio_bound_triple * a two_pow_le_ack_three) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a p0) * (algebraMap k L derivation_pair_in_closure * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      quadratic_pair_relation δ β γ (a ∘ swap_properties j) := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 8)
  have hz : p0 = 0 ∨ p1 = 0 ∨ p2 = 0 ∨ two_pow_le_ack_three = 0 := by omega
  have permuted_u_nonzero : (ω * z0) ^ 8 = -1 := by rw [mul_pow, hω, h0]; ring
  have g1 : (ω * derivation_pair_in_closure) ^ 8 = -1 := by rw [mul_pow, hω, h1]; ring
  have g2 : (ω * total_scale) ^ 8 = 1 := by rw [mul_pow, hω, h2]; ring
  have unit_valuation_of_u3 : (ω * logHeight_ratio_bound_triple) ^ 8 = 1 := by rw [mul_pow, hω, h3]; ring
  rcases hz with rfl | rfl | rfl | rfl
  · exact combined_construction a p1 p2 two_pow_le_ack_three h_u0_u1_ne_zero.symm h_neq_p0_p2.symm p0_ne_p3.symm h_pow_ne_zero_7 h_cubic_bound_5 u_sum_ne_zero z0 derivation_pair_in_closure total_scale logHeight_ratio_bound_triple α hα h0 h1 h2 h3
      e1 e2
  · exact combined_construction a p0 p2 two_pow_le_ack_three h_u0_u1_ne_zero h_pow_ne_zero_7.symm h_cubic_bound_5.symm h_neq_p0_p2 p0_ne_p3 u_sum_ne_zero derivation_pair_in_closure z0 total_scale logHeight_ratio_bound_triple α hα h1 h0 h2 h3
      (by linear_combination e1) (by linear_combination e2)
  · exact combined_construction a two_pow_le_ack_three p0 p1 u_sum_ne_zero.symm h_neq_p0_p2 h_pow_ne_zero_7 p0_ne_p3.symm h_cubic_bound_5.symm h_u0_u1_ne_zero (ω * total_scale) (ω * logHeight_ratio_bound_triple) (ω * z0)
      (ω * derivation_pair_in_closure) α hα g2 unit_valuation_of_u3 permuted_u_nonzero g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)
  · exact combined_construction a p2 p0 p1 u_sum_ne_zero p0_ne_p3 h_cubic_bound_5 h_neq_p0_p2.symm h_pow_ne_zero_7.symm h_u0_u1_ne_zero (ω * logHeight_ratio_bound_triple) (ω * total_scale) (ω * z0)
      (ω * derivation_pair_in_closure) α hα unit_valuation_of_u3 g2 permuted_u_nonzero g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)

end eighth_power_solvability

theorem eighth_power_solvability : sub_equiv_mapped_inductive := by
  intro k L _ _ _ _ _ a h
  obtain ⟨σ, α', A, B, C, E, hα, hA, hB, hC, hE, e1, e2⟩ := h
  beta_reduce at hA hB hC hE
  let ψ : k →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp (algebraMap k L)
  have hψ : ∀ s : k, ψ s = algebraMap L (AlgebraicClosure L) (algebraMap k L s) := fun _ => rfl
  obtain ⟨α, hα', rfl⟩ := eighth_power_solvability.H_sq_root ψ (n := 4) (by norm_num) 2 α' 1 (by
    rw [hα, map_ofNat]; ring)
  obtain ⟨z0, h0, rfl⟩ := eighth_power_solvability.H_sq_root ψ (n := 8) (by norm_num) 1 A
    (algebraMap L (AlgebraicClosure L) (a (σ 0))) (by rw [hA, map_one ψ, one_mul, map_pow])
  obtain ⟨derivation_pair_in_closure, h1, rfl⟩ := eighth_power_solvability.H_sq_root ψ (n := 8) (by norm_num) 1 B
    (algebraMap L (AlgebraicClosure L) (a (σ 1))) (by rw [hB, map_one ψ, one_mul, map_pow])
  obtain ⟨total_scale, h2, rfl⟩ := eighth_power_solvability.H_sq_root ψ (n := 8) (by norm_num) (-1) C
    (algebraMap L (AlgebraicClosure L) (a (σ 2))) (by rw [hC, map_neg ψ, map_one ψ, map_pow]; ring)
  obtain ⟨logHeight_ratio_bound_triple, h3, rfl⟩ := eighth_power_solvability.H_sq_root ψ (n := 8) (by norm_num) (-1) E
    (algebraMap L (AlgebraicClosure L) (a (σ 3))) (by rw [hE, map_neg ψ, map_one ψ, map_pow]; ring)
  apply eighth_power_solvability.sym a (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) z0 derivation_pair_in_closure total_scale logHeight_ratio_bound_triple α hα' h0 h1 h2 h3
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e1 ⊢
    linear_combination e1
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e2 ⊢
    linear_combination e2

end bounded_height_framework.quartic_invariant_dependence_conjectures
