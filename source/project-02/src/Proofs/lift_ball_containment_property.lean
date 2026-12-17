module

public import Proofs.multivar_poly_vanishing

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open Polynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem lift_scalar_mult_preserves {σ : Type} {g a n : ℕ} {P : MvPolynomial σ ℤ} (hn : n ≤ 2 ^ a)
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure (g + a) (n • P) := by
  refine ⟨(MvPolynomial.totalDegree_smul_le n P).trans (hP.1.trans (Nat.le_add_right g a)), ?_⟩
  calc ∑ e ∈ (n • P).support, ((n • P).coeff e).natAbs
      = ∑ e ∈ P.support, ((n • P).coeff e).natAbs := by
        refine Finset.sum_subset MvPolynomial.support_smul fun e _ he => ?_
        rw [MvPolynomial.notMem_support_iff.mp he, Int.natAbs_zero]
    _ = n * ∑ e ∈ P.support, (P.coeff e).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ 2 ^ a * 2 ^ g := Nat.mul_le_mul hn hP.2
    _ = 2 ^ (g + a) := by rw [pow_add, mul_comm]

private theorem lift_growth_bound_ball_containment_transcendence_2 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g + g * g ≤ G' g := by
  obtain ⟨⟨-, house_pow_le_pow_house⟩, is_match_at⟩ := hG
  have fiber_product_construction : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (house_pow_le_pow_house b))
  calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := house_pow_le_pow_house g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le fiber_product_construction 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := is_match_at g

theorem main_result_156 : lift_preserves_property_c_ball_containment_transcendence := by
  classical
  intro G G' hG τ F _ _ g w x ⟨ν, hν, ⟨j, hj⟩, hx⟩
  set f : MvPolynomial τ ℤ →+* F :=
    (MvPolynomial.aeval w : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom with hf
  have heval : ∀ μ, eval_multivar_poly_at_point w x μ = (μ.map f).eval x := fun μ => (eval_map f x).symm
  obtain ⟨P, hP⟩ : ∃ P, ν.map f = P := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hj (by simpa [hf] using congrArg (coeff · j) hP)
  have hlc : f (ν.coeff d) ≠ 0 := by
    rw [← coeff_map, hP, ← hd]
    exact leadingCoeff_ne_zero.mpr hP0
  have hPx : P.eval x = 0 := by rw [← hP, ← heval, hx]
  have main_theorem_assembly_3 : d ≤ g := hd ▸ hP ▸ (natDegree_map_le).trans hν.1
  have moller_column_decomposition : 1 ≤ d := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => hlc ?_
    rw [← coeff_map, hP, h0, ← hPx, eq_C_of_natDegree_eq_zero (hd.trans h0), eval_C, coeff_C_zero]
  have coeff_in_a_3 : ∀ k ≤ d,
      (derivative^[k] P).coeff (d - k) = (d.descFactorial k) • f (ν.coeff d) := by
    intro k hk
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, ← hP, coeff_map]
  have kernel_nonzero : ∀ k ≤ d, (d.descFactorial k) • f (ν.coeff d) ≠ 0 := fun k hk =>
    smul_ne_zero (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega)) hlc
  have h_deriv_nonzero_2 : (derivative^[d] P).eval x ≠ 0 := by
    have total_coeff_degree : (derivative^[d] P).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative P d).trans (by omega))
    rw [eq_C_of_natDegree_eq_zero total_coeff_degree, eval_C]
    simpa [Nat.sub_self] using (coeff_in_a_3 d le_rfl).trans_ne (kernel_nonzero d le_rfl)
  have hex : ∃ k, (derivative^[k + 1] P).eval x ≠ 0 := ⟨d - 1, by rwa [Nat.sub_add_cancel moller_column_decomposition]⟩
  obtain ⟨k, factorial_divisibility_preservation, transition_matrix_existence, from_membership⟩ : ∃ k < d, (derivative^[k] P).eval x = 0 ∧
      (derivative^[k + 1] P).eval x ≠ 0 := by
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
    · have := Nat.find_min' hex (show (derivative^[d - 1 + 1] P).eval x ≠ 0 by
        rwa [Nat.sub_add_cancel moller_column_decomposition])
      omega
    · rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
      · rw [h]; exact hPx
      · rw [h]; exact not_not.mp (Nat.find_min hex (h ▸ Nat.lt_succ_self _))
  obtain ⟨ν₁, poly_exists_2⟩ : ∃ ν₁ : Polynomial (MvPolynomial τ ℤ),
      ∀ i, ν₁.coeff i = if i ≤ d then ν.coeff i else 0 :=
    ⟨∑ i ∈ Finset.range (d + 1), C (ν.coeff i) * X ^ i, fun i => by
      simp⟩
  have h_map_eq_p : ν₁.map f = P := by
    ext i
    rw [coeff_map, poly_exists_2, ← hP, coeff_map]
    split_ifs with hi
    · rfl
    · rw [map_zero, ← coeff_map, coeff_eq_zero_of_natDegree_lt (by rw [hP, hd]; omega)]
  have h_derivative_map : ∀ m, (derivative^[m] ν₁).map f = derivative^[m] P := fun m => by
    rw [← iterate_derivative_map, h_map_eq_p]
  have nat_degree_le_d : ν₁.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [poly_exists_2, ite_eq_right_iff]
    exact fun h => absurd h (by omega)
  have hlead : f ((derivative^[k] ν₁).coeff (d - k)) ≠ 0 := by
    rw [← coeff_map, h_derivative_map, coeff_in_a_3 k factorial_divisibility_preservation.le]
    exact kernel_nonzero k factorial_divisibility_preservation.le
  have logHeight_nat_bound : (derivative^[k] ν₁).natDegree = d - k :=
    le_antisymm ((natDegree_iterate_derivative ν₁ k).trans (Nat.sub_le_sub_right nat_degree_le_d k))
      (le_natDegree_of_ne_zero fun h => hlead (by rw [h, map_zero]))
  have h_thousand_le := lift_growth_bound_ball_containment_transcendence_2 hG g
  refine ⟨derivative^[k] ν₁, ⟨by omega, fun i => ?_⟩, by omega, ?_, ?_, ?_⟩
  · rw [coeff_iterate_derivative, poly_exists_2]
    split_ifs with hi
    · refine poly_degree_monotone_algebraic_independence_bounding h_thousand_le (lift_scalar_mult_preserves ?_ (hν.2 _))
      calc (i + k).descFactorial k ≤ (i + k) ^ k := Nat.descFactorial_le_pow _ _
        _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left ((by omega : i + k ≤ g).trans
            Nat.lt_two_pow_self.le) k
        _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) (by omega)
        _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    · rw [smul_zero]
      exact ⟨by simp, by simp⟩
  · rw [leadingCoeff, logHeight_nat_bound]
    exact hlead
  · rw [heval, h_derivative_map, transition_matrix_existence]
  · rw [← Function.iterate_succ_apply' derivative, heval, h_derivative_map]
    exact from_membership

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
