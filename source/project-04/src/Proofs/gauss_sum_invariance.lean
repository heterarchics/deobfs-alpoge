module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

open diophantine_approximation_height_bounds Matrix

namespace gauss_sum_invariance

theorem scalar_mult_invariant {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    eigenspace_of_vector (c • w) = eigenspace_of_vector w := by
  ext a
  simp only [eigenspace_of_vector, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  refine exists_congr fun t => ?_
  rw [smul_comm t c w, smul_right_inj hc]

end gauss_sum_invariance

open gauss_sum_invariance in
theorem mod_p_vector_unimodular_reduction_exists : gauss_sum_invariance := by
  intro p _ ν hν
  set g : ℕ := Int.gcd (ν 0) (ν 1) with hg
  have h_height_bound_2 : (g : ℤ) ∣ ν 0 := Int.gcd_dvd_left ..
  have h_gcd_dvd_right : (g : ℤ) ∣ ν 1 := Int.gcd_dvd_right ..
  obtain ⟨a, ha⟩ := h_height_bound_2
  obtain ⟨b, hb⟩ := h_gcd_dvd_right
  have hg0 : g ≠ 0 := by
    intro h0
    apply hν
    funext i
    fin_cases i <;> simp [ha, hb, h0]
  have h_bezout : (g : ℤ) = ν 0 * Int.gcdA (ν 0) (ν 1) + ν 1 * Int.gcdB (ν 0) (ν 1) :=
    Int.gcd_eq_gcd_ab _ _
  have house_one_le_one_house_function_and_theta_polynomials : a * Int.gcdA (ν 0) (ν 1) + b * Int.gcdB (ν 0) (ν 1) = 1 := by
    have h_cond : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    apply mul_left_cancel₀ h_cond
    generalize Int.gcdA (ν 0) (ν 1) = A at h_bezout ⊢
    generalize Int.gcdB (ν 0) (ν 1) = B at h_bezout ⊢
    rw [ha, hb] at h_bezout
    linear_combination -h_bezout
  have coefficient_vector_from_roots : (fun i => (ν i : ZMod p)) = (g : ZMod p) • ![(a : ZMod p), b] := by
    funext i
    fin_cases i <;> simp [ha, hb]
  have hgp : (g : ZMod p) ≠ 0 := by
    intro h0
    apply hν
    rw [coefficient_vector_from_roots, h0, zero_smul]
  refine ⟨a, b, -Int.gcdB (ν 0) (ν 1), Int.gcdA (ν 0) (ν 1), by linarith, ?_, ?_, ?_⟩
  · have h0 : a.natAbs ≤ (ν 0).natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    have h1 : b.natAbs ≤ (ν 1).natAbs := by
      rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    omega
  · intro h0
    apply hν
    rw [coefficient_vector_from_roots, h0, smul_zero]
  · rw [coefficient_vector_from_roots, scalar_mult_invariant _ hgp]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
