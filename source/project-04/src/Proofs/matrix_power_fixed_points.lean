module
public import Proofs.lucas_poly_matrix_power

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem trace_zero_nonsingular_det.fixed_points_of_matrix_power_bounded (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (hp : p ≠ 2) {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (Finset.univ.filter fun t : ZMod p => is_scalar_matrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)).card ≤ k - 1 := by
  obtain ⟨P, Q, total_coeff_degree, hcoeff, house_pow_le_pow_house⟩ := trace_zero_nonsingular_det.nullstellensatz_homogeneous left_kernel_of_one_minus_eps k
  have transition_matrix_existence : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact transition_matrix_existence (by simpa using hcoeff.symm)
  have hsub : (Finset.univ.filter fun t : ZMod p =>
      is_scalar_matrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)) ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
    rw [house_pow_le_pow_house] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    by_contra kernel_nonzero
    have qj_le_mu := eq_sub_of_add_eq' hc
    refine trace_zero_nonsingular_det.not_predicate_when_p_ne_two left_kernel_of_one_minus_eps hp ⟨(Q.eval t)⁻¹ * (c - P.eval t), ?_⟩
    rw [mul_smul, sub_smul, ← qj_le_mu, smul_smul, inv_mul_cancel₀ kernel_nonzero, one_smul]
  calc _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ k - 1 := total_coeff_degree

end valuation_height_bounds_4.entropy_structure
