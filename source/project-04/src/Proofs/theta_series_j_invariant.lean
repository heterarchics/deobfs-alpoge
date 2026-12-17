module
public import Proofs.det_over_linear_form
public import Proofs.approximation_pair_construction
public import Proofs.symmetric_function_factorization
public import Proofs.matrix_factorization_finite
public import Proofs.eisenstein_j_invariant
public import Proofs.j_invariant_surjectivity
public import Proofs.q_expansion_conjecture

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime] {τ : ℍ}

omit [Fact p.Prime] in
private lemma j_invariant_mod_p (hj : modular_j_invariant_ratio τ ≠ 0) (hj' : modular_j_invariant_ratio τ ≠ 1728)
    {u v : Fin 2 → ZMod p} (h : scaled_weierstrass_triple 0 p u τ = scaled_weierstrass_triple 0 p v τ) :
    weierstrass_p_at_lattice_point p u τ = weierstrass_p_at_lattice_point p v τ := by
  have hL := j_invariant_two_definitions_agree τ
  have hD0 : discriminant_j_invariant τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, j_invariant_ratio, h0, div_zero]
  have h_eisenstein_ne_zero : eisenstein_g2_scaled τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, j_invariant_ratio, h0]
    simp
  have h_eisenstein_ne_zero_2 : eisenstein_g3_scaled τ ≠ 0 := by
    intro h0
    apply hj'
    have e : discriminant_j_invariant τ = eisenstein_g2_scaled τ ^ 3 / 1728 := by
      rw [discriminant_j_invariant, h0]
      ring
    rw [← hL, j_invariant_ratio, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_eisenstein_ne_zero)]
  simp only [scaled_weierstrass_triple] at h
  have hc : eisenstein_g2_scaled τ * eisenstein_g3_scaled τ / discriminant_j_invariant τ ≠ 0 :=
    div_ne_zero (mul_ne_zero h_eisenstein_ne_zero h_eisenstein_ne_zero_2) hD0
  refine mul_left_cancel₀ hc ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact h

theorem j_invariant_vector_determines_up_to_sign (hj : modular_j_invariant_ratio τ ≠ 0) (hj' : modular_j_invariant_ratio τ ≠ 1728) {u v : Fin 2 → ZMod p}
    (hu : u ≠ 0) (fatou_component : v ≠ 0) (h : scaled_weierstrass_triple 0 p u τ = scaled_weierstrass_triple 0 p v τ) : u = v ∨ u = -v := by
  have hX := j_invariant_mod_p hj hj' h
  by_contra kernel_nonzero
  rw [not_or] at kernel_nonzero
  exact ((main_result_valuation_height_bounds_5_2 (symmetric_function_factorization_from_q_expansion single_function_q_expansion_conjecture_valuation_height_bounds_5_2)
    j_invariant_surjectivity) p u v hu fatou_component kernel_nonzero.1 kernel_nonzero.2).1 τ hX

theorem matrix_theta_equality_implies_scalar_multiple (hp : 7 ≤ p) (hj : modular_j_invariant_ratio τ ≠ 0) (hj' : modular_j_invariant_ratio τ ≠ 1728)
    {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : ∀ v, v ≠ 0 → scaled_weierstrass_triple 0 p (M *ᵥ v) τ = scaled_weierstrass_triple 0 p (M' *ᵥ v) τ) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ M = ε • M' := by
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have existence_special_eigenvector : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      M *ᵥ a = U *ᵥ (M' *ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    have analytic_at_m : M *ᵥ a ≠ 0 := fun h0 => hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    have mul_vec_ne_zero : M' *ᵥ a ≠ 0 := fun h0 => hM' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    rcases j_invariant_vector_determines_up_to_sign hj hj' analytic_at_m mul_vec_ne_zero (h a ha) with e | e
    · exact ⟨1, by simp, by rw [e, one_mulVec]⟩
    · exact ⟨-1, by simp, by rw [e, neg_mulVec, one_mulVec]⟩
  obtain ⟨U, hU, hMU⟩ := matrix_factorization_finite_set_holds p _ M M' hp hcard existence_special_eigenvector
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hMU, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton] at hU
    subst hU
    exact ⟨-1, Or.inr rfl, by rw [hMU, neg_one_mul, neg_one_smul]⟩

end valuation_height_bounds_4.entropy_structure
