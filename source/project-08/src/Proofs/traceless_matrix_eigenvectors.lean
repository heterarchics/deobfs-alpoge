import Proofs.mod_p_galois_torsion

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open Matrix
open scoped MatrixGroups Classical

namespace mod_p_no_exceptional_torsion

variable {p : ℕ}

theorem traceless_matrix_squared (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (left_kernel_of_one_minus_eps : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [Matrix.trace_fin_two] at left_kernel_of_one_minus_eps
  have hd : J 1 1 = -J 0 0 := by linear_combination left_kernel_of_one_minus_eps
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hd] <;> ring

theorem no_eigenvector_for_traceless_matrix [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (x : ZMod p) : a ᵥ* J ≠ x • a := by
  intro h
  have h2 : a ᵥ* (J * J) = (x ^ 2) • a := by
    rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, h, smul_smul, sq]
  rw [traceless_matrix_squared J left_kernel_of_one_minus_eps.1, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
  have h3 : (x ^ 2 + J.det) • a = 0 := by
    rw [add_smul, ← h2, neg_smul, neg_add_cancel]
  exact left_kernel_of_one_minus_eps.2 x ((smul_eq_zero.mp h3).resolve_right ha)

theorem additive_map_annihilated_by_p {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by
    ext i
    simp
  rw [this, map_zero]

abbrev std_basis_vec_traceless_matrix_and_unipotent_eigenvectors : Fin 2 → ZMod p := ![1, 0]

def upper_unipotent_element : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem unipotent_fixes_basis_vec :
    ((upper_unipotent_element : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ (std_basis_vec_traceless_matrix_and_unipotent_eigenvectors : Fin 2 → ZMod p) = std_basis_vec_traceless_matrix_and_unipotent_eigenvectors := by
  ext i
  fin_cases i <;> simp [upper_unipotent_element, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem unipotent_eigenvector_has_zero_second_coord [Fact p.Prime] (hp : 5 ≤ p) (w : Fin 2 → ZMod p) (s : ℤˣ)
    (h : ((upper_unipotent_element : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = (s : ℤ) • w) : w 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [upper_unipotent_element, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h0
  · have two : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    simp at h1
    have : (2 : ZMod p) * w 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two

theorem vanishing_second_coord_is_scalar_basis [NeZero p] (w : Fin 2 → ZMod p) (h : w 1 = 0) : w = (w 0).val • std_basis_vec_traceless_matrix_and_unipotent_eigenvectors := by
  ext i
  fin_cases i <;> simp [h]

end mod_p_no_exceptional_torsion

open mod_p_no_exceptional_torsion in
theorem namespace_self_reference : valuation_height_bounds_4.main_result_and_hypothesis_chain.mod_p_no_exceptional_torsion := by
  intro F _ _ W p hp p_ge_five hN hB
  have := Fact.mk hp
  obtain ⟨e, J, ⟨he, h_ramification_tower⟩, left_kernel_of_one_minus_eps, hcomm⟩ := hN
  obtain ⟨e', ⟨coroot_commutes_with_other_e, coroot_prop⟩, h_det_norm_lower_bound⟩ := hB
  obtain ⟨σ, hσ⟩ := h_det_norm_lower_bound upper_unipotent_element
  obtain ⟨s, hs⟩ := hcomm σ
  obtain ⟨a, ha⟩ := h_ramification_tower (e' std_basis_vec_traceless_matrix_and_unipotent_eigenvectors) (additive_map_annihilated_by_p (M := valuation_height_bounds_4.weierstrass_points_algebraic_closure W) e' _)
  have hfix : valuation_height_bounds_4.galois_action_on_weierstrass_points W σ (e a) = e a := by
    rw [ha, hσ, unipotent_fixes_basis_vec]
  obtain ⟨w, hw⟩ := coroot_prop (e (a ᵥ* J)) (additive_map_annihilated_by_p (M := valuation_height_bounds_4.weierstrass_points_algebraic_closure W) e _)
  have hQ := hs a a hfix
  rw [← hw, hσ, ← map_zsmul] at hQ
  have hw1 := unipotent_eigenvector_has_zero_second_coord p_ge_five w s (coroot_commutes_with_other_e hQ)
  rw [vanishing_second_coord_is_scalar_basis w hw1, map_nsmul, ← ha, ← map_nsmul] at hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    have := coroot_commutes_with_other_e (ha.symm.trans (map_zero e').symm)
    simpa using congrFun this 0
  apply no_eigenvector_for_traceless_matrix left_kernel_of_one_minus_eps ha0 (w 0)
  rw [← he hw, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end valuation_height_bounds_4.main_result_and_hypothesis_chain
