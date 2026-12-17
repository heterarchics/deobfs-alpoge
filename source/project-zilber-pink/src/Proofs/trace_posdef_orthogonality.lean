import Mathlib
import Proofs.analytic_matrix_cocycle
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private theorem trace_product_posdef_possemidef {n : Type} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → Y = 0) := by
  obtain ⟨m, v, boolean_component_weight⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.posSemidef
  have log_height_bound_2 : ∀ i, (vecMulVec (v i) (star (v i)) * Y).trace = star (v i) ⬝ᵥ Y *ᵥ v i := by
    intro i
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have pred_trace : (X * Y).trace = ∑ i, star (v i) ⬝ᵥ Y *ᵥ v i := by
    rw [boolean_component_weight, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => log_height_bound_2 i
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ Y *ᵥ v i := fun i => hY.dotProduct_mulVec_nonneg _
  refine ⟨pred_trace ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [pred_trace, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  have h_aeval_eq_y : ∀ i, Y *ᵥ v i = 0 := fun i =>
    hY.dotProduct_mulVec_zero_iff.mp (h0 i (Finset.mem_univ _))
  have hYX : Y * X = 0 := by
    rw [boolean_component_weight, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext a b
    have := congrFun (h_aeval_eq_y i) a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul,
      this, zero_mul]
  have h_det_unit : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  calc Y = Y * X * X⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv X h_det_unit, Matrix.mul_one]
    _ = 0 := by rw [hYX, Matrix.zero_mul]

private theorem posdef_orthogonality {p r : Type} [Fintype p] [Fintype r]
    {H : Matrix p p ℝ} (hH : H.PosDef) {D : Matrix p r ℝ} (hD : Dᵀ * H * D = 0) : D = 0 := by
  have boolean_component_weight : ∀ x : r → ℝ, D *ᵥ x = 0 := by
    intro x
    by_contra hx
    have hpos := hH.dotProduct_mulVec_pos hx
    have house_zero_eq_zero_house_function_and_theta_polynomials : star (D *ᵥ x) ⬝ᵥ H *ᵥ (D *ᵥ x) = x ⬝ᵥ (Dᵀ * H * D) *ᵥ x := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, hD, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  classical
  have := congrFun (boolean_component_weight (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem trace_nonneg_with_commutator_condition_symmetric_matrix_foundation_2 : trace_nonneg_with_commutator_condition_symmetric_matrix_foundation_3 := by
  intro p r _ _ _ _ H A B hH h_log_height_bound_3 hB
  have h_def_eq_2 : Hᵀ = H := by
    have h := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have h_extra_24 : Aᵀ * H = H * A := by
    have h : (H * A)ᵀ = H * A := h_log_height_bound_3
    rwa [transpose_mul, h_def_eq_2] at h
  obtain ⟨G, h_zero_2⟩ : ∃ G, G = Bᵀ * H * B := ⟨_, rfl⟩
  have hG : G.PosDef := by
    have h := hH.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial, ← h_zero_2] at h
  have h_unipotent_radical_subgroup : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have h_aeval_ne_zero : Gᵀ = G := by rw [h_zero_2, transpose_mul, transpose_mul, h_def_eq_2, transpose_transpose, Matrix.mul_assoc]
  have h_inv_transpose_3 : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, h_aeval_ne_zero]
  obtain ⟨P, h_p_def_2⟩ : ∃ P, P = existence_of_commuting_projection H B := ⟨_, rfl⟩
  have hP : P = B * G⁻¹ * Bᵀ * H := by rw [h_p_def_2, h_zero_2]; rfl
  rw [← h_p_def_2]
  have h_closed_ball_prop : P * P = P := by
    calc P * P = B * (G⁻¹ * (Bᵀ * H * B)) * G⁻¹ * Bᵀ * H := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← h_zero_2, nonsing_inv_mul G h_unipotent_radical_subgroup, Matrix.mul_one, hP]
  have transpose_commutes_with_h : Pᵀ * H = H * P := by
    rw [hP]
    simp only [transpose_mul, transpose_transpose, h_def_eq_2, h_inv_transpose_3, Matrix.mul_assoc]
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
  rw [← q_zero_eq]
  have h_commute_2 : Qᵀ * H = H * Q := by
    rw [q_zero_eq, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, transpose_commutes_with_h,
      Matrix.one_mul, Matrix.mul_one]
  have h_transpose_mul_inv : Q * Q = Q := by
    calc Q * Q = 1 - P - P + P * P := by rw [q_zero_eq]; noncomm_ring
      _ = Q := by rw [h_closed_ball_prop, q_zero_eq]; abel
  obtain ⟨D, hd_def⟩ : ∃ D, D = Q * A * B := ⟨_, rfl⟩
  have hY : Dᵀ * H * D = Bᵀ * H * A * Q * A * B := by
    calc Dᵀ * H * D = Bᵀ * Aᵀ * (Qᵀ * H) * Q * A * B := by
          rw [hd_def]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Aᵀ * H) * (Q * Q) * A * B := by rw [h_commute_2]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * H * A * Q * A * B := by rw [h_extra_24, h_transpose_mul_inv]; simp only [Matrix.mul_assoc]
  have pred_trace : (P * A * Q * A).trace = (G⁻¹ * (Dᵀ * H * D)).trace := by
    rw [hY, hP, show B * G⁻¹ * Bᵀ * H * A * Q * A = B * (G⁻¹ * Bᵀ * H * A * Q * A) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h_pos_semidef_2 : (Dᵀ * H * D).PosSemidef := by
    have h := hH.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hnn, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := trace_product_posdef_possemidef hG.inv h_pos_semidef_2
  refine ⟨pred_trace ▸ hnn, fun h0 => ⟨G⁻¹ * Bᵀ * H * A * B, ?_⟩⟩
  have hD0 : D = 0 := posdef_orthogonality hH (house_zero_eq_zero_house_function_and_theta_polynomials (pred_trace ▸ h0))
  have hAB : A * B = P * A * B := by
    have h : (1 - P) * A * B = 0 := by rw [← q_zero_eq, ← hd_def, hD0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  rw [hAB, hP]
  simp only [Matrix.mul_assoc]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
