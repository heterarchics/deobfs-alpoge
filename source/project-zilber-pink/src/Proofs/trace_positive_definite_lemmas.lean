import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.hermitian_matrix_properties
import Proofs.slice_lie_algebra
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.integral_dependence_filtration
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

lemma trace_zero_anticommuting_complex_structure {g : ℕ} (J W : matrix_over g ℝ) (left_kernel_of_one_minus_eps : J * J = -1)
    (hW : J * W = -(W * J)) : W.trace = 0 := by
  have h1 : (W * J * J).trace = -W.trace := by
    rw [Matrix.mul_assoc, left_kernel_of_one_minus_eps, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h2 : (W * J * J).trace = W.trace := by
    rw [Matrix.trace_mul_comm (W * J) J, ← Matrix.mul_assoc, hW, Matrix.neg_mul,
      Matrix.mul_assoc, left_kernel_of_one_minus_eps, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  linarith

lemma trace_posdef_congruence_positive {n : Type} [Fintype n] [DecidableEq n]
    (Z P : Matrix n n ℝ) (hP : P.PosDef) (one_point_weighted_sum_probabilistic_independence_bounds : Z ≠ 0) : 0 < (Z * P * Zᵀ).trace := by
  have key : ∀ i, (Z * P * Zᵀ).diag i = Z i ⬝ᵥ (P *ᵥ Z i) := fun i => by
    simp [Matrix.diag, Matrix.mul_mul_apply]
  obtain ⟨i, hi⟩ : ∃ i, Z i ≠ 0 := by
    by_contra h
    push Not at h
    exact one_point_weighted_sum_probabilistic_independence_bounds (funext h)
  unfold Matrix.trace
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [key]
    by_cases hj : Z j = 0
    · simp [hj]
    · simpa using (hP.dotProduct_mulVec_pos hj).le
  · rw [key]
    simpa using hP.dotProduct_mulVec_pos hi

open scoped MatrixOrder in
lemma trace_positive_commutator_product {g : ℕ} (Q Y P : matrix_over g ℝ) (hQ : Q.PosDef) (hP : P.PosDef)
    (h_commute_9 : Q * Y = Yᵀ * Q) (hY : Y ≠ 0) : 0 < (Y * Y * (P * Q)).trace := by
  obtain ⟨C, hC⟩ : ∃ C : matrix_over g ℝ, Q = Cᵀ * C := by
    refine ⟨CFC.sqrt Q, ?_⟩
    have h0 : 0 ≤ Q := hQ.posSemidef.nonneg
    have hs : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      have := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [hs, CFC.sqrt_mul_sqrt_self Q h0]
  have h_cy_ne_zero : C * Y ≠ 0 := by
    intro h
    apply hY
    have h_qy_zero : Q * Y = 0 := by rw [hC, Matrix.mul_assoc, h, Matrix.mul_zero]
    have hu := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    calc Y = Q⁻¹ * Q * Y := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, h_qy_zero, Matrix.mul_zero]
  have e : (Y * Y * (P * Q)).trace = (C * Y * P * (C * Y)ᵀ).trace := by
    rw [show Y * Y * (P * Q) = (Y * Y * P) * Q by noncomm_ring,
      Matrix.trace_mul_comm (Y * Y * P) Q,
      show Q * (Y * Y * P) = (Q * Y) * Y * P by noncomm_ring, h_commute_9, hC, Matrix.transpose_mul,
      show Yᵀ * (Cᵀ * C) * Y * P = (Yᵀ * Cᵀ) * (C * Y * P) by noncomm_ring,
      Matrix.trace_mul_comm (Yᵀ * Cᵀ) (C * Y * P)]
  rw [e]
  exact trace_posdef_congruence_positive (C * Y) P hP h_cy_ne_zero

lemma trace_identity_complex_structure {g : ℕ} (J₀ J Y N : matrix_over g ℝ) (hJ₀ : J₀ * J₀ = -1)
    (hanti : J₀ * Y + Y * J₀ = 0) (hrel : J * (1 + Y) = (1 + Y) * J₀)
    (hMN : (1 - Y * Y) * N = 1) (hNM : N * (1 - Y * Y) = 1) :
    -(J₀ * J).trace = (2 * g : ℝ) + 2 * (Y * Y * N).trace := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have h_j0_commute : J₀ * (Y * Y) = Y * Y * J₀ := by
    calc J₀ * (Y * Y) = J₀ * Y * Y := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * Y := by rw [hJY]
      _ = -(Y * (J₀ * Y)) := by noncomm_ring
      _ = -(Y * -(Y * J₀)) := by rw [hJY]
      _ = Y * Y * J₀ := by noncomm_ring
  have theta_transform_law : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    calc J₀ * (1 - Y * Y) = J₀ - J₀ * (Y * Y) := by noncomm_ring
      _ = J₀ - Y * Y * J₀ := by rw [h_j0_commute]
      _ = (1 - Y * Y) * J₀ := by noncomm_ring
  have h_commute_3 : J₀ * N = N * J₀ := by
    calc J₀ * N = (N * (1 - Y * Y)) * J₀ * N := by rw [hNM, Matrix.one_mul]
      _ = N * ((1 - Y * Y) * J₀) * N := by noncomm_ring
      _ = N * (J₀ * (1 - Y * Y)) * N := by rw [theta_transform_law]
      _ = N * J₀ * ((1 - Y * Y) * N) := by noncomm_ring
      _ = N * J₀ := by rw [hMN, Matrix.mul_one]
  have left_kernel_of_one_minus_eps : J = (1 + Y) * J₀ * (1 - Y) * N := by
    calc J = J * ((1 - Y * Y) * N) := by rw [hMN, Matrix.mul_one]
      _ = J * (1 + Y) * (1 - Y) * N := by noncomm_ring
      _ = (1 + Y) * J₀ * (1 - Y) * N := by rw [hrel]
  have j0_commutes_with_y : J₀ * (1 + Y) = (1 - Y) * J₀ := by
    calc J₀ * (1 + Y) = J₀ + (J₀ * Y + Y * J₀) - Y * J₀ := by noncomm_ring
      _ = (1 - Y) * J₀ := by rw [hanti]; noncomm_ring
  have key : J₀ * J = -((1 - Y * Y) * N + Y * Y * N + Y * Y * N - Y * N - Y * N) := by
    rw [left_kernel_of_one_minus_eps]
    calc J₀ * ((1 + Y) * J₀ * (1 - Y) * N) = (J₀ * (1 + Y)) * J₀ * (1 - Y) * N := by noncomm_ring
      _ = (1 - Y) * (J₀ * J₀) * (1 - Y) * N := by rw [j0_commutes_with_y]; noncomm_ring
      _ = _ := by rw [hJ₀]; noncomm_ring
  have trace_zero_2 : (Y * N).trace = 0 := by
    refine trace_zero_anticommuting_complex_structure J₀ (Y * N) hJ₀ ?_
    calc J₀ * (Y * N) = (J₀ * Y) * N := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * N := by rw [hJY]
      _ = -(Y * (J₀ * N)) := by noncomm_ring
      _ = -(Y * (N * J₀)) := by rw [h_commute_3]
      _ = -(Y * N * J₀) := by noncomm_ring
  rw [key, Matrix.trace_neg, neg_neg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, hMN, Matrix.trace_one, trace_zero_2]
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

lemma trace_bound_distinct_elements {g : ℕ} (τ₀ τ : triplet_structure g) (h₀ : τ₀ ∈ symm_implies g) (h : τ ∈ symm_implies g)
    (kernel_nonzero : τ ≠ τ₀) : (2 * g : ℝ) < -(cast_to_complex τ₀ * cast_to_complex τ).trace := by
  obtain ⟨cayley_cont_result, h_cayley_continuity, continuity_bound, -⟩ := cayley_transform_continuity_main g τ₀ h₀
  obtain ⟨h_lie_struct, h_lie_structure, h_slice_lie, -⟩ := slice_lie_algebra_structure_instance g τ₀ h₀
  obtain ⟨h_period_domain, h_period_domain_bound, prod_monic, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ₀ h₀
  have theorem_aux : co τ₀ τ ∈ p_adic_norm_bound τ₀ := (cayley_cont_result τ h).1
  have hus : inverse_cayley_shift τ₀ (co τ₀ τ) = τ := (cayley_cont_result τ h).2
  obtain ⟨h_exists, h_aux_result_2⟩ := h_lie_struct (co τ₀ τ) theorem_aux.1
  obtain ⟨hrel, hR⟩ := h_slice_lie (co τ₀ τ) theorem_aux
  rw [hus] at hrel
  unfold neg_j_times_tau at hR prod_monic
  have hanti : cast_to_complex τ₀ * real_part_scaled_conjugate τ₀ (co τ₀ τ) + real_part_scaled_conjugate τ₀ (co τ₀ τ) * cast_to_complex τ₀ = 0 := by
    simpa [mono_order, LinearMap.mem_ker] using h_aux_result_2
  have log_height_nonneg_2 : real_part_scaled_conjugate τ₀ (co τ₀ τ) ≠ 0 := by
    intro hY
    have hz : real_part_scaled_conjugate τ₀ 0 = 0 := by ext i j; simp [real_part_scaled_conjugate, evaluated_family_in_kernel]
    obtain ⟨s', -, huniq⟩ := h_lie_structure 0 (Submodule.zero_mem _) (by simp [anti_commutes_with_J])
    have hs0 : co τ₀ τ = 0 :=
      (huniq _ ⟨theorem_aux.1, hY⟩).trans (huniq 0 ⟨Matrix.isSymm_zero, hz⟩).symm
    apply kernel_nonzero
    calc τ = inverse_cayley_shift τ₀ (co τ₀ τ) := hus.symm
      _ = inverse_cayley_shift τ₀ (co τ₀ τ₀) := by rw [hs0, continuity_bound]
      _ = τ₀ := (cayley_cont_result τ₀ h₀).2
  generalize real_part_scaled_conjugate τ₀ (co τ₀ τ) = Y at h_exists hanti hrel hR log_height_nonneg_2
  generalize cast_to_complex τ₀ = J₀ at h_period_domain h_period_domain_bound hanti hrel hR prod_monic ⊢
  generalize cast_to_complex τ = J at hrel ⊢
  generalize q_zero_eq : -(Matrix.J (Fin g) ℝ * J₀) = Q₀ at hR prod_monic
  have h_commute_9 : Q₀ * Y = Yᵀ * Q₀ := by
    have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
    have h_symplectic_rel : Matrix.J (Fin g) ℝ * Y = -(Yᵀ * Matrix.J (Fin g) ℝ) :=
      eq_neg_of_add_eq_zero_right h_exists
    rw [← q_zero_eq]
    calc -(Matrix.J (Fin g) ℝ * J₀) * Y = -(Matrix.J (Fin g) ℝ * (J₀ * Y)) := by noncomm_ring
      _ = -(Matrix.J (Fin g) ℝ * -(Y * J₀)) := by rw [hJY]
      _ = (Matrix.J (Fin g) ℝ * Y) * J₀ := by noncomm_ring
      _ = -(Yᵀ * Matrix.J (Fin g) ℝ) * J₀ := by rw [h_symplectic_rel]
      _ = Yᵀ * -(Matrix.J (Fin g) ℝ * J₀) := by noncomm_ring
  have h_unit_det : IsUnit (Q₀ * (1 - Y * Y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hNM : ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) * (1 - Y * Y) = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_unit_det]
  have hMN : (1 - Y * Y) * ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) = 1 := mul_eq_one_comm.1 hNM
  have e := trace_identity_complex_structure J₀ J Y _ h_period_domain hanti hrel hMN hNM
  have hpos := trace_positive_commutator_product Q₀ Y _ prod_monic hR.inv h_commute_9 log_height_nonneg_2
  linarith

end matrix_quadratic_form_bounds.integral_dependence_filtration
