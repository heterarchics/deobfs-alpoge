import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
import Proofs.lie_algebra_pos_def
import Proofs.hermitian_matrix_properties
import Proofs.slice_lie_algebra
import Proofs.cayley_polynomial_representation
set_option autoImplicit false

namespace matrix_quadratic_form_bounds
open Matrix Polynomial

section Algebra
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma inverse_is_polynomial_in_matrix (M : Matrix n n ℝ) (h : IsUnit M.det) :
    ∃ p : ℝ[X], M⁻¹ = aeval M p := by
  have hc : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have det_bound_divisibility := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at det_bound_divisibility
    exact h.ne_zero det_bound_divisibility
  have h2 : aeval M (X * M.charpoly.divX + C (M.charpoly.coeff 0)) = 0 := by
    rw [X_mul_divX_add]; exact Matrix.aeval_self_charpoly M
  simp only [map_add, map_mul, aeval_X, aeval_C] at h2
  refine ⟨-C (M.charpoly.coeff 0)⁻¹ * M.charpoly.divX, Matrix.inv_eq_right_inv ?_⟩
  rw [map_mul, map_neg, aeval_C, Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul,
    mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left h2, Algebra.algebraMap_eq_smul_one, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma submodule_contains_polynomial_product (V : Submodule ℝ (Matrix n n ℝ)) {J₀ Y : Matrix n n ℝ}
    (commutator_in_r : ∀ a ∈ V, ∀ b ∈ V, a * b - b * a ∈ V) (left_kernel_of_one_minus_eps : ∀ a ∈ V, J₀ * a - a * J₀ ∈ V)
    (hY : Y ∈ V) (hanti : J₀ * Y + Y * J₀ = 0) (p : ℝ[X]) : Y * aeval Y p * J₀ ∈ V := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have house_pow_le_pow_house : ∀ k : ℕ, Y ^ (k + 1) * J₀ ∈ V := by
    intro k
    induction k with
    | zero =>
      have h := left_kernel_of_one_minus_eps Y hY
      rw [hJY, ← neg_add', ← two_smul ℝ, ← smul_neg] at h
      simpa using (V.smul_mem_iff two_ne_zero).mp h
    | succ k ih =>
      have h := commutator_in_r Y hY _ ih
      have hc : Y ^ (k + 1) * J₀ * Y = -(Y ^ (k + 2) * J₀) := by
        rw [mul_assoc, hJY, mul_neg, ← mul_assoc, ← pow_succ]
      rw [hc, sub_neg_eq_add, ← mul_assoc, ← pow_succ', ← two_smul ℝ] at h
      exact (V.smul_mem_iff two_ne_zero).mp h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul]; exact V.add_mem hp hq
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_mul_assoc, ← pow_succ']
    exact V.smul_mem a (house_pow_le_pow_house k)


private lemma anticommuting_inverse_commutes {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) : J₀ * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * J₀ := by
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hWr : W * (1 - Y * Y) = 1 := nonsing_inv_mul _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have h_j0_commute : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hJY, neg_mul, mul_assoc, hJY, mul_neg,
      neg_neg, mul_assoc]
  calc J₀ * W = W * (1 - Y * Y) * J₀ * W := by rw [hWr, one_mul]
    _ = W * (J₀ * (1 - Y * Y)) * W := by rw [h_j0_commute]; simp only [mul_assoc]
    _ = W * J₀ * ((1 - Y * Y) * W) := by simp only [mul_assoc]
    _ = W * J₀ := by rw [hWl, mul_one]

private lemma cayley_transform_difference {J J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (left_kernel_of_one_minus_eps : J * (1 + Y) = (1 + Y) * J₀) (hu : IsUnit (1 - Y * Y).det) :
    J - J₀ = (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ := by
  have anti_commute := anticommuting_inverse_commutes hanti hu
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have e1 : J = (1 + Y) * (J₀ * (1 - Y)) * W := by
    calc J = J * ((1 + Y) * (1 - Y) * W) := by
          rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, hWl, mul_one]
      _ = J * (1 + Y) * (1 - Y) * W := by simp only [mul_assoc]
      _ = (1 + Y) * (J₀ * (1 - Y)) * W := by rw [left_kernel_of_one_minus_eps]; simp only [mul_assoc]
  have e2 : J₀ * (1 - Y) = (1 + Y) * J₀ := by
    rw [mul_sub, mul_one, hJY, add_mul, one_mul, sub_neg_eq_add]
  have phi_preserves_sum_condition : (1 + Y) * ((1 + Y) * J₀) * W - J₀ =
      (1 + Y) * ((1 + Y) * J₀) * W - (1 - Y * Y) * W * J₀ := by rw [hWl, one_mul]
  rw [e1, e2, phi_preserves_sum_condition, mul_assoc (1 + Y) _ W, mul_assoc (1 + Y) J₀ W, anti_commute, two_smul]
  noncomm_ring

private lemma conjugation_identity_matrix_quadratic_form_bounds {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) (hu : IsUnit (1 - Y * Y).det) :
    (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ +
        J₀ * ((2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀) * J₀ =
      (2 : ℝ) • ((2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀) := by
  have anti_commute := anticommuting_inverse_commutes hanti hu
  set W := (1 - Y * Y)⁻¹
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hY' : ∀ X, J₀ * (Y * X) = -(Y * (J₀ * X)) := fun X => by
    rw [← mul_assoc, hJY, neg_mul, mul_assoc]
  have hW' : ∀ X, J₀ * (W * X) = W * (J₀ * X) := fun X => by
    rw [← mul_assoc, anti_commute, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hY', hW', hJ₀,
    mul_neg, neg_mul, neg_neg, mul_one, smul_add, smul_neg]
  module

private lemma anticommuting_resolvent {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) :
    J₀ * ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) + (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀ = 0 := by
  have anti_commute := anticommuting_inverse_commutes hanti hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hJY, neg_mul, mul_assoc,
    anti_commute, mul_assoc, ← smul_add, neg_add_cancel, smul_zero]

private lemma anticommutator_simplification {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) : J₀ * (Y * J₀) - Y * J₀ * J₀ = (2 : ℝ) • Y := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [← mul_assoc, hJY, neg_mul, mul_assoc, hJ₀, two_smul]; noncomm_ring

end Algebra

variable {g : ℕ}


private lemma carrier_bracket_closure {𝔩 : Lie g} {τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ) :
    ∀ Y ∈ real_span_lie 𝔩, cast_to_complex τ * Y - Y * cast_to_complex τ ∈ real_span_lie 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    rwa [show cast_to_complex τ * x - x * cast_to_complex τ + (cast_to_complex τ * y - y * cast_to_complex τ) = cast_to_complex τ * (x + y) - (x + y) * cast_to_complex τ by
      noncomm_ring] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at this

private lemma symmetry_of_transformed_element {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) {Y : real_matrix g ℝ} (hY : subring_second_projection_condition Y)
    (hanti : cast_to_complex τ * Y + Y * cast_to_complex τ = 0) : (neg_j_times_tau τ * Y).IsSymm := by
  obtain ⟨-, hC, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ
  unfold subring_second_projection_condition at hY hC
  have h_stabilizes_eventually : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left hY
  have h_c_le_t : (cast_to_complex τ)ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * cast_to_complex τ) := eq_neg_of_add_eq_zero_left hC
  have h_second : Y * cast_to_complex τ = -(cast_to_complex τ * Y) := eq_neg_of_add_eq_zero_right hanti
  unfold IsSymm neg_j_times_tau
  rw [transpose_mul, transpose_neg, transpose_mul, J_transpose]
  calc Yᵀ * -((cast_to_complex τ)ᵀ * -J (Fin g) ℝ) = Yᵀ * ((cast_to_complex τ)ᵀ * J (Fin g) ℝ) := by simp
    _ = -(Yᵀ * J (Fin g) ℝ * cast_to_complex τ) := by rw [h_c_le_t]; noncomm_ring
    _ = J (Fin g) ℝ * (Y * cast_to_complex τ) := by rw [h_stabilizes_eventually]; noncomm_ring
    _ = -(J (Fin g) ℝ * cast_to_complex τ) * Y := by rw [h_second]; noncomm_ring

theorem slice_membership_via_cayley_transform : saturation_subalgebra := by
  intro g 𝔩 τ₀ hN τ hτ
  have h_tau0_nonneg : τ₀ ∈ symm_implies g := hN.1
  obtain ⟨h_exists_14, h_quadratic_bound, hQ, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ₀ h_tau0_nonneg
  obtain ⟨hs, h_product_bound_5⟩ := (cayley_transform_continuity_main g τ₀ h_tau0_nonneg).1 τ hτ
  have h7 := slice_lie_algebra_structure_instance g τ₀ h_tau0_nonneg
  set s := co τ₀ τ with h_s_def
  set Y := real_part_scaled_conjugate τ₀ s with h_y_def_3
  have hsymm : s.IsSymm := hs.1
  obtain ⟨h_exists_2, h_symm_result⟩ := h7.1 s hsymm
  have hanti : cast_to_complex τ₀ * Y + Y * cast_to_complex τ₀ = 0 := by simpa [P_monotone_decreasing] using h_symm_result
  obtain ⟨hint, hpos⟩ := h7.2.2.1 s hs
  rw [h_product_bound_5] at hint
  have h_diff_on : s ∈ slice 𝔩 τ₀ ↔ Y ∈ real_span_lie 𝔩 := by
    rw [((h7.2.2.2 𝔩 hN).1 s)]; simp [hsymm, h_y_def_3]
  have hu : IsUnit (1 - Y * Y).det := by
    have := hpos.det_pos.ne'
    rw [det_mul] at this
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul this)
  have commutator_in_r := ((real_lie_algebra_axiom_main g).2.2 𝔩).2.2.1
  have left_kernel_of_one_minus_eps := carrier_bracket_closure hN
  have hD := cayley_transform_difference hanti hint hu
  rw [h_diff_on]
  simp only [shifted_set, Set.mem_ofPred_eq, hτ, true_and, hD]
  constructor
  · intro hmem
    have hconj := (lie_algebra_invariant_properties_main g 𝔩 τ₀ hN).1 _ hmem
    have h1 := conjugation_identity_matrix_quadratic_form_bounds hanti h_exists_14 hu
    have h_in_zmod_reduction : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * cast_to_complex τ₀ ∈ real_span_lie 𝔩 := by
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ hmem hconj)
      rw [h1, smul_smul] at this
      simpa using this
    have ha₁ := anticommuting_resolvent hanti hu
    have pos_def_preserved : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ ∈ real_span_lie 𝔩 := by
      have := left_kernel_of_one_minus_eps _ h_in_zmod_reduction
      rw [anticommutator_simplification ha₁ h_exists_14] at this
      simpa using (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
    obtain ⟨q, hq⟩ := polynomial_representation_cayley_holds (fin_g_coproduct g) (neg_j_times_tau τ₀) Y hQ (symmetry_of_transformed_element h_tau0_nonneg h_exists_2 hanti) hpos
    have h_anti_commute : Y * cast_to_complex τ₀ ∈ real_span_lie 𝔩 := by
      have := submodule_contains_polynomial_product _ commutator_in_r left_kernel_of_one_minus_eps pos_def_preserved ha₁ q
      rwa [← hq] at this
    have := left_kernel_of_one_minus_eps _ h_anti_commute
    rw [anticommutator_simplification hanti h_exists_14] at this
    exact (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
  · intro hmem
    obtain ⟨p, hp⟩ := inverse_is_polynomial_in_matrix _ hu
    have := submodule_contains_polynomial_product _ commutator_in_r left_kernel_of_one_minus_eps hmem hanti (C 2 * (1 + X) * p.comp (1 - X * X))
    convert this using 1
    simp only [map_mul, map_add, map_one, aeval_X, aeval_C, aeval_comp, map_sub, hp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul, mul_one, mul_assoc, smul_add]

end matrix_quadratic_form_bounds
