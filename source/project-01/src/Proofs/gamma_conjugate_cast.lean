import Mathlib
import Proofs.analytic_growth_lattice
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma map_mul_real_rat_commute {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (M : real_matrix g ℝ) (N : real_matrix g ℚ) :
    (M * N.map (Rat.cast : ℚ → ℝ)).map l = M.map l * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma map_mul_rat_real_commute {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (N : real_matrix g ℚ) (M : real_matrix g ℝ) :
    (N.map (Rat.cast : ℚ → ℝ) * M).map l = N * M.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma map_smul_real_rat {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (N : real_matrix g ℚ) :
    (r • N.map (Rat.cast : ℚ → ℝ)).map l = l r • N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma norm_real_rat_cast_commute {g : ℕ} (γ : multiplicative_submultiplicative g) :
    gamma_matrix_over_ring ℝ γ = (gamma_matrix_over_ring ℚ γ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [gamma_matrix_over_ring]

private lemma operator_cast_commute {g : ℕ} (γ : multiplicative_submultiplicative g) (b : real_matrix g ℚ) :
    conjugate_by_gamma_group_action_analytic_solution ℝ γ (b.map (Rat.cast : ℚ → ℝ)) = (conjugate_by_gamma_group_action_analytic_solution ℚ γ b).map (Rat.cast : ℚ → ℝ) := by
  have h : ∀ X Y : real_matrix g ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [conjugate_by_gamma_group_action_analytic_solution, conjugate_by_gamma_group_action_analytic_solution, norm_real_rat_cast_commute, norm_real_rat_cast_commute, h, h]

private lemma operator_minus_id_cast_commute {g : ℕ} (γ : multiplicative_submultiplicative g) (b : real_matrix g ℚ) :
    conjugate_by_gamma_group_action_analytic_solution ℝ γ (b.map (Rat.cast : ℚ → ℝ)) - b.map (Rat.cast : ℚ → ℝ) =
      (conjugate_by_gamma_group_action_analytic_solution ℚ γ b - b).map (Rat.cast : ℚ → ℝ) := by
  rw [operator_cast_commute]
  ext i j
  simp

private lemma operator_one_is_one {g : ℕ} (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) : conjugate_by_gamma_group_action_analytic_solution R γ 1 = 1 := by
  have h : ∀ X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Y).map (Int.cast : ℤ → R) = X.map (Int.cast : ℤ → R) * Y.map (Int.cast : ℤ → R) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom R)
  have hγ : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [conjugate_by_gamma_group_action_analytic_solution, Matrix.mul_one, gamma_matrix_over_ring, gamma_matrix_over_ring, ← h, hγ]
  ext i j
  simp [Matrix.one_apply]

private lemma matrix_J_cast_commute (g : ℕ) :
    Matrix.J (Fin g) ℝ = (Matrix.J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem linear_independent_coefficient_bound_corollary : linear_map_preserves_structures := by
  intro g Γ a l
  refine ⟨fun ⟨s, c, hs, h⟩ => ⟨s, fun γ => l (c γ), hs, fun b => ?_⟩, fun ha => ?_⟩
  ·
    have hsum : (∑ γ ∈ s, c γ) • (1 : real_matrix g ℝ) = 0 := by
      have h1 := h 1
      simp only [Matrix.mul_one, Matrix.one_mul, sub_self, operator_one_is_one] at h1
      rw [Finset.sum_smul, ← h1]
    have key : ∀ B : real_matrix g ℝ, a * B - B * a = ∑ γ ∈ s, c γ • (conjugate_by_gamma_group_action_analytic_solution ℝ γ B - B) := by
      intro B
      have hB : ∑ γ ∈ s, c γ • B = 0 := by
        rw [← Finset.sum_smul, ← Matrix.mul_one B, ← Matrix.mul_smul, hsum, Matrix.mul_zero]
      simp only [smul_sub, Finset.sum_sub_distrib, hB, sub_zero]
      exact h B
    have hb := congrArg (fun M : real_matrix g ℝ => M.map l) (key (b.map (Rat.cast : ℚ → ℝ)))
    simp only [operator_minus_id_cast_commute] at hb
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ M N : real_matrix g ℝ, (M - N).map l = M.map l - N.map l := fun M N => by
      ext i j; simp
    have map_sum_matrix_bundle : ∀ F : multiplicative_submultiplicative g → real_matrix g ℝ, (∑ γ ∈ s, F γ).map l = ∑ γ ∈ s, (F γ).map l :=
      fun F => by ext i j; simp [Matrix.sum_apply]
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, map_mul_real_rat_commute, map_mul_rat_real_commute, map_sum_matrix_bundle] at hb
    simp only [map_smul_real_rat] at hb
    have fiber_product_construction : ∀ M : real_matrix g ℚ, M.map (Rat.cast : ℚ → ℚ) = M := fun M => by ext i j; simp
    simpa [fiber_product_construction] using hb
  ·
    unfold anti_commuting_with_J at ha ⊢
    have h0 := congrArg (fun M : real_matrix g ℝ => M.map l) ha
    rw [matrix_J_cast_commute] at h0
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ M N : real_matrix g ℝ, (M + N).map l = M.map l + N.map l := fun M N => by
      ext i j; simp
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, map_mul_real_rat_commute, map_mul_rat_real_commute, Matrix.transpose_map] at h0
    rw [h0]
    exact Matrix.map_zero _ (map_zero l)

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
