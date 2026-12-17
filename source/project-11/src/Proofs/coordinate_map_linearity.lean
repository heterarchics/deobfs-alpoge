import Proofs.schanuel_height_determinant

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial NumberField IsDedekindDomain witt_vector_height_assembly.hensel_lift_transcendence

private theorem coordinate_map_zero_vector (h_linear_map_2 : poly_smul_distrib) {F : Type} [Field F] [NumberField F]
    {d : ℕ} (x₀ : F) :
    hensel_lift_transcendence.ratio_mod_p x₀ (0 : Fin d → ℚ) = 0 := by
  have h := h_linear_map_2 F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h

private theorem coordinate_map_linear (h_linear_map_2 : poly_smul_distrib) {F : Type} [Field F] [NumberField F]
    {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    hensel_lift_transcendence.ratio_mod_p x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * hensel_lift_transcendence.ratio_mod_p x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using coordinate_map_zero_vector h_linear_map_2 x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h_linear_map_2 F d x₀ (c a) (u a), ih]

private theorem matrix_mul_column_expansion {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem coordinate_map_matrix_mul (h_linear_map_2 : poly_smul_distrib) {F L : Type} [Field F] [NumberField F]
    [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) :
    evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * evaluation_matrix_schanuel_height_assembly x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [evaluation_matrix_schanuel_height_assembly, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Rat.coe_castHom]
  rw [matrix_mul_column_expansion, coordinate_map_linear h_linear_map_2 x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]

theorem mul_prop_conclusion : mul_prop_implies_det_multiplicativity := by
  intro h_linear_map_2 F L _ _ _ _ d s x₀ ψ C v
  rw [coordinate_map_matrix_mul h_linear_map_2, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
