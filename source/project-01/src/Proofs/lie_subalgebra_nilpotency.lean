import Mathlib
import Proofs.analytic_growth_lattice

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma commutator_preserved_under_rat_cast {g : ℕ} (x y : real_matrix g ℚ) :
    (x * y - y * x).map (Rat.cast : ℚ → ℝ) =
      x.map (Rat.cast : ℚ → ℝ) * y.map (Rat.cast : ℚ → ℝ) -
        y.map (Rat.cast : ℚ → ℝ) * x.map (Rat.cast : ℚ → ℝ) := by
  rw [← Rat.coe_castHom, Matrix.map_sub, Matrix.map_mul, Matrix.map_mul]
  all_goals simp

private lemma property_preserved_under_rat_cast {g : ℕ} {x : real_matrix g ℚ} (hx : anti_commuting_with_J x) : anti_commuting_with_J (x.map (Rat.cast : ℚ → ℝ)) := by
  have h := congrArg (fun A : real_matrix g ℚ => A.map (Rat.castHom ℝ)) hx
  simp only [anti_commuting_with_J] at h ⊢
  rw [Matrix.map_add, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J,
    Matrix.map_zero] at h
  · simpa using h
  all_goals simp

theorem lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_3 : lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 := by
  intro g 𝔫
  refine ⟨fun a ha b hb => ?_, fun eval_le a ha => ?_⟩
  · refine Submodule.span_induction₂ (p := fun a b _ _ => a * b - b * a ∈
      real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      rw [← commutator_preserved_under_rat_cast]
      refine Submodule.subset_span ⟨x * y - y * x, ?_, rfl⟩
      have := 𝔫.lie_mem hx hy
      rwa [Ring.lie_def] at this
    · intro y _
      simp
    · intro x _
      simp
    · intro x y z _ _ _ hxz hyz
      have e : (x + y) * z - z * (x + y) = (x * z - z * x) + (y * z - z * y) := by noncomm_ring
      rw [e]
      exact add_mem hxz hyz
    · intro x y z _ _ _ hxy hxz
      have e : x * (y + z) - (y + z) * x = (x * y - y * x) + (x * z - z * x) := by noncomm_ring
      rw [e]
      exact add_mem hxy hxz
    · intro r x y _ _ hxy
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ r hxy
    · intro r x y _ _ hxy
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ r hxy
  · refine Submodule.span_induction (p := fun a _ => anti_commuting_with_J a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, rfl⟩
      exact property_preserved_under_rat_cast (eval_le x hx)
    · simp [anti_commuting_with_J]
    · intro x y _ _ hx hy
      simp only [anti_commuting_with_J] at hx hy ⊢
      rw [transpose_add, add_mul, mul_add,
        show xᵀ * Matrix.J (Fin g) ℝ + yᵀ * Matrix.J (Fin g) ℝ +
            (Matrix.J (Fin g) ℝ * x + Matrix.J (Fin g) ℝ * y) =
          (xᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * x) +
            (yᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * y) by abel, hx, hy, add_zero]
    · intro r x _ hx
      simp only [anti_commuting_with_J] at hx ⊢
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
