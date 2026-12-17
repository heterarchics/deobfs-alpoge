module
public import Proofs.mobius_transform_bounds

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory
open scoped Pointwise

theorem sl2z_action_preserves_lint_integral (γ : SL(2, ℤ)) (s : Set ℍ) (U : ℍ → ENNReal) :
    ∫⁻ ζ in γ • s, U ζ = ∫⁻ ζ in s, U (γ • ζ) := by
  have hmp : MeasurePreserving (fun ζ : ℍ ↦ (γ : GL (Fin 2) ℝ) • ζ) volume volume :=
    measurePreserving_smul _ _
  have he : MeasurableEmbedding (fun ζ : ℍ ↦ (γ : GL (Fin 2) ℝ) • ζ) :=
    (MeasurableEquiv.smul (γ : GL (Fin 2) ℝ)).measurableEmbedding
  rw [← Set.image_smul]
  exact (hmp.setLIntegral_comp_emb he U s).symm

end UpperHalfPlane

