module
public import Proofs.dual_basis_determinant_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Module Polynomial IntermediateField

private theorem separable_derivation_vanishes_heights_valuations_kahler {F L : Type} [Field F] [Field L]
    [Algebra F L] [Algebra.IsSeparable F L] (δ : Derivation F L L) (x : L) : δ x = 0 := by
  have h := δ.map_aeval (minpoly F x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((Algebra.IsSeparable.isSeparable F x).aeval_derivative_ne_zero (minpoly.aeval F x))

private theorem aeval_smul_commute {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) (p : k[X])
    (x : K) : aeval t p * x = aeval (AdjoinSimple.gen k t) p • x := by
  rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem omega_table_vanishing_holds : omega_table_vanishing_condition := by
  intro k K _ _ _ _ 𝓑 v boolean_component_weight
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero k⟮𝓑.t⟯ := (algebraMap k⟮𝓑.t⟯ K).charZero
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  set δ : K →ₗ[k⟮𝓑.t⟯] K := 𝓑.ω.constr ℕ v with hδ
  have hω : ∀ l, δ (𝓑.ω l) = v l := fun l => 𝓑.ω.constr_basis ℕ v l
  have h_nonzero_on_tower : (LinearMap.mul k⟮𝓑.t⟯ K).compr₂ δ =
      (LinearMap.mul k⟮𝓑.t⟯ K).compl₂ δ + (LinearMap.mul k⟮𝓑.t⟯ K).flip.comp δ := by
    refine LinearMap.ext_basis 𝓑.ω 𝓑.ω fun l l' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', hω]
    rw [𝓑.mul_eq, map_sum]
    simp only [aeval_smul_commute, map_smul, hω]
    simp only [← aeval_smul_commute]
    rw [← boolean_component_weight l l']
    ring
  let D : Derivation k⟮𝓑.t⟯ K K := Derivation.mk' δ fun x y => by
    have := LinearMap.congr_fun₂ h_nonzero_on_tower x y
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply'] at this
    rw [this, smul_eq_mul, smul_eq_mul]
  funext l
  rw [← hω l]
  exact separable_derivation_vanishes_heights_valuations_kahler D (𝓑.ω l)

end valuation_height_bounds_4.heights_valuations_kahler
