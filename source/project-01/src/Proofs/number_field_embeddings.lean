module
public import Proofs.smooth_adelic_approximation
public import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open NumberField Module

namespace height_bound_base_change

variable {K L : Type} [Field K] [Field L]

public theorem loc_finite_support [Algebra K L] [NumberField K] [NumberField L] {L₁ : Type} [Field L₁]
    [NumberField L₁] (a : K →+* L₁) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (i : L →+* L₂)
      (i₁ : L₁ →+* L₂), i.comp (algebraMap K L) = i₁.comp a := by
  letI : Algebra K (AlgebraicClosure L₁) := ((algebraMap L₁ (AlgebraicClosure L₁)).comp a).toAlgebra
  let σ : L →ₐ[K] AlgebraicClosure L₁ := IsAlgClosed.lift
  let rat_alg_hom := σ.toRingHom.toRatAlgHom
  let alg_map_rat := (algebraMap L₁ (AlgebraicClosure L₁)).toRatAlgHom
  haveI : FiniteDimensional ℚ rat_alg_hom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField rat_alg_hom).toLinearEquiv
  haveI : FiniteDimensional ℚ alg_map_rat.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField alg_map_rat).toLinearEquiv
  let F := rat_alg_hom.fieldRange ⊔ alg_map_rat.fieldRange
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance,
    σ.toRingHom.codRestrict F.toSubfield fun x => (le_sup_left : rat_alg_hom.fieldRange ≤ F) ⟨x, rfl⟩,
    (algebraMap L₁ (AlgebraicClosure L₁)).codRestrict F.toSubfield
      fun x => (le_sup_right : alg_map_rat.fieldRange ≤ F) ⟨x, rfl⟩, ?_⟩
  ext x
  exact σ.commutes x

theorem card_extensions_to_complex [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L]
    (t : K →+* ℂ) :
    Nat.card {s : L →+* ℂ // s.comp (algebraMap K L) = t} = finrank K L := by
  letI : Algebra K ℂ := t.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun s => { s.1 with commutes' := fun x => congrArg (· x) s.2 }
      invFun := fun σ => ⟨σ.toRingHom, RingHom.ext σ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public theorem sum_over_embeddings_averaging [Algebra K L] [NumberField K] [NumberField L] [IsScalarTower ℚ K L]
    [FiniteDimensional K L] (F : (K →+* ℂ) → ℝ) :
    (∑ s : L →+* ℂ, F (s.comp (algebraMap K L))) / finrank ℚ L = (∑ t, F t) / finrank ℚ K := by
  classical
  have hsum : ∑ s : L →+* ℂ, F (s.comp (algebraMap K L)) = finrank K L * ∑ t, F t := by
    rw [← Finset.sum_fiberwise Finset.univ (fun s : L →+* ℂ => s.comp (algebraMap K L)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F t) fun s hs => by rw [(Finset.mem_filter.1 hs).2],
      Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_extensions_to_complex,
      nsmul_eq_mul]
  have kernel_nonzero : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hsum, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (finrank ℚ K : ℝ),
    mul_div_mul_left _ _ kernel_nonzero]

end height_bound_base_change

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
