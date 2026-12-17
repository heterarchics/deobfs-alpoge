module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open Polynomial

variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]

private lemma derivation_vanishes_on_base_kahler_differential_scheme_theory_4 (δ : Derivation ℚ K K) (c : k) :
    δ (algebraMap k K c) = 0 := by
  have hsep : IsSeparable ℚ c := Algebra.IsSeparable.isSeparable ℚ c
  have h1 : aeval (algebraMap k K c) (minpoly ℚ c) = 0 := by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h2 : aeval (algebraMap k K c) (derivative (minpoly ℚ c)) ≠ 0 := by
    rw [aeval_algebraMap_apply]
    exact (_root_.map_ne_zero _).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ c))
  have h3 := congrArg δ h1
  rw [Derivation.map_aeval, map_zero] at h3
  exact (smul_eq_zero.1 h3).resolve_left h2

private noncomputable def derivation_extend_scalars (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    rw [Algebra.smul_def, δ.leibniz, derivation_vanishes_on_base_kahler_differential_scheme_theory_4, smul_zero, add_zero]
    simp [Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

private noncomputable def derivation_scalar_restriction_equiv : Derivation k K K ≃ₗ[K] Derivation ℚ K K where
  toFun d := d.restrictScalars ℚ
  invFun := derivation_extend_scalars
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

theorem main_V_theorem : derivations_basis_exists := by
  intro k K _ _ _ _ _ n hn
  have : Module.Finite K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
  have hfin : Module.finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
  exact ⟨(Module.finBasisOfFinrankEq K Ω[K⁄k] hfin).dualBasis.map
    ((KaehlerDifferential.linearMapEquivDerivation k K).trans derivation_scalar_restriction_equiv)⟩

end bounded_height_framework.V.extended_scheme_height_properties
