module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Proofs.sieve_density_frobenius

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

open NumberField Polynomial

def galois_chebotarev_hypothesis : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    sieve_inequality_with_arbitrary_subset (arith_frob_density L) (totally_split_primes_set L) δ

instance cyclotomic_field_is_cyclotomic_extension (N : ℕ) [NeZero N] :
    IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
  have h : @IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) _ _ (CyclotomicField.algebra N ℚ) :=
    inferInstance
  convert h
  exact Subsingleton.elim _ _

instance cyclotomic_field_is_galois (N : ℕ) [NeZero N] : IsGalois ℚ (CyclotomicField N ℚ) :=
  IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)

instance dirichlet_character_conductor_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

noncomputable def rep_character_value (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) : ℂ :=
  χ ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N)

end additive_combinatorics_sieve.dirichlet_l_function_rh
