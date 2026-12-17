module
public import Proofs.field_sieve_separation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

def option_elim_nat (N : ℕ) {σ : Type} (algebraic_closure_Q_in_C : σ → ℕ) : Option σ → ℕ := fun α => α.elim N algebraic_closure_Q_in_C

instance option_elim_nat_nezero (N : ℕ) [NeZero N] {σ : Type} (algebraic_closure_Q_in_C : σ → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (α : Option σ) :
    NeZero (option_elim_nat N algebraic_closure_Q_in_C α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (algebraic_closure_Q_in_C γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)

def def_height_bounds_and_constructions_4 (v : ℤ) : saturation_set → uniform_ball w.D N :=
  w.elementary_row_map 1 signed_divisors.X fun o => (v : 𝓞 L) * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o

def integer_vector (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), saturation_set → uniform_ball w.D (option_elim_nat N algebraic_closure_Q_in_C α) := fun α =>
  Option.rec (motive := fun α => saturation_set → uniform_ball w.D (option_elim_nat N algebraic_closure_Q_in_C α)) (def_height_bounds_and_constructions_4 signed_divisors v) (fun γ => signed_divisors.U γ) α

def field_shift_add {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr signed_divisors.j), i.2) o) fun _ => E i o

end additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
