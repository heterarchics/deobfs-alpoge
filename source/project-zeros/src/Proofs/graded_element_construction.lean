module
public import Proofs.galois_separation_bounds

@[expose] public section

noncomputable section
open scoped NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

def option_elim_nat (N : ℕ) {σ : Type} (reindexed_Q : σ → ℕ) : Option σ → ℕ := fun α => α.elim N reindexed_Q

instance option_elim_nat_nezero (N : ℕ) [NeZero N] {σ : Type} (reindexed_Q : σ → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (α : Option σ) :
    NeZero (option_elim_nat N reindexed_Q α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (reindexed_Q γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)] (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)

def def_height_bounds_and_constructions_4 (v : ℤ) : product_finite_type → vec_mod_q w.D N :=
  w.elementary_row_map 1 theta_automorphic_forms.X fun o => (v : 𝓞 L) * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o

def graded_element (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), product_finite_type → vec_mod_q w.D (option_elim_nat N reindexed_Q α) := fun α =>
  Option.rec (motive := fun α => product_finite_type → vec_mod_q w.D (option_elim_nat N reindexed_Q α)) (def_height_bounds_and_constructions_4 theta_automorphic_forms v) (fun γ => theta_automorphic_forms.U γ) α

def field_shift_add {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr theta_automorphic_forms.j), i.2) o) fun _ => E i o

end additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
