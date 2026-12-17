module
public import Proofs.norm_coverage_condition
public import Proofs.local_weight_approximation
public import Proofs.equivariant_reindexing_preservation
public import Proofs.galois_twist_approximation
public import Proofs.field_galois_weight_data
public import Proofs.galois_valuation_product

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev composite_structure (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def decode_node (x y : ν) (hxy : x ≠ y) : Option (composite_structure x y ⊕ Unit) ≃ ν where
  toFun := fun i => i.elim x (Sum.elim Subtype.val fun _ => y)
  invFun := fun γ => if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev lifted_weight_fn (algebraic_closure_Q_in_C : ν → ℕ) (x y : ν) : composite_structure x y ⊕ Unit → ℕ := Sum.elim (fun γ => algebraic_closure_Q_in_C γ.1) fun _ => algebraic_closure_Q_in_C y

instance lifted_weight_nezero (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (x y : ν) : ∀ i, NeZero (lifted_weight_fn algebraic_closure_Q_in_C x y i)
  | .inl γ => inferInstanceAs (NeZero (algebraic_closure_Q_in_C γ.1))
  | .inr _ => inferInstanceAs (NeZero (algebraic_closure_Q_in_C y))

abbrev dependent_type_on_complement (w : main_construction_data_additive_combinatorics_sieve L) (algebraic_closure_Q_in_C : ν → ℕ) (x y : ν) : Type := ∀ γ : composite_structure x y, uniform_ball w.D (algebraic_closure_Q_in_C γ.1)

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

def decomposition_data_prop {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ)
    (signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y)) :
    Prop :=
  signed_divisors.τ = τ ∧ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function = matrix_entrywise_analytic_analytic_matrix_implicit_function ∧ signed_divisors.X = X x ∧ (signed_divisors.T₀ = fun o (γ : composite_structure x y) => X γ.1 o) ∧ signed_divisors.T₁ = X y ∧
    signed_divisors.U (.inr ()) = X y ∧ (∀ γ, signed_divisors.U (.inl γ) = X γ.1) ∧ ∀ i, signed_divisors.a i = a (decode_node x y hxy i.1, i.2)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
