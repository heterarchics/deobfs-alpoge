module
public import Proofs.norm_coverage_conditions
public import Proofs.local_weight_galois_sums
public import Proofs.equivariant_reindexing
public import Proofs.galois_twist_weighted
public import Proofs.main_construction_data
public import Proofs.galois_valuation_combining

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev ne_pair_subtype (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def decode_node (x y : ν) (hxy : x ≠ y) : Option (ne_pair_subtype x y ⊕ Unit) ≃ ν where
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

abbrev lifted_weight_fn (reindexed_Q : ν → ℕ) (x y : ν) : ne_pair_subtype x y ⊕ Unit → ℕ := Sum.elim (fun γ => reindexed_Q γ.1) fun _ => reindexed_Q y

instance lifted_weight_nezero (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (x y : ν) : ∀ i, NeZero (lifted_weight_fn reindexed_Q x y i)
  | .inl γ => inferInstanceAs (NeZero (reindexed_Q γ.1))
  | .inr _ => inferInstanceAs (NeZero (reindexed_Q y))

abbrev dependent_type_on_complement (w : main_construction_data_additive_combinatorics_sieve L) (reindexed_Q : ν → ℕ) (x y : ν) : Type := ∀ γ : ne_pair_subtype x y, vec_mod_q w.D (reindexed_Q γ.1)

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]

def decomposition_data_prop {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (scaled_power_matrix : ℝ)
    (theta_automorphic_forms : structured_data w sc g c (ne_pair_subtype x y) Unit (dependent_type_on_complement w reindexed_Q x y) (vec_mod_q w.D (reindexed_Q y)) (reindexed_Q x) (lifted_weight_fn reindexed_Q x y)) :
    Prop :=
  theta_automorphic_forms.τ = τ ∧ theta_automorphic_forms.scaled_power_matrix = scaled_power_matrix ∧ theta_automorphic_forms.X = X x ∧ (theta_automorphic_forms.T₀ = fun o (γ : ne_pair_subtype x y) => X γ.1 o) ∧ theta_automorphic_forms.T₁ = X y ∧
    theta_automorphic_forms.U (.inr ()) = X y ∧ (∀ γ, theta_automorphic_forms.U (.inl γ) = X γ.1) ∧ ∀ i, theta_automorphic_forms.a i = a (decode_node x y hxy i.1, i.2)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
