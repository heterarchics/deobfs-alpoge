import Mathlib

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev tree_truncation_data (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev matrix_bundle (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev multiplicative_submultiplicative (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def set_of_positive_definite_symmetric (g : ℕ) : Set (tree_truncation_data g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : matrix_bundle g ℤ) (τ : tree_truncation_data g) : tree_truncation_data g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def base_tag_true (γ : matrix_bundle g ℤ) (τ : tree_truncation_data g) : tree_truncation_data g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure modular_form_structure (Γ : Subgroup (multiplicative_submultiplicative g)) (k : ℕ) (f : tree_truncation_data g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ set_of_positive_definite_symmetric g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ set_of_positive_definite_symmetric g, f (base_tag_true γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : multiplicative_submultiplicative g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ set_of_positive_definite_symmetric g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (base_tag_true γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def triple_from_pair (Γ : Subgroup (multiplicative_submultiplicative g)) : Set (tree_truncation_data g → ℂ) := {f | ∃ k, modular_form_structure Γ k f}

section
variable (𝓕 : Set (tree_truncation_data g → ℂ)) (Γ : Subgroup (multiplicative_submultiplicative g))

def ring_like_structure_on_relation (W : Set (tree_truncation_data g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ set_of_positive_definite_symmetric g | ∀ f ∈ T, f τ = 0}

def is_irreducible_component_matrix_quadratic_form_bounds (W : Set (tree_truncation_data g)) : Prop :=
  ring_like_structure_on_relation 𝓕 W ∧ W.Nonempty ∧ ∀ A B, ring_like_structure_on_relation 𝓕 A → ring_like_structure_on_relation 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chainable_subsets (W : Set (tree_truncation_data g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (tree_truncation_data g), StrictMono c ∧ ∀ i, is_irreducible_component_matrix_quadratic_form_bounds 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (tree_truncation_data g)) : ℕ := sSup (chainable_subsets 𝓕 W)

def is_eigenvalue_condition (τ : tree_truncation_data g) (J : matrix_bundle g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : tree_truncation_data g) = I • fromRows τ (1 : tree_truncation_data g)

def real_span_of_rational_set (U : Set (matrix_bundle g ℚ)) : Submodule ℝ (matrix_bundle g ℝ) :=
  Submodule.span ℝ ((fun A : matrix_bundle g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def h_omega_set (𝔥 : LieSubalgebra ℚ (matrix_bundle g ℚ)) : Set (tree_truncation_data g) :=
  {τ ∈ set_of_positive_definite_symmetric g | ∃ J ∈ real_span_of_rational_set (𝔥 : Set (matrix_bundle g ℚ)), is_eigenvalue_condition τ J}

def schneider_transcendence_height (S : Set (tree_truncation_data g)) : Prop :=
  ∃ 𝔥, (h_omega_set 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ h_omega_set 𝔥, τ = base_tag_true γ.1 τ'}

def negative_inner_sum (W : Set (tree_truncation_data g)) : ℤ :=
  (sInf {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def is_maximal_by_defect (V W : Set (tree_truncation_data g)) : Prop :=
  is_irreducible_component_matrix_quadratic_form_bounds 𝓕 W ∧ W ⊆ V ∧
    ∀ W', is_irreducible_component_matrix_quadratic_form_bounds 𝓕 W' → W ⊂ W' → W' ⊆ V → negative_inner_sum 𝓕 Γ W < negative_inner_sum 𝓕 Γ W'

def defect_condition (S V W : Set (tree_truncation_data g)) : Prop :=
  ∃ T, schneider_transcendence_height Γ T ∧ T ⊆ S ∧ Maximal (fun Y => is_irreducible_component_matrix_quadratic_form_bounds 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def finite_witness_set : Prop := ∀ V, is_irreducible_component_matrix_quadratic_form_bounds 𝓕 V → {W | is_maximal_by_defect 𝓕 Γ V W}.Finite

def finite_critical_cover_matrix_quadratic_form_bounds : Prop :=
  ∀ S V, schneider_transcendence_height Γ S → is_irreducible_component_matrix_quadratic_form_bounds 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (tree_truncation_data g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, defect_condition 𝓕 Γ S V Q) ∧ ∀ W, defect_condition 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def main_hypotheses_matrix_quadratic_form_bounds : Prop :=
  (∀ τ ∈ set_of_positive_definite_symmetric g, is_irreducible_component_matrix_quadratic_form_bounds 𝓕 {τ' | ∃ γ ∈ Γ, τ' = base_tag_true γ.1 τ}) ∧
  (∀ S, schneider_transcendence_height Γ S → is_irreducible_component_matrix_quadratic_form_bounds 𝓕 S) ∧
  IsGreatest (chainable_subsets 𝓕 (set_of_positive_definite_symmetric g)) (g * (g + 1) / 2) ∧
  ∀ W, is_irreducible_component_matrix_quadratic_form_bounds 𝓕 W → ∃ S, IsLeast {S | schneider_transcendence_height Γ S ∧ W ⊆ S} S

end

def is_congruence_subgroup (Γ : Subgroup (multiplicative_submultiplicative g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : multiplicative_submultiplicative g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def main_subgroup_property : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)), is_congruence_subgroup Γ →
    main_hypotheses_matrix_quadratic_form_bounds (triple_from_pair Γ) Γ ∧ finite_witness_set (triple_from_pair Γ) Γ ∧ finite_critical_cover_matrix_quadratic_form_bounds (triple_from_pair Γ) Γ

def subgroup_finite_intermediate_property : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)), is_congruence_subgroup Γ → main_hypotheses_matrix_quadratic_form_bounds (triple_from_pair Γ) Γ ∧
    ∀ V, is_irreducible_component_matrix_quadratic_form_bounds (triple_from_pair Γ) V → dim (triple_from_pair Γ) V = 1 → {W | is_maximal_by_defect (triple_from_pair Γ) Γ V W}.Finite

end matrix_quadratic_form_bounds
