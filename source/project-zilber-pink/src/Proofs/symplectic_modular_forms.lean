import Mathlib

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev triplet_structure (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev matrix_over (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev multiplicative_submultiplicative (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def symm_implies (g : ℕ) : Set (triplet_structure g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : matrix_over g ℤ) (τ : triplet_structure g) : triplet_structure g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def multiplicative_action_instance (γ : matrix_over g ℤ) (τ : triplet_structure g) : triplet_structure g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure modular_form_structure (Γ : Subgroup (multiplicative_submultiplicative g)) (k : ℕ) (f : triplet_structure g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ symm_implies g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ symm_implies g, f (multiplicative_action_instance γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : multiplicative_submultiplicative g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ symm_implies g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (multiplicative_action_instance γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def eval_family_on_support (Γ : Subgroup (multiplicative_submultiplicative g)) : Set (triplet_structure g → ℂ) := {f | ∃ k, modular_form_structure Γ k f}

section
variable (𝓕 : Set (triplet_structure g → ℂ)) (Γ : Subgroup (multiplicative_submultiplicative g))

def ring_like_structure_on_relation (W : Set (triplet_structure g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ symm_implies g | ∀ f ∈ T, f τ = 0}

def is_irreducible_component_irreducible_component_dimension_3 (W : Set (triplet_structure g)) : Prop :=
  ring_like_structure_on_relation 𝓕 W ∧ W.Nonempty ∧ ∀ A B, ring_like_structure_on_relation 𝓕 A → ring_like_structure_on_relation 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def irreducible_chain_indices (W : Set (triplet_structure g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (triplet_structure g), StrictMono c ∧ ∀ i, is_irreducible_component_irreducible_component_dimension_3 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (triplet_structure g)) : ℕ := sSup (irreducible_chain_indices 𝓕 W)

def is_eigenvalue_condition (τ : triplet_structure g) (J : matrix_over g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : triplet_structure g) = I • fromRows τ (1 : triplet_structure g)

def real_span_of_rational_set (U : Set (matrix_over g ℚ)) : Submodule ℝ (matrix_over g ℝ) :=
  Submodule.span ℝ ((fun A : matrix_over g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def h_omega_set (𝔥 : LieSubalgebra ℚ (matrix_over g ℚ)) : Set (triplet_structure g) :=
  {τ ∈ symm_implies g | ∃ J ∈ real_span_of_rational_set (𝔥 : Set (matrix_over g ℚ)), is_eigenvalue_condition τ J}

def schneider_transcendence_height (S : Set (triplet_structure g)) : Prop :=
  ∃ 𝔥, (h_omega_set 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ h_omega_set 𝔥, τ = multiplicative_action_instance γ.1 τ'}

def codimension_irreducible_component_dimension_3 (W : Set (triplet_structure g)) : ℤ :=
  (sInf {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def is_maximal_irreducible_in (V W : Set (triplet_structure g)) : Prop :=
  is_irreducible_component_irreducible_component_dimension_3 𝓕 W ∧ W ⊆ V ∧
    ∀ W', is_irreducible_component_irreducible_component_dimension_3 𝓕 W' → W ⊂ W' → W' ⊆ V → codimension_irreducible_component_dimension_3 𝓕 Γ W < codimension_irreducible_component_dimension_3 𝓕 Γ W'

def defect_condition (S V W : Set (triplet_structure g)) : Prop :=
  ∃ T, schneider_transcendence_height Γ T ∧ T ⊆ S ∧ Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def finite_witness_set : Prop := ∀ V, is_irreducible_component_irreducible_component_dimension_3 𝓕 V → {W | is_maximal_irreducible_in 𝓕 Γ V W}.Finite

def finite_cover_exists_irreducible_component_dimension_3 : Prop :=
  ∀ S V, schneider_transcendence_height Γ S → is_irreducible_component_irreducible_component_dimension_3 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (triplet_structure g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, defect_condition 𝓕 Γ S V Q) ∧ ∀ W, defect_condition 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def structural_properties : Prop :=
  (∀ τ ∈ symm_implies g, is_irreducible_component_irreducible_component_dimension_3 𝓕 {τ' | ∃ γ ∈ Γ, τ' = multiplicative_action_instance γ.1 τ}) ∧
  (∀ S, schneider_transcendence_height Γ S → is_irreducible_component_irreducible_component_dimension_3 𝓕 S) ∧
  IsGreatest (irreducible_chain_indices 𝓕 (symm_implies g)) (g * (g + 1) / 2) ∧
  ∀ W, is_irreducible_component_irreducible_component_dimension_3 𝓕 W → ∃ S, IsLeast {S | schneider_transcendence_height Γ S ∧ W ⊆ S} S

end

def bilinear_bound_holds (Γ : Subgroup (multiplicative_submultiplicative g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : multiplicative_submultiplicative g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def main_subgroup_property : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)), bilinear_bound_holds Γ →
    structural_properties (eval_family_on_support Γ) Γ ∧ finite_witness_set (eval_family_on_support Γ) Γ ∧ finite_cover_exists_irreducible_component_dimension_3 (eval_family_on_support Γ) Γ

def subgroup_finite_intermediate_property : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)), bilinear_bound_holds Γ → structural_properties (eval_family_on_support Γ) Γ ∧
    ∀ V, is_irreducible_component_irreducible_component_dimension_3 (eval_family_on_support Γ) V → dim (eval_family_on_support Γ) V = 1 → {W | is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W}.Finite

end matrix_quadratic_form_bounds
