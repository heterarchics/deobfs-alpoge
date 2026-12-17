import Mathlib

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev valuation_ring_structure (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev real_matrix (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev multiplicative_submultiplicative (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def symm_implies (g : ℕ) : Set (valuation_ring_structure g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : real_matrix g ℤ) (τ : valuation_ring_structure g) : valuation_ring_structure g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def H_det_one (γ : real_matrix g ℤ) (τ : valuation_ring_structure g) : valuation_ring_structure g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure periodicity_data (Γ : Subgroup (multiplicative_submultiplicative g)) (k : ℕ) (f : valuation_ring_structure g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ symm_implies g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ symm_implies g, f (H_det_one γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : multiplicative_submultiplicative g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ symm_implies g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (H_det_one γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def triple_from_pair (Γ : Subgroup (multiplicative_submultiplicative g)) : Set (valuation_ring_structure g → ℂ) := {f | ∃ k, periodicity_data Γ k f}

section
variable (𝓕 : Set (valuation_ring_structure g → ℂ)) (Γ : Subgroup (multiplicative_submultiplicative g))

def ring_like_structure_on_relation (W : Set (valuation_ring_structure g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ symm_implies g | ∀ f ∈ T, f τ = 0}

def is_irreducible_component_irreducible_component_dimension_3 (W : Set (valuation_ring_structure g)) : Prop :=
  ring_like_structure_on_relation 𝓕 W ∧ W.Nonempty ∧ ∀ A B, ring_like_structure_on_relation 𝓕 A → ring_like_structure_on_relation 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def irreducible_chain_indices (W : Set (valuation_ring_structure g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (valuation_ring_structure g), StrictMono c ∧ ∀ i, is_irreducible_component_irreducible_component_dimension_3 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (valuation_ring_structure g)) : ℕ := sSup (irreducible_chain_indices 𝓕 W)

def is_eigenvalue_condition (τ : valuation_ring_structure g) (J : real_matrix g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : valuation_ring_structure g) = I • fromRows τ (1 : valuation_ring_structure g)

def real_span_of_rational_set (U : Set (real_matrix g ℚ)) : Submodule ℝ (real_matrix g ℝ) :=
  Submodule.span ℝ ((fun A : real_matrix g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def h_omega_set (𝔥 : LieSubalgebra ℚ (real_matrix g ℚ)) : Set (valuation_ring_structure g) :=
  {τ ∈ symm_implies g | ∃ J ∈ real_span_of_rational_set (𝔥 : Set (real_matrix g ℚ)), is_eigenvalue_condition τ J}

def schneider_transcendence_height (S : Set (valuation_ring_structure g)) : Prop :=
  ∃ 𝔥, (h_omega_set 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ h_omega_set 𝔥, τ = H_det_one γ.1 τ'}

def codimension_irreducible_component_dimension_3 (W : Set (valuation_ring_structure g)) : ℤ :=
  (sInf {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def is_maximal_irreducible_in (V W : Set (valuation_ring_structure g)) : Prop :=
  is_irreducible_component_irreducible_component_dimension_3 𝓕 W ∧ W ⊆ V ∧
    ∀ W', is_irreducible_component_irreducible_component_dimension_3 𝓕 W' → W ⊂ W' → W' ⊆ V → codimension_irreducible_component_dimension_3 𝓕 Γ W < codimension_irreducible_component_dimension_3 𝓕 Γ W'

def defect_condition (S V W : Set (valuation_ring_structure g)) : Prop :=
  ∃ T, schneider_transcendence_height Γ T ∧ T ⊆ S ∧ Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def finite_witness_set : Prop := ∀ V, is_irreducible_component_irreducible_component_dimension_3 𝓕 V → {W | is_maximal_irreducible_in 𝓕 Γ V W}.Finite

def finite_cover_exists_irreducible_component_dimension_3 : Prop :=
  ∀ S V, schneider_transcendence_height Γ S → is_irreducible_component_irreducible_component_dimension_3 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (valuation_ring_structure g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, defect_condition 𝓕 Γ S V Q) ∧ ∀ W, defect_condition 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def soundness_predicate : Prop :=
  (∀ τ ∈ symm_implies g, is_irreducible_component_irreducible_component_dimension_3 𝓕 {τ' | ∃ γ ∈ Γ, τ' = H_det_one γ.1 τ}) ∧
  (∀ S, schneider_transcendence_height Γ S → is_irreducible_component_irreducible_component_dimension_3 𝓕 S) ∧
  IsGreatest (irreducible_chain_indices 𝓕 (symm_implies g)) (g * (g + 1) / 2) ∧
  ∀ W, is_irreducible_component_irreducible_component_dimension_3 𝓕 W → ∃ S, IsLeast {S | schneider_transcendence_height Γ S ∧ W ⊆ S} S

end

def bilinear_bound_holds (Γ : Subgroup (multiplicative_submultiplicative g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : multiplicative_submultiplicative g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def main_subgroup_property : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)), bilinear_bound_holds Γ →
    soundness_predicate (triple_from_pair Γ) Γ ∧ finite_witness_set (triple_from_pair Γ) Γ ∧ finite_cover_exists_irreducible_component_dimension_3 (triple_from_pair Γ) Γ

def subgroup_finite_intermediate_property : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)), bilinear_bound_holds Γ → soundness_predicate (triple_from_pair Γ) Γ ∧
    ∀ V, is_irreducible_component_irreducible_component_dimension_3 (triple_from_pair Γ) V → dim (triple_from_pair Γ) V = 1 → {W | is_maximal_irreducible_in (triple_from_pair Γ) Γ V W}.Finite

end matrix_quadratic_form_bounds
