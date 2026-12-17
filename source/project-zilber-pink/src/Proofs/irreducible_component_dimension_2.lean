import Mathlib
import Proofs.symplectic_modular_forms

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (is_toric_image_set : Set A → Prop)

def ring_like_structure_on_relation (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def is_irreducible_component_irreducible_component_dimension_3 (W : Set A) : Prop :=
  ring_like_structure_on_relation X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def irreducible_chain_indices (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (irreducible_chain_indices X 𝓕 W)
def codimension_irreducible_component_dimension_3 (W : Set A) : ℤ := (sInf {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def is_maximal_irreducible_in (V W : Set A) : Prop := is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W' → W ⊂ W' → W' ⊆ V → codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W < codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W'
def defect_condition (S V W : Set A) : Prop :=
  ∃ T, is_toric_image_set T ∧ T ⊆ S ∧ Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def finite_witness_set : Prop := ∀ V, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → {W | is_maximal_irreducible_in X 𝓕 is_toric_image_set V W}.Finite
def finite_cover_exists_irreducible_component_dimension_3 : Prop :=
  ∀ S V, is_toric_image_set S → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, defect_condition X 𝓕 is_toric_image_set S V Q) ∧ ∀ W, defect_condition X 𝓕 is_toric_image_set S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def relation_image_theta_series_lie_algebra (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def small_leading_coefficient (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 (relation_image_theta_series_lie_algebra R {p})) ∧ (∀ W, ring_like_structure_on_relation X 𝓕 W → relation_image_theta_series_lie_algebra R W = W) ∧
    (∀ S, is_toric_image_set S → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S) ∧ IsGreatest (irreducible_chain_indices X 𝓕 X) N ∧
    ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → ∃ S, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S) ∧
  finite_witness_set X 𝓕 is_toric_image_set ∧ finite_cover_exists_irreducible_component_dimension_3 X 𝓕 is_toric_image_set
end

def exp_decay_factor (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)
variable {g n r : ℕ}

abbrev parameter_triple (g n : ℕ) := triplet_structure g × (Fin g → ℂ) × (Fin n → ℂ)
def convex_set_univ (g n : ℕ) : Set (parameter_triple g n) := {p | p.1 ∈ symm_implies g ∧ ∀ j, p.2.2 j ≠ 0}
def affine_transform (τ : triplet_structure g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : triplet_structure g) (-τ) *ᵥ fun i => (v i : ℂ)
def transformed_vector_theta_series_lie_algebra (γ : matrix_over g ℤ) (τ : triplet_structure g) (z : Fin g → ℂ) : Fin g → ℂ := ((den γ τ)⁻¹)ᵀ *ᵥ z
def group_orbit_relation (Γ : Subgroup (multiplicative_submultiplicative g)) (p q : parameter_triple g n) : Prop :=
  ∃ γ ∈ Γ, ∃ l : Fin g ⊕ Fin g → ℤ,
    q = (multiplicative_action_instance γ.1 p.1, transformed_vector_theta_series_lie_algebra γ.1 p.1 (p.2.1 + affine_transform p.1 fun i => (l i : ℝ)), p.2.2)

structure jacobi_form_conditions (Γ : Subgroup (multiplicative_submultiplicative g)) (k m : ℕ) (f : triplet_structure g → (Fin g → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
    {p | Matrix.of p.1 ∈ symm_implies g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ symm_implies g, ∀ z, f (multiplicative_action_instance γ.1 τ) (transformed_vector_theta_series_lie_algebra γ.1 τ z) = (den γ.1 τ).det ^ k *
    exp_decay_factor (m * (z ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ z)) * f τ z
  cross_rel : ∀ τ ∈ symm_implies g, ∀ z, ∀ a b : Fin g → ℤ,
    f τ (z + τ *ᵥ (fun i => (a i : ℂ)) + fun i => (b i : ℂ)) =
      exp_decay_factor (-(m * ((fun i => (a i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a i : ℂ)) + (2 : ℂ) • z)))) * f τ z
  bdd : ∀ (γ : multiplicative_submultiplicative g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ symm_implies g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ z : Fin g → ℂ,
      ‖f (multiplicative_action_instance γ.1 τ) z‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m *
        ((fun i => (z i).im) ⬝ᵥ ((multiplicative_action_instance γ.1 τ).map im)⁻¹ *ᵥ fun i => (z i).im))

def jacobi_forms_set (Γ : Subgroup (multiplicative_submultiplicative g)) (n : ℕ) : Set (parameter_triple g n → ℂ) :=
  {F | ∃ (k m : ℕ) (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → triplet_structure g → (Fin g → ℂ) → ℂ),
    (∀ α ∈ s, jacobi_form_conditions Γ k m (f α)) ∧ F = fun p => ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j}

def span_rational_set (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def shioda_mori_condition (Γ : Subgroup (multiplicative_submultiplicative g)) (S : Set (parameter_triple g n)) : Prop :=
  ∃ (𝔥 : LieSubalgebra ℚ (matrix_over g ℚ)) (B : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) (v₀ : Fin g ⊕ Fin g → ℚ)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (h_omega_set 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
      S = relation_image_theta_series_lie_algebra (group_orbit_relation Γ) {p | p.1 ∈ h_omega_set 𝔥 ∧
        (∃ v ∈ span_rational_set ℝ (B : Set (Fin g ⊕ Fin g → ℚ)), p.2.1 = affine_transform p.1 fun i => (v₀ i : ℝ) + v i) ∧
        ∃ w ∈ span_rational_set ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => exp_decay_factor ((w₀ j : ℂ) + w j)}

def main_theorem_statement_theta_series_lie_algebra : Prop :=
  ∀ (g n : ℕ) (Γ : Subgroup (multiplicative_submultiplicative g)), bilinear_bound_holds Γ →
    small_leading_coefficient (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) (group_orbit_relation Γ) (g * (g + 1) / 2 + g + n)

def extended_siegel_domain (g r : ℕ) : Set (triplet_structure (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ symm_implies g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def fixes_low_vectors (γ : multiplicative_submultiplicative (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def corner_pair (g : ℕ) (S : triplet_structure r) : triplet_structure (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

structure scalar_jacobi_form_conditions (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (k : ℕ) (μ : Matrix (Fin r) (Fin r) ℚ)
    (f : triplet_structure (g + r) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T))
    {T | Matrix.of T ∈ extended_siegel_domain g r}
  inv : ∀ γ ∈ Γ, ∀ T ∈ extended_siegel_domain g r, f (multiplicative_action_instance γ.1 T) = (den γ.1 T).det ^ k * f T
  index : ∀ T ∈ extended_siegel_domain g r, ∀ S : triplet_structure r, S.IsSymm →
    f (T + corner_pair g S) = exp_decay_factor (μ.map (Rat.cast : ℚ → ℂ) * S).trace * f T
  bdd : ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ T ∈ extended_siegel_domain g r,
    (T.map im - c • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
      ‖f (multiplicative_action_instance γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k

def forms_eq_reference (Γ : Subgroup (multiplicative_submultiplicative (g + r))) : Set (triplet_structure (g + r) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Matrix (Fin r) (Fin r) ℚ)) (f : Matrix (Fin r) (Fin r) ℚ → triplet_structure (g + r) → ℂ),
    (∀ μ ∈ s, scalar_jacobi_form_conditions Γ k μ (f μ)) ∧ F = ∑ μ ∈ s, f μ}

def almost_complex_structure_condition (T : triplet_structure (g + r)) (J : matrix_over (g + r) ℂ) : Prop :=
  J * fromRows T (1 : triplet_structure (g + r)) = I • fromRows T (1 : triplet_structure (g + r)) ∧
  (∀ i : Fin g, J *ᵥ star (fun a => fromRows T (1 : triplet_structure (g + r)) a (Fin.castAdd r i)) =
    -I • star (fun a => fromRows T (1 : triplet_structure (g + r)) a (Fin.castAdd r i))) ∧
  ∀ j, J *ᵥ low ℂ g j = -I • low ℂ g j

def lie_algebra_compatible_domain (𝔥 : LieSubalgebra ℚ (matrix_over (g + r) ℚ)) : Set (triplet_structure (g + r)) :=
  {T ∈ extended_siegel_domain g r | ∃ J ∈ Submodule.span ℂ ((fun A : matrix_over (g + r) ℚ => A.map (Rat.cast : ℚ → ℂ)) ''
    (𝔥 : Set (matrix_over (g + r) ℚ))), almost_complex_structure_condition T J}

def gamma_equivalence (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (T T' : triplet_structure (g + r)) : Prop := ∃ γ ∈ Γ, T' = multiplicative_action_instance γ.1 T
def is_congruent_subgroup_image (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (S : Set (triplet_structure (g + r))) : Prop :=
  ∃ 𝔥, (lie_algebra_compatible_domain 𝔥).Nonempty ∧ S = relation_image_theta_series_lie_algebra (gamma_equivalence Γ) (lie_algebra_compatible_domain 𝔥)
def is_arithmetically_defined (Γ : Subgroup (multiplicative_submultiplicative (g + r))) : Prop :=
  (∀ γ ∈ Γ, fixes_low_vectors γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def main_congruent_subgroup_property : Prop :=
  ∀ (g r : ℕ) (Γ : Subgroup (multiplicative_submultiplicative (g + r))), is_arithmetically_defined Γ →
    small_leading_coefficient (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) (gamma_equivalence Γ) ((g + r) * (g + r + 1) / 2)

end theta_series_lie_algebra
