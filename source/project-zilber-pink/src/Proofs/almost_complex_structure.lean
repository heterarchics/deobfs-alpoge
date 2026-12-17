import Mathlib

noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex

structure structure_alt_jac (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : structure_alt_jac n)

def ad (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def transpose_relation (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def special_mu_set : Set (Fin n → ℝ) :=
  {J | ad L ℝ J ^ 3 = - ad L ℝ J ∧ (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def affine_set : Set (Fin n → ℝ) := connectedComponentIn (special_mu_set L) J₀

def good_dim : ℕ := (ad L ℝ J₀).rank / 2

abbrev period_domain_seminorm_axiom_bundle := Fin n → Fin (good_dim L J₀) → ℂ

def matrix_factorization_of_submodule (J : Fin n → ℝ) (B : period_domain_seminorm_axiom_bundle L J₀) : Prop :=
  J ∈ affine_set L J₀ ∧ (ad L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = good_dim L J₀

def multiplicative_action_instance (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def preserves_structure (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * ad L ℤ x = ad L ℤ (γ.1 *ᵥ x) * γ.1) ∧ multiplicative_action_instance γ '' affine_set L J₀ = affine_set L J₀

def galois_scheme_definitions (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, preserves_structure L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, preserves_structure L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure modular_form_structure (k : ℕ) (f : period_domain_seminorm_axiom_bundle L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, matrix_factorization_of_submodule L J₀ J B}
  wt : ∀ J B, matrix_factorization_of_submodule L J₀ J B → ∀ g : Matrix (Fin (good_dim L J₀)) (Fin (good_dim L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, matrix_factorization_of_submodule L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, matrix_factorization_of_submodule L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * transpose_relation L ℂ * Matrix.of B).det‖ ^ k ≤ C

def ring_like_structure_on_relation (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (period_domain_seminorm_axiom_bundle L J₀ → ℂ), (∀ f ∈ T, ∃ k, modular_form_structure L J₀ Γ k f) ∧
    W = {J ∈ affine_set L J₀ | ∀ f ∈ T, ∀ B, matrix_factorization_of_submodule L J₀ J B → f B = 0}

def is_irreducible_component_irreducible_component_dimension_3 (W : Set (Fin n → ℝ)) : Prop :=
  ring_like_structure_on_relation L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, ring_like_structure_on_relation L J₀ Γ A → ring_like_structure_on_relation L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def irreducible_chain_indices (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ (c i) ∧ c i ⊆ W}

def dim (W : Set (Fin n → ℝ)) : ℕ := sSup (irreducible_chain_indices L J₀ Γ W)

def h_omega_set (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ affine_set L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def schneider_transcendence_height (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    (h_omega_set L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ h_omega_set L J₀ U, J = multiplicative_action_instance γ J'}

def codimension_irreducible_component_dimension_3 (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, schneider_transcendence_height L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def is_maximal_irreducible_in (V W : Set (Fin n → ℝ)) : Prop :=
  is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ W' → W ⊂ W' → W' ⊆ V → codimension_irreducible_component_dimension_3 L J₀ Γ W < codimension_irreducible_component_dimension_3 L J₀ Γ W'

def defect_condition (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, schneider_transcendence_height L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ W + dim L J₀ Γ S

def finite_cover_exists_irreducible_component_dimension_3 : Prop :=
  ∀ S V, schneider_transcendence_height L J₀ Γ S → is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, defect_condition L J₀ Γ S V Q) ∧ ∀ W, defect_condition L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def structural_properties : Prop :=
  (∀ J ∈ affine_set L J₀, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ {J' | ∃ γ ∈ Γ, J' = multiplicative_action_instance γ J}) ∧
  (∀ S, schneider_transcendence_height L J₀ Γ S → is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ S) ∧
  IsGreatest (irreducible_chain_indices L J₀ Γ (affine_set L J₀)) (good_dim L J₀) ∧
  ∀ W, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ W → ∃ S, IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ W ⊆ S} S

def main_subgroup_property : Prop :=
  ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ special_mu_set L → galois_scheme_definitions L J₀ Γ →
      structural_properties L J₀ Γ ∧ (∀ V, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → {W | is_maximal_irreducible_in L J₀ Γ V W}.Finite) ∧ finite_cover_exists_irreducible_component_dimension_3 L J₀ Γ

end almost_complex_lattice_automorphic
