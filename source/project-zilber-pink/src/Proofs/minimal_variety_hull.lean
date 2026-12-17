import Proofs.orbit_set_good_sets

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def dimension_decrease_covering : Prop :=
  ∀ V S, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ V ⊆ S} S → ∃ W, ring_like_structure_on_relation L J₀ Γ W ∧ ¬ V ⊆ W ∧
    ∀ T, schneider_transcendence_height L J₀ Γ T → T ⊆ S → dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def finite_exceptional_set_property : Prop :=
  ∀ V S, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ V ⊆ S} S →
    ∃ F : Set (Fin n → ℝ), F.Finite ∧ ∀ T, schneider_transcendence_height L J₀ Γ T → T ⊆ S → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
      ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, multiplicative_action_instance γ J ∈ F

def admissible_tree_pullback_submodule (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ rational_submodule_extension U

section
variable {m : ℕ} (L' : structure_alt_jac m)

def morphism_compatibility_almost_complex_lattice_automorphic (U : Submodule ℚ (Fin m → ℚ)) (φ : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L' ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)

def image_set_under_morphism (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ U φ, admissible_tree_pullback_submodule L' U P ∧ morphism_compatibility_almost_complex_lattice_automorphic L L' U φ ∧ J = φ.map (Rat.cast : ℚ → ℝ) *ᵥ P}

def algebraic_hull_set (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ G : Submodule ℚ ((Fin m → ℚ) × (Fin n → ℚ)),
    (∀ x ∈ G, ∀ y ∈ G, (ad L' ℚ x.1 *ᵥ y.1, ad L ℚ x.2 *ᵥ y.2) ∈ G) ∧
    (P, J) ∈ Submodule.span ℝ {z | ∃ x ∈ G, z = (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ))} ∧
    ∀ b, (0, b) ∈ G → (ad L ℝ J *ᵥ fun i => (b i : ℝ)) = 0}
end

def is_minimal_variety (A V : Set (Fin n → ℝ)) : Prop := ∀ W, ring_like_structure_on_relation L J₀ Γ W → A ∩ V ⊆ W → V ⊆ W

def minimal_hull_implication : Prop :=
  ∀ (m : ℕ) (L' : structure_alt_jac m), ∀ P ∈ special_mu_set L', ∀ V, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V →
    (is_minimal_variety L J₀ Γ (image_set_under_morphism L L' P) V → structured_set_def L J₀ Γ V) ∧ (is_minimal_variety L J₀ Γ (algebraic_hull_set L L' P) V → structured_set_def L J₀ Γ V)

def bounded_degree_cut (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (period_domain_seminorm_axiom_bundle L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, modular_form_structure L J₀ Γ k f) ∧
    V = {J ∈ affine_set L J₀ | ∀ f ∈ T, ∀ B, matrix_factorization_of_submodule L J₀ J B → f B = 0}

def uniform_bounded_degree : Prop :=
  (∀ V, ring_like_structure_on_relation L J₀ Γ V → ∃ δ, bounded_degree_cut L J₀ Γ δ V) ∧
    ∀ δ, ∃ C : ℕ, ∀ V, bounded_degree_cut L J₀ Γ δ V → {W | is_maximal_irreducible_in L J₀ Γ V W}.encard ≤ C ∧
      ∀ W, is_maximal_irreducible_in L J₀ Γ V W → ∃ Z, bounded_degree_cut L J₀ Γ C Z ∧ Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ Y ∧ Y ⊆ Z) W

structure separating_tuple where
  r : ℕ
  k : ℕ
  f : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ
  form : ∀ i, modular_form_structure L J₀ Γ k (f i)
  ne : ∀ J B, matrix_factorization_of_submodule L J₀ J B → ∃ i, f i B ≠ 0
  sep : ∀ J B J' B', matrix_factorization_of_submodule L J₀ J B → matrix_factorization_of_submodule L J₀ J' B' → (∀ i j, f i B * f j B' = f j B * f i B') →
    ∃ γ ∈ Γ, J' = multiplicative_action_instance γ J

variable {L J₀ Γ} in
def separating_tuple.filtered_ring_structure_witt_verschiebung_filtration (c : separating_tuple L J₀ Γ) (s : Finset ℂ) (d : ℕ) (J : Fin n → ℝ) : Prop :=
  J ∈ affine_set L J₀ ∧ ∃ E : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ,
    FiniteDimensional (Subfield.closure (s : Set ℂ)) E ∧ Module.finrank (Subfield.closure (s : Set ℂ)) E ≤ d ∧
      ∀ B, matrix_factorization_of_submodule L J₀ J B → ∀ i j, c.f i B / c.f j B ∈ E

def choice_admissibility (U : Submodule ℚ (Fin n → ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}

def separation_with_field_bound : Prop :=
  Nonempty (separating_tuple L J₀ Γ) ∧ ∀ c : separating_tuple L J₀ Γ, ∃ s, ∀ S, schneider_transcendence_height L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.filtered_ring_structure_witt_verschiebung_filtration s d J

def galois_automorphisms_alg_closure : Prop :=
  ∀ (c : separating_tuple L J₀ Γ) s, ∃ e : ℕ, ∀ d J, c.filtered_ring_structure_witt_verschiebung_filtration s d J → ∃ γ ∈ Γ, ∃ U, IsLeast {U | admissible_tree_pullback_submodule L U (multiplicative_action_instance γ J)} U ∧
    choice_admissibility U ((d + 1) ^ e) ∧ IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ J ∈ S} (orbit_set_def L J₀ Γ U (multiplicative_action_instance γ J))

def main_result_and_hypothesis_chain : Prop :=
  ∀ (c : separating_tuple L J₀ Γ) s, ∃ e : ℕ, ∀ d J U φ, IsLeast {U | admissible_tree_pullback_submodule L U J} U → morphism_compatibility_almost_complex_lattice_automorphic L L U φ → c.filtered_ring_structure_witt_verschiebung_filtration s d J →
    c.filtered_ring_structure_witt_verschiebung_filtration s d (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 1) ^ e ∧ ∀ a : Fin n → ℤ,
      (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def main_theorem_almost_complex_lattice_automorphic : Prop :=
  ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ special_mu_set L → galois_scheme_definitions L J₀ Γ →
    dimension_decrease_covering L J₀ Γ ∧ finite_exceptional_set_property L J₀ Γ ∧ minimal_hull_implication L J₀ Γ ∧ uniform_bounded_degree L J₀ Γ ∧ separation_with_field_bound L J₀ Γ ∧ galois_automorphisms_alg_closure L J₀ Γ ∧
      main_result_and_hypothesis_chain L J₀ Γ

end almost_complex_lattice_automorphic
