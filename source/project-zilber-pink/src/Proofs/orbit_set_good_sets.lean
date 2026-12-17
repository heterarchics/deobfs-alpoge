import Proofs.almost_complex_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def rational_submodule_extension (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

def sub_equiv_mapped_inductive (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  J ∈ affine_set L J₀ ∧ (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ ∀ x ∈ U, (ad L ℝ J *ᵥ fun i => (x i : ℝ)) ∈ rational_submodule_extension U

def orbit_set_def (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ γ ∈ Γ, ∃ y' ∈ affine_set L J₀, y' - J ∈ rational_submodule_extension U ∧ y = multiplicative_action_instance γ y'}

def structured_set_def (S : Set (Fin n → ℝ)) : Prop := ∃ U J, sub_equiv_mapped_inductive L J₀ U J ∧ S = orbit_set_def L J₀ Γ U J

def codimension_defect_almost_complex_lattice_automorphic (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, structured_set_def L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def is_maximal_good_set (V W : Set (Fin n → ℝ)) : Prop :=
  is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ W' → W ⊂ W' → W' ⊆ V → codimension_defect_almost_complex_lattice_automorphic L J₀ Γ W < codimension_defect_almost_complex_lattice_automorphic L J₀ Γ W'

def good_sets_have_least_polar_cylinders : Prop :=
  (∀ U J, sub_equiv_mapped_inductive L J₀ U J → is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ (orbit_set_def L J₀ Γ U J) ∧ dim L J₀ Γ (orbit_set_def L J₀ Γ U J) =
    Module.finrank ℝ ↥(rational_submodule_extension U ⊓ LinearMap.range (ad L ℝ J).mulVecLin) / 2) ∧
  ∀ W, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ W → ∃ S, IsLeast {S | structured_set_def L J₀ Γ S ∧ W ⊆ S} S

def algebraic_dependence_over_ball {κ : Type} (a : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (a + 1) → κ, ∃ P : MvPolynomial (Fin (a + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval (fun i => f t (j i)) P = 0

def dimension_drop_under_nonconstant_map : Prop :=
  ∀ (y : ℂ → Fin n → ℝ) (B : ℂ → period_domain_seminorm_axiom_bundle L J₀), DifferentiableOn ℂ B (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0 : ℂ) 1, matrix_factorization_of_submodule L J₀ (y t) (B t)) → (∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0) →
    ∃ S, structured_set_def L J₀ Γ S ∧ y '' Metric.ball 0 1 ⊆ S ∧ ∀ V a, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → y '' Metric.ball 0 1 ⊆ V →
      algebraic_dependence_over_ball a (fun t (p : Fin n × Fin (good_dim L J₀)) => B t p.1 p.2) → dim L J₀ Γ S < a + dim L J₀ Γ V

def finite_cover_by_rational_submodules : Prop :=
  ∀ V, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → ∃ 𝒰 : Set (Submodule ℚ (Fin n → ℚ)), 𝒰.Finite ∧ ∀ W, is_maximal_good_set L J₀ Γ V W →
    ∃ U ∈ 𝒰, ∃ J, sub_equiv_mapped_inductive L J₀ U J ∧ IsLeast {S | structured_set_def L J₀ Γ S ∧ W ⊆ S} (orbit_set_def L J₀ Γ U J)

def main_property_bundle : Prop :=
  ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ special_mu_set L → galois_scheme_definitions L J₀ Γ →
    structural_properties L J₀ Γ ∧ good_sets_have_least_polar_cylinders L J₀ Γ ∧ dimension_drop_under_nonconstant_map L J₀ Γ ∧ finite_cover_by_rational_submodules L J₀ Γ

end almost_complex_lattice_automorphic
