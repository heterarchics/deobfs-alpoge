module
public import Proofs.witt_vector_cartier

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial KaehlerDifferential

def perfect_field_bijectivity_conjecture_gaussian_theta_transformations_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ → Function.Bijective (artin_schreier_map_gaussian_theta_transformations p x)

def separable_extension_bijectivity_conjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Field L] [Algebra E L] [CharP E p]
    [Algebra.IsSeparable E L] (g : ℕ) (x : Fin g → E),
    Function.Bijective (artin_schreier_map_gaussian_theta_transformations p x) →
    Function.Bijective (artin_schreier_map_gaussian_theta_transformations p fun j => algebraMap E L (x j))

def perfect_field_bijectivity_conjecture_gaussian_theta_transformations_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), separable_transcendence_basis k x →
    Function.Bijective (artin_schreier_map_gaussian_theta_transformations p x)

def bijectivity_conjecture_package : Prop := perfect_field_bijectivity_conjecture_gaussian_theta_transformations_2 → separable_extension_bijectivity_conjecture → perfect_field_bijectivity_conjecture_gaussian_theta_transformations_3

def derivation_basis_over_generating_tuple : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def derivation_basis_preserved_under_separable_extension : Prop :=
  ∀ (k E L : Type) [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra.IsSeparable E L] (g : ℕ) (y : Fin g → E),
    LinearIndependent E (fun j => D k E (y j)) →
    Submodule.span E (Set.range fun j => D k E (y j)) = ⊤ →
    LinearIndependent L (fun j => D k L (algebraMap E L (y j))) ∧
      Submodule.span L (Set.range fun j => D k L (algebraMap E L (y j))) = ⊤

def derivation_basis_from : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    separable_transcendence_basis k x → LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def derivation_basis_conjecture_package_gaussian_theta_transformations_3 : Prop := derivation_basis_over_generating_tuple → derivation_basis_preserved_under_separable_extension → derivation_basis_from

def hasartine_derivation_additivity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (f g : K), (f + g) ^ (p - 1) • D k K (f + g) =
      f ^ (p - 1) • D k K f + g ^ (p - 1) • D k K g +
        D k K (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : K) * f ^ i * g ^ (p - i))

def hasse_deriv_criterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), separable_transcendence_basis k x →
    ∀ f : K, D k K f = 0 ↔ ∃ h : K, h ^ p = f

def hasse_deriv_criterion_implication : Prop := perfect_field_bijectivity_conjecture_gaussian_theta_transformations_3 → derivation_basis_from → hasse_deriv_criterion

def cartier_operator_existence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), separable_transcendence_basis k x →
    ∃ C : Ω[K⁄k] →+ Ω[K⁄k], cartier_operator_structure k K p C ∧
      ∀ (j : Fin g) (a : Fin g → ℕ), (∀ i, a i < p) → ∀ c : K,
        C ((c ^ p * ∏ i, x i ^ a i) • D k K (x j)) =
          if a = Pi.single j (p - 1) then c • D k K (x j) else 0

def cartier_from_derivations_implication : Prop :=
  perfect_field_bijectivity_conjecture_gaussian_theta_transformations_3 → derivation_basis_from → hasartine_derivation_additivity → cartier_operator_existence

def witt_poly_zero_level_identity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] (F : MvPolynomial σ (WittVector p k)),
    coeff_extract_witt_polynomial p k F 0 = rename_to_level_zero k (constant_coefficient_map_polynomial p k F)

def witt_pderiv_level_one_identity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    pderiv (j, 1) (coeff_extract_witt_polynomial p k F 1) = rename_to_level_zero k (pderiv j (constant_coefficient_map_polynomial p k F)) ^ p

def witt_derivative_recursion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    cartier_derivative_operator p k j (coeff_extract_witt_polynomial p k F 1) =
      -(coeff_extract_witt_polynomial p k F 0) ^ (p - 1) * pderiv (j, 0) (coeff_extract_witt_polynomial p k F 0)

def differential_module_exact_sequence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    kaehler_independence_condition p k ξ G →
    Function.Injective (to_relation_quotient p k ξ G) ∧
    LinearMap.range (to_relation_quotient p k ξ G) = LinearMap.ker (quotient_to_derivative_quotient p k ξ G) ∧
    Function.Surjective (quotient_to_derivative_quotient p k ξ G) ∧
    Module.finrank K (derivative_quotient_gaussian_theta_transformations p k ξ G) = Module.finrank K Ω[K⁄k] ∧
    ∃ φ : Ω[K⁄k] →+ derivative_quotient_gaussian_theta_transformations p k ξ G, Function.Injective φ ∧
      (∀ (f : K) (ω : Ω[K⁄k]), φ (f • ω) = f ^ p • φ ω) ∧
      Submodule.span K (Set.range φ) = ⊤ ∧
      ∀ F : MvPolynomial σ (WittVector p k),
        quotient_to_derivative_quotient p k ξ G (poly_class_in_quotient p k ξ G F) = φ (D k K (eval_poly_at_point_lift_preservation_main_theorems p k ξ F))

def witt_deriv_implies_exact_seq : Prop := witt_pderiv_level_one_identity → differential_module_exact_sequence

def linear_independence_lift_gaussian_theta_transformations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    kaehler_independence_condition p k ξ G → ∀ (g : ℕ) (F' : Fin g → MvPolynomial σ (WittVector p k)),
    LinearIndependent K (fun j => D k K (eval_poly_at_point_lift_preservation_main_theorems p k ξ (F' j))) →
    Submodule.span K (Set.range fun j => D k K (eval_poly_at_point_lift_preservation_main_theorems p k ξ (F' j))) = ⊤ →
    LinearIndependent K
        (Fin.cons (to_relation_quotient p k ξ G 1) (fun j => poly_class_in_quotient p k ξ G (F' j)) : Fin (g + 1) → _) ∧
      Submodule.span K (Set.range
        (Fin.cons (to_relation_quotient p k ξ G 1) (fun j => poly_class_in_quotient p k ξ G (F' j)) : Fin (g + 1) → _)) = ⊤ ∧
      ∀ (F : MvPolynomial σ (WittVector p k)) (c : Fin g → K),
        D k K (eval_poly_at_point_lift_preservation_main_theorems p k ξ F) = ∑ j, c j • D k K (eval_poly_at_point_lift_preservation_main_theorems p k ξ (F' j)) →
        poly_class_in_quotient p k ξ G F - ∑ j, c j ^ p • poly_class_in_quotient p k ξ G (F' j) ∈ LinearMap.range (to_relation_quotient p k ξ G)

def exact_seq_implies_lift : Prop := differential_module_exact_sequence → linear_independence_lift_gaussian_theta_transformations

def witt_frobenius_pullback : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)),
    kaehler_lift p k ξ (eval_and_derivs p k ξ F) =
      (-(eval_poly_at_point_lift_preservation_main_theorems p k ξ F ^ (p - 1) • D k K (eval_poly_at_point_lift_preservation_main_theorems p k ξ F)), 0)

def witt_frobenius_implication : Prop :=
  witt_poly_zero_level_identity → witt_pderiv_level_one_identity → witt_derivative_recursion → witt_frobenius_pullback

def cartier_on_witt_sums : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (C : Ω[K⁄k] →+ Ω[K⁄k]), cartier_operator_structure k K p C →
    ∀ (ξ : σ → K) (n : ℕ) (u : Fin n → K) (V : Fin n → MvPolynomial σ (WittVector p k)),
      (kaehler_lift p k ξ (∑ i, u i ^ p • eval_and_derivs p k ξ (V i))).2 = 0 ∧
      C (kaehler_lift p k ξ (∑ i, u i ^ p • eval_and_derivs p k ξ (V i))).1 =
        -∑ i, u i • D k K (eval_poly_at_point_lift_preservation_main_theorems p k ξ (V i))

def frobenius_implies_cartier_witt : Prop := witt_frobenius_pullback → cartier_on_witt_sums

def conjunction_of_nine_deriv_conditions : Prop :=
  hasse_deriv_criterion ∧ cartier_operator_existence ∧ witt_poly_zero_level_identity ∧ witt_pderiv_level_one_identity ∧
    witt_derivative_recursion ∧ differential_module_exact_sequence ∧ linear_independence_lift_gaussian_theta_transformations ∧ witt_frobenius_pullback ∧ cartier_on_witt_sums

end bounded_height_framework.gaussian_theta_transformations
