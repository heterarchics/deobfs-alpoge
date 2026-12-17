module
public import Proofs.circulant_matrix_gauss_norm
public import Proofs.nondegenerate_form_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def iterate_eval_commutes : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : homogeneous_form_data F δ) (i : ℕ) (x : Fin 2 → F) (e : Fin 2),
    eval x (f.iterated_polynomial_substitution_resultant_iteration i e) = (f.lift^[i] x) e

def iterated_component_homogeneous : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : homogeneous_form_data F δ) (i : ℕ) (e : Fin 2), (f.iterated_polynomial_substitution_resultant_iteration i e).IsHomogeneous (δ ^ i)

def iterated_components_nonvanishing : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : homogeneous_form_data F δ) (i : ℕ) (x : Fin 2 → AlgebraicClosure F),
    (∀ e, aeval x (f.iterated_polynomial_substitution_resultant_iteration i e) = 0) → x = 0

def coprime_from_nonvanishing : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D D' : ℕ), U.IsHomogeneous D → V.IsHomogeneous D' →
    (∀ x : Fin 2 → AlgebraicClosure F, aeval x U = 0 → aeval x V = 0 → x = 0) → IsRelPrime U V

def sylvester_bound : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D m n : ℕ) (A : Fin n → MvPolynomial (Fin 2) F),
    U.IsHomogeneous D → V.IsHomogeneous D → IsRelPrime U V → m < D → (∀ a, (A a).IsHomogeneous m) →
      ∑ a, A a * U ^ (a : ℕ) * V ^ (n - 1 - a) = 0 → ∀ a, A a = 0

def jacobian_homogeneous : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : homogeneous_form_data F δ) (j : ℕ) (a : Fin j → Fin δ), 1 ≤ δ →
    (f.product_of_powered_iterated_polynomials j a).IsHomogeneous (δ ^ j - 1)

def homogeneity_implies_jacobian_homogeneity : Prop := iterated_component_homogeneous → jacobian_homogeneous

def jacobian_linear_independence : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : homogeneous_form_data F δ) (j : ℕ), 1 ≤ δ → LinearIndependent F (f.product_of_powered_iterated_polynomials j)

def main_independence_from_properties : Prop :=
  iterated_component_homogeneous → iterated_components_nonvanishing → coprime_from_nonvanishing → sylvester_bound → jacobian_homogeneous →
    jacobian_linear_independence

def homogeneous_vanishing_implies_zero_height_conjectures_and_cross_ratio : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (P : MvPolynomial (Fin 2) F) (x : Fin (n + 1) → Fin 2 → F),
    P.IsHomogeneous n → pairwise_independent x → (∀ b, eval (x b) P = 0) → P = 0

def vandermonde_determinant_nonzero_height_conjectures_and_cross_ratio : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (s : Fin k → MvPolynomial (Fin 2) F) (x : Fin k → Fin 2 → F), 1 ≤ k →
    (∀ a, (s a).IsHomogeneous (k - 1)) → LinearIndependent F s → pairwise_independent x →
      (Matrix.of fun a b => eval (x b) (s a)).det ≠ 0

def vanishing_implies_determinant : Prop := homogeneous_vanishing_implies_zero_height_conjectures_and_cross_ratio → vandermonde_determinant_nonzero_height_conjectures_and_cross_ratio

end bounded_height_framework.height_conjectures_and_cross_ratio
