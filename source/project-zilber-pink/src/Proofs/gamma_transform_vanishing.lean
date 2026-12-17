import Mathlib
import Proofs.analytic_foundation_beta
import Proofs.analytic_germ_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I

open Metric
open scoped MatrixGroups

noncomputable section

def product_set_definition (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => bounded_coefficient_condition_bounded_growth_radical

def apply_gamma_to_path {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) : ℂ → Fin n → ℂ :=
  fun u => multiplicative_action_instance γ (P.β u)

def is_gamma_transform_of {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∃ (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n), Over P C ∧ α = apply_gamma_to_path γ P

def good_function_structure_probabilistic_independence_bounds {n : ℕ} (α0 : analytic_data_structure n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (product_set_definition n) →
    ((∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F (α u) = 0) ↔ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F (α0.β u) = 0)

def preserves_vanishing_under_gamma {n : ℕ} (α0 : analytic_data_structure n) (γ : Fin n → SL(2, ℤ)) : Prop :=
  ∀ α : ℂ → Fin n → ℂ, good_function_structure_probabilistic_independence_bounds α0 α → good_function_structure_probabilistic_independence_bounds α0 (fun u => multiplicative_action_instance γ (α u))

structure mirror_pair_structure (n : ℕ) where
  C : step_function_structure_matrix_step_filtration_foundations n
  α0 : analytic_data_structure n
  S0 : Finset (Fin n)
  over_field : Over α0 C
  s0_nonempty : S0.Nonempty
  s0_subset_cs : S0 ⊆ C.S

def vanishing_independent_of_transform_theta_vanishing_modular_invariance_2 : Prop :=
  ∀ (n : ℕ) (C : step_function_structure_matrix_step_filtration_foundations n) (α0 : analytic_data_structure n) (α α' : ℂ → Fin n → ℂ), is_gamma_transform_of C α → is_gamma_transform_of C α' →
    ¬ (α '' bounded_coefficient_condition_bounded_growth_radical ∩ α' '' bounded_coefficient_condition_bounded_growth_radical).Countable → (good_function_structure_probabilistic_independence_bounds α0 α ↔ good_function_structure_probabilistic_independence_bounds α0 α')

def fibers_countable_theta_vanishing_modular_invariance_2 : Prop :=
  ∀ (n : ℕ) (C : step_function_structure_matrix_step_filtration_foundations n) (α : ℂ → Fin n → ℂ), is_gamma_transform_of C α → C.S.Nonempty →
    ∀ z : Fin n → ℂ, {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ α u = z}.Countable

def countable_exception_set_theta_vanishing_modular_invariance_2 : Prop :=
  ∀ (n : ℕ) (C : step_function_structure_matrix_step_filtration_foundations n) (α0 : analytic_data_structure n) (α : ℂ → Fin n → ℂ), C.S.Nonempty → is_gamma_transform_of C α →
    good_function_structure_probabilistic_independence_bounds α0 α → ∀ (ι : Type) [Countable ι] (A : ι → ℂ → Fin n → ℂ), (∀ m, is_gamma_transform_of C (A m)) →
      ∀ (W : Set (Fin n → ℂ)) (O : Set ℂ) (pick : ℂ → ι), W.Countable → O ⊆ bounded_coefficient_condition_bounded_growth_radical →
        (∀ u ∈ O, α u ∉ W → ∃ v ∈ bounded_coefficient_condition_bounded_growth_radical, A (pick u) v = α u) →
          {u | u ∈ O ∧ (α u ∈ W ∨ ¬ good_function_structure_probabilistic_independence_bounds α0 (A (pick u)))}.Countable

def vanishing_implies_gamma_invariance_theta_vanishing_modular_invariance_2 : Prop :=
  ∀ (n : ℕ) (α0 : analytic_data_structure n) (γ : Fin n → SL(2, ℤ)) (α : ℂ → Fin n → ℂ),
    good_function_structure_probabilistic_independence_bounds α0 α → good_function_structure_probabilistic_independence_bounds α0 (fun u => multiplicative_action_instance γ (α u)) → preserves_vanishing_under_gamma α0 γ

def twist_by_modular_T_preserves_vanishing_theta_vanishing_modular_invariance_2 : Prop :=
  ∀ (n : ℕ) (α0 : analytic_data_structure n) (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n),
    good_function_structure_probabilistic_independence_bounds α0 (apply_gamma_to_path γ P) →
      good_function_structure_probabilistic_independence_bounds α0 (apply_gamma_to_path (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P)

def doubled_fin : Prop :=
  ∀ (n : ℕ) (X : mirror_pair_structure n) (i : Fin n), i ∈ X.C.S →
    bounded_coefficient_condition_bounded_growth_radical ⊆ closure (⋃ (α : ℂ → Fin n → ℂ) (_ : is_gamma_transform_of X.C α ∧ good_function_structure_probabilistic_independence_bounds X.α0 α), (fun u => α u i) '' bounded_coefficient_condition_bounded_growth_radical)

def commutator_x (p r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * r 1 - p 1 * r 0, 2 * (p 0 * r 2 - p 2 * r 0), p 1 * r 2 - p 2 * r 1]

def to_quadratic_polynomial (p : Fin 3 → ℚ) : Polynomial ℚ :=
  Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X + Polynomial.C (p 2) * Polynomial.X ^ 2

def to_mv_polynomial_single_var {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def shift_deriv {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => to_mv_polynomial_single_var (ξ k) k

def pointwise_cross_product_derivation_bracket_main_results {σ : Type} (ξ index_map_2 : σ → Fin 3 → ℚ) : σ → Fin 3 → ℚ := fun k => commutator_x (ξ k) (index_map_2 k)

def ideal_of_variety {n : ℕ} (α0 : analytic_data_structure n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def lie_algebra_subspace {n : ℕ} (α0 : analytic_data_structure n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ ideal_of_variety α0 S0, shift_deriv ξ Q ∈ ideal_of_variety α0 S0}

def e_is_idempotent (a c : ℚ) : Fin 3 → ℚ := ![a ^ 2, -2 * a * c, c ^ 2]

def scaled_quadratic_vector {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) (S0 : Finset (Fin n)) :
    S0 → Fin 3 → ℚ :=
  fun k => (P.e k : ℚ) • e_is_idempotent (γ k 0 0 : ℚ) (γ k 1 0 : ℚ)

def bracket_homomorphism_property : Prop :=
  ∀ (σ : Type) (ξ index_map_2 : σ → Fin 3 → ℚ), shift_deriv (pointwise_cross_product_derivation_bracket_main_results ξ index_map_2) = ⁅shift_deriv ξ, shift_deriv index_map_2⁆

def subalgebra_closure_property : Prop :=
  ∀ (n : ℕ) (α0 : analytic_data_structure n) (S0 : Finset (Fin n)),
    0 ∈ lie_algebra_subspace α0 S0 ∧ (∀ ξ ∈ lie_algebra_subspace α0 S0, ∀ index_map_2 ∈ lie_algebra_subspace α0 S0, ξ + index_map_2 ∈ lie_algebra_subspace α0 S0) ∧
      (∀ q : ℚ, ∀ ξ ∈ lie_algebra_subspace α0 S0, q • ξ ∈ lie_algebra_subspace α0 S0) ∧
        ∀ ξ ∈ lie_algebra_subspace α0 S0, ∀ index_map_2 ∈ lie_algebra_subspace α0 S0, pointwise_cross_product_derivation_bracket_main_results ξ index_map_2 ∈ lie_algebra_subspace α0 S0

def scaled_vector_in_subalgebra : Prop :=
  ∀ (n : ℕ) (X : mirror_pair_structure n) (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n), Over P X.C →
    good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ P) → scaled_quadratic_vector γ P X.S0 ∈ lie_algebra_subspace X.α0 X.S0

def coordinate_axis_decomposition : Prop :=
  ∀ (n : ℕ) (X : mirror_pair_structure n) (i : Fin n) (hi : i ∈ X.S0),
    (∃ (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n), Over P X.C ∧ good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ P) ∧
      ∃ e : ℚ, 0 < e ∧ scaled_quadratic_vector γ P X.S0 ⟨i, hi⟩ = ![e, 0, 0]) ∧
    (∃ (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n), Over P X.C ∧ good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path γ P) ∧
      ∃ e : ℚ, 0 < e ∧ scaled_quadratic_vector γ P X.S0 ⟨i, hi⟩ = ![0, 0, e])

def surjectivity_at_site {n : ℕ} (X : mirror_pair_structure n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨i, hi⟩ = p

def global_surjectivity : Prop := ∀ (n : ℕ) (X : mirror_pair_structure n), surjectivity_at_site X

def no_proper_invariant_submodule_theta_vanishing_modular_invariance : Prop :=
  ∀ J : Submodule ℚ (Fin 3 → ℚ), (∀ r : Fin 3 → ℚ, ∀ p ∈ J, commutator_x r p ∈ J) → J ≠ ⊥ → J = ⊤

def independence_from_surjectivity : Prop :=
  ∀ (n : ℕ) (X : mirror_pair_structure n), surjectivity_at_site X →
    (∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0) →
    Indep X.α0 X.S0

def linear_dependence_via_isomorphism : Prop :=
  ∀ (n : ℕ) (X : mirror_pair_structure n), surjectivity_at_site X →
    ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      (∀ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨i, hi⟩ = 0 → ξ ⟨k, hk⟩ = 0) →
        ∃ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r)) ∧
          ∀ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)

def bidiagonal_matrix (a c a' c' : ℚ) : Fin 3 → ℚ := ![a * a', -(a * c' + c * a'), c * c']

def linear_map_extension (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ m : Fin 3, p m * ((θ (Pi.single m 1) j : ℚ) : ℂ)

def quadratic_evaluation (p : Fin 3 → ℂ) (w : ℂ) : ℂ := p 0 + p 1 * w + p 2 * w ^ 2

def pairing_with_nu_definition (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ :=
  quadratic_evaluation (linear_map_extension θ ![z ^ 2, -2 * z, 1]) w

def discriminant_at_z (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)

def epsilon_lift (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ := pairing_with_nu_definition θ z w ^ 6 * discriminant_at_z z * discriminant_at_z w

def push (g : SL(2, ℤ)) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * (g 0 0 : ℚ) ^ 2 - p 1 * (g 0 0 : ℚ) * (g 0 1 : ℚ) + p 2 * (g 0 1 : ℚ) ^ 2,
    -2 * p 0 * (g 0 0 : ℚ) * (g 1 0 : ℚ) + p 1 * ((g 0 0 : ℚ) * (g 1 1 : ℚ) + (g 0 1 : ℚ) * (g 1 0 : ℚ))
      - 2 * p 2 * (g 0 1 : ℚ) * (g 1 1 : ℚ),
    p 0 * (g 1 0 : ℚ) ^ 2 - p 1 * (g 1 0 : ℚ) * (g 1 1 : ℚ) + p 2 * (g 1 1 : ℚ) ^ 2]

def theta_preserves_bilinear_form_determinant_condition : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • e_is_idempotent a c → θ ![0, 0, 1] = mu • e_is_idempotent a' c' →
        lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
          θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • bidiagonal_matrix a c a' c'

def theta_jacobian_formula : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • e_is_idempotent a c → θ ![0, 0, 1] = mu • e_is_idempotent a' c' →
        ∀ z w : ℂ, pairing_with_nu_definition θ z w =
          (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
            z * ((a : ℂ) - (c : ℂ) * w)) ^ 2

def push_is_monoid_homomorphism_on_quadratic_forms : Prop :=
  (∀ (g : SL(2, ℤ)) (p r : Fin 3 → ℚ), push g (commutator_x p r) = commutator_x (push g p) (push g r)) ∧
    (∀ (g h : SL(2, ℤ)) (p : Fin 3 → ℚ), push (g * h) p = push g (push h p)) ∧
      (∀ p : Fin 3 → ℚ, push 1 p = p) ∧
        ∀ (n : ℕ) (γ' γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) (S0 : Finset (Fin n)) (k : S0),
          push (γ' k) (scaled_quadratic_vector γ P S0 k) = scaled_quadratic_vector (γ' * γ) P S0 k

def theta_preserves_push_action_on_sieve_indices : Prop :=
  ∀ (n : ℕ) (X : mirror_pair_structure n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r)) →
      (∀ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ γ : Fin n → SL(2, ℤ), preserves_vanishing_under_gamma X.α0 γ →
          ∀ p : Fin 3 → ℚ, θ (push (γ i) p) = push (γ k) (θ p)

def theta_invariance_under_push : Prop :=
  ∀ (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ)),
    (∀ p, θ (push g p) = push h (θ p)) →
      ∀ z ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ w ∈ bounded_coefficient_condition_bounded_growth_radical, epsilon_lift θ (gamma_order_equiv g z) (gamma_order_equiv h w) = epsilon_lift θ z w

def theta_vanishing_on_family_theta_vanishing_modular_invariance_3 : Prop :=
  ∀ (n : ℕ) (X : mirror_pair_structure n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r)) →
      (∀ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, epsilon_lift θ (X.α0.β u i) (X.α0.β u k) = 0

def good_uniformization_hypotheses : Prop :=
  ∀ (n : ℕ) (C : step_function_structure_matrix_step_filtration_foundations n) (α0 : analytic_data_structure n) (S0 : Finset (Fin n)), Over α0 C → S0.Nonempty →
    S0 ⊆ C.S →
      Indep α0 S0 ∨ ∃ i ∈ S0, ∃ k ∈ S0, i ≠ k ∧
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, mobius_fixed_point g (α0.β u k) (α0.β u i)

def independence_or_degeneracy_alias : Prop := good_uniformization_hypotheses

def full_hypothesis_conjunction_theta_vanishing_modular_invariance : Prop :=
  (vanishing_independent_of_transform_theta_vanishing_modular_invariance_2 ∧ fibers_countable_theta_vanishing_modular_invariance_2 ∧ countable_exception_set_theta_vanishing_modular_invariance_2 ∧ vanishing_implies_gamma_invariance_theta_vanishing_modular_invariance_2 ∧ twist_by_modular_T_preserves_vanishing_theta_vanishing_modular_invariance_2) ∧ doubled_fin ∧ (bracket_homomorphism_property ∧ subalgebra_closure_property ∧ scaled_vector_in_subalgebra ∧ coordinate_axis_decomposition ∧ global_surjectivity) ∧ (no_proper_invariant_submodule_theta_vanishing_modular_invariance ∧ independence_from_surjectivity ∧ linear_dependence_via_isomorphism) ∧
    (theta_preserves_bilinear_form_determinant_condition ∧ theta_jacobian_formula ∧ push_is_monoid_homomorphism_on_quadratic_forms ∧ theta_preserves_push_action_on_sieve_indices ∧ theta_invariance_under_push) ∧ theta_vanishing_on_family_theta_vanishing_modular_invariance_3 ∧ independence_or_degeneracy_alias

def main_theorem_implication_theta_vanishing_modular_invariance : Prop := abc_analytic_foundation.P.galois_sum_bound → abc_analytic_foundation.P.strip_domain_existence → abc_analytic_foundation.P.least_value_vanishing → abc_analytic_foundation.P.almost_finite_zeros → full_hypothesis_conjunction_theta_vanishing_modular_invariance

theorem sl2z_action_compat_coe (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    gamma_order_equiv g (τ : ℂ) = ((g • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [gamma_order_equiv]

theorem beta_satisfies {n : ℕ} (α0 : analytic_data_structure n) : good_function_structure_probabilistic_independence_bounds α0 α0.β := fun _ _ => Iff.rfl

theorem beta_projection_identity {n : ℕ} (P : analytic_data_structure n) : apply_gamma_to_path 1 P = P.β := by
  funext u k
  simp [apply_gamma_to_path, multiplicative_action_instance, gamma_order_equiv]

theorem over_implies_beta_in_set {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (P : analytic_data_structure n) (h : Over P C) : is_gamma_transform_of C P.β :=
  ⟨1, P, h, (beta_projection_identity P).symm⟩

theorem cross_product_e1_e3_theta_vanishing_modular_invariance : commutator_x ![1, 0, 0] ![0, 0, 1] = ![0, 2, 0] := by
  ext j; fin_cases j <;> simp [commutator_x]

theorem cross_product_e1_2e2 : commutator_x ![1, 0, 0] ![0, 2, 0] = ![2, 0, 0] := by
  ext j; fin_cases j <;> simp [commutator_x]

theorem cross_product_derivative_rule (p r : Fin 3 → ℚ) :
    to_quadratic_polynomial (commutator_x p r) = to_quadratic_polynomial p * Polynomial.derivative (to_quadratic_polynomial r) -
      Polynomial.derivative (to_quadratic_polynomial p) * to_quadratic_polynomial r := by
  simp only [to_quadratic_polynomial, commutator_x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, map_sub, map_mul, zero_mul, zero_add,
    mul_one, Nat.cast_ofNat, map_ofNat]
  ring

theorem cross_product_linearity_and_basis :
    (∀ p r, (LinearEquiv.refl ℚ (Fin 3 → ℚ)) (commutator_x p r) =
      commutator_x ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) p) ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) r)) ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![1, 0, 0] = (1 : ℚ) • e_is_idempotent 1 0 ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![0, 0, 1] = (1 : ℚ) • e_is_idempotent 0 (-1) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp [e_is_idempotent])

def trivial_cover_one : step_function_structure_matrix_step_filtration_foundations 1 where
  G := ∅
  S := Finset.univ
  c := fun _ => 0
  matrix_step_poly := fun _ _ => Polynomial.X - Polynomial.C Polynomial.X
  const := fun k hk => absurd (Finset.mem_univ k) hk
  matrix_entry_nonzero := fun _ _ _ _ => Polynomial.X_sub_C_ne_zero (Polynomial.X : Polynomial ℂ)
  eval_poly_system_zero := by
    intro i _ k _ x _
    have hik : i = k := Subsingleton.elim i k
    subst hik
    simp [Polynomial.evalEval]
  fibre := by
    intro i _ a
    apply Set.Subsingleton.finite
    intro x hx y hy
    funext j
    have hj : j = i := Subsingleton.elim j i
    subst hj
    rw [hx.2, hy.2]

def trivial_point_one : analytic_data_structure 1 where
  e := fun _ => 1
  φ := fun _ _ => Complex.I
  B := 1
  y0_in_domain_X := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  residual_pos := one_pos
  h_residual_bound_2 := fun _ _ _ => by simp

theorem trivial_point_over_trivial_cover : Over trivial_point_one trivial_cover_one := by
  refine ⟨fun u _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk, fun k _ => ?_⟩
  · intro F hF
    exact absurd hF (Finset.notMem_empty F)
  · rintro ⟨z, hz⟩
    have h1 := hz Complex.I (by simp [bounded_coefficient_condition_bounded_growth_radical])
    have h2 := hz (2 * Complex.I) (by simp [bounded_coefficient_condition_bounded_growth_radical])
    simp only [analytic_data_structure.β, trivial_point_one, Nat.cast_one, one_mul] at h1 h2
    apply Complex.I_ne_zero
    linear_combination h2 - h1

def witness_one : mirror_pair_structure 1 where
  C := trivial_cover_one
  α0 := trivial_point_one
  S0 := Finset.univ
  over_field := trivial_point_over_trivial_cover
  s0_nonempty := Finset.univ_nonempty
  s0_subset_cs := fun x _ => Finset.mem_univ x

theorem one_nonempty_x : Nonempty (mirror_pair_structure 1) := ⟨witness_one⟩

end

end abc_analytic_foundation.I
