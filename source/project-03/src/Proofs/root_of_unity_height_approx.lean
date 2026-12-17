module
public import Proofs.linear_recurrence_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def roots_of_unity_approximation_height_and_lattice_definitions_3 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), all_unit_modulus x → ∀ η : ℝ, 0 < η → ∀ M : ℕ,
    ∃ p : ℕ, M ≤ p ∧ 0 < p ∧ ∀ j, ‖x j ^ p - 1‖ < η

def real_valued_linear_combination : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ), Function.Injective z → (∀ m, (weighted_power_sum_height_and_lattice_definitions e z m).im = 0) →
    ∀ (R : ℝ) (m : ℕ), (restricted_weighted_power_sum e z R m).im = 0

def height_ratio_bound_height_and_lattice_definitions_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (a b : K) (h : ℕ), a ≠ 0 → b ≠ 0 →
    log_height_single_element a ≤ h → log_height_single_element b ≤ h → ‖σ a‖ < ‖σ b‖ →
    ‖σ a‖ ≤ (1 - 1 / (bound_d_h (Module.finrank ℚ K) h : ℝ)) * ‖σ b‖

def small_height_implies_root_of_unity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
    log_height_single_element x < 1 / (poly_bound_d (Module.finrank ℚ K) : ℝ) → ∃ m : ℕ, 0 < m ∧ x ^ m = 1

def height_product_formula_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : K), y ≠ 0 →
    2 * (Module.finrank ℚ K : ℝ) * log_height_single_element y =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)| + ∑ᶠ v : FinitePlace K, |Real.log (v y)|

def height_axioms_height_and_lattice_definitions_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      log_height_single_element (∑ i ∈ S, x i) ≤ ∑ i ∈ S, log_height_single_element (x i) + S.card * Real.log 2) ∧
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      log_height_single_element (∏ i ∈ S, x i) ≤ ∑ i ∈ S, log_height_single_element (x i)) ∧
    (∀ x : K, 0 ≤ log_height_single_element x) ∧
    (∀ z : ℤ, log_height_single_element (z : K) ≤ Real.log (|(z : ℝ)| + 1)) ∧
    (∀ (τ : K →+* K) (x : K), log_height_single_element (τ x) = log_height_single_element x) ∧
    ∀ (σ : K →+* ℂ) (x : K), ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * log_height_single_element x)

def multiplicative_group_structure : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℂ), all_unit_modulus ν → ∀ (r β : ℕ) (b : Fin r → Fin n → ℤ),
    (∀ i j, |b i j| ≤ β) →
    (∀ c : Fin n → ℤ, monomial_product_height_and_lattice_definitions ν c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)) →
    ∃ (s : ℕ) (B : Fin n → Fin s → ℤ) (y : Fin s → ℂ), s ≤ n ∧ all_unit_modulus y ∧
      (∀ j i, |B j i| ≤ factorial_power_bound_height_and_lattice_definitions_2 n β) ∧ (∀ j, ν j = monomial_product_height_and_lattice_definitions y (B j)) ∧
      ∀ x : Fin s → ℂ, all_unit_modulus x → ∀ c : Fin n → ℤ, monomial_product_height_and_lattice_definitions ν c = 1 →
        monomial_product_height_and_lattice_definitions (fun j => monomial_product_height_and_lattice_definitions x (B j)) c = 1

def simultaneous_power_approximation : Prop :=
  ∀ (n : ℕ) (ν z : Fin n → ℂ), all_unit_modulus ν → all_unit_modulus z →
    (∀ c : Fin n → ℤ, monomial_product_height_and_lattice_definitions ν c = 1 → monomial_product_height_and_lattice_definitions z c = 1) →
    ∀ k κ : ℕ, 0 < k → 0 < κ →
    (∀ c : Fin n → ℤ, (∀ j, |c j| ≤ coefficient_bound_n_k n k) → monomial_product_height_and_lattice_definitions ν c ≠ 1 →
      1 / (κ : ℝ) ≤ ‖monomial_product_height_and_lattice_definitions ν c - 1‖) →
    ∀ N₀ : ℕ, ∃ q : ℕ, N₀ ≤ q ∧ q < N₀ + exponential_bound_n_k_kappa n k κ ∧
      ∀ j, ‖ν j ^ q - z j‖ < 1 / (k : ℝ)

def optimization_root_of_unity_condition : Prop :=
  ∀ (s m : ℕ) (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ),
    (∀ x, all_unit_modulus x → (linear_combination_monomials_height_and_lattice_definitions c e x).im = 0) → ∀ (D : ℕ) (t : ℝ), 0 < t →
    ∃ x : Fin s → ℂ, all_unit_modulus x ∧
      (∀ y, all_unit_modulus y → (linear_combination_monomials_height_and_lattice_definitions c e x).re + t * symmetric_power_sum_real D x ≤
        (linear_combination_monomials_height_and_lattice_definitions c e y).re + t * symmetric_power_sum_real D y) ∧
      ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
        -(1 / (t * D)) * ∑ i, (e i j : ℂ) * c i * monomial_product_height_and_lattice_definitions x (e i)

def root_separation_bound_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (p : Polynomial K) (h : ℕ), p ≠ 0 →
    (∀ i, log_height_single_element (p.coeff i) ≤ h) → ∀ y : ℂ, y ≠ 0 → (p.map σ).eval y = 0 →
    1 / (((p.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h)) ≤ ‖y‖

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
