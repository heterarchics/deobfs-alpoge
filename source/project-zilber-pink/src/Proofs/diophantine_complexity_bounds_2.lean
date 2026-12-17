import Proofs.witt_frobenius_weighted
import Proofs.height_data_rules
import Proofs.abc_bounded_height_conjecture

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.adelic_transcendence_setup
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)

abbrev variable_type_a (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev theory_with_continuous_lub (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def four_point_cayley_matrix (r : ℕ) : Fin 3 → MvPolynomial (variable_type_a r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def constraint_vector (r : ℕ) (v : Fin 3) : MvPolynomial (variable_type_a r) ℤ :=
  four_point_cayley_matrix r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def valuation_subring_from_prime_ideal_valuation_galois_descent (r : ℕ) : ℕ → theory_with_continuous_lub r → MvPolynomial (variable_type_a r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => four_point_cayley_matrix r i.succ
  | _, _ => 1
def fin_to_finsupp_degree_vector (r m D κ : ℕ) : ℕ → theory_with_continuous_lub r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def weight_function_diophantine_complexity_bounds {r : ℕ} (D N κ : ℕ) (τ : variable_type_a r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def auxiliary_degree_bound_diophantine_complexity_bounds (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def constrained_submodule_diophantine_complexity_bounds (D N : ℕ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :=
  weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N ⊓ (⨅ i : Fin 2, weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), derivative_constraint_submodule p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def split_vars_polynomial : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1)) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : variable_type_a r => m + 1 :=
  ev K _ fun i => teichm_ller_lift p (fun _ : variable_type_a r => m + 1) K (.inl i)
def evaluation_homomorphism_diophantine_complexity_bounds : triplet_structure p (Fin 3) (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : variable_type_a r => m + 1) :=
  fun v => aeval (teichm_ller_lift p (fun _ : variable_type_a r => m + 1) K) (constraint_vector r v)
def sandwich_submodule (D N κ k : ℕ) (τ : variable_type_a r → ℝ) : ℕ → Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : variable_type_a r => m + 1) :=
  null p K (m + 1) k (evaluation_homomorphism_diophantine_complexity_bounds p K r m) τ (weight_function_diophantine_complexity_bounds D N κ τ)
    fun j f => conjugate_tau p _ _ (MvPolynomial.map (Int.castRingHom K) (valuation_subring_from_prime_ideal_valuation_galois_descent r j f)) ^ fin_to_finsupp_degree_vector r m D κ j f
end Prime

def certificate_definitions (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (positive_valuation_set p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ conjugate_tau p _ (positive_valuation_set p) h ∈ constrained_submodule_diophantine_complexity_bounds p (positive_valuation_set p) r m D N * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (positive_valuation_set p) 1 δ

def main_conjecture_statement_diophantine_complexity_bounds : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  witt_vector_weighted_frobenius.parameter_constraints_main_result_estimates 3 m D i N T → certificate_definitions r m D N (weighted_degree_support.bound_r_m_N 2 m N)

def algebra_map_valuation_compatibility_diophantine_complexity_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : variable_type_a r → ℝ) (γ : ℝ) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))), P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun i => τ (.inl i)) γ →
    split_vars_polynomial p K r m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, split_vars_polynomial p K r m (conjugate_tau p _ K f) = conjugate_tau p _ K (rename Sum.inl f)

def three_variable_algebra_map_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : variable_type_a r => m + 1,
    ψ (X (mu_applied_to_base m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1))), 0 ≤ γ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → ψ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1)), split_vars_polynomial p K r m P =
      ev K _ (triplet_structure.map (ψ : _ →+* _) (option_elim_fun p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (evaluation_homomorphism_diophantine_complexity_bounds p K r m v)) P

def evaluation_valuation_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))), 0 ≤ γ → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ →
    ev K _ (option_elim_fun p K m v e) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ →
    ev K _ (evaluation_homomorphism_diophantine_complexity_bounds p K r m) Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((r ^ 2 + 1) * γ)

def submodule_membership_condition_diophantine_complexity_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N → P ∈ derivative_constraint_submodule p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → split_vars_polynomial p K r m P ∈
    (Submodule.span K {conjugate_tau p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ evaluation_submodule_bounded_height_framework p K (m + 1) k (evaluation_homomorphism_diophantine_complexity_bounds p K r m)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k

def main_submodule_inclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : variable_type_a r → ℝ), 1 ≤ m →
  2 * D ≤ N → auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ constrained_submodule_diophantine_complexity_bounds p K r m D N,
    split_vars_polynomial p K r m P ∈ sandwich_submodule p K r m D N κ k τ 1

def specific_polynomial_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : variable_type_a r → ℝ), certificate_definitions r m D N κ →
  1 ≤ m → 2 * D ≤ N → auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  conjugate_tau p _ (positive_valuation_set p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ sandwich_submodule p (positive_valuation_set p) r m D N κ k τ 2

def smooth_factorization_bound : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def valuation_divisibility_condition_diophantine_complexity_bounds : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, height_bound_algebraic_independence k Q J (constraint_vector r v)) ∧ ∀ j f, height_bound_algebraic_independence k Q J (valuation_subring_from_prime_ideal_valuation_galois_descent r j f)

def transcendence_structure_bounded_growth_height_transcendence (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def main_construction_statement_diophantine_complexity_bounds : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → transcendence_structure_bounded_growth_height_transcendence j r m D N → auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : variable_type_a r → ℤ) (τ : variable_type_a r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ one_le_pow_2 (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (constraint_vector r v) = 0) ∧
    ∀ s < 2, (∀ f, fin_to_finsupp_degree_vector r m D κ s f ≤ k ∧ 0 < eval z (valuation_subring_from_prime_ideal_valuation_galois_descent r s f) ∧ one_le_pow_2 (eval z (valuation_subring_from_prime_ideal_valuation_galois_descent r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (valuation_subring_from_prime_ideal_valuation_galois_descent r s f)) (eval z (valuation_subring_from_prime_ideal_valuation_galois_descent r s f'))) ∧ 0 ≤ weight_function_diophantine_complexity_bounds D N κ τ s ∧
      weight_function_diophantine_complexity_bounds D N κ τ s + 1 / k ≤ ∑ f, fin_to_finsupp_degree_vector r m D κ s f * (one_le_pow_2 (eval z (valuation_subring_from_prime_ideal_valuation_galois_descent r s f)) / (4 * Real.log c))

def log_product_lower_bound_diophantine_complexity_bounds (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c))

def main_implication_statement_diophantine_complexity_bounds : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → transcendence_structure_bounded_growth_height_transcendence j r m D N → auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k →
  2 ≤ B → certificate_definitions r m D N κ → witt_vector_submodule_bounds (variable_type_a r) (Fin 3) (theory_with_continuous_lub r) (m + 1) 2 k B B → log_product_lower_bound_diophantine_complexity_bounds j B

def hermitian_matrix_identities : Prop := witt_vector_weighted_frobenius.substitution_coefficient_estimates → weighted_degree_support.resultant_weight_bound_2 → main_conjecture_statement_diophantine_complexity_bounds
def algebra_map_existence_to_valuation_bounds_implication : Prop := three_variable_algebra_map_existence → evaluation_valuation_bounds → submodule_membership_condition_diophantine_complexity_bounds
def valuation_set_filtration_properties : Prop := algebra_map_valuation_compatibility_diophantine_complexity_bounds → submodule_membership_condition_diophantine_complexity_bounds → main_submodule_inclusion
def valuation_compatibility_to_polynomial_membership_implication : Prop := algebra_map_valuation_compatibility_diophantine_complexity_bounds → main_submodule_inclusion → specific_polynomial_membership
def ideal_factorization_to_main_construction_implication : Prop := smooth_factorization_bound → main_construction_statement_diophantine_complexity_bounds
def valuation_divisibility_to_main_implication : Prop := valuation_divisibility_condition_diophantine_complexity_bounds → main_construction_statement_diophantine_complexity_bounds → specific_polynomial_membership → main_implication_statement_diophantine_complexity_bounds

end bounded_height_framework.adelic_transcendence_setup
