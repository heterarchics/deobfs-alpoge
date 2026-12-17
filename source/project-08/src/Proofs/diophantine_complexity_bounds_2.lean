import Proofs.witt_frobenius_weighted
import Proofs.height_data_rules
import Proofs.abc_bounded_height_conjecture

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.adelic_transcendence_setup
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

abbrev variable_type_a (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev theory_with_continuous_lub (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def submodule_x (r : ℕ) : Fin 3 → MvPolynomial (variable_type_a r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def corrected_polynomials (r : ℕ) (v : Fin 3) : MvPolynomial (variable_type_a r) ℤ :=
  submodule_x r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def choose_witness (r : ℕ) : ℕ → theory_with_continuous_lub r → MvPolynomial (variable_type_a r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => submodule_x r i.succ
  | _, _ => 1
def fin_to_finsupp_polynomial_split_and_degree_bounds (r m D κ : ℕ) : ℕ → theory_with_continuous_lub r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def weight_function_diophantine_complexity_bounds {r : ℕ} (D N κ : ℕ) (τ : variable_type_a r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def auxiliary_degree_bound_diophantine_complexity_bounds (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def constrained_submodule_diophantine_complexity_bounds (D N : ℕ) : Submodule K (computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :=
  weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N ⊓ (⨅ i : Fin 2, weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), derivative_constraint_submodule p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def algebra_map_embedding : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) →ₐ[K] computable_with_exp_bound K fun _ : variable_type_a r => m + 1 :=
  ev K _ fun i => teichm_ller_lift p (fun _ : variable_type_a r => m + 1) K (.inl i)
def evaluation_homomorphism_diophantine_complexity_bounds : tree_truncation_data p (Fin 3) (computable_with_exp_bound K fun _ : variable_type_a r => m + 1) :=
  fun v => aeval (teichm_ller_lift p (fun _ : variable_type_a r => m + 1) K) (corrected_polynomials r v)
def sandwich_submodule (D N κ k : ℕ) (τ : variable_type_a r → ℝ) : ℕ → Submodule K (computable_with_exp_bound K fun _ : variable_type_a r => m + 1) :=
  null p K (m + 1) k (evaluation_homomorphism_diophantine_complexity_bounds p K r m) τ (weight_function_diophantine_complexity_bounds D N κ τ)
    fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom K) (choose_witness r j f)) ^ fin_to_finsupp_polynomial_split_and_degree_bounds r m D κ j f
end Prime

def certificate_definitions (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h ∈ constrained_submodule_diophantine_complexity_bounds p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m D N * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 δ

def main_conjecture_statement_diophantine_complexity_bounds : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  witt_vector_weighted_frobenius.parameter_constraints_main_result_estimates 3 m D i N T → certificate_definitions r m D N (weighted_degree_support.bound_r_m_N 2 m N)

def algebra_map_valuation_compatibility_diophantine_complexity_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : variable_type_a r → ℝ) (γ : ℝ) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))), P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun i => τ (.inl i)) γ →
    algebra_map_embedding p K r m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, algebra_map_embedding p K r m (map_stab p _ K f) = map_stab p _ K (rename Sum.inl f)

def three_variable_algebra_map_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] computable_with_exp_bound K fun _ : variable_type_a r => m + 1,
    ψ (X (canonical_index_one_zero m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))), 0 ≤ γ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ → ψ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : computable_with_exp_bound K (const_fin_fun 2 (m + 1)), algebra_map_embedding p K r m P =
      ev K _ (tree_truncation_data.map (ψ : _ →+* _) (sig_pair_from_fin3 p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (evaluation_homomorphism_diophantine_complexity_bounds p K r m v)) P

def evaluation_valuation_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))), 0 ≤ γ → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ →
    ev K _ (sig_pair_from_fin3 p K m v e) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : computable_with_exp_bound K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ →
    ev K _ (evaluation_homomorphism_diophantine_complexity_bounds p K r m) Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((r ^ 2 + 1) * γ)

def submodule_membership_condition_diophantine_complexity_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N → P ∈ derivative_constraint_submodule p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → algebra_map_embedding p K r m P ∈
    (Submodule.span K {map_stab p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ evaluation_submodule_bounded_height_framework p K (m + 1) k (evaluation_homomorphism_diophantine_complexity_bounds p K r m)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k

def main_submodule_inclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : variable_type_a r → ℝ), 1 ≤ m →
  2 * D ≤ N → auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ constrained_submodule_diophantine_complexity_bounds p K r m D N,
    algebra_map_embedding p K r m P ∈ sandwich_submodule p K r m D N κ k τ 1

def specific_polynomial_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : variable_type_a r → ℝ), certificate_definitions r m D N κ →
  1 ≤ m → 2 * D ≤ N → auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ sandwich_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m D N κ k τ 2

def smooth_factorization_bound : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def valuation_divisibility_condition_diophantine_complexity_bounds : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, height_bound_algebraic_independence k Q J (corrected_polynomials r v)) ∧ ∀ j f, height_bound_algebraic_independence k Q J (choose_witness r j f)

def exp_dominance_condition (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def main_construction_statement_diophantine_complexity_bounds : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → exp_dominance_condition j r m D N → auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : variable_type_a r → ℤ) (τ : variable_type_a r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ negation_vector (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (corrected_polynomials r v) = 0) ∧
    ∀ s < 2, (∀ f, fin_to_finsupp_polynomial_split_and_degree_bounds r m D κ s f ≤ k ∧ 0 < eval z (choose_witness r s f) ∧ negation_vector (eval z (choose_witness r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (choose_witness r s f)) (eval z (choose_witness r s f'))) ∧ 0 ≤ weight_function_diophantine_complexity_bounds D N κ τ s ∧
      weight_function_diophantine_complexity_bounds D N κ τ s + 1 / k ≤ ∑ f, fin_to_finsupp_polynomial_split_and_degree_bounds r m D κ s f * (negation_vector (eval z (choose_witness r s f)) / (4 * Real.log c))

def log_product_lower_bound_diophantine_complexity_bounds (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c))

def main_implication_statement_diophantine_complexity_bounds : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → exp_dominance_condition j r m D N → auxiliary_degree_bound_diophantine_complexity_bounds r N κ ≤ k →
  2 ≤ B → certificate_definitions r m D N κ → witt_vector_submodule_bounds (variable_type_a r) (Fin 3) (theory_with_continuous_lub r) (m + 1) 2 k B B → log_product_lower_bound_diophantine_complexity_bounds j B

def hermitian_matrix_identities : Prop := witt_vector_weighted_frobenius.substitution_coefficient_estimates → weighted_degree_support.resultant_weight_bound → main_conjecture_statement_diophantine_complexity_bounds
def algebra_map_existence_to_valuation_bounds_implication : Prop := three_variable_algebra_map_existence → evaluation_valuation_bounds → submodule_membership_condition_diophantine_complexity_bounds
def valuation_set_filtration_properties : Prop := algebra_map_valuation_compatibility_diophantine_complexity_bounds → submodule_membership_condition_diophantine_complexity_bounds → main_submodule_inclusion
def valuation_compatibility_to_polynomial_membership_implication : Prop := algebra_map_valuation_compatibility_diophantine_complexity_bounds → main_submodule_inclusion → specific_polynomial_membership
def ideal_factorization_to_main_construction_implication : Prop := smooth_factorization_bound → main_construction_statement_diophantine_complexity_bounds
def valuation_divisibility_to_main_implication : Prop := valuation_divisibility_condition_diophantine_complexity_bounds → main_construction_statement_diophantine_complexity_bounds → specific_polynomial_membership → main_implication_statement_diophantine_complexity_bounds

end bounded_height_framework.adelic_transcendence_setup
