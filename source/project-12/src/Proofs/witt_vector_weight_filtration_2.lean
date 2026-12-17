import Proofs.diophantine_p_adic_properties
import Proofs.assignment_weight_existence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def real_weight_function_witt_vector_weight_filtration (n k : ℕ) (τ : ι → ℝ) : index_type_v1 ι φ s → ℝ
  | Sum.inl l => node_ceil_bound n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def t_pos (n : ℕ) (hn : 0 < n) : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) := ⟨(zero_label, 0), hn⟩

def nat_weight_function (n k : ℕ) (τ : ι → ℝ) : index_type_v1 ι φ s → ℕ
  | Sum.inl l => node_ceil_bound n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def indicator_nonneg_real (n k : ℕ) (τ : ι → ℝ) (a : grid_index_type (fun _ : index_type_v1 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) => nat_weight_function n k τ v.1.1 * p ^ v.1.2) a

def matrix_step_filtration_foundations (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (t_pos n hn) (N - indicator_nonneg_real p n k τ a)) (F.coeff a)

def specialized_shifted_monomial_map (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
  matrix_step_filtration_foundations p K n k hn τ (p ^ (n - 1) * E) F

def witt_vector_indeterminate (n : ℕ) : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(zero_label, j), h.2⟩ else 0

def witt_frobenius_correction_poly (n ceil_t_pow : ℕ) : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((ceil_t_pow + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n ^ i

def witt_algebra_map (n k : ℕ) (τ : ι → ℝ) : computable_with_exp_bound K (fun _ : ι => n) →ₐ[K] computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) * witt_frobenius_correction_poly p K n (node_ceil_bound n k τ l))

def degree_bound_with_growth (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(count_bound_formula n k : ℝ) * γ j⌉₊ + n * k

def aeval_witt_hom (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :=
  fun i => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)
def witt_power_of_mapped_poly (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n :=
  fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def combined_aeval_witt (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v2 κ φ s) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n) :=
  fun i => aeval (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (system_polynomials_witt_vector_weight_filtration n k τ ρ u i)
def witt_power_of_variable (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => n :=
  fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (conditional_index s j f))) ^ g j f
end

def main_approximation_property_witt_vector_weight_filtration : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (diophantine_condition : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ hilbert_nullstellensatz_core.submodule_intersection_condition p n k (aeval_witt_hom p n ρ) τ γ (witt_power_of_mapped_poly p n u g) i,
    witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration (s := s) n k τ) (degree_bound_with_growth n k γ i) ∧
    specialized_shifted_monomial_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_with_growth n k γ i) (witt_algebra_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) ∈
      null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (combined_aeval_witt (s := s) p n k τ ρ u) (weight_vector_witt_vector_weight_filtration (s := s) n k τ u) (shifted_ratio k γ) (witt_power_of_variable (s := s) p n g) (i + 1)

def contrapositive_vanishing : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)),
    witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration (s := s) n k τ) E →
  ∀ z' : index_type_v1 ι φ s → ℤ, congruence_modulus_condition q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z') (specialized_shifted_monomial_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ E (witt_algebra_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)) = 0 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P = 0

def main_theorem_implication_witt_vector_weight_filtration : Prop := main_approximation_property_witt_vector_weight_filtration → contrapositive_vanishing → p_adic_transfer_property_witt_vector_weight_filtration

end bounded_height_framework.E.diophantine_approximation_main_5
