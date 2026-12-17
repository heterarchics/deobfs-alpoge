import Proofs.variable_index_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def vertex_weight_fn (n k : ℕ) (τ : ι → ℝ) : variable_index_type_bounds_group ι φ s → ℝ
  | Sum.inl l => ceiling_weighted_value n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def constant_degree_instance (n : ℕ) (hn : 0 < n) : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) := ⟨(zero_marker, 0), hn⟩

def nat_eval_on_sum_type (n k : ℕ) (τ : ι → ℝ) : variable_index_type_bounds_group ι φ s → ℕ
  | Sum.inl l => ceiling_weighted_value n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def weighted_degree_on_finsupp (n k : ℕ) (τ : ι → ℝ) (a : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) =>
    nat_eval_on_sum_type n k τ v.1.1 * p ^ v.1.2) a

def shift_monomial_support (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (constant_degree_instance n hn) (N - weighted_degree_on_finsupp p n k τ a)) (F.coeff a)

def shift_monomial_support_scaled (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n) :=
  shift_monomial_support p K n k hn τ (p ^ (n - 1) * E) F

def witt_vector_x_generator (n : ℕ) : WittVector p (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(zero_marker, j), h.2⟩ else 0

def witt_vector_binomial_series (n m : ℕ) : WittVector p (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n ^ i

def alg_hom_evaluation_map (n k : ℕ) (τ : ι → ℝ) :
    computable_with_exp_bound K (fun _ : ι => n) →ₐ[K] computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l =>
    teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl l) *
      witt_vector_binomial_series p K n (ceiling_weighted_value n k τ l))

def degree_bound_function_bounds_group (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(scaling_factor_bounds_group n k : ℝ) * γ j⌉₊ + n * k

def aeval_witt_polynomial_map (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    witt_vector_family p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :=
  fun i => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)

def mapped_polynomial_power (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n :=
  fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def combined_aeval_map (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    witt_vector_family p (auxiliary_index_type_bounds_group κ φ s) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_index_type_bounds_group ι φ s => n) :=
  fun i => aeval (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (polynomial_relation_generator n k τ ρ u i)

def variable_power_map (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_index_type_bounds_group ι φ s => n :=
  fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (conditional_variable_embedding s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def weighted_degree_subgroup (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :=
  restrictSupport K {a | weighted_degree_on_finsupp p n k τ a ≤ N}

def exact_support_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :=
  restrictSupport K {a | weighted_degree_on_finsupp p n k τ a = N}

open Classical in
def alg_hom_option_elim (n : ℕ) (hn : 0 < n) :
    computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n) →ₐ[K] computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n) :=
  aeval fun v => if v = constant_degree_instance n hn then 1 else X v

def indicator_weight_function_bounds_group : variable_index_type_bounds_group ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def variable_power_prime (n : ℕ) (hn : 0 < n) : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n) :=
  X (constant_degree_instance n hn) ^ p ^ (n - 1)

def witt_indexed_family (n : ℕ) : witt_vector_family p (variable_index_type_bounds_group ι φ s) (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + witt_vector_x_generator p K n
  | l => teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K l

end

def teichmuller_scaling_factor (n k : ℕ) : ℕ := 3 * scaling_factor_bounds_group n k * k ^ 3

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
