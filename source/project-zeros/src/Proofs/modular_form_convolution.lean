module

public import Proofs.digit_weighted_lifts

public import Proofs.equivariant_embedding_sum

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def multilinear_form_from_evaluations (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → product_finite_type → ZMod (p ^ n)) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun α => weighted_sum_construction_probabilistic_independence_bounds W n (E α)

def integral_step_def {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → product_finite_type → R) : product_finite_type → R :=
  fun ω => ∑ α, a α * E α ω

def mod_p_linear_combination {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → product_finite_type → ZMod (p ^ n)) : product_finite_type → ZMod p :=
  integral_step_def (fun α => tensor_decomposition_constrained p 0 (a α)) fun α => tensor_decomposition_constrained p i ∘ E α

def approximation_step_frobenius_approximation_convergence {n : ℕ} (q y : modular_function_space W n) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (one_point_linear_combo E₁ E₂ s) ⊞₂ y (one_point_swap_combo E₁ E₂ s)

def lifted_quadratic_form_pairing (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))) : W.M.F :=
  (constant_gamma_eta D η l j).up (j + 1) E₁ ⊞₂ (constant_gamma_eta D η l j).up (j + 1) E₂

def weighted_convolution_mf (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  fibonacci_map_zmod_p p C (fun v => D.filter_set_def (γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l)) (one_point_linear_combo (tensor_decomposition_constrained p 0 ∘ E₁) (tensor_decomposition_constrained p 0 ∘ E₂) v)) s ⊞₂
    fibonacci_map_zmod_p p C (fun v => D.filter_set_def (γ * interval_indicator_probabilistic_independence_bounds_3 η l) (one_point_linear_combo (tensor_decomposition_constrained p j ∘ E₁) (tensor_decomposition_constrained p j ∘ E₂) v)) s

end entropy_decomposition_determinant.probabilistic_independence_bounds
