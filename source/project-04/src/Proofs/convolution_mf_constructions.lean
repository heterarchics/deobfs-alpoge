module

public import Proofs.modular_taylor_expansion
public import Proofs.weight_compatible_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def m_f_from_family (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → product_finite_type → ZMod (p ^ n)) : W.M.F :=
  box_finset_sum Finset.univ fun α => taylor_expand_map W n (E α)
def linear_map_preserves_reduction {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → product_finite_type → R) : product_finite_type → R := fun ω => ∑ α, a α * E α ω
def mod_p_truncated_combination {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n)) (E : σ → product_finite_type → ZMod (p ^ n)) : product_finite_type → ZMod p :=
  linear_map_preserves_reduction (fun α => zmod_digit_extraction p 0 (a α)) fun α => zmod_digit_extraction p i ∘ E α
def approximation_step_frobenius_approximation_convergence {n : ℕ} (q y : reduction_structure_residue_map_module_structure W n) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (one_point_linear_combination E₁ E₂ s) ⊞₂ y (one_point_swap_projection E₁ E₂ s)
def lifted_convolution_mf (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))) : W.M.F :=
  (constant_gamma_eta D η l j).up (j + 1) E₁ ⊞₂ (constant_gamma_eta D η l j).up (j + 1) E₂
def weighted_convolution_mf (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  map_fiber_function p C (fun v => D.convolution_identity_D (γ * (1 - interval_indicator_probabilistic_independence_bounds_2 η l)) (one_point_linear_combination (zmod_digit_extraction p 0 ∘ E₁) (zmod_digit_extraction p 0 ∘ E₂) v)) s ⊞₂
    map_fiber_function p C (fun v => D.convolution_identity_D (γ * interval_indicator_probabilistic_independence_bounds_2 η l) (one_point_linear_combination (zmod_digit_extraction p j ∘ E₁) (zmod_digit_extraction p j ∘ E₂) v)) s

end entropy_decomposition_determinant.probabilistic_independence_bounds
