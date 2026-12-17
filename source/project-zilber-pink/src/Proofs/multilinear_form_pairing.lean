module

public import Proofs.weighted_digit_lift

public import Proofs.equivariant_embedding_sum

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (one_point_swap_combo)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def multilinear_form_from_evaluations (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → saturation_set → ZMod (p ^ n)) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun α => weighted_sum_construction_probabilistic_independence_bounds W n (E α)

def linear_combination_of_evaluations {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → saturation_set → R) : saturation_set → R :=
  fun ω => ∑ α, a α * E α ω

def mod_p_linear_combination {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → saturation_set → ZMod (p ^ n)) : saturation_set → ZMod p :=
  linear_combination_of_evaluations (fun α => distribution_concentration_property p 0 (a α)) fun α => distribution_concentration_property p i ∘ E α

def scaled_ker_projection {n : ℕ} (q y : divisibility_structure W n) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (one_point_linear_combo E₁ E₂ s) ⊞₂ y (one_point_swap_combo E₁ E₂ s)

def lifted_quadratic_form_pairing (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))) : W.M.F :=
  (constant_gamma_eta D η l j).up (j + 1) E₁ ⊞₂ (constant_gamma_eta D η l j).up (j + 1) E₂

def weighted_convolution_mf (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  fibonacci_map_zmod_p p C (fun v => D.convolution_decomposition_under_partition (γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l)) (one_point_linear_combo (distribution_concentration_property p 0 ∘ E₁) (distribution_concentration_property p 0 ∘ E₂) v)) s ⊞₂
    fibonacci_map_zmod_p p C (fun v => D.convolution_decomposition_under_partition (γ * interval_indicator_probabilistic_independence_bounds_3 η l) (one_point_linear_combo (distribution_concentration_property p j ∘ E₁) (distribution_concentration_property p j ∘ E₂) v)) s

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
