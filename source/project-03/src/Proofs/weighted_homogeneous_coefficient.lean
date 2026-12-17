module
public import Proofs.witt_product_decomposition_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def weighted_homogeneous_coefficient_bound_diophantine_approximation_bounds_3_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ) (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) G).coeff j ∈
      weight_eq_submodule p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (w l : ℝ)) ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end bounded_height_framework.diophantine_approximation_bounds_2
