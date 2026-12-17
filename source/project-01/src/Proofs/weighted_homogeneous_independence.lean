module
public import Proofs.jacobian_vanishing_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

def weight_homogeneous_pair (g M : ℕ) : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

def evaluation_map_gaussian_theta_transformations_2 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  Sum.elim (eval_tau_at_c M τ) fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def weighted_homogeneous_linear_independence_bound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ,
    ∀ s : Finset (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ) =>
          aeval (evaluation_map_gaussian_theta_transformations_2 M p.1.1 p.2) G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def implies_gaussian_theta_transformations_3 : Prop :=
  weighted_homogeneous_linear_independence_bound → ideal_generation_prop

end bounded_height_framework_2.gaussian_theta_transformations
