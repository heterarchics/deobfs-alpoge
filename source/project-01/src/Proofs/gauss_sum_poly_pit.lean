module
public import Proofs.weighted_homogeneous_independence
public import Proofs.fourier_vanishing_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

def gauss_integral {g : ℕ} (M : ℕ) (f : (Fin g → ℂ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
    f (fun i => (M : ℂ) * x i) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i, (m i : ℂ) * x i)

def eval_multivariate_poly_on_matrix (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) : (Fin g → ℂ) → ℂ :=
  fun z => aeval (evaluation_map_gaussian_theta_transformations_2 M τ z) G

def gauss_sum_poly_eval (M l : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    (Fin g → Fin (l * M ^ 2)) → ℂ :=
  fun a => gauss_integral M (eval_multivariate_poly_on_matrix M τ G) fun i => ((a i : ℕ) : ℤ)

def weighted_homog_vanishing_prop : Prop :=
  ∀ (g M j l : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → 1 ≤ l →
    G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l) → symmetric_positive_definite_complex_matrix τ →
    gauss_sum_poly_eval M l τ G = 0 → eval_multivariate_poly_on_matrix M τ G = 0

def linear_independence_bound_prop : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ, 1 ≤ l →
    ∀ s : Finset (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} => gauss_sum_poly_eval M l τ.1 G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def pit_main_proposition : Prop :=
  weighted_homogeneous_independence_bound_gaussian_theta_transformations_3 → weighted_homog_vanishing_prop → linear_independence_bound_prop → weighted_homogeneous_linear_independence_bound

end bounded_height_framework_2.gaussian_theta_transformations
