module

public import Proofs.flat_metric_approximation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} [Fintype V]

def support_function_theta (θ : ℝ) (p : euclidean_plane) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def support_function_set (K : Set euclidean_plane) (θ : ℝ) : ℝ := sSup (support_function_theta θ '' K)

def mean_width (K : Set euclidean_plane) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, support_function_set K θ) / 2

def half_mean_width_upper (y : V → euclidean_plane) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, support_function_set (Set.range y) θ) / 2

def half_mean_width_lower (y : V → euclidean_plane) : ℝ := (∫ θ in Real.pi..2 * Real.pi, support_function_set (Set.range y) θ) / 2

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
