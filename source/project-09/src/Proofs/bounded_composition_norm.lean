module
public import Proofs.sigma_ideal_polynomial_vars

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial

abbrev bounded_composition_main_development (q N : ℕ) : Type := {μ : Fin q → Fin (N + 1) // ∑ i, (μ i : ℕ) = N}

def bounded_composition_main_development.to_finsupp {q N : ℕ} (μ : bounded_composition_main_development q N) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ.1 i : ℕ)

def mv_polynomial_coefficient_matrix {K : Type} [CommRing K] {q N : ℕ} (e : bounded_composition_main_development q N → MvPolynomial (Fin q) K) :
    Matrix (bounded_composition_main_development q N) (bounded_composition_main_development q N) K :=
  Matrix.of fun μ k => (e k).coeff μ.to_finsupp

def sum_natAbs_coeffs {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ∑ μ ∈ p.support, v (p.coeff μ)

def linf_norm_polynomial {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ⨆ μ : p.support, v (p.coeff μ)

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
