module
public import Proofs.theta_function_bidegree_pair
public import Proofs.kahler_wedge_period_integral
public import Proofs.generic_smoothness_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

def sum_elim_linear_map_gaussian_theta_transformations_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  Sum.elim (s • eval_tau_at_c M τ) (t • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)

open Classical in
def weighted_invariant_function (M : ℕ) (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) : ℂ :=
  if h : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      symmetric_positive_definite_complex_matrix p.1 ∧ x = sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2 then
    h.choose.2.2.1 ^ 2 * h.choose.2.2.2 ^ (g + 1) *
      (extended_jacobian_determinant M h.choose.1 h.choose.2.1 I / (2 * Real.pi * Complex.I) ^ g)
  else 0

def restricted_zero_locus_set (g M : ℕ) : Set (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :=
  {x | x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) ∧
    (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
      eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) ∧ ∃ c, x (Sum.inr c) ≠ 0}

def invariant_equality_conjecture : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), symmetric_positive_definite_complex_matrix τ₁ → symmetric_positive_definite_complex_matrix τ₂ →
      sum_elim_linear_map_gaussian_theta_transformations_3 M τ₁ z₁ s₁ t₁ = sum_elim_linear_map_gaussian_theta_transformations_3 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * extended_jacobian_determinant M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * extended_jacobian_determinant M τ₂ z₂ I

def invariant_continuity_conjecture : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ I : Option (Fin g) → derivation_rank_kernel_structure g M,
      ContinuousOn (weighted_invariant_function M I) (restricted_zero_locus_set g M)

def geometric_construction_conjecture : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
      (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
      ∃ (d : ℕ) (𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) d)
        (h : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ),
        𝒢.good_frame_structure_algebraic_number_theory_minkowski (vanishing_ideal_gaussian_theta_transformations_2 g M) h ∧
        (∀ x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M), eval x h ≠ 0 → x ∈ restricted_zero_locus_set g M) ∧
        eval (𝒢.coord_change_map (theta_function_gaussian_theta_transformations_2 M τ z₀)) 𝒢.field_sum_sq_bound ≠ 0

def rational_function_representation_conjecture : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) →
      ContinuousOn w {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0} →
      ∃ A B : MvPolynomial ι ℂ, B ∉ P ∧ ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 →
        eval x B * w x = eval x A

def denominator_clearing_conjecture_gaussian_theta_transformations : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ) (A B : MvPolynomial ι ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) → B ∉ P →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 → eval x B * w x = eval x A) →
      ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 →
        eval x B ≠ 0 → eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ^ k * w x = eval x A'

def locus_density_conjecture : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d) (B : MvPolynomial ι ℂ), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h → B ∉ P →
      zeroLocus ℂ P ⊆ closure {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 ∧ eval x B ≠ 0}

def ideal_primality_conjecture : Prop :=
  ∀ g M : ℕ, 0 < M → (vanishing_ideal_gaussian_theta_transformations_2 g M).IsPrime

def main_theorem_conditional_gaussian_theta_transformations : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → monic_polynomial_annihilation_property_gaussian_theta_transformations g M) →
    invariant_equality_conjecture → invariant_continuity_conjecture → geometric_construction_conjecture →
    rational_function_representation_conjecture → denominator_clearing_conjecture_gaussian_theta_transformations → ideal_primality_conjecture → nonvanishing_of_sigma_function_gaussian_theta_transformations_3 →
    extended_ideal_properties → locus_density_conjecture → nonvanishing_on_divisible_level → existence_of_bounded_degree_pair

end bounded_height_framework_2.gaussian_theta_transformations
