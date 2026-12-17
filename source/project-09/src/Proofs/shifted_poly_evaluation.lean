import Proofs.growth_tower_bounds
import Proofs.homogeneous_system_bounds

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module Height effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open Classical in
def log_deriv_pairing {F τ : Type} [Field F] {Λ : Set τ} (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (b : τ) (a : Fin s.N) : MvPolynomial (Fin q) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j) (s.σ (a, b))

def homogeneity_property_main_development : Prop :=
  ∀ (F τ : Type) [Field F] (Λ : Set τ) (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N), (log_deriv_pairing s z y b a).IsHomogeneous s.m

def linear_substitution_property : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (G : Matrix (Fin q) (Fin q) F) (c : Fin q → F)
    (b : τ), s.auxiliary_polynomial_properties ρ z → (∀ j, busemann_retraction_structure ρ z (y j)) →
    (∀ a, log_deriv_pairing s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (log_deriv_pairing s z y b a)) ∧
      ∀ p, cross_difference_polynomial z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (cross_difference_polynomial z y p)

def zero_equivalence_property : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), s.auxiliary_polynomial_properties ρ z → (∀ j, busemann_retraction_structure ρ z (y j)) →
    ∀ b b' a, C (z b') ^ (s.W + s.k) * log_deriv_pairing s z y b a = C (z b) ^ (s.W + s.k) * log_deriv_pairing s z y b' a

def injectivity_property : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ), s.auxiliary_polynomial_properties ρ z →
    (∀ j, busemann_retraction_structure ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b ≠ 0 →
    ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (log_deriv_pairing s z y b a) = 0) → t = 0

open Classical in
def gauss_norm_bounds : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (n : ℕ) (τ : Type) [Fintype τ] (Λ : Set τ) (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ)
    (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b b' : τ) (a : Fin s.N), Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n →
    (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → (∀ j l, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) →
    sum_natAbs_coeffs v (log_deriv_pairing s z y b' a) ≤
        (2 * n + 1) ^ (2 * n) * q ^ s.m * (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W ∧
      (IsNonarchimedean v → linf_norm_polynomial v (log_deriv_pairing s z y b' a) ≤
        (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W)

open Classical in
def resultant_cons_evaluation : Prop :=
  ∀ (F τ : Type) [Field F] [NumberField F] [Fintype τ] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F),
    logHeight z ≤ auxiliary_log_height_bound Λ z y

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
