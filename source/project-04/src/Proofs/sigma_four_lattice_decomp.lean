module
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

open diophantine_approximation_height_bounds Real Module Matrix Complex
open scoped Classical

def sigma_four_converges_to_p_sq : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 * ((z - ω) ^ 4)⁻¹) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def sigma_four_lattice_decomposition : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') →
      ∑' ω : Λ'.lattice, ((z - ω) ^ 4)⁻¹ =
        ∑ k ∈ Finset.range p, ∑' ω : Λ.lattice, ((z - k * t - ω) ^ 4)⁻¹

def p_sq_lattice_decomposition : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') → z ∉ Λ'.lattice →
      6 * Λ'.weierstrassP z ^ 2 - Λ'.g₂ / 2 =
        ∑ k ∈ Finset.range p, (6 * Λ.weierstrassP (z - k * t) ^ 2 - Λ.g₂ / 2)

def sigma_four_decomposition_chain : Prop := sigma_four_converges_to_p_sq → sigma_four_lattice_decomposition → p_sq_lattice_decomposition

def lattice_coset_fundamental : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) (w_measure ν₁ α β : ℤ), p.Prime → w_measure * β - ν₁ * α = 1 →
    ∃ Λ' : PeriodPair, Λ'.ω₁ = (w_measure * Λ.ω₁ + ν₁ * Λ.ω₂) / p ∧ Λ'.ω₂ = α * Λ.ω₁ + β * Λ.ω₂ ∧
      (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * Λ'.ω₁ ∈ Λ.lattice) ∧
      (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * Λ'.ω₁ ∈ Λ.lattice → k = k') ∧
      |(Λ'.ω₂ / Λ'.ω₁).im| * ‖(w_measure : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 = p * |(Λ.ω₂ / Λ.ω₁).im|

def linear_form_norm_bound : Prop :=
  ∀ (Λ : PeriodPair) (l : ℝ) (M : ℕ) (w_measure ν₁ : ℤ), good_basis_structure_valuation_transcendence_main Λ → 2 ≤ l → ‖Λ.ω₂ / Λ.ω₁‖ ≤ l →
    w_measure.natAbs ≤ M → ν₁.natAbs ≤ M → (w_measure ≠ 0 ∨ ν₁ ≠ 0) →
      1 ≤ ‖(w_measure : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ∧
      ‖(w_measure : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 ≤ 5 * l * M ^ 2 * |(Λ.ω₂ / Λ.ω₁).im|

def gauss_sum_invariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ℤ), (fun i => (ν i : ZMod p)) ≠ 0 →
    ∃ w_measure ν₁ α β : ℤ, w_measure * β - ν₁ * α = 1 ∧
      max w_measure.natAbs ν₁.natAbs ≤ max (ν 0).natAbs (ν 1).natAbs ∧ ![(w_measure : ZMod p), ν₁] ≠ 0 ∧
      eigenspace_of_vector ![(w_measure : ZMod p), ν₁] = eigenspace_of_vector (fun i => (ν i : ZMod p))

def zmod_lattice_expansion : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) [Fact p.Prime] (w_measure ν₁ α β : ℤ) (f : ℂ → ℂ),
    (∀ z, ∀ ω ∈ Λ.lattice, f (z + ω) = f z) →
      ∑ k ∈ Finset.range p, f ((α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((w_measure * Λ.ω₁ + ν₁ * Λ.ω₂) / p)) =
        ∑ t : ZMod p, f (sum_of_two_lattice_shifts Λ ![(α : ZMod 2), β] (t • ![(w_measure : ZMod p), ν₁]))

def algebraic_gamma_existence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2), ν ≠ 0 → j_invariant_galois_condition L j Λ (eigenspace_of_vector ν) →
      ∃ γ : L, ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) =
        ∑ t : ZMod p, (6 * Λ.weierstrassP (sum_of_two_lattice_shifts Λ h (t • ν)) ^ 2 - Λ.g₂ / 2)

def gamma_log_lower_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2) (γ : L), 3 ≤ p → good_basis_structure_valuation_transcendence_main Λ →
    j_invariant_galois_condition L j Λ (eigenspace_of_vector ν) →
    ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) =
      ∑ t : ZMod p, (6 * Λ.weierstrassP (sum_of_two_lattice_shifts Λ h (t • ν)) ^ 2 - Λ.g₂ / 2) → γ ≠ 0 →
      -(finrank ℚ L * Real.log (7 * p) + loc_scale (finrank ℚ L) (ht j) p / 5) ≤
        Real.log ‖((γ : hypothesis_bundle_discriminant_height_main) : ℂ)‖

def multivariable_polynomial_over_zmod : Prop := period_lower_bound_and_baker_type → gamma_log_lower_bound

def height_nonnegativity_sigma_four_decomposition : Prop := ∀ (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L), 0 ≤ ht j

def scaling_support_bound : Prop :=
  ∀ (p d : ℕ) (h : ℝ), p.Prime → 0 ≤ h → loc_scale d h p ^ 30 < p → 3 ≤ p ∧ 2 ≤ loc_scale d h p

def no_solution_contradiction : Prop :=
  ∀ (p d M : ℕ) (h G W W' I N Y : ℝ), 0 ≤ h → loc_scale d h p ^ 30 < p → M ^ 4 ≤ p → 0 < G → 0 < W →
    0 ≤ I → 1 ≤ N → Y * N = p * I → N ≤ 5 * loc_scale d h p * (M : ℝ) ^ 2 * I →
    -(d * Real.log (7 * p) + loc_scale d h p / 5) ≤ Real.log G → W⁻¹ ≤ Real.exp (loc_scale d h p / 100) →
    W ≤ p * W' → (1 ≤ Y → G ≤ 10 ^ 4 / W' ^ 4 * Real.exp (-π * Y)) → False

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
