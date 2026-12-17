module
public import Proofs.algebraic_group_decomposition
public import Proofs.derivation_transcendence_basis_4
import Proofs.homogeneous_aeval_scaling_3

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace number_field_data_structure_derivations_and_power_series_independence
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r)

private theorem derivation_jacobian_formula {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.xi_nonzero, fun i => ⟨hρ i, ?_⟩⟩
  rw [← derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, hρ i, map_zero]

private theorem homogeneous_vanishing_jacobian {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (total_coeff_degree : ∀ i, (ρ i).IsHomogeneous (deg i)) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) :
    bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ Z.ξ Z.ξ := by
  refine ⟨Z.xi_nonzero, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (total_coeff_degree i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

theorem derivation_coefficient_expansion {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : gluing_data ρ) (morphism_evaluation_at_points : ∀ i, aeval Z.ξ (ρ i) = 0)
    (a : Fin ω.g) (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.submodule_2 ω a δ = ∑ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.derivation_jacobian_formula morphism_evaluation_at_points δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.cone_log_separation Z.K Z.ξ Z.ξ (Z.homogeneous_vanishing_jacobian hρ morphism_evaluation_at_points)).mpr ⟨1, by simp⟩ a b
  have hc : ∀ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) =
      aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M := by
    intro l
    rw [eq_div_iff (pow_ne_zero _ hb), mul_comm,
      ← (ω.homogeneous a b l).aeval_homogeneous_scaling_aeval_scaling]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  have key : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  simp_rw [hc]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end number_field_data_structure_derivations_and_power_series_independence

end valuation_height_bounds_3.derivations_and_power_series_independence
