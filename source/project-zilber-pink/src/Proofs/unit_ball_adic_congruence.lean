import Proofs.adic_valuation_splitting_2
import Proofs.equivariant_scaling_property
import Proofs.p_adic_valuation_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix

def unit_ball_characterization {p : ℕ} (v : transcendental_witness p) : Prop := ∃ u : frobenius_lift_framework.rule_entry p, diophantine_valuation_approximation.has_relatively_compact_range u ∧ ∀ x, x ∈ v.V ↔ u.ν x ≤ 1
def main_congruence_condition_adic_valuation_splitting (S : zeta_measure_structure) : Prop := ∀ D c 𝔱, growth_param_conditions D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), s.L = H.L ∧ algebraic_group_decomposition.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ good_cover_properties (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : transcendental_witness p, (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ ∧
      (unit_ball_characterization v → ∃ 𝒜 Φ, main_structure_adic_valuation_splitting v (S.C D) s H 𝒜 Φ 𝒢 c δ ∧ unit_sum_preservation 𝒜 r (3 * m) c 𝔱))

end almost_complex_lattice_automorphic.matrix_degree_bounded
