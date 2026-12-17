import Proofs.bounded_integral_coefficients
import Proofs.finite_ideal_witness

noncomputable section

open MvPolynomial NumberField Module

namespace derivation_frame_existence

theorem implies_main_result_derivation_frame_existence_2 : degree_at_least_three_specialization_property → main_structure_unitary_approximation_setup := fun st n d r d3 => by
  obtain ⟨S, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := finite_witness_polynomial_ideals.exp_linear_map (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : bounded_multi_indices n d → F), finrank ℚ F = r → 0 < N →
    cover_structure N (degree_bounded_polynomial y) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 → bounded_coefficients_after_extension c N (degree_bounded_polynomial y)) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 r⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun K _ _ e N F theta_nonvanishing_bound hF g => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : bounded_multi_indices n d → K, degree_bounded_polynomial y = F := ⟨_, finite_witness_polynomial_ideals.eval_2 hF⟩
  obtain ⟨q, m, a, a'⟩ := main_theorem_chain_2_main_implication_chains K y
  obtain ⟨L, _, _, _, γ, l, z⟩ := hc q m K N y e theta_nonvanishing_bound g a a'
  have le := b ⟨q, m, rfl⟩
  have t : (1 : ℝ) ≤ N * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 theta_nonvanishing_bound) (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have w := mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg
  exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => ⟨(z α).1.imp fun _ h => ⟨h.1, h.2.1.trans w, h.2.2⟩, fun ι => ((z α).2 ι).trans w⟩⟩

end derivation_frame_existence
