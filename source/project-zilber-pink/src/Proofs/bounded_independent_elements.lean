module
public import Proofs.norm_coverage_condition
public import Proofs.frobenius_ideal_structure
public import Proofs.galois_entropy_invariance

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.bounded_independent_elements_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem existence_small_house_elements (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ 2 ≤ Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v => p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := entropy_admissibility.galois_invariance_of_property w.entropy_admissible 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, h_coeff_bound_2, hneg⟩ := main_existence_theorem.existence_small_house_elements _ hb p
  obtain ⟨hnorm, hf1, hfd⟩ := absNorm_equals_prime_pow_degree p
  have hd : Module.finrank ℚ L = Fintype.card w.D := Module.finrank_eq_card_basis w.b
  have h_one_le_9 : (1 : ℝ) ≤ r_val := le_trans (by norm_num) K.h_lower_bound_17
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_divides_2 : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ r_val := K.valuation_nonneg_pow_valuation_int_part_algebraic_laws
  have h_card_bound_31 : (Fintype.card C : ℝ) ≤ r_val := by
    have e : (Fintype.card C : ℝ) = ((p.1.P : ℕ) : ℝ) ^ ramification_index_log L p.1.P p.1.ker_2 := by
      rw [hcard, hnorm]; push_cast; rfl
    rw [e]
    calc ((p.1.P : ℕ) : ℝ) ^ ramification_index_log L p.1.P p.1.ker_2 ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D :=
          pow_le_pow_right₀ hP1 (hd ▸ hfd)
      _ ≤ r_val := h_divides_2
  have h_t_upper_bound : r_val ≤ sc.T := by
    rw [K.T_eq]
    calc r_val = r_val ^ 1 := (pow_one _).symm
      _ ≤ r_val ^ 30 := pow_le_pow_right₀ h_one_le_9 (by norm_num)
  have finrank_pos_3 : 1 ≤ Fintype.card w.D := by
    rw [← hd]; exact Module.finrank_pos
  have h_subset_span : ((p.1.P : ℕ) : ℝ) ≤ r_val := by
    calc ((p.1.P : ℕ) : ℝ) = ((p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 finrank_pos_3
      _ ≤ r_val := h_divides_2
  have hc1 : 1 ≤ w.supported_by_K_only := hb.one_le
  have h_applied_10 : w.supported_by_K_only ^ 5 ≤ r_val :=
    le_trans (pow_le_pow_right₀ hc1 (by norm_num)) K.bound_le_S
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, ?_, h2, le_trans h_card_bound_31 h_t_upper_bound, injectivity_preserved_under_galois_action p K.frob hinj,
    ?_, ?_⟩
  · rw [hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  · intro v n hn h
    have nonunit_preservation : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    have boolean_component_weight : ul v = (n : 𝓞 L) := by
      rw [← nonunit_preservation] at h
      exact MulAction.injective σ h
    have := hneg v n boolean_component_weight
    omega
  · intro v
    have valuation_subring_integral : (0 : ℝ) ≤ r_val := le_trans zero_le_one h_one_le_9
    calc NumberField.house (ul v : L) ≤ w.supported_by_K_only ^ 5 * ((p.1.P : ℕ) : ℝ) := h_coeff_bound_2 v
      _ ≤ r_val * r_val := mul_le_mul h_applied_10 h_subset_span (by positivity) valuation_subring_integral
      _ = r_val ^ 2 := by ring
      _ ≤ r_val ^ (30 * 62) := pow_le_pow_right₀ h_one_le_9 (by norm_num)
      _ = sc.T ^ 62 := by rw [K.T_eq, pow_mul]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.bounded_independent_elements_existence
