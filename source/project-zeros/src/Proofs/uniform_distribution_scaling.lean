module

public import Proofs.sieve_weight_construction
public import Proofs.field_sieve_approximation_5
public import Proofs.truncated_sequence_regularity
public import Proofs.galois_valuation_combining

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.uniform_distribution_predicate

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem construction_uniform_distribution_predicate {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} (hS : 1 ≤ S) (hω : w.tendsto_to_zero_transverse_tendsto ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (h_pow_bound_8 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (h_det_norm_lower_bound : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, product_finite_type → vec_mod_q w.D (q α)} (hX : uniform_random_variable fun o α => X α o) :
    w.chain_and_tails_property ω S n a (scaled_pair_of_spectral_projections w X) := by
  obtain ⟨hA, hcard, nonvanishing_log_representation⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (scaled_pair_of_spectral_projections w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • lift_vec_to_O (w.basis_poly_term 1) (X α.1 o) = α.2 • lift_vec_to_O (w.basis_poly_term 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, nonvanishing_log_representation P hP, ?_⟩⟩
  have hSp : P ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with q_zero_eq
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (h_pow_bound_8 α P hP) (Nat.ceil_le.2 (h_det_norm_lower_bound α P hP))
  obtain ⟨E, hE⟩ := w.existence_of_modular_bound hSp n Q hPQ hQ X hX
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_card_bound_10 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have h_sum_bound_3 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ delta_i S := by
    rw [div_le_iff₀ h_log_height_nonneg_2, additive_combinatorics_sieve.delta_i, inv_pow]
    have s_pow_20_pos : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_card_bound_10 (inv_nonneg.2 s_pow_20_pos.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans h_sum_bound_3

open Classical in
theorem scaling_uniform_distribution_predicate {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q)
    (h_det_norm_lower_bound : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : uniform_distribution_property w ω S n a q B e) :
    uniform_distribution_property w ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_pow_bound_8 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α := fun α P hP => by
    have h_good_regime := (hq α).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have h_find_spec := pow_pos hP0 n
    have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by push_cast; nlinarith
    exact_mod_cast this
  intro X hX
  exact main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.smul hreg (construction_uniform_distribution_predicate hS hreg.2.1 ha h_pow_bound_8 h_det_norm_lower_bound hX) hc (construction_uniform_distribution_predicate hS hreg.2.1 hca h_pow_bound_8 h_det_norm_lower_bound hX)
    hB he hce (h X hX)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.uniform_distribution_predicate
