module

public import Proofs.sieve_weight_construction
public import Proofs.sieve_bound_transfer
public import Proofs.translation_split_system
public import Proofs.truncation_sum_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shifted_weight_sieve_decomposition

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def shifted_weight_function_shifted_weight_sieve_decomposition {σ : Type} (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    Nat.Primes → (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ) (fun α j μ => a P (α, i.2) j μ - θ) i.1

omit [IsGalois ℚ L] in
theorem shifted_weight_preserves_condition {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n (shifted_weight_function_shifted_weight_sieve_decomposition a θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · obtain ⟨hst, -⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hst (α, τ)
    · refine ⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => ?_⟩
      funext μ
      simp [shifted_weight_function_shifted_weight_sieve_decomposition, hz i hi]
    · refine ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => ?_⟩
      funext μ
      simp [shifted_weight_function_shifted_weight_sieve_decomposition, hz i hi]
  · obtain ⟨-, hb⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ i μ
    · exact (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans (hb (α, τ) i μ)
    · exact (NNReal.coe_le_coe.mpr tsub_le_self).trans (hb (α, τ) i μ)
  · have e : Fintype.card ((σ ⊕ σ) × (L ≃ₐ[ℚ] L)) = 2 * Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]; ring
    rw [e]; push_cast; exact hσ

open Classical in
theorem main_construction_property_shifted_weight_sieve_decomposition {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} (hS : 1 ≤ S) (hω : w.tendsto_to_zero_transverse_tendsto ω) {n : ℕ} {σ : Type}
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
theorem shifted_construction_property {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q') (h_eq_q : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_det_norm_lower_bound : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {Z : product_finite_type → (α : σ) → vec_mod_q w.D (q α)} {X' : product_finite_type → (α : σ) → vec_mod_q w.D (q' α)} (h_subset_4 : uniform_random_variable (shifted_pair Z X')) :
    w.chain_and_tails_property ω S n (shifted_weight_function_shifted_weight_sieve_decomposition a θ) (scaled_pair_of_spectral_projections w fun γ o => matrix_split_data.sum_couple Z X' γ o) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h_cell_property : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ := by
    rintro (α | α) P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := h_det_norm_lower_bound α P hP
        _ = q' α * 1 := (mul_one _).symm
        _ ≤ q' α * S ^ 20 := mul_le_mul_of_nonneg_left s_pow_20_pos h0
        _ ≤ q α := h_eq_q α
    · exact h_det_norm_lower_bound α P hP
  have h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim q q') := fun γ => by
    cases γ with
    | inl α => exact hq α
    | inr α => exact hq' α
  have h_pow_bound_8 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ P hP => by
    have hf := (h_good_regime γ).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have h_find_spec := pow_pos hP0 n
    have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by
      calc ((P : ℕ) : ℝ) ^ n = ((P : ℕ) : ℝ) ^ n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := mul_le_mul_of_nonneg_left (by linarith) h_find_spec.le
        _ = 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by ring
    have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((Sum.elim q q' γ : ℕ) : ℝ) := by
      push_cast; exact h4.trans hf
    exact_mod_cast h5
  have hU : uniform_random_variable fun o γ => matrix_split_data.sum_couple Z X' γ o := matrix_split_data.sum_couple_preserves_independence h_subset_4
  convert main_construction_property_shifted_weight_sieve_decomposition (σ := σ ⊕ σ) (a := shifted_weight_function_shifted_weight_sieve_decomposition a θ) (q := Sum.elim q q')
    (X := fun γ o => matrix_split_data.sum_couple Z X' γ o) hS hreg.2.1 (shifted_weight_preserves_condition ha hσ θ) h_pow_bound_8 h_cell_property (by convert hU)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shifted_weight_sieve_decomposition
