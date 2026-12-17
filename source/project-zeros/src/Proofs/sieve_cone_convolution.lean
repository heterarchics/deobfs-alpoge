module

public import Proofs.sieve_weight_construction
public import Proofs.truncation_sum_preservation
public import Proofs.equivariant_lifting_mod_pn
public import Proofs.equidistribution_invariance
public import Proofs.sieve_cone_split

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_elim_left_sieve_cone_convolution_main_constructions {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (i : (σ ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun _ : σ => (0 : ℕ → ℝ → ℝ≥0)) i.1 := by
  have hS : (0 : ℝ) ≤ S := le_trans (by positivity) hσ
  refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, ?_, ha.2.2⟩
  · rcases i with ⟨α | α, g⟩
    · exact (ha.1 P hP).1 (α, g)
    · show decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0)
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  · rcases i with ⟨α | α, g⟩
    · exact (ha.1 P hP).2 (α, g) m μ
    · show (((0 : ℕ → ℝ → ℝ≥0) m μ : ℝ≥0) : ℝ) ≤ S
      simpa using hS
  · rw [Fintype.card_prod] at hσ
    rw [Fintype.card_prod, Fintype.card_sum]
    push_cast at hσ ⊢
    have e : ((Fintype.card σ : ℝ) + Fintype.card σ) * Fintype.card (L ≃ₐ[ℚ] L) =
        2 * ((Fintype.card σ : ℝ) * Fintype.card (L ≃ₐ[ℚ] L)) := by ring
    rw [e]; exact hσ

theorem sum_elim_right_sieve_cone_convolution_main_constructions {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (i : (σ ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun _ : σ => (0 : ℕ → ℝ → ℝ≥0)) (fun α => a P (α, i.2)) i.1 := by
  have hS : (0 : ℝ) ≤ S := le_trans (by positivity) hσ
  refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, ?_, ha.2.2⟩
  · rcases i with ⟨α | α, g⟩
    · show decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0)
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact (ha.1 P hP).1 (α, g)
  · rcases i with ⟨α | α, g⟩
    · show (((0 : ℕ → ℝ → ℝ≥0) m μ : ℝ≥0) : ℝ) ≤ S
      simpa using hS
    · exact (ha.1 P hP).2 (α, g) m μ
  · rw [Fintype.card_prod] at hσ
    rw [Fintype.card_prod, Fintype.card_sum]
    push_cast at hσ ⊢
    have e : ((Fintype.card σ : ℝ) + Fintype.card σ) * Fintype.card (L ≃ₐ[ℚ] L) =
        2 * ((Fintype.card σ : ℝ) * Fintype.card (L ≃ₐ[ℚ] L)) := by ring
    rw [e]; exact hσ

open Classical in
theorem uniform_distribution_property.convex_combination_toward_point {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q') (h_eq_q : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_det_norm_lower_bound : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : uniform_distribution_property w ω S n a q B e) :
    uniform_distribution_property w ω S n a q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_pow_le_pow_40 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
  have hG : S ^ 30 ≤ G := h_pow_le_pow_40.trans hreg.1.2.1
  have h_self_pow : 0 ≤ S ^ 30 := by positivity
  have h_inv_submult : 1 / S ≤ 1 := by rw [div_le_one (by linarith)]; exact hS1
  have homogeneous_submodule_as_span := uniform_distribution_property.split hreg ha hσ hq hq' h_eq_q h_det_norm_lower_bound (θ := 0) (by simp only [NNReal.coe_zero]; linarith)
    (by linarith) (by linarith) h
  simp only [min_zero, tsub_zero] at homogeneous_submodule_as_span
  have theta_series_eq := uniform_distribution_property.swap (a := fun _ _ => (0 : ℕ → ℝ → ℝ≥0)) (a' := a) (sum_elim_right_sieve_cone_convolution_main_constructions ha hσ) homogeneous_submodule_as_span
  have h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim q' q) := fun x => by
    cases x with
    | inl α => exact hq' α
    | inr α => exact hq α
  have h_card_pow_bound : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q' q γ := by
    rintro (α | α) P hP
    · exact h_det_norm_lower_bound α P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := h_det_norm_lower_bound α P hP
        _ ≤ q' α * S ^ 20 := le_mul_of_one_le_right h0 s_pow_20_pos
        _ ≤ q α := h_eq_q α
  have hd := uniform_distribution_property.drop hreg (a := a) (a' := fun _ _ => (0 : ℕ → ℝ → ℝ≥0)) (sum_elim_left_sieve_cone_convolution_main_constructions ha hσ) h_good_regime
    h_card_pow_bound (by linarith) (by linarith) theta_series_eq
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]
  exact hd

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
