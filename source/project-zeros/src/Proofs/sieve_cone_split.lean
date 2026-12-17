module

public import Proofs.sieve_weight_construction
public import Proofs.truncation_sum_preservation
public import Proofs.equivariant_lifting_mod_pn
public import Proofs.shifted_weight_sieve
public import Proofs.sieve_translation_invariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem uniform_distribution_property.split {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S n q') (h_eq_q : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_det_norm_lower_bound : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2) (h : uniform_distribution_property w ω S n a q B e) :
    uniform_distribution_property w ω S n (fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ)
        (fun α j μ => a P (α, i.2) j μ - θ) i.1) (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  have h_height_bound_6 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.tendsto_to_zero_transverse_tendsto ω := hreg.2.1
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    have h0 : (0 : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := Nat.cast_nonneg _
    linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_subset_4, h_depends_on_7, h_gamma_bound, hXI, hIX⟩ := matrix_split_data.existence_independent_local_processes (D := w.D) q q'
  have h_mem_z : uniform_random_variable Z := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_4).1
  have h_det_unit : uniform_random_variable X' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_4).2.1
  have hst' := shifted_weight_sieve_decomposition.shifted_weight_preserves_condition ha hσ θ
  refine shift_measure_transfer.sieve_main_bound_transfer hst' hω (X := fun γ o => matrix_split_data.sum_couple Z X' γ o) (matrix_split_data.sum_couple_preserves_independence h_subset_4) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_sum_eq_n, h_last_component_28⟩ :=
    h (fun α o => add_basis_repr_to_zmod (w.basis_poly_term 1) (Z o α) (lift_vec_to_O (w.basis_poly_term 1) (X' o α))) (matrix_split_data.basis_transfer_preserves_independence (w.basis_poly_term 1) h_subset_4)
  have h_intro_var_19 := matrix_split_data.entropy_and_log_card_bound h_mem_z hS0.le (fun α => (hq α).1) hcard
  have h_continuous_on_3 := matrix_split_data.entropy_and_log_card_bound h_det_unit hS0.le (fun α => (hq' α).1) hcard
  have h_prod_not_in_d : H (coordinate_projection_probabilistic_independence_bounds I) ≤ S ^ 2 := (entropy_deterministic_map h_mem_z.1 h_gamma_bound).trans h_intro_var_19.1
  have entropy_bound_sq : H (coordinate_projection_probabilistic_independence_bounds I') ≤ S ^ 2 := (entropy_deterministic_map h_det_unit.1 hIX).trans h_continuous_on_3.1
  obtain ⟨y, hy, h_ae_nonsingular⟩ := w.rat_construction_with_local_data hreg hy₀ hB h_mem_z.1 h_det_unit.1 h_intro_var_19.1 h_continuous_on_3.1 h_prod_not_in_d entropy_bound_sq hθ hTS.le
  have key := fun P (hP : P ∈ ω.S) =>
    shifted_weight_sieve_decomposition.sieve_decomposition_main hreg ha hσ hq hq' h_eq_q h_det_norm_lower_bound hθ hTS hd h_subset_4 h_depends_on_7 h_gamma_bound hXI hIX h_last_component_28 y hP
  choose! E hE nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat using key
  refine w.main_counting_simplified hreg
    (shifted_weight_sieve_decomposition.shifted_construction_property hreg ha hσ θ hq hq' h_eq_q h_det_norm_lower_bound h_subset_4) hy le_rfl E hE hf₀
    (by linarith) h_sum_eq_n ?_
  exact prime_weight_structure.weight_exception_sum_bound.mono ω h_ae_nonsingular le_rfl fun P hP hg => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat P hP hg


end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
