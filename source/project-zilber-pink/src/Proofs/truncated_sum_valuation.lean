module
public import Proofs.truncated_sequence_regularity
public import Proofs.truncation_preservation
public import Proofs.field_galois_approximation_transfer

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private lemma sum_of_three_preserves_condition {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b)
    (hc : decreasing_truncated_sequence_prop n c) : decreasing_truncated_sequence_prop n (a + b + c) := by
  obtain ⟨admissible_from_relation, ⟨data_structure_bundle, h_sq_eq⟩, derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities, complex_norm_bound⟩ := ha
  obtain ⟨graded_alg_hom_iterated, ⟨q_expansion_image_ball, h_extra_bound_2⟩, fourier_transform_sum_b_identity, map_to_V⟩ := hb
  obtain ⟨map_ofReal_formula, ⟨transfer_data_structure_weight_decomposition_proximity, hBc⟩, col_dot_symm, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨data_structure_bundle + q_expansion_image_ball + transfer_data_structure_weight_decomposition_proximity, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.add_apply]
    exact ((admissible_from_relation m).add (graded_alg_hom_iterated m)).add (map_ofReal_formula m)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (h_sq_eq m μ) (h_extra_bound_2 m μ)) (hBc m μ)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities m μ) (fourier_transform_sum_b_identity m μ)) (col_dot_symm m μ)
  · simp [complex_norm_bound m hm, map_to_V m hm, zc m hm]

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.sum_of_three_instances {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a₁ a₂ a₃ : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B₁ B₂ B₃ e₁ e₂ e₃ : ℝ}
    (h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S n q) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (hst : ∀ i ∈ [a₁, a₂, a₃], ∀ P ∈ ω.S, ∀ α, decreasing_truncated_sequence_prop n (i P α))
    (hle : ∀ P α m μ, ((a₁ + a₂ + a₃) P α m μ : ℝ) ≤ S)
    (hB : B₁ + B₂ + B₃ + 3 * S ^ 30 ≤ G) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (h_b3_exists : 0 ≤ B₃)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (h_e_def : e₃ ≤ 1)
    (he : e₁ + e₂ + e₃ + 3 / S ≤ 1)
    (h₁ : w.compatibility_condition_extension_data_boundedness ω S n a₁ β q B₁ e₁) (h₂ : w.compatibility_condition_extension_data_boundedness ω S n a₂ β q B₂ e₂) (h₃ : w.compatibility_condition_extension_data_boundedness ω S n a₃ β q B₃ e₃) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) β q
      (B₁ + B₂ + B₃ + S ^ 31) (e₁ + e₂ + e₃ + 4 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  by_cases kernel_nonzero : Nonempty σ
  · obtain ⟨α₀⟩ := kernel_nonzero
    have moller_column_decomposition : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr w.b.index_nonempty
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast moller_column_decomposition
    have nonvanishing_log_representation : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
      intro P hP
      obtain ⟨hlq, h_pow_bound_3⟩ := h_good_regime α₀
      have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (q α₀ : ℝ) := by
        have := NeZero.ne (q α₀)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have h_last_bound_4 : 0 ≤ Real.log (q α₀ : ℝ) := Real.log_nonneg integral_valued_implies_bounded_denominator
      have h_l_eq_q : Real.log (q α₀ : ℝ) ≤ S := by nlinarith
      have h_card_bound_6 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast ω.prime_lower_bound_2 P hP
      have hq_inv : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ 4 * S ^ 20 := by
        have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
        linarith
      have h_find_spec_3 : ((P : ℕ) : ℝ) ^ n ≤ (q α₀ : ℝ) := by
        have h2 := h_pow_bound_3 P hP
        have hp0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
        nlinarith
      calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
        _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log (by positivity) h_find_spec_3
        _ ≤ S := h_l_eq_q
    have hcard : (Fintype.card σ : ℝ) ≤ S := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      linarith
    have h_st_apply_2 := hst a₁ (by simp)
    have hst_applied := hst a₂ (by simp)
    have h_st_apply := hst a₃ (by simp)
    have hle' : ∀ P α m μ, (a₁ P α m μ : ℝ) + a₂ P α m μ + a₃ P α m μ ≤ S := by
      intro P α m μ
      simpa [Pi.add_apply] using hle P α m μ
    have hS₁ : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a₁ := ⟨fun P hP => ⟨h_st_apply_2 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₂ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, nonvanishing_log_representation⟩
    have hS₂ : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a₂ := ⟨fun P hP => ⟨hst_applied P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, nonvanishing_log_representation⟩
    have h_product_condition : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a₃ := ⟨fun P hP => ⟨h_st_apply P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₂ P α m μ); linarith⟩, hcard, nonvanishing_log_representation⟩
    have h_s_exists : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (a₁ + a₂ + a₃) :=
      ⟨fun P hP => ⟨fun α => sum_of_three_preserves_condition (h_st_apply_2 P hP α) (hst_applied P hP α) (h_st_apply P hP α), hle P⟩, hcard, nonvanishing_log_representation⟩
    have h_a_exists : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![a₁, a₂, a₃] i = a₁ + a₂ + a₃ := by
      simp [Fin.sum_univ_three]
    have card_eq_sum_dep : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![B₁, B₂, B₃] i = B₁ + B₂ + B₃ := by
      simp [Fin.sum_univ_three]
    have h_sum_expand : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![e₁, e₂, e₃] i = e₁ + e₂ + e₃ := by
      simp [Fin.sum_univ_three]
    have h_self_pow : (0 : ℝ) ≤ S ^ 30 := by positivity
    have hsum := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_sum_le_bounded_arithmetic_instances_3 (w := w) (β := β) hreg (Finset.univ : Finset (Fin 3)) (by simp; linarith)
      (a := ![a₁, a₂, a₃]) (fun i _ => by fin_cases i <;> simpa)
      (by rw [h_a_exists]; exact h_s_exists) h_good_regime (B := ![B₁, B₂, B₃]) (e := ![e₁, e₂, e₃])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by rw [card_eq_sum_dep]; linarith) (fun i _ => by fin_cases i <;> simpa)
      (fun i _ => by fin_cases i <;> simpa)
    rw [h_a_exists, card_eq_sum_dep, h_sum_expand] at hsum
    have hinv : 1 / S ≤ 3 / S := div_le_div_of_nonneg_right (by norm_num) hS0.le
    have third_component_7 := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.meet_ladder hreg h_s_exists hσ h_good_regime (fun α P hP => hq P hP α) (θ := 1) (by simp; linarith)
      (by linarith) (by linarith) hsum
    have h_sum_elim_eq : (fun P α i μ => min ((a₁ + a₂ + a₃) P α i μ) (1 : ℝ≥0)) =
        fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ) := by
      funext P α m μ
      simp [Pi.add_apply, min_comm]
    rw [h_sum_elim_eq] at third_component_7
    have h31 : 3 * S ^ 30 ≤ S ^ 31 := by
      rw [pow_succ]
      nlinarith
    have h4 : 1 / S + 2 / S ≤ 4 / S := by
      rw [show 1 / S + 2 / S = 3 / S by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS0.le
    intro X hX
    exact (third_component_7 X hX).mono (by linarith) (by linarith)
  · rw [not_nonempty_iff] at kernel_nonzero
    intro X hX
    have w_order_nonneg_from_v : ∀ {b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B e : ℝ},
        w.approximation_with_fixed_radius ω S n b (fun α o => inv_apply_2 (w.ext_galois_basis β) (X α o)) B e → 0 ≤ e := by
      intro b B e hb
      obtain ⟨y, f, -, rational_in_zmultiples_implies_zero, hfe, -⟩ := hb
      exact le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (rational_in_zmultiples_implies_zero P)) hfe
    have h2 := w_order_nonneg_from_v (h₂ X hX)
    have h3 := w_order_nonneg_from_v (h₃ X hX)
    have h_sum_elim_eq : (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) = a₁ := by
      funext P α
      exact isEmptyElim α
    rw [h_sum_elim_eq]
    have h31 : (0 : ℝ) ≤ S ^ 31 := by positivity
    have h4 : (0 : ℝ) ≤ 4 / S := by positivity
    exact (h₁ X hX).mono (by linarith) (by linarith)

end additive_combinatorics_sieve.Field.field_galois_approximation
