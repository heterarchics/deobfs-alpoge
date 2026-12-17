module
public import Proofs.field_sieve_construction
public import Proofs.covering_contraction_bounds
public import Proofs.projection_module_properties
public import Proofs.cone_mollifier_construction
public import Proofs.pairwise_independence_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem main_construction_data_additive_combinatorics_sieve.sum_vanishes {ι : Type} (s : Finset ι) (u : ι → w.W.M.F)
    (h : ∀ i ∈ s, (u i).step_mean = 0) : (span_of_finset_pairwise s u).step_mean = 0 := by
  unfold span_of_finset_pairwise
  have h' : ∀ i ∈ s.toList, (u i).step_mean = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem main_construction_data_additive_combinatorics_sieve.sum_extension_by_zero_padding {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    span_of_finset_pairwise s (fun i => w.omega_is_good.span_membership_set P n (a (e i)) (E (e i))) =
      span_of_finset_pairwise Finset.univ fun α => w.omega_is_good.span_membership_set P n (a α) (E α) := by
  exact w.omega_is_good.sum_extension_by_zero_padding P n a ha E hE s e he ha0

theorem sc_ratio_lt_four_fifths (sc : sieve_parameter_context) (hc : w.supported_by_K_only ≤ sc.T) :
    (Fintype.card w.D : ℝ) *
        (sc.G + sc.G + w.supported_by_K_only * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.scale_bound
  have hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  set d : ℝ := (Fintype.card w.D : ℝ)
  set c := w.supported_by_K_only
  have hG : 100 ≤ G := hT.trans h_ideal_gen_prop
  have power_series_homogenized_eval : c ≤ G := hc.trans h_ideal_gen_prop
  have d_hyp : d ≤ G := hd.trans power_series_homogenized_eval
  have hc0 : 0 ≤ c := moller_character_formula.trans hd
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have group_power_bound : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have h_norm_nonzero : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have z_sub_x_ne_zero : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
  rw [z_sub_x_ne_zero]
  have hX2 : (G + e / 2) ^ 2 ≤ 4 * G ^ 2 := by nlinarith
  have hinner : G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 34 * G ^ 3 / e := by
    rw [show c * (G + e / 2) * (8 * (G + e / 2) / e) = 8 * c * (G + e / 2) ^ 2 / e by ring]
    have h1 : 8 * c * (G + e / 2) ^ 2 ≤ 32 * G ^ 3 := by
      have : 8 * c * (G + e / 2) ^ 2 ≤ 8 * G * (4 * G ^ 2) :=
        mul_le_mul (by linarith) hX2 (by positivity) (by positivity)
      nlinarith
    have h2 : (G + G) * e ≤ 2 * G ^ 3 := by nlinarith
    rw [le_div_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']
    linarith
  have hnum : d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) ≤ 68 * G ^ 5 / e := by
    have h_analytic_closure : 0 ≤ G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) := by positivity
    calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ G * (34 * G ^ 3 / e) * (2 * G) :=
          mul_le_mul (mul_le_mul d_hyp hinner h_analytic_closure (by linarith)) hS2 hS.le (by positivity)
      _ = 68 * G ^ 5 / e := by ring
  have hrhs : 68 * G ^ 5 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have h5 : 0 < G ^ 5 := by positivity
    have g_pow_bound : (100 : ℝ) ≤ G ^ 15 := by
      calc (100 : ℝ) ≤ G := hG
        _ ≤ G ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    have : 68 * G ^ 5 < 72 / 5 * G ^ 20 := by
      have : G ^ 20 = G ^ 5 * G ^ 15 := by ring
      rw [this]; nlinarith
    nlinarith
  calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e))
      = d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ hS]; linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
