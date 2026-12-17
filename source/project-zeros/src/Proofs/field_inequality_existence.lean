module
public import Proofs.encoding_sequence_bounds
import Proofs.tiling_cardinality_bounds
import Proofs.rat_integral_functional
import Proofs.sieve_constant_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_inequality_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA exponential_map_definition : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, product_finite_type → vec_mod_q w.D (q α)}
  {V : ∀ α, product_finite_type → Θ α} {Ps : Finset (place_type_measure_minkowski_constructions L)}

open Classical in
theorem bound_N_times_T_inv : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps, letI := U.lv.h_lv_instance; ∀ p (hp : p ∈ Ps),
      sc.T * √(2 * ((sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
          2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * norm_from_origin (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field))) +
          U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) ≤
        sc.T ^ (-10 : ℤ) := by
  intro c₂ cF hc₂
  obtain ⟨c₀, hc₀⟩ := instance_construction_for_bound (L := L) c₂ cF hc₂
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s H U p hp => ?_⟩
  letI := U.lv.h_lv_instance
  have hN2 := hc₀ c hc w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s H U
  have iterated_tower_bounds_2 : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  set T := sc.T with ht_def
  set N := norm_from_origin (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field)) with card_def_x
  set k : ℝ := (Fintype.card κ : ℝ) with k_def
  have h_sc_lower_bound : (100 : ℝ) ≤ T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < T := by linarith
  have hk : k ≤ T := H.card
  have transition_matrix_existence : 0 ≤ k := by positivity
  have hn : (sc.n : ℝ) ≤ T := sc.n_leq_T
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by positivity
  have hNe : N = norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) := (additive_combinatorics_sieve.Field.masking_structure.restriction_preserves_invariants (h := w.tomasking_structure) p _).2
  have valuation_bound_submodule_2 : 0 ≤ N := by rw [hNe]; exact dist_nonneg
  have hN : N ≤ T ^ 3 := by
    rw [hNe]
    have h0 : 0 ≤ norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) := dist_nonneg
    by_contra hlt
    push_neg at hlt
    have : (T ^ 3) ^ 2 < norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) ^ 2 := by
      have h3 : 0 ≤ T ^ 3 := by positivity
      nlinarith
    have reduction_coordinate_height_dichotomy : (T ^ 3) ^ 2 = T ^ 6 := by ring
    linarith
  set a : ℝ := T⁻¹ with ha_def
  have ha0 : 0 < a := inv_pos.mpr valuation_subring_integral
  have last_component_8 : T * a = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have imaginary_part_inequality : a ≤ 1 / 100 := by
    rw [ha_def, one_div]; exact inv_anti₀ (by norm_num) h_sc_lower_bound
  have h_submodule_base_ge_one : a ≤ 1 := by linarith
  have hz : ∀ m : ℕ, (T ^ 30) ^ (-(m : ℤ)) = a ^ (30 * m) := by
    intro m
    rw [zpow_neg, zpow_natCast, ← pow_mul, ha_def, inv_pow]
  have bilinear_vanishing_main_implication : U.sc₂.T ^ (-9 : ℤ) = a ^ 270 := by rw [iterated_tower_bounds_2]; exact hz 9
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : U.sc₂.T ^ (-10 : ℤ) = a ^ 300 := by rw [iterated_tower_bounds_2]; exact hz 10
  have bounded_rational_projection_from_linear_map : U.sc₂.T ^ (-4 : ℤ) = a ^ 120 := by rw [iterated_tower_bounds_2]; exact hz 4
  have h_pow_succ : (T ^ 30)⁻¹ = a ^ 30 := by rw [ha_def, inv_pow]
  have inverse_complexity_factor : T ^ (-10 : ℤ) = a ^ 10 := by
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ha_def, inv_pow]
  rw [bilinear_vanishing_main_implication, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, bounded_rational_projection_from_linear_map, h_pow_succ, inverse_complexity_factor]
  have hle : ∀ i j : ℕ, i ≤ j → a ^ j ≤ a ^ i := fun i j hij => pow_le_pow_of_le_one ha0.le h_submodule_base_ge_one hij
  have h1 : ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ 2 * a ^ 28 := by
    calc ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ (2 * T) * T * a ^ 30 := by
          gcongr
          linarith
      _ = 2 * (T * a) ^ 2 * a ^ 28 := by ring
      _ = 2 * a ^ 28 := by rw [last_component_8]; ring
  have h2 : 2 * k * (4 * a ^ 270) * N ≤ a ^ 28 := by
    calc 2 * k * (4 * a ^ 270) * N ≤ 2 * T * (4 * a ^ 270) * T ^ 3 := by gcongr
      _ = 8 * (T * a) ^ 4 * (a ^ 28 * a ^ 238) := by ring
      _ ≤ 8 * 1 * (a ^ 28 * a ^ 1) := by
          rw [last_component_8, one_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle 1 238 (by norm_num)) (by positivity))
            (by norm_num)
      _ ≤ a ^ 28 := by
          have : 0 ≤ a ^ 28 := by positivity
          rw [pow_one]; nlinarith
  have h3 : a ^ 300 ≤ a ^ 28 := hle 28 300 (by norm_num)
  have hA : 2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300 ≤ (3 * a ^ 14) ^ 2 := by
    have : (3 * a ^ 14) ^ 2 = 9 * a ^ 28 := by ring
    have : 0 ≤ a ^ 28 := by positivity
    nlinarith
  have hS : √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 14 :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hTS : T * √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 13 := by
    calc _ ≤ T * (3 * a ^ 14) := by gcongr
      _ = 3 * (T * a) * a ^ 13 := by ring
      _ = 3 * a ^ 13 := by rw [last_component_8]; ring
  have h4 : a ^ 300 ≤ a ^ 13 := hle 13 300 (by norm_num)
  have h5 : k * a ^ 120 ≤ a ^ 13 := by
    calc k * a ^ 120 ≤ T * a ^ 120 := by gcongr
      _ = (T * a) * a ^ 119 := by ring
      _ = a ^ 119 := by rw [last_component_8]; ring
      _ ≤ a ^ 13 := hle 13 119 (by norm_num)
  have reduction_coordinate_height_dichotomy : 5 * a ^ 13 ≤ a ^ 10 := by
    have e : a ^ 13 = a ^ 10 * a ^ 3 := by ring
    have : a ^ 3 ≤ a ^ 1 := hle 1 3 (by norm_num)
    have : 0 ≤ a ^ 10 := by positivity
    rw [e, pow_one] at *
    nlinarith
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_inequality_existence
