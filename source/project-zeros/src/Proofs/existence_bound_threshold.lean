module
public import Proofs.encoding_sequence_bounds
public import Proofs.tiling_cardinality_bounds
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_existence_threshold
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA exponential_map_definition : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, product_finite_type → vec_mod_q w.D (q α)}
  {V : ∀ α, product_finite_type → Θ α} {Ps : Finset (place_type_measure_minkowski_constructions L)}

open Classical in
theorem cost_function_difference_bound : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps, letI := U.lv.h_lv_instance; ∀ m : ℝ, 0 ≤ m → m ≤ g.β * sc.T →
      m * sc.T ^ (-10 : ℤ) + 2 * norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field).is_rat_of ≤ g.β / (4 * sc.T) := by
  intro c₂ cF hc₂
  obtain ⟨c₆, h₆⟩ := instance_construction_for_bound (L := L) c₂ cF hc₂
  refine ⟨max 10 c₆, ?_⟩
  intro c hc w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.h_lv_instance
  intro m hm0 hm
  have c1_nonneg : 10 ≤ c := (le_max_left _ _).trans hc
  have h_c6_eq : c₆ ≤ c := (le_max_right _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_beta_bound_12 : sc.T ^ c ≤ g.β := hyp.beta_T_bounds.1.2.2.2.1
  have h_pow_le_beta : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx c1_nonneg) h_beta_bound_12
  have h_red : norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) ≤ sc.T ^ 3 := by
    have h2 := h₆ c h_c6_eq w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U
    have h0 : 0 ≤ norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) := norm_nonneg_normed_cone_structure_3 _
    by_contra hcon
    push_neg at hcon
    have h3 : 0 ≤ sc.T ^ 3 := by positivity
    have : (sc.T ^ 3) ^ 2 < norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) ^ 2 := by nlinarith
    have reduction_coordinate_height_dichotomy : (sc.T ^ 3) ^ 2 = sc.T ^ 6 := by ring
    linarith
  have h_val_ideal : norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field).is_rat_of ≤ sc.T ^ 3 := le_trans (step_function_structure_entropy_decomposition_determinant.le_R (finite_strict_complete_distance.val_eq_M_val.trans w.W.mass) _) h_red
  have cumulative_implication : 16 * sc.T ^ 4 ≤ sc.T ^ 10 := by
    have reduction_coordinate_height_dichotomy : (16 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ analytic_approx (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 6 * sc.T ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
  have iterated_tower_bounds_2 : 8 * sc.T ^ 2 ≤ sc.T ^ 10 := by
    have z_sub_x_ne_zero : (8 : ℝ) ≤ sc.T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ analytic_approx (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 8 * sc.T ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right z_sub_x_ne_zero (by positivity)
  have beta_ne_zero : 0 ≤ g.β := le_trans (by positivity) h_pow_le_beta
  have hA : m * sc.T ^ (-10 : ℤ) ≤ g.β / (8 * sc.T) := by
    rw [zpow_neg, zpow_ofNat]
    have h1 : m * (sc.T ^ 10)⁻¹ ≤ g.β * sc.T * (sc.T ^ 10)⁻¹ :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have : g.β * sc.T * (8 * sc.T) = g.β * (8 * sc.T ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left iterated_tower_bounds_2 beta_ne_zero
  have hB : 2 * norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field).is_rat_of ≤ g.β / (8 * sc.T) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field).is_rat_of * (8 * sc.T) ≤ 2 * sc.T ^ 3 * (8 * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * sc.T ^ 3 * (8 * sc.T) = 16 * sc.T ^ 4 := by ring
    linarith
  have hsum : g.β / (8 * sc.T) + g.β / (8 * sc.T) = g.β / (4 * sc.T) := by
    field_simp; ring
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_existence_threshold
