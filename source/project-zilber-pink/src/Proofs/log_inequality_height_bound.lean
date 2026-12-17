module
public import Proofs.energy_function_bounds
public import Proofs.matrix_map_height_identities
public import Proofs.trace_house_bound
public import Proofs.step_infimum_distance_metric
public import Proofs.matrix_vector_submodule_actions

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

namespace log_real_inequality_bounds

theorem log_inequality_bound_log_real_inequality_bounds {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have height_bound_9 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have h_norm_sq_bound_4 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have nonvanishing_log_representation : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [h_norm_sq_bound_4]; exact Real.log_le_log (by positivity) hsq
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) nonvanishing_log_representation h_log_nonneg_29 (by positivity)

theorem real_inequality_bound_log_real_inequality_bounds {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have h_last_bound_4 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have derivation_valuation_transfer_from_hypotheses : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg derivation_valuation_transfer_from_hypotheses hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h_last_bound_4 hn2) derivation_valuation_transfer_from_hypotheses
  have h_lower_bound_6 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right h_lower_bound_6 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have bound_iterated : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have k_leq_R_bound : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have h_triple_5 : 0 ≤ n * l := mul_nonneg (by linarith) h_last_bound_4
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end log_real_inequality_bounds

theorem house_map_lower_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.is_real_vector →
      -h.normalized_degree ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) ≤ -h.normalized_degree (E.full_convolution_bound e e) + scaled_energy_function h c E Hp := by
  obtain ⟨supported_by_K_only, supported_by_k_3, hreg⟩ := trace_house_bound.matrix_to_vector_house_bound h
  have moller_character_formula : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have spec_map_comp_eq : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  refine ⟨2 * Real.log supported_by_K_only + 8 * Real.log (Fintype.card h.D) + 10, by positivity,
    fun {k} E p Hp _ hHp h1 h2 e he1 e2_intertwining => ?_⟩
  have hw : h.W.sub_module_closure_inductive (E.full_convolution_bound e e) := (E.tomatrix_step_function_data_structure.unit_step_membership (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := matrix_step_filtration_foundations.row_vector_from_pair p e
  have htF : (toF t : Matrix Unit (Fin e) L) = matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, matrix_step_filtration_foundations.row_vector_from_pair]
  have h_one_le_hp : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have h_coeff_bound_2 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, matrix_step_filtration_foundations.row_vector_from_pair]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have h_valuation_norm := hreg t _ h_coeff_bound_2
  have h_pos_n : 0 < supported_by_K_only * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have boolean_component_weight := h.toExt.height_intersection_inequality (E.full_convolution_bound e e) hw t h_pos_n h_valuation_norm
  rw [htF] at boolean_component_weight
  have hk : h.W.sub_module_closure_inductive (E.full_convolution_bound e e ⊓ (⊥ : h.W.M.Sub Unit).preimage_2 (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) :=
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf hw (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _))
  have hK := h.toExt.nonpositive_under_condition _ hk
  have hτ : 0 ≤ h.A.delta_i (at_4 h.ω t) (h.e (Fin e) (E.full_convolution_bound e e)) / Fintype.card h.D :=
    div_nonneg (matrix_word_quotient_entropy.matrix_form_nonneg _ (h.free_implies_ext_free _ hw)) (Nat.cast_nonneg _)
  have hlg : finite_strict_complete_distance.theta_log_map ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ finite_strict_complete_distance.theta_log_map (⊤ : h.W.M.Sub Unit) := finite_strict_complete_distance.val_strictMono_x.monotone le_top
      _ = 1 := by rw [finite_strict_complete_distance.rank_top_formula, h.W.mass]; simp
  have log_bound_8 : Real.log (supported_by_K_only * (Hp : ℝ) ^ (e - 1)) = Real.log supported_by_K_only + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have log_nonneg_6 : 0 ≤ Real.log (supported_by_K_only * (Hp : ℝ) ^ (e - 1)) := by
    rw [log_bound_8]; have := Real.log_nonneg h_one_le_hp; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at boolean_component_weight
  push_cast at boolean_component_weight
  have r_nonneg : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have one_le_h : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have positive_definite_lattice_reduction_holds : (e : ℝ) ≤ 2 * E.is_real_vector := by exact_mod_cast e2_intertwining
  have h_e_ge_one : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, h_entropy_nonneg⟩ := log_real_inequality_bounds.log_inequality_bound_log_real_inequality_bounds positive_definite_lattice_reduction_holds h_e_ge_one r_nonneg one_le_h
  have filter_eval_clear_denominator : entropy_bound_m (e + 1) ≤ 2 * ((E.is_real_vector : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1))) := by
    unfold entropy_bound_m; push_cast; exact h_entropy_nonneg
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.is_real_vector : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have h_log_nonneg_12 : 0 ≤ Real.log Hp := Real.log_nonneg h_one_le_hp
  have h_norm_bound_47 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.is_real_vector : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem h_log_nonneg_12
  have log_cubed_eq : finite_strict_complete_distance.theta_log_map ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) *
      Real.log (supported_by_K_only * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (supported_by_K_only * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg log_nonneg_6
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.is_real_vector : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) moller_character_formula
  have h_mul_le_mul_17 : Real.log supported_by_K_only + 2 * ((E.is_real_vector : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.is_real_vector : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)))) +
      4 * ((E.is_real_vector : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      scaled_energy_function h (2 * Real.log supported_by_K_only + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [factorization_energy_function_bounds_and_decay]
    unfold commutator_preserves_commuting
    exact log_real_inequality_bounds.real_inequality_bound_log_real_inequality_bounds (by linarith) hℓ (vertex_sum_nonneg h E) spec_map_comp_eq moller_character_formula h_log_nonneg_12
  linarith [log_bound_8]

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
