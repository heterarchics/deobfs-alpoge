module
public import Proofs.bounded_index_compression
public import Proofs.scaled_threshold_indicator_defs
public import Proofs.box_extension_closeness
public import Proofs.bounded_index_compression_3
public import Proofs.admissible_function_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open Classical

private def bounded_index_condition_bounded_index_compression {Φ : Type} {r h₀ : ℕ} (x : integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀)) : Prop :=
  (((x.1.2 : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * ceiling_step_count (1 / 20) r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ (1 / 20 : ℝ) * 2 ^ h₀ / 70)

private def fin_swap_equiv (Φ : Type) (r h₀ : ℕ) :
    product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1) ≃ {x : integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀) // bounded_index_condition_bounded_index_compression x} where
  toFun a := ⟨(((a.1.1, Fin.rev a.2), a.1.2.1.1), a.1.2.1.2), a.1.2.2⟩
  invFun x := ((x.1.1.1.1, (⟨(x.1.1.2, x.1.2), x.2⟩ : bounded_index_subtype (1 / 20) r h₀)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨φ, ⟨⟨l, lv⟩, hk⟩⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, lv⟩, hx⟩ := x
    simp

private def sum_partition_equiv (Φ : Type) (r h₀ : ℕ) :
    (product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1)) ⊕ {x : integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀) // ¬ bounded_index_condition_bounded_index_compression x} ≃
      integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀) :=
  (Equiv.sumCongr (fin_swap_equiv Φ r h₀) (Equiv.refl _)).trans (Equiv.sumCompl bounded_index_condition_bounded_index_compression)

private theorem bounded_case_functional_eq {h η : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) :
    (fun a => binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := r) h η) (sum_partition_equiv Φ r h₀ (Sum.inl a))) =
      wrapped_shifted_frequency_grid r (count_from_product_element η (1 / 20) r h₀ (Φ := Φ)) := by
  funext a
  obtain ⟨⟨φ, x⟩, s⟩ := a
  change binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := r) h η) (((φ, Fin.rev s), x.1.1), x.1.2) = _
  rw [eval_composition_identity_bounded_index_compression hh (by norm_num) (by norm_num) φ (Fin.rev s) x]
  congr 1
  simp only [reverse_index_pairing, Prod.mk.injEq, true_and]
  ext
  simp only [Fin.val_rev]
  omega


private theorem card_product_bound_bounded_index_compression (Φ : Type) [Fintype Φ] [Nonempty Φ] {r h₀ : ℕ} (eval_sum_result : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (Fintype.card (integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) ≤
        640000 * Fintype.card (product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1)) ∧
      0 < Fintype.card (product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1)) := by
  have hN : 100000 ≤ 2 ^ h₀ := by exact_mod_cast eval_sum_result
  have hW : (ceiling_step_count (1 / 20) r / 400 : ℕ) ≤ ceiling_step_count (1 / 20) r := Nat.div_le_self _ _
  let f : Fin (ceiling_step_count (1 / 20) r / 400 + 1) × Fin (2 ^ h₀ / 1400) → bounded_index_subtype (1 / 20) r h₀ := fun p =>
    ⟨(⟨p.1, by have := p.1.isLt; omega⟩, ⟨p.2, by have := p.2.isLt; omega⟩), by
      constructor
      · have h1 : (p.1 : ℕ) ≤ ceiling_step_count (1 / 20) r / 400 := by have := p.1.isLt; omega
        calc ((p.1 : ℕ) : ℝ) ≤ ((ceiling_step_count (1 / 20) r / 400 : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ (ceiling_step_count (1 / 20) r : ℝ) / 400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * ceiling_step_count (1 / 20) r / 20 := by ring
      · have h2 : (p.2 : ℕ) + 1 ≤ 2 ^ h₀ / 1400 := p.2.isLt
        calc ((p.2 : ℕ) : ℝ) + 1 = (((p.2 : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ ((2 ^ h₀ : ℕ) : ℝ) / 1400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * 2 ^ h₀ / 70 := by push_cast; ring⟩
  have hf : Function.Injective f := by
    intro p p' hpp
    have h := congrArg (fun x : bounded_index_subtype (1 / 20) r h₀ => ((x.1.1 : ℕ), (x.1.2 : ℕ))) hpp
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hK := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hK ⊢
  have hΦ : 0 < Fintype.card Φ := Fintype.card_pos
  have hb : 71 ≤ 2 ^ h₀ / 1400 := by omega
  have ha : ceiling_step_count (1 / 20) r + 1 ≤ 400 * (ceiling_step_count (1 / 20) r / 400 + 1) := by omega
  have hb' : 2 ^ h₀ ≤ 1600 * (2 ^ h₀ / 1400) := by omega
  have log_bound_8 : (ceiling_step_count (1 / 20) r + 1) * 2 ^ h₀ ≤ 640000 * Fintype.card (bounded_index_subtype (1 / 20) r h₀) :=
    calc (ceiling_step_count (1 / 20) r + 1) * 2 ^ h₀ ≤ (400 * (ceiling_step_count (1 / 20) r / 400 + 1)) * (1600 * (2 ^ h₀ / 1400)) :=
          Nat.mul_le_mul ha hb'
      _ = 640000 * ((ceiling_step_count (1 / 20) r / 400 + 1) * (2 ^ h₀ / 1400)) := by ring
      _ ≤ 640000 * Fintype.card (bounded_index_subtype (1 / 20) r h₀) := Nat.mul_le_mul_left _ hK
  have abs_norm_pos_3 : 0 < Fintype.card (bounded_index_subtype (1 / 20) r h₀) :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (by omega)) hK
  refine ⟨?_, by positivity⟩
  have logHeight_nat_bound : Fintype.card Φ * (r + 1) * (ceiling_step_count (1 / 20) r + 1) * 2 ^ h₀ ≤
      640000 * (Fintype.card Φ * Fintype.card (bounded_index_subtype (1 / 20) r h₀) * (r + 1)) := by
    calc Fintype.card Φ * (r + 1) * (ceiling_step_count (1 / 20) r + 1) * 2 ^ h₀ =
          Fintype.card Φ * (r + 1) * ((ceiling_step_count (1 / 20) r + 1) * 2 ^ h₀) := by ring
      _ ≤ Fintype.card Φ * (r + 1) * (640000 * Fintype.card (bounded_index_subtype (1 / 20) r h₀)) :=
          Nat.mul_le_mul_left _ log_bound_8
      _ = 640000 * (Fintype.card Φ * Fintype.card (bounded_index_subtype (1 / 20) r h₀) * (r + 1)) := by ring
  exact_mod_cast logHeight_nat_bound

private theorem epsilon_nonneg_bounded_index_compression {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ}
    (s : approximation_data_admissible_function_sieve w sc h η P q D R o ε) : 0 ≤ ε := by
  obtain ⟨E, -, -, hE, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_power_r_divisors (Box q) ∅
  have h1 := s.Z_satisfies_relation E hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

private theorem delta_nonneg_bounded_index_compression {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → grid_function_type} {qs : ℕ} [NeZero qs]
    {y : approximation_data_field_sieve_construction w (Box fun _ : σ => qs)} {δ : ℝ}
    (hT : zmod_equidistribution_main.sieve_condition sc) (hS : zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc)
    (intro_hypothesis : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (tail_in_u : Real.log qs + 30 * Real.log sc.T ≤ U)
    (hlo : lo + 30 * Real.log sc.T ≤ U) (hA : zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) y lo U δ) : 0 ≤ δ := by
  have eval_sum_result : (2 : ℝ) ≤ 10 ^ 5000 :=
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans eval_sum_result hT.1
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_log_abs_norm : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) iterated_tower_bounds_2
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqs : (1 : ℝ) ≤ qs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne qs)
  have hlq : 0 ≤ Real.log qs := Real.log_nonneg hqs
  set a := max lo (Real.log qs + 10 * Real.log sc.T) with ha
  have ha0 : 0 ≤ a := le_max_of_le_right (by linarith)
  have haU : a ≤ U - Real.log 2 := max_le (by linarith) (by linarith)
  have h_remainder_6 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  set Q₀ : ℕ := ⌈Real.exp a⌉₊ with prod_monic
  have h_q_plus_one_bound : Real.exp a ≤ Q₀ := Nat.le_ceil _
  have q_pos_3 : (0 : ℝ) < Q₀ := lt_of_lt_of_le (by linarith) h_q_plus_one_bound
  have : NeZero Q₀ := ⟨by exact_mod_cast q_pos_3.ne'⟩
  have card_lower_bound_5 : (Q₀ : ℝ) ≤ 2 * Real.exp a := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have l_ne_one : a ≤ Real.log Q₀ := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) h_q_plus_one_bound
  have linear_le_tower : Real.log Q₀ ≤ U := by
    calc Real.log Q₀ ≤ Real.log (2 * Real.exp a) := Real.log_le_log q_pos_3 card_lower_bound_5
      _ = Real.log 2 + a := by rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp]
      _ ≤ U := by linarith
  have h_det_norm_lower_bound : (qs : ℝ) * sc.T ^ 10 ≤ Q₀ := by
    have hpos : 0 < (qs : ℝ) * sc.T ^ 10 := by positivity
    have nonvanishing_log_representation : Real.log ((qs : ℝ) * sc.T ^ 10) ≤ a := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      exact le_max_right _ _
    calc (qs : ℝ) * sc.T ^ 10 = Real.exp (Real.log ((qs : ℝ) * sc.T ^ 10)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr nonvanishing_log_representation
      _ ≤ Q₀ := h_q_plus_one_bound
  have h_log_ratio : lo ≤ Real.log Q₀ := (le_max_left _ _).trans l_ne_one
  have hU' : Real.log Q₀ ≤ U + 30 * Real.log sc.T := by linarith
  have J : ∀ α, w.field_sieve_data sc Q₀ (approx_bound_fn h η P α) := fun α =>
    Classical.choice ((hS (P α) (intro_hypothesis α)).1 Q₀ h_log_ratio hU')
  have h_measure_bound_4 := hA (fun _ => Q₀) (fun _ => h_det_norm_lower_bound) (fun _ => ⟨h_log_ratio, linear_le_tower⟩) J
  obtain ⟨E, -, -, hE, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_power_r_divisors ((Box fun _ : σ => Q₀) × Box fun _ : σ => qs) ∅
  have h1 := h_measure_bound_4.2 (fun o => (E o).1) (fun o => (E o).2) hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

theorem main_iteration_step_bounded_index_compression : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {r h₀ : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ radius_val : ℝ},
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η r k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := r) h η) α).valid_encoding_structure_conditional_midpoint_protocol r k₀ k₁) →
    0 < h → 1 ≤ r → (10 : ℝ) ^ 5 ≤ 2 ^ h₀ →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (Fintype.card (integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card (integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log qs + 30 * Real.log sc.T ≤ U → lo + (c + 60 + 30 * h₀) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : approximation_data_admissible_function_sieve w sc h η (binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := r) h η)) (fun _ => qs) D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (wrapped_shifted_frequency_grid r (count_from_product_element η (1 / 20) r h₀ (Φ := Φ))) (fun _ => qs)
          (D + S₁ ^ 6 * Real.log S) (R + radius_val) (o + 2 * radius_val) (800 * ε + o₁ sc),
        ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := r) h η))) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (evaluate_weight_function h η r (count_from_product_element η (1 / 20) r h₀ (Φ := Φ))) s'.y lo (U - 10 * Real.log sc.T)
            (800 * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := spectral_character_approximation.canonical_submodule_pair.main_descent_existence_admissible_function_sieve
  refine ⟨c, ?_⟩
  intro w sc h η k₀ k₁ lo U zc z r h₀ Φ _ _ _ qs _ D R o ε S S₁ radius_val hT he hS intro_hypothesis hh hr eval_sum_result coeff_complex_height_bound hqz hz xu4_le_z hcard
    h_matrix_eq hR imag_lower_bound hD tail_in_u prime_lower_bound hUT s
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_taylor_error : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hloc : lo + ((c : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc' : (c : ℝ) + 30 ≤ (c : ℝ) + 60 + 30 * (h₀ : ℝ) := by
      have delta_nonzero : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
      linarith
    linarith [mul_le_mul_of_nonneg_right hc' h_log_abs_norm]
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (30 : ℝ) ≤ (c : ℝ) + 30) h_log_abs_norm]
  obtain ⟨h_log_cubed_eq_2, hpos⟩ := card_product_bound_bounded_index_compression Φ (r := r) eval_sum_result
  obtain ⟨s₁, -, h_open_dense⟩ := hc (sum_partition_equiv Φ r h₀) hT he hS intro_hypothesis (fun _ => coeff_complex_height_bound) (fun _ => hqz) hz hcard h_matrix_eq hR
    imag_lower_bound hD (fun _ => tail_in_u) hloc xu4_le_z hUT hpos s
  have hsq : Real.sqrt ((Fintype.card (integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1))) ≤ 800 := by
    have hp : (0 : ℝ) < Fintype.card (product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1)) := by exact_mod_cast hpos
    calc _ ≤ Real.sqrt 640000 := Real.sqrt_le_sqrt ((div_le_iff₀ hp).mpr h_log_cubed_eq_2)
      _ = 800 := by rw [show (640000 : ℝ) = 800 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hε : 0 ≤ ε := epsilon_nonneg_bounded_index_compression s
  obtain ⟨s₂, hy₂⟩ := approximation_data_admissible_function_sieve.eq_subst_admissible_function_sieve (bounded_case_functional_eq (η := η) (h₀ := h₀) (Φ := Φ) hh) s₁
  obtain ⟨s₃, common_multiple⟩ := approximation_data_admissible_function_sieve.mono (ε' := 800 * ε + o₁ sc) le_rfl le_rfl le_rfl
    (by nlinarith [Real.sqrt_nonneg ((Fintype.card (integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1)))]) s₂
  refine ⟨s₃, fun δ hδ => ?_⟩
  have h_delta_nonneg_3 : 0 ≤ δ := delta_nonneg_bounded_index_compression hT hS intro_hypothesis tail_in_u hlo hδ
  have h1 := h_open_dense δ hδ
  rw [common_multiple, hy₂]
  have hst : approx_bound_fn h η (fun a => binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := r) h η)
      (sum_partition_equiv Φ r h₀ (Sum.inl a))) = evaluate_weight_function h η r (count_from_product_element η (1 / 20) r h₀ (Φ := Φ)) := by
    rw [bounded_case_functional_eq hh]; rfl
  rw [hst] at h1
  exact mono_in_U_delta le_rfl (by nlinarith [Real.sqrt_nonneg ((Fintype.card (integral_section_main Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1)))]) h1

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
