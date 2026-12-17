module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.approximation_transfer_2
public import Proofs.independent_product_pairing
public import Proofs.approximation_transfer
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private theorem log_lower_bound_1e9 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_upper_bound_admissible_function_sieve : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem log_sqrt_upper_bound {x S₁ radius_val : ℝ} (hx : 1 ≤ x) (hxS : x ≤ S₁) (hS₁ : 10 ^ 9 ≤ S₁)
    (hδ : 1 / S₁ ≤ radius_val) :
    20 * √x * (1 + Real.log (√x / radius_val)) + 2 ≤ 100 * √x * Real.log S₁ ∧
      100 * √x * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hδ
  have pade_approx_main : 3 ≤ Real.log S₁ := log_lower_bound_1e9 hS₁
  set L := Real.log S₁ with hL
  set t := √x with ht
  have height_eq_one_when_in_ring : 1 ≤ t := by rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hxS
  have w_log_t : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log height_of_finite_family_nonneg htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / radius_val ≤ S₁ := by
    rw [div_le_iff₀ h_delta_nonneg_3]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (t / radius_val) ≤ 1 + 1.5 * L := by
    have h1 : t / radius_val ≤ t * S₁ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv height_of_finite_family_nonneg.le
    have h2 : Real.log (t / radius_val) ≤ Real.log (t * S₁) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul height_of_finite_family_nonneg.ne' hS0.ne'] at h2
    linarith
  refine ⟨?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 20 * t)
    have : 0 ≤ t * (L - 3) := mul_nonneg height_of_finite_family_nonneg.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_lo : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have log_u_bound : Real.log u ≤ 10.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_upper_bound_admissible_function_sieve
      linarith
    have l_pos : 0 ≤ L := by linarith
    have e1 : 100 * t * L ≤ 100 * u * L := by
      have := mul_le_mul_of_nonneg_right htu l_pos
      nlinarith
    have e2 : 100 * u * L ≤ 200 * u * (10.4 + u / 31622) := by
      rw [h_lo]; have := mul_le_mul_of_nonneg_left log_u_bound (by positivity : (0 : ℝ) ≤ 200 * u)
      nlinarith
    have eval_rename_sum_inr_eq_aeval_map : 200 * u * (10.4 + u / 31622) ≤ u ^ 2 / 2 := by
      have : 0 ≤ u * (u - 31622) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [← hu]; linarith

private theorem bounded_by_o1 {sc : sieve_parameter_context} (hT : 1 ≤ sc.T) {k : ℕ} (hk : k ≤ 5) : zmod_equidistribution_main.sieve_decay_power sc k ≤ o₁ sc := by
  unfold o₁ zmod_equidistribution_main.sieve_decay_power
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 : ℝ) / 3) ^ 5 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem existence_of_modified_solution_with_tighter_parameters : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η P q' (D + 2 * S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * radius_val) (ε + o₁ sc),
        s'.y = injective_reindex 1 q' s.y ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val q' _ hT _ hS hP coeff_complex_height_bound hz coordinate_satisfies_H hcz hr hR
    h_bound_89 hD tail_in_u hlo _ h_cubic h_eq_q reverse_direction hcard0 s
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_card_eq_degree : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard0
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) coordinate_satisfies_H) hcz
  have integral_valued_implies_bounded_denominator : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_radius : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_log_inverse_eq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [tail_in_u α]
  have approximation_bound_4 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
    have := h_eq_q α
    nlinarith [h_radius α]
  have h_log_bound_81 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_radius α]) (approximation_bound_4 α)).trans (h_log_inverse_eq α)
  choose ζ' hζ' using fun α => (hS (P α) (hP α)).2 (q' α) (reverse_direction α) (h_log_bound_81 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have omega1_relation : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (integral_valued_implies_bounded_denominator α)) (by linarith))
  have hMU : ∀ α, M α + 1 ≤ U + 30 * Real.log sc.T := fun α => by
    have log_ge_one : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le valuation_subring_integral]
      have := Real.exp_one_lt_d9
      have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have h_witness_57 : (10 : ℝ) ≤ sc.T := eval_sum_result.trans hT.1
      linarith
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [tail_in_u α]
    · rw [max_eq_left hle]; push_cast at hlo; linarith
  obtain ⟨quadratic_form_eval_sieve_constructions, hQf⟩ : ∃ quadratic_form_eval_sieve_constructions : σ → ℕ, ∀ α, quadratic_form_eval_sieve_constructions α = ⌈Real.exp (M α)⌉₊ := ⟨_, fun _ => rfl⟩
  have q_pos_3 : ∀ α, 0 < quadratic_form_eval_sieve_constructions α := fun α => by rw [hQf]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have : ∀ α, NeZero (quadratic_form_eval_sieve_constructions α) := fun α => ⟨(q_pos_3 α).ne'⟩
  have h_exp_bound_3 : ∀ α, Real.exp (M α) ≤ quadratic_form_eval_sieve_constructions α := fun α => by rw [hQf]; exact Nat.le_ceil _
  have log_quasi_parallelogram : ∀ α, M α ≤ Real.log (quadratic_form_eval_sieve_constructions α) := fun α => by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast q_pos_3 α)]; exact h_exp_bound_3 α
  have h_log_bound_154 : ∀ α, Real.log (quadratic_form_eval_sieve_constructions α) ≤ M α + 1 := fun α => by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast q_pos_3 α), Real.exp_add]
    have h1 : 1 ≤ Real.exp (M α) := Real.one_le_exp (omega1_relation α)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : ((quadratic_form_eval_sieve_constructions α : ℕ) : ℝ) < Real.exp (M α) + 1 := by
      rw [hQf]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
    nlinarith
  have t_plus_s1_ne : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ quadratic_form_eval_sieve_constructions α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [integral_valued_implies_bounded_denominator α]), t_plus_s1_ne]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ quadratic_form_eval_sieve_constructions α := h_exp_bound_3 α
  have hq_bound : ∀ α, lo ≤ Real.log (quadratic_form_eval_sieve_constructions α) := fun α =>
    le_trans (by rw [hM]; exact le_max_left _ _) (log_quasi_parallelogram α)
  have h_log_bound_24 : ∀ α, Real.log (quadratic_form_eval_sieve_constructions α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_log_bound_154 α, hMU α]
  have J : ∀ α, w.field_sieve_data sc (quadratic_form_eval_sieve_constructions α) ((P α).iterative_join h η) := fun α =>
    ((hS (P α) (hP α)).1 (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α)).some
  have hcell := zmod_equidistribution_main.multi_dim_equipollide_bound (a := fun α => (P α).iterative_join h η) (Q := quadratic_form_eval_sieve_constructions) h_eq_q hQ
    (fun α => (h_log_bound_24 α).trans h_cubic) hT hcard J s.good hζ'
  have h_s1_nonneg : 0 < S₁ := by linarith [hr.h_height_lower_bound_2]
  have v_aeval_eq_one : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  obtain ⟨hb1, hb2⟩ := log_sqrt_upper_bound v_aeval_eq_one h_bound_89 hr.h_height_lower_bound_2 hr.delta_lower_bound
  set s0 := √((Fintype.card σ : ℝ) * z) with hs0
  have quad_eq_three_q : 1 ≤ s0 := by rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt v_aeval_eq_one
  have h_s0_cond : s0 ≤ S₁ := by
    rw [hs0]
    calc √((Fintype.card σ : ℝ) * z) ≤ √(S₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr.h_height_lower_bound_2])
      _ = S₁ := Real.sqrt_sq h_s1_nonneg.le
  have hH : Real.log (∏ α, (q α : ℝ)) ≤ s0 ^ 2 := by
    rw [hs0, Real.sq_sqrt (by positivity), Real.log_prod (fun α _ => by linarith [integral_valued_implies_bounded_denominator α])]
    calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      _ = (Fintype.card σ : ℝ) * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0 : 0 ≤ S := by linarith [hr.s_lower_bound_2]
  have hD' : D ≤ S / 10 ^ 9 := hD.trans (div_le_div_of_nonneg_left hS0 (by norm_num) (by norm_num))
  have log_height_rational_bound := matrix_word_data.predicate_zmod_transform_bound hr 1 (by push_cast; linarith [hr.h_height_lower_bound_2]) q' quad_eq_three_q h_s0_cond hH
    (by linarith) (by push_cast; linarith) hD' s.rat
  refine ⟨⟨ζ', hζ', injective_reindex 1 q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · refine matrix_word_data.predicate_monotone_upper_predicate_height_bounds log_height_rational_bound (by push_cast; linarith) le_rfl (by push_cast; linarith)
  · intro X hX
    have a1 := corner_distance_structure.injective_reindex 1 q' s.Z_satisfies_relation X hX
    have a2 := hcell X hX
    have he : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ o₁ sc := bounded_by_o1 analytic_approx (by norm_num)
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    calc dist ((injective_reindex 1 q' s.y).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X)
        ≤ dist ((injective_reindex 1 q' s.y).Y X) ((injective_reindex 1 q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X) +
          dist ((injective_reindex 1 q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X)
            ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X) := dist_triangle _ _ _
      _ ≤ (ε + o₁ sc) * √(Fintype.card σ) := by linarith
  · intro δ hab
    have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
        (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
        ∀ α, Nonempty (w.field_sieve_data sc (Q α) (approx_bound_fn h η P α)) := fun Q _ _ h_one_le_gr α =>
      (hS (P α) (hP α)).1 (Q α) (h_one_le_gr α).1 (h_one_le_gr α).2
    have := zmod_equidistribution_main.approximation_reduction_step hT hcard h_cubic h_eq_q tail_in_u s.y hex hab
    exact mono_in_U_delta le_rfl (by linarith [bounded_by_o1 (sc := sc) analytic_approx (k := 2) (by norm_num)]) this

end spectral_character_approximation.canonical_submodule_pair
