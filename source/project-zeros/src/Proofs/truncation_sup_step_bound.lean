module
public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.pigeonhole_mod_lift
public import Proofs.additive_combinatorics_sieve
public import Proofs.approximation_transfer_2
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_sum_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem log_lower_bound_from_power {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 20 ≤ Real.log S₁ := by
  have he : Real.exp 20 < 10 ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 20 := by gcongr
      _ ≤ 10 ^ 9 := by norm_num
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem log_linear_inequality_product_sum_tower_bounds {S₁ δ θ u : ℝ} (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ δ) (h_siegel_exists : 0 ≤ θ)
    (hδ1 : δ ≤ 1) (hθ : θ ≤ 1) (hu : 1 ≤ u) (hs : Real.sqrt 2 * u ≤ S₁) :
    200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20 ≤ 2000 * u * Real.log S₁ := by
  have hL := log_lower_bound_from_power hS₁
  have hS0 : 0 < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have norm_inv_two_real_le_one : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have transcendence_basis_implies_intermediate_field_generation : 0 < Real.sqrt 2 * u := by positivity
  have hSd : 1 ≤ S₁ * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have nonvanishing_log_representation : Real.log (Real.sqrt 2 * u / δ) ≤ 2 * Real.log S₁ := by
    have h1 : Real.sqrt 2 * u / δ ≤ S₁ * S₁ := by
      rw [div_le_iff₀ h_delta_nonneg_3]
      nlinarith
    calc Real.log (Real.sqrt 2 * u / δ) ≤ Real.log (S₁ * S₁) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hS0.ne' hS0.ne']; ring
  have hB : 1 + Real.log (Real.sqrt 2 * u / δ) ≤ 2.05 * Real.log S₁ := by linarith
  have hA : 0 ≤ 1 + Real.log (Real.sqrt 2 * u / δ) := by
    have h1 : 1 ≤ Real.sqrt 2 * u / δ := by
      rw [le_div_iff₀ h_delta_nonneg_3]; nlinarith
    have := Real.log_nonneg h1; linarith
  have hC : 200 * (θ + 2) * (Real.sqrt 2 * u) ≤ 600 * 1.415 * u := by nlinarith
  have valuation_compat_3 : 0 ≤ 200 * (θ + 2) * (Real.sqrt 2 * u) := by positivity
  calc 200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20
      ≤ 600 * 1.415 * u * (2.05 * Real.log S₁) + 20 := by gcongr
    _ ≤ 2000 * u * Real.log S₁ := by nlinarith

theorem approximate_preservation_under_truncation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {S S₁ radius_val z R D o : ℝ} {θ : ℝ≥0}
    (hr : parameter_constraints_predicate_height_bounds S S₁ radius_val) (hθ : θ ≤ 1) (hz : 1 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    (hq' : ∀ α, (q' α : ℝ) ≤ q α) (h_m_le_z : (Fintype.card σ : ℝ) * z ≤ S₁)
    (hR : R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D ≤ S / 10 ^ 10)
    {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (zmod_equidistribution_main.lift_to_sum_zmod θ q' y) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * radius_val) := by
  have hS₁ := hr.h_height_lower_bound_2
  have hS0 : 0 < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
  have hM : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set u := Real.sqrt (Fintype.card σ * z) with h_u_exists_2
  have h_sqrt_ge_one_4 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hu1 : 1 ≤ u := by rw [h_u_exists_2, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu2 : u ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by positivity)
  have norm_inv_two_real_le_one : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs1 : 1 ≤ Real.sqrt 2 * u := by nlinarith
  have hsS : Real.sqrt 2 * u ≤ S₁ := by
    have h2 : (Real.sqrt 2 * u) ^ 2 ≤ S₁ ^ 2 := by
      rw [mul_pow, norm_inv_two_real_le_one, hu2]; nlinarith
    nlinarith [h2]
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_q_prime_pos : ∀ α, (0 : ℝ) < q' α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))
  have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ (Real.sqrt 2 * u) ^ 2 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun α _ => (pos_power_term α).ne')
      (Finset.prod_ne_zero_iff.2 fun α _ => (h_q_prime_pos α).ne'),
      Real.log_prod (fun α _ => (pos_power_term α).ne'), Real.log_prod (fun α _ => (h_q_prime_pos α).ne'),
      mul_pow, norm_inv_two_real_le_one, hu2]
    have h1 : ∑ α, Real.log (q α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hq α
        _ = Fintype.card σ * z := by simp
    have h2 : ∑ α, Real.log (q' α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z :=
            Finset.sum_le_sum fun α _ => (Real.log_le_log (h_q_prime_pos α) (hq' α)).trans (hq α)
        _ = Fintype.card σ * z := by simp
    linarith
  have h_theta_eq : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have h_tau_eq := log_linear_inequality_product_sum_tower_bounds hS₁ hr.delta_lower_bound h_siegel_exists hr.delta_le_one_3 h_theta_eq hu1 hsS
  have hL := log_lower_bound_from_power hS₁
  have hpos : 0 ≤ 2000 * u * Real.log S₁ := by positivity
  have h_height_bound_6 := hr.s_lower_bound_2
  have h1 := zmod_equidistribution_main.relation_transfer_with_bounds (q' := q') hr θ (by linarith) hs1 hsS hH (by linarith) (by linarith)
    (by linarith) h
  unfold zmod_equidistribution_main.lift_to_sum_zmod
  refine predicate_monotone_upper_predicate_height_bounds (predicate_preserved_under_map _ h1) (by linarith) le_rfl ?_
  nlinarith


theorem property_preserved_under_construction {σ : Type} {P : σ → grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (α : σ) : (cap_threshold θ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k kernel_nonzero_2 => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => kernel_nonzero_2 ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

theorem min_truncation_formula {σ : Type} (θ : ℝ≥0) (P : σ → grid_function_type) (h η : ℝ) (α : σ) :
    (cap_threshold θ P α).iterative_join h η = fun j μ => min ((P α).iterative_join h η j μ) θ := by
  funext j μ
  simp only [grid_function_type.iterative_join, cap_threshold]
  split_ifs <;> simp

theorem subtraction_truncation_formula {σ : Type} (θ : ℝ≥0) (P : σ → grid_function_type) (h η : ℝ) (α : σ) :
    (subtract_threshold_admissible_function_sieve θ P α).iterative_join h η = fun j μ => (P α).iterative_join h η j μ - θ := by
  funext j μ
  simp only [grid_function_type.iterative_join, subtract_threshold_admissible_function_sieve]
  split_ifs <;> simp

theorem bound_on_o1_from_T {sc : sieve_parameter_context} (hT : 1 ≤ sc.T) : zmod_equidistribution_main.sieve_decay_level3 sc ≤ o₁ sc := by
  unfold zmod_equidistribution_main.sieve_decay_level3 o₁ zmod_equidistribution_main.sieve_decay_power
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)


theorem sum_pi_decomposition {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ x : σ ⊕ σ, approximation_data_field_sieve_construction w (ZMod (Sum.elim q q' x))) :
    corner_distance_structure (preimage_2 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (probabilistic_independence_bounds.equiv_is_valid _)
        (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => F (Sum.inl α)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => F (Sum.inr α)))) (approximation_data_field_sieve_construction.iInf_mem_x F) 0 := by
  intro X hX
  obtain ⟨h_det_unit, hI⟩ := (indep_pi_iff (E := fun x o => X o x)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hI
    (x := fun x => (F x).Y fun o => X o x) fun x =>
      ⟨zero_norm_implies_special_property ((F x).mean _ (h_det_unit x)), (F x).fix _ (h_det_unit x)⟩
  have heq : (preimage_2 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (probabilistic_independence_bounds.equiv_is_valid _)
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => F (Sum.inl α)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => F (Sum.inr α)))).Y X = (approximation_data_field_sieve_construction.iInf_mem_x F).Y X := by
    show _ = span_of_finset_pairwise Finset.univ (fun x => (F x).Y fun o => X o x)
    rw [finite_sum_sum_type_decompose hK hmem]
    rfl
  rw [heq, dist_self]

theorem equality_rewrite_preserves_property {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (ζ : structure_with_cell_distance_bound w sc q a) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (e ▸ ζ) ∧ (e ▸ ζ).toapproximation_data_field_sieve_construction = ζ.toapproximation_data_field_sieve_construction := by
  subst e; exact ⟨hζ, rfl⟩

theorem nonempty_congruent_family {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (h : Nonempty (w.field_sieve_data sc Q a)) : Nonempty (w.field_sieve_data sc Q b) := by
  subst e; exact h

theorem averaged_truncation_preserves_property {P P' : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hP' : P'.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) :
    grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h_coeff_eq_5, h2', h_g3_fixed, h_a4_ne_zero⟩ := hP'
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k kernel_nonzero_2 => ?_⟩
  · have := add_le_add (h1 k hab) (h_coeff_eq_5 k hab)
    show (1 / 2 : ℝ≥0) * (P b k + P' b k) ≤ (1 / 2 : ℝ≥0) * (P a k + P' a k)
    gcongr
  · have := add_le_add (h2 i k) (h2' i k)
    calc (1 / 2 : ℝ≥0) * (P i k + P' i k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · simp [h3 i k hi, h_g3_fixed i k hi]
  · by_cases h0 : P i k = 0
    · refine h_a4_ne_zero i k fun k_nonneg => kernel_nonzero_2 ?_
      simp [h0, k_nonneg]
    · exact h4 i k h0

theorem midpoint_linear (P P' : grid_function_type) (h η : ℝ) :
    grid_function_type.iterative_join (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) h η = (1 / 2 : ℝ≥0) • (P.iterative_join h η + P'.iterative_join h η) := by
  funext j μ
  simp only [grid_function_type.iterative_join, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem approx_error_monotone {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e)
    (he : e ≤ e') : corner_distance_structure y y' e' := fun X hX => (h X hX).trans he

theorem distance_triangle {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ}
    (h : corner_distance_structure y y' e) (h' : corner_distance_structure y' y'' e') : corner_distance_structure y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))


theorem exp_log_nat_bound {x : ℝ} (hx : 0 ≤ x) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.exp x ≤ N ∧ Real.log N ≤ x + 1 := by
  refine ⟨⌈Real.exp x⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  · have h1 : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h3 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]; nlinarith
    have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (Real.exp_pos x)
    calc Real.log ⌈Real.exp x⌉₊ ≤ Real.log (Real.exp (x + 1)) := Real.log_le_log hpos (by linarith)
      _ = x + 1 := Real.log_exp _

theorem intermediate_naturals_existence {σ : Type} {q : σ → ℕ} [∀ α, NeZero (q α)] {T lo U : ℝ}
    (hT : (10 : ℝ) ^ 5000 ≤ T) (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U)
    (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q Q₂ : σ → ℕ, (∀ α, 1 ≤ Q α) ∧ (∀ α, 1 ≤ Q₂ α) ∧
      (∀ α, (q α : ℝ) * T ^ 10 ≤ Q α) ∧ (∀ α, (Q α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    have := Real.exp_one_lt_d9
    have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans (le_trans this.le (by norm_num)) (le_trans eval_sum_result hT)
  have t_plus_s1_ne : T ^ 10 = Real.exp (10 * Real.log T) := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have zero_character_bounded_denominator : ∀ α, 0 ≤ Real.log (q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  set x : σ → ℝ := fun α => max lo (Real.log (q α) + 10 * Real.log T) with hx
  have hx0 : ∀ α, 0 ≤ x α := fun α => le_max_of_le_right (by linarith [zero_character_bounded_denominator α])
  choose Q h_q_plus_one_bound hQe hQl using fun α => exp_log_nat_bound (hx0 α)
  choose Q₂ q2_ge_one h_q2_decomp h_inter_mod using fun α => exp_log_nat_bound (x := x α + 1 + 10 * Real.log T) (by linarith [hx0 α])
  have q_pos_3 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast h_q_plus_one_bound α
  have quadratic_form_bound_2 : ∀ α, (0 : ℝ) < Q₂ α := fun α => by exact_mod_cast q2_ge_one α
  have hxl : ∀ α, lo ≤ x α := fun α => le_max_left _ _
  have hxu : ∀ α, x α + 2 + 10 * Real.log T ≤ U + 30 * Real.log T := fun α => by
    have h1 : x α ≤ U + 20 * Real.log T - 2 := max_le (by linarith) (by linarith [tail_in_u α])
    linarith
  refine ⟨Q, Q₂, h_q_plus_one_bound, q2_ge_one, fun α => ?_, fun α => ?_, fun α => ⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log (pos_power_term α), t_plus_s1_ne]
      _ ≤ Real.exp (x α) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ Q α := hQe α
  · have h1 : (Q α : ℝ) ≤ Real.exp (x α + 1) := by
      rw [← Real.exp_log (q_pos_3 α)]; exact Real.exp_le_exp.2 (hQl α)
    calc (Q α : ℝ) * T ^ 10 ≤ Real.exp (x α + 1) * Real.exp (10 * Real.log T) := by
          rw [t_plus_s1_ne]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (x α + 1 + 10 * Real.log T) := by rw [← Real.exp_add]
      _ ≤ Q₂ α := h_q2_decomp α
  · rw [Real.le_log_iff_exp_le (q_pos_3 α)]
    exact (Real.exp_le_exp.2 (hxl α)).trans (hQe α)
  · linarith [hQl α, hxu α]
  · rw [Real.le_log_iff_exp_le (quadratic_form_bound_2 α)]
    exact (Real.exp_le_exp.2 (by linarith [hxl α])).trans (h_q2_decomp α)
  · linarith [h_inter_mod α, hxu α]

end spectral_character_approximation.product_sum_tower_bounds
