import Proofs.power_series_weight_bounds
import Proofs.laurent_series_derivative

namespace bounded_height_framework.smooth_proper_integral_curve.admissible_growth
open height_bound_conjectures_2 Metric IntermediateField
open LaurentSeries (derivative)
open scoped LaurentSeries

private lemma hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma hahn_series_of_power_series_eq_self (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma hahn_series_single_pow_mul_coeff (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma hahn_series_single_one_has_sum (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma local_representation_via_evaluation {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : laurent_series_subalgebra_properties B ev) {k : ℕ} (hk : 0 < k)
    {η : ℂ⸨X⸩} (hη : factorizable_laurent_element B k η) : ∃ (Q H : B) (h : ℂ → ℂ), H.1 = Q.1 * η ∧
      DifferentiableOn ℂ h (Metric.ball 0 (1 / 50)) ∧ h 0 = η.coeff 0 ∧
      ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s Q ≠ 0 ∧ h s = ev s H / ev s Q := by
  obtain ⟨hneg, y, n, N, c, hy, hc, h_eval_lift_zero⟩ := hη
  set is_bounded_element_bounded_integer_matrix_constructions : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : is_bounded_element_bounded_integer_matrix_constructions ∈ B := hB.1 _ fun k => by
    show ‖is_bounded_element_bounded_integer_matrix_constructions.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  let full_theorem_hypotheses_bundle : B := ⟨is_bounded_element_bounded_integer_matrix_constructions, hX⟩
  let field_bound_b_exponential : B := ⟨y, hB.1 y hy.2⟩
  set K := k * n * N with hK
  let algebraic_closure_Q_galois_stabilizer_arithmetic : B := full_theorem_hypotheses_bundle ^ K * (∏ i, (field_bound_b_exponential - algebraMap ℂ B (c i))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => is_bounded_element_bounded_integer_matrix_constructions ^ k * (y - algebraMap ℂ ℂ⸨X⸩ (c i))
  have h_neg_coeff_zero_2 : ∀ i, ∀ l < 0, (S i).coeff l = 0 := by
    intro i l hl
    simp only [S]
    rw [hahn_series_single_pow_mul_coeff, HahnSeries.coeff_sub, hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation, ite_eq_right (by omega), hy.1.2 _ (by omega),
      sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [hahn_series_single_pow_mul_coeff, HahnSeries.coeff_sub, hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation, ite_eq_right (by omega), zero_sub, hy.1.1, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => hahn_series_of_power_series_eq_self _ (h_neg_coeff_zero_2 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, hp, hS0]
  let power_membership : PowerSeries ℂ := PowerSeries.mk fun k => η.coeff k
  have p_le_h : HahnSeries.ofPowerSeries ℤ ℂ power_membership = η := hahn_series_of_power_series_eq_self _ hneg
  have hQ : (algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, algebraic_closure_Q_galois_stabilizer_arithmetic, full_theorem_hypotheses_bundle, field_bound_b_exponential]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc k n N]
  have h_log_height_nonneg_2 : (algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, map_pow, map_prod]
    simp [hp0]
  let b_value : B := full_theorem_hypotheses_bundle ^ K * ⟨_, h_eval_lift_zero⟩
  have h_height_bound_16 : (b_value : ℂ⸨X⸩) = (algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩) * η := by
    simp only [b_value, algebraic_closure_Q_galois_stabilizer_arithmetic, full_theorem_hypotheses_bundle, field_bound_b_exponential]
    push_cast
    ring
  have h_hahn_series_eq : (b_value : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * power_membership) := by
    rw [h_height_bound_16, hQ, map_mul, p_le_h]
  have h_coeff_zero_10 : (b_value : ℂ⸨X⸩).coeff 0 = η.coeff 0 := by
    rw [h_hahn_series_eq, hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, map_mul, ← hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, ← hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, ← hQ,
      h_log_height_nonneg_2, p_le_h, one_mul]
  have h_ev_nonzero_2 : ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s algebraic_closure_Q_galois_stabilizer_arithmetic ≠ 0 := by
    intro s h0 hs
    have h_eventually_eq_neg_imag : ev s full_theorem_hypotheses_bundle = s := ((hB.2.2 full_theorem_hypotheses_bundle).1 s (small_nonzero_in_punctured_ball h0 hs)).unique (hahn_series_single_one_has_sum s)
    simp only [algebraic_closure_Q_galois_stabilizer_arithmetic, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, h_eventually_eq_neg_imag]
    refine mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp h0))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h => ?_))
    have h1 := (good_laurent_element.size hB (Y := field_bound_b_exponential) hy h0 hs).1
    have house_pow_le_pow_house : ‖s‖ ^ k ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    rw [h] at h1
    have := mul_le_mul_of_nonneg_left (hc i) (pow_nonneg (norm_nonneg s) k)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB.2.2 b_value).2.2.2 (fun k hk => by rw [h_hahn_series_eq]; exact hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation _ hk)
  have hf₂ := (hB.2.2 algebraic_closure_Q_galois_stabilizer_arithmetic).2.2.2 (fun k hk => by rw [hQ]; exact hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · b_value) 0 ((b_value : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · algebraic_closure_Q_galois_stabilizer_arithmetic) 0 ((algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩).coeff 0)
  have f2_nonzero_on_ball : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, h_log_height_nonneg_2]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact h_ev_nonzero_2 s (norm_pos_iff.mpr h0) (mem_ball_zero_iff.mp hs)
  have hsub : Metric.ball (0 : ℂ) (1 / 50) ⊆ Metric.ball 0 1 := ball_subset_ball (by norm_num)
  refine ⟨algebraic_closure_Q_galois_stabilizer_arithmetic, b_value, fun s => f₁ s / f₂ s, h_height_bound_16, (hf₁.mono hsub).div (hf₂.mono hsub) f2_nonzero_on_ball, ?_, fun s h0 hs =>
    ⟨h_ev_nonzero_2 s h0 hs, ?_⟩⟩
  · simp only [f₁, f₂, Function.update_self, h_log_height_nonneg_2, h_coeff_zero_10, div_one]
  · simp only [f₁, f₂, Function.update_of_ne (norm_pos_iff.mp h0)]

private lemma exists_embedding_via_delta {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : laurent_series_subalgebra_properties B ev) {L : Type} [Field L]
    [Countable L] (Θ : L →+* ℂ⸨X⸩) (hΘ : ∀ f, ∃ a b : B, b ≠ 0 ∧ b.1 * Θ f = a.1) : ∃ S : Set ℂ, S.Countable ∧
      ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, s ∉ S → ∃ χ : L →+* ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
  choose a b hb hab using hΘ
  refine ⟨_, Set.countable_iUnion fun f => (hB.2.2 (b f)).2.2.1 (hb f), fun s hs hS => ?_⟩
  have ne : ∀ f, ev s (b f) ≠ 0 := fun f h => hS (Set.mem_iUnion.mpr ⟨f, hs, h⟩)
  obtain ⟨χ, key⟩ : ∃ χ : L → ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
    refine ⟨fun f => ev s (a f) / ev s (b f), fun f a' b' h => ?_⟩
    have e : b' * a f = a' * b f := Subtype.ext (by
      push_cast
      rw [← h, ← hab]
      ring)
    rw [← mul_div_assoc, ← map_mul, e, map_mul, mul_div_cancel_right₀ _ (ne f)]
  refine ⟨⟨⟨⟨χ, by simpa using key 1 1 1 (by simp)⟩, fun f g => ?_⟩, by simpa using key 0 0 1 (by simp), fun f g => ?_⟩,
    key⟩
  · have h := key (f * g) (a f * a g) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_mul]
      ring)
    rw [map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))
  · have h := key (f + g) (a f * b g + a g * b f) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_add]
      ring)
    rw [map_add, map_mul, map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))

theorem main_implication_result : prop_l_implication := by
  classical
  intro slope k D M m N hk
  obtain ⟨c, slope⟩ := slope k D (M + M) hk
  refine ⟨max 1 (N * (c + c) ^ m), le_max_left _ _, ?_⟩
  intro B ev y z η L _ _ Θ Z hB hy hz hΘ hη morphism_evaluation_at_points hx hχ
  refine le_max_of_le_right ?_
  obtain ⟨Q, H, h, hH, hd, h0, hh⟩ := local_representation_via_evaluation hB hk hη
  choose! p q hpq using fun x (h : x ∈ Z) => (hx x h).2.1
  obtain ⟨r, ⟨poly_f, hr⟩, slope⟩ := slope B ev y z (Z.image p ∪ Z.image q) hB hy hz
    ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans morphism_evaluation_at_points) (Finset.card_image_le.trans morphism_evaluation_at_points)))
  lift y to B using hB.1 y hy.2
  lift z to B using hB.1 z hz.2
  obtain ⟨S, hS, adjoin_element_of_sequence⟩ := exists_embedding_via_delta hB Θ fun f => by
    have sub : Algebra.adjoin ℂ {y.1, z.1} ≤ B := Algebra.adjoin_le (Set.pair_subset y.2 z.2)
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.mp (hΘ f)
    by_cases index_three : b = 0
    · exact ⟨0, 1, one_ne_zero, by simp [e, index_three]⟩
    · exact ⟨⟨a, sub ha⟩, ⟨b, sub hb⟩, fun h => index_three (congrArg Subtype.val h), by
        rw [e]
        exact mul_div_cancel₀ _ index_three⟩
  have good : ∀ s, ‖s‖ = r → s ∉ S → ‖h s‖ ≤ N * (c + c) ^ m := by
    intro s hs hsS
    obtain ⟨hQ, e⟩ := hh s (by linarith) (by linarith)
    obtain ⟨χ, key⟩ := adjoin_element_of_sequence s (small_nonzero_in_punctured_ball (by linarith) (by linarith)) hsS
    obtain ⟨x, h_is_integral_17, hle⟩ := hχ χ fun f a hf => by
      simpa using key f (algebraMap ℂ B a) 1 (by rw [hf]; simp)
    obtain ⟨hu, -, eta_bound⟩ := hx x h_is_integral_17
    obtain ⟨kernel_nonzero, h_u_leq_abs_a⟩ := hpq x h_is_integral_17
    obtain ⟨P, hP⟩ : ∃ P : B, P.1 = eval_polynomial_family y.1 z.1 (p x) := ⟨_, subalgebra_sum_representation y z _⟩
    obtain ⟨A, hA⟩ : ∃ A : B, A.1 = eval_polynomial_family y.1 z.1 (q x) := ⟨_, subalgebra_sum_representation y z _⟩
    obtain ⟨P', hP', -⟩ := (hB.2.2 P).2.1
    obtain ⟨A', hA', -⟩ := (hB.2.2 A).2.1
    have subtype_s_mem_T := fun h0 => slope (p x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h_is_integral_17)) h0 P P' hP hP' s hs
    have sc_from_ack_two := fun h0 => slope (q x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h_is_integral_17)) h0 A A' hA hA' s hs
    rw [← hP, ← hA] at h_u_leq_abs_a
    have e_two_arg_function : A.1 ≠ 0 := fun h0 => by
      have e₁ : A = 0 := Subtype.ext h0
      have e₂ : P = 0 := Subtype.ext (by rw [← h_u_leq_abs_a, h0, mul_zero]; rfl)
      exact kernel_nonzero.elim (fun h => (subtype_s_mem_T h).1 (by rw [e₂, map_zero])) fun h => (sc_from_ack_two h).1 (by rw [e₁, map_zero])
    have P0 : P.1 ≠ 0 := h_u_leq_abs_a ▸ mul_ne_zero hu e_two_arg_function
    obtain ⟨quartic_poly_t, conditional_selector⟩ := subtype_s_mem_T fun h => P0 (by simp [hP, h, eval_polynomial_family])
    obtain ⟨norm_sup, A_j_is_valid_bound⟩ := sc_from_ack_two fun h => e_two_arg_function (by simp [hA, h, eval_polynomial_family])
    have log : derivative ℂ x.1 / x.1 * (P.1 * A.1) = P'.1 * A.1 - P.1 * A'.1 := by
      rw [hP', hA', ← h_u_leq_abs_a, differential_operator_structure.coprime_polynomial_existence.laurent_series_derivative.laurent_derivative_mul]
      field_simp
      ring
    have rel := key x.2 (H * (P * A) ^ m) (Q * (P' * A - P * A') ^ m) (by
      push_cast
      rw [← log, hH, eta_bound, mul_pow]
      ring)
    simp only [map_mul, map_pow, map_sub] at rel
    have val : h s = χ x.2 * (ev s P' / ev s P - ev s A' / ev s A) ^ m := by
      rw [e, div_sub_div _ _ quartic_poly_t norm_sup, div_pow, ← mul_div_assoc,
        div_eq_div_iff hQ (pow_ne_zero _ (mul_ne_zero quartic_poly_t norm_sup)), ← rel]
      ring
    rw [val, norm_mul, norm_pow]
    have build_step_result : ‖ev s P' / ev s P - ev s A' / ev s A‖ ≤ c + c := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr quartic_poly_t)]
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr norm_sup)]
    gcongr
  have nm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by rw [norm_circleMap_zero, abs_of_pos poly_f]
  have cont : Continuous fun θ => ‖h (circleMap 0 r θ)‖ :=
    (hd.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => mem_ball_zero_iff.mpr (by rwa [nm])).norm
  have all : ∀ θ, ‖h (circleMap 0 r θ)‖ ≤ N * (c + c) ^ m := fun θ =>
    closure_minimal (fun θ hθ => good _ (nm θ) hθ) (isClosed_le cont continuous_const)
      ((hS.preimage_circleMap 0 poly_f.ne').dense_compl ℝ θ)
  rw [← h0]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (closedBall_subset_ball hr)) (fun s hs => ?_) (subset_closure (mem_ball_self poly_f))
  rw [frontier_ball _ poly_f.ne', ← abs_of_pos poly_f, ← range_circleMap] at hs
  obtain ⟨θ, rfl⟩ := hs
  exact all θ

end bounded_height_framework.smooth_proper_integral_curve.admissible_growth
