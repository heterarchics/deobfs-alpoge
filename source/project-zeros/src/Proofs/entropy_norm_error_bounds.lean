module
public import Proofs.box_character_product
public import Proofs.multidimensional_sieve_approximation
public import Proofs.character_sum_smooth_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.entropy_norm_error_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

theorem cone_indicator_cardinality_bound {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop m a) (h1 : ∀ j μ, a j μ ≤ 1) {lo hi : ℝ}
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hs : ∀ j μ, a j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    weighted_integral_sum_additive_combinatorics_sieve n a a ≤ m * Real.log (hi / lo) := by
  have hL : 0 ≤ Real.log (hi / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  have key : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ ≤ Real.log (hi / lo) := by
    intro j
    have hg : Integrable ((Set.Icc lo hi).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi) =>
        (ne_of_gt (lt_of_lt_of_le hlo hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a j μ).2 (a j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_trans hlo.le hx.1)) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs j μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have imaginary_part_inequality : (a j μ : ℝ) ≤ 1 := by exact_mod_cast h1 j μ
              rw [div_eq_mul_inv]
              calc (a j μ : ℝ) * a j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            show Set.Ioi (0 : ℝ) ∩ Set.Icc lo hi = Set.Icc lo hi from
              Set.inter_eq_right.mpr fun μ hμ => lt_of_lt_of_le hlo hμ.1, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlh, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hlh)]
  have zero : ∀ j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ = 0 := by
    intro j hj
    simp [ha.2.2.2 j hj]
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rcases le_or_gt n m with hnm | hmn
  · calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range n, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = n * Real.log (hi / lo) := by simp
      _ ≤ m * Real.log (hi / lo) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hL
  · rw [← Finset.sum_subset (Finset.range_mono hmn.le) fun j _ hj => zero j (by simpa using hj)]
    calc ∑ j ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range m, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = m * Real.log (hi / lo) := by simp

theorem norm_sq_bound_card_times_m_plus_one {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} {m : ℕ} {lo hi : ℝ} (J : ∀ α, w.field_sieve_data sc (Q α) (st α))
    (hst : ∀ α, decreasing_truncated_sequence_prop m (st α)) (h1 : ∀ α j μ, st α j μ ≤ 1)
    (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (he : 100 * sc.e * sc.T ≤ 1) (V : product_finite_type → Box Q) (hV : uniform_random_variable V) :
    norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y V) ^ 2 ≤ Fintype.card σ * ((m : ℝ) + 1) := by
  have hBc := (indep_pi_iff (E := fun α ω => V ω α)).1 hV
  have h_aux_6 : ∀ α, (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => V o α) ∈ zero_valued_set w.A (fun o => V o α) :=
    fun α => ⟨(J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ (hBc.1 α), (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ (hBc.1 α)⟩
  have P : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y V) ^ 2 =
      ∑ α, norm_from_origin ((J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => V o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact zmod_equidistribution_main.independence_norm_misc.prod_sum_2 hBc.2 h_aux_6 h_aux_6
  have h_bdd_support : Real.log (hi / lo) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlo hlh) hlo)
    have h2 : hi / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  have reindex_valuation : ∀ α, norm_from_origin ((J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => V o α) ^ 2 ≤ (m : ℝ) + 1 := by
    intro α
    have e1 : norm_from_origin ((J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => V o α) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (st α) (st α) ≤
        100 * sc.e * sc.T := (abs_le.1 (additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w (J α) (hBc.1 α))).2
    have e2 := cone_indicator_cardinality_bound (n := sc.n) (hst α) (h1 α) hlo hlh (hs α)
    have eval_rename_sum_inr_eq_aeval_map : (m : ℝ) * Real.log (hi / lo) ≤ m := by
      have := mul_le_mul_of_nonneg_left h_bdd_support (Nat.cast_nonneg (α := ℝ) m)
      linarith
    linarith
  rw [P]
  calc ∑ α, norm_from_origin ((J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => V o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => reindex_valuation α
    _ = Fintype.card σ * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_add_sq_le_two_norm_sq {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ^ 2 ≤ 2 * norm_from_origin x ^ 2 + 2 * norm_from_origin y ^ 2 := by
  rw [norm_sq_expansion]
  have h := le_abs_self (inner_product_form x y)
  have h' := inner_le_norm_mul_norm_normed_cone_structure_3 x y
  nlinarith [sq_nonneg (norm_from_origin x - norm_from_origin y)]

theorem entropy_of_box_equals_log_sum {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {B : product_finite_type → Box Q}
    (hB : uniform_random_variable B) : H B = ∑ α, Real.log (Q α) := by
  rw [uniform_random_variable.H hB, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  exact Real.log_prod fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α))

theorem main_three_way_error_bound (hS : uniform_nonempty_property) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi → 1 ≤ lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      norm_from_origin ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 ≤
                       4 * Fintype.card σ * (m + Θ + 1) ∧
        norm_from_origin ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z)) ^ 2 ≤ 4 * Fintype.card σ * (m + Θ + 1) ∧
        norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) ^ 2 ≤
          4 * Fintype.card σ * (m + Θ + 1) := by
  refine ⟨2, fun c hc w sc g hR _ => ?_⟩
  intro Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hlh h_lo_le_one Θ h_m_le_theta h_qp_pair J u _ B' Z h_omega_bound_2
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hc
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : sc.e * sc.T ≤ sc.T⁻¹ := by
      calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h3) valuation_subring_integral.le
        _ = sc.T⁻¹ := by field_simp
    have h5 : sc.T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
    linarith
  have h_sigma_exists : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_cast_nonneg_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) h_m_le_theta
  have hlo : (0 : ℝ) < lo := by linarith
  have hX1 : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := uniform_random_variable.comp h_omega_bound_2 box_pair_to_product_map
  have hV : uniform_random_variable fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) := uniform_random_variable.comp hX1 (e.box_translation_preserves_uniform_fiber_cardinality u)
  have apply_extension : norm_from_origin ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 ≤
      Fintype.card σ * ((m : ℝ) + 1) :=
    norm_sq_bound_card_times_m_plus_one J hCS.iterative_join hCS.le_one hsupp hhi hlo hlh he _ hV
  have hB' : uniform_random_variable B' := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst h_omega_bound_2
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd h_omega_bound_2
  have hQs : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => h_qp_pair α
      _ = Fintype.card σ * Θ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_val_integrality : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have valuation_bound_submodule_2 : (0 : ℝ) < N α := Nat.cast_pos.mpr (NeZero.pos _)
    have h_continuous_3 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have := hCS.q_lower_bound α
    exact Real.log_le_log valuation_bound_submodule_2 (by nlinarith)
  have h_family_bound : ∑ α, Real.log (N α) ≤ Fintype.card σ * Θ :=
    (Finset.sum_le_sum fun α _ => h_val_integrality α).trans hQs
  have h_alg_closure_result : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ^ 2 ≤ Fintype.card σ * Θ := by
    rw [norm_sq_W_eq_H hB'.1, entropy_of_box_equals_log_sum hB']
    exact hQs
  have hp1 := mul_nonneg h_sigma_exists (Nat.cast_nonneg (α := ℝ) m)
  have hp2 := mul_nonneg h_sigma_exists h_cast_nonneg_4
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  ·
    have hsum := norm_add_sq_le_two_norm_sq ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)))
      ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    rw [one_smul] at hsum
    have hY : (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z) =
        (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
          (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' := rfl
    rw [hY, one_smul]
    linarith
  ·
    have h_linear_indep : measurable_wrt (zmod_from_box_at_index e Z) Z := fun ω ω' h => by
      funext x
      simp only [zmod_from_box_at_index, h]
    have hfB : measurable_wrt (zmod_from_box_at_index e B') B' := fun ω ω' h => by
      funext x
      simp only [zmod_from_box_at_index, h]
    have h1 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [norm_sq_W_eq_H (Loc.pair_relation_base one_point_weighted_sum_probabilistic_independence_bounds.1 h_linear_indep)]
      exact (entropy_deterministic_map one_point_weighted_sum_probabilistic_independence_bounds.1 h_linear_indep).trans (by rw [entropy_of_box_equals_log_sum one_point_weighted_sum_probabilistic_independence_bounds]; exact h_family_bound)
    have h2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [norm_sq_W_eq_H (Loc.pair_relation_base hB'.1 hfB)]
      exact (entropy_deterministic_map hB'.1 hfB).trans (by rw [entropy_of_box_equals_log_sum hB']; exact hQs)
    have h3 := norm_add_sq_le_two_norm_sq (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B'))
    linarith

end spectral_character_approximation.global_zeta_properties.entropy_norm_error_bounds
