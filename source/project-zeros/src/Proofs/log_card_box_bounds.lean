module

public import Proofs.box_character_product
public import Proofs.multidimensional_sieve_approximation
public import Proofs.entropy_support_bounds
public import Proofs.finsum_list_independence
public import Proofs.error_bound_power_decay
public import Proofs.tower_sum_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.log_sum_and_norm_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

theorem log_card_box_product {σ : Type} [Fintype σ] [DecidableEq σ] (Q N : σ → ℕ) [∀ α, NeZero (Q α)]
    [∀ α, NeZero (N α)] :
    Real.log (Fintype.card (Box Q × Box N)) = ∑ α, Real.log (Q α) + ∑ α, Real.log (N α) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card]
  have hQ : ((∏ α, Q α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (Q α))
  have hN : ((∏ α, N α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (N α))
  rw [Nat.cast_mul, Real.log_mul hQ hN, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α)),
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]

theorem log_N_le_log_Q {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ]
    [DecidableEq σ] {e : root_continuity_and_factorization Pl h_pl_type σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q Hc) (α : σ) :
    Real.log (N α) ≤ Real.log (Q α) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_bound_submodule_2 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
  exact Real.log_le_log valuation_bound_submodule_2 (le_trans (le_mul_of_one_le_right valuation_bound_submodule_2.le (one_le_pow₀ analytic_approx)) (hC.q_lower_bound α))

theorem squared_norm_bound_by_log_sum {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type]
    [Fintype σ] [DecidableEq σ] {e : root_continuity_and_factorization Pl h_pl_type σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q Hc)
    (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {Γ : Type} {B' : product_finite_type → Box Q} {Z : product_finite_type → Box N} (h_omega_bound_2 : uniform_random_variable (shifted_pair B' Z)) {V : product_finite_type → Γ}
    (hV : measurable_wrt V (shifted_pair B' Z)) : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  rw [norm_sq_W_eq_H (h_omega_bound_2.1.pair_relation_base hV)]
  refine ((entropy_deterministic_map h_omega_bound_2.1 hV).trans_eq h_omega_bound_2.H).trans ?_
  rw [log_card_box_product]
  have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_N_le_log_Q hC α
  linarith

theorem main_combined_bounds_log_sum_and_norm_bounds (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      norm_from_origin ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 ≤ sum_st_diagonal sc.n st + (sc.T ^ c₁)⁻¹ ∧
      norm_from_origin ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y (shifted_pair B' Z)) ^ 2 ≤
        2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ ∧
      norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e 0 Z) (zmod_from_box_at_up e 0 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) ∧
      norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e 1 Z) (zmod_from_box_at_up e 1 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  obtain ⟨cF, hF⟩ := spectral_character_approximation.encoding_fiber_decomposition.main_upper_bound_theorem (c₁ + 10)
  refine ⟨cF, ?_⟩
  intro c hc w sc g hR _ Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC J u _ B' Z h_omega_bound_2
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hp : sc.T ^ c₁ * sc.T ≤ sc.T ^ (c₁ + 10) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ analytic_approx (by norm_num)) (by positivity)
  have hδ : (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ sc.T * (sc.T ^ c₁ * sc.T)⁻¹ :=
          mul_le_mul hcard (inv_anti₀ (by positivity) hp) (by positivity) valuation_subring_integral.le
      _ = (sc.T ^ c₁)⁻¹ := by rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', mul_one]
  set congruence_vanishing_with_moment_data : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)) := fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with h_fin_family
  set X : product_finite_type → Box Q := fun o => zmod_shift_add (B' o) (Z o) with h_deriv_continuous
  have hX : uniform_random_variable X := matrix_word_data.composition_preserves_property_predicate_height_bounds box_pair_to_product_map (shifted_pair B' Z) h_omega_bound_2
  set Y : product_finite_type → Box Q := fun o => e.rel_update u (X o) with h_diff_at_4
  have hY : uniform_random_variable Y := matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) X hX
  have hU : ∀ α, uniform_random_variable fun o => Y o α := fun α => (indep_pi_iff.mp hY).1 α
  have apply_extension : (lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X = spectral_character_approximation.encoding_fiber_decomposition.finsum_list (Finset.univ : Finset σ).toList (fun α => (congruence_vanishing_with_moment_data α).Y (fun o => Y o α)) := rfl
  have hsq : norm_from_origin ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X) ^ 2 = ∑ α, norm_from_origin ((congruence_vanishing_with_moment_data α).Y (fun o => Y o α)) ^ 2 := by
    rw [apply_extension, spectral_character_approximation.encoding_fiber_decomposition.binary_product_norm_squared hY _ (fun α => (congruence_vanishing_with_moment_data α).mean _ (hU α)) (fun α => (congruence_vanishing_with_moment_data α).fix _ (hU α)) _
      (Finset.nodup_toList _), Finset.sum_map_toList]
  have h1 : norm_from_origin ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X) ^ 2 ≤ sum_st_diagonal sc.n st + (sc.T ^ c₁)⁻¹ := by
    rw [hsq]
    calc ∑ α, norm_from_origin ((congruence_vanishing_with_moment_data α).Y (fun o => Y o α)) ^ 2
        ≤ ∑ α, (weighted_integral_sum_additive_combinatorics_sieve sc.n (st α) (st α) + (sc.T ^ (c₁ + 10))⁻¹) :=
          Finset.sum_le_sum fun α _ => hF c hc w sc g hR (J α) _ (hU α)
      _ = sum_st_diagonal sc.n st + Fintype.card σ * (sc.T ^ (c₁ + 10))⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      _ ≤ sum_st_diagonal sc.n st + (sc.T ^ c₁)⁻¹ := by linarith
  have hP : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ^ 2 = ∑ α, Real.log (Q α) :=
    spectral_character_approximation.global_zeta_properties.security_energy_estimates.box_volume_squared_equals_log_sum w B' Z h_omega_bound_2
  have det_function_exists : (box_char_mul_prod e congruence_vanishing_with_moment_data u N).Y (shifted_pair B' Z) =
      (lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' := rfl
  have h2 : norm_from_origin ((box_char_mul_prod e congruence_vanishing_with_moment_data u N).Y (shifted_pair B' Z)) ^ 2 ≤
      2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ := by
    rw [det_function_exists, one_smul]
    have ha := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X)
    have hb := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    have hle : norm_from_origin ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
        norm_from_origin ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X) + norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := by
      have h := op_lipschitz ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') 0 0
      rw [op_zero_right] at h
      exact h
    have hs : norm_from_origin ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ^ 2 ≤
        (norm_from_origin ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X) + norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) ^ 2 :=
      pow_le_pow_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hle 2
    nlinarith [sq_nonneg (norm_from_origin ((lift_zmod_to_box e congruence_vanishing_with_moment_data u).Y X) - norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'))]
  have h_sum_elim_eq : ∀ v : ℤ, measurable_wrt (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B')) (shifted_pair B' Z) := fun v o o' h => by
    have hB : B' o = B' o' := congrArg Prod.fst h
    have one_point_weighted_sum_probabilistic_independence_bounds : Z o = Z o' := congrArg Prod.snd h
    show (zmod_from_box_at_up e v Z o, zmod_from_box_at_up e v B' o) = (zmod_from_box_at_up e v Z o', zmod_from_box_at_up e v B' o')
    unfold zmod_from_box_at_up
    rw [hB, one_point_weighted_sum_probabilistic_independence_bounds]
  exact ⟨h1, h2, squared_norm_bound_by_log_sum hC w h_omega_bound_2 (h_sum_elim_eq 0), squared_norm_bound_by_log_sum hC w h_omega_bound_2 (h_sum_elim_eq 1)⟩

theorem entropy_bound_by_card_times_m {σ : Type} [Fintype σ] {n m : ℕ} {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, decreasing_truncated_sequence_prop m (st α))
    (hle : ∀ α j μ, st α j μ ≤ 1) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) : sum_st_diagonal n st ≤ Fintype.card σ * m := by
  have cross_product_proportionality : ∀ α j, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ ≤ 1 := by
    intro α j
    set hi' := max lo hi with log_ratio_bound_snd
    have h_bound_70 : lo ≤ hi' := le_max_left _ _
    have hg : Integrable ((Set.Icc lo hi').indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi') =>
        (ne_of_gt (hlo.trans_le hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi').indicator (fun μ : ℝ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (st α j μ).2 (st α j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : st α j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hlo.le.trans hx.1)) μ
            · have hs := hsupp α j μ h
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi' from ⟨hs.1, hs.2.trans (le_max_right _ _)⟩)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have imaginary_part_inequality : (st α j μ : ℝ) ≤ 1 := by exact_mod_cast hle α j μ
              have ha0 : (0 : ℝ) ≤ st α j μ := (st α j μ).2
              dsimp only
              rw [div_eq_mul_inv]
              calc (st α j μ : ℝ) * st α j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi' / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.2 (show Set.Icc lo hi' ⊆ Set.Ioi 0 from fun x hx => hlo.trans_le hx.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h_bound_70,
            integral_inv_of_pos hlo (hlo.trans_le h_bound_70)]
      _ ≤ hi' / lo - 1 := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le h_bound_70) hlo)
      _ ≤ 1 := by
          have u_pow_pos : hi' ≤ 19 / 10 * lo := max_le (by linarith) hhi
          have : hi' / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
          linarith
  have opaque_proposition_forwarding : ∀ α j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ = 0 := by
    intro α j hj
    simp [(hst α).2.2.2 j hj]
  have hα : ∀ α, weighted_integral_sum_additive_combinatorics_sieve n (st α) (st α) ≤ m := by
    intro α
    unfold weighted_integral_sum_additive_combinatorics_sieve
    calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∑ j ∈ Finset.range n, (if j < m then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact cross_product_proportionality α j
          · rw [opaque_proposition_forwarding α j (not_lt.1 h)]
      _ = (((Finset.range n).filter (· < m)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ m := by
          have : ((Finset.range n).filter (· < m)) ⊆ Finset.range m := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range m).le
  unfold sum_st_diagonal
  calc ∑ α, weighted_integral_sum_additive_combinatorics_sieve n (st α) (st α) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => hα α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem scalar_mul_additivity_and_vanishing :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
    ∀ lam : ℝ≥0,
      lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z) ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B') =
          lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B')) ∧
        w.approximation_sequence (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B'))) (sc.G / 2) (sc.G ^ 20) (sc.G ^ 4)⁻¹ := by
  refine ⟨30, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC B' Z h_omega_bound_2 v _ lam
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hR.2.2.2.1
  have power_inequality : sc.T ^ 30 ≤ sc.G := by
    calc sc.T ^ 30 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) one_le_exp_beta) c
      _ ≤ sc.G := hG
  obtain ⟨-, -, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_omega_bound_2
  have hgV : measurable_wrt (zmod_from_box_at_up e v Z) Z := fun o o' h => by
    show zmod_from_box_at_up e v Z o = zmod_from_box_at_up e v Z o'
    unfold zmod_from_box_at_up
    rw [h]
  have h_ideal_eq_span : measurable_wrt (zmod_from_box_at_up e v B') B' := fun o o' h => by
    show zmod_from_box_at_up e v B' o = zmod_from_box_at_up e v B' o'
    unfold zmod_from_box_at_up
    rw [h]
  have h_f_property : measurable_wrt (zmod_from_box_at_up e v Z) (shifted_pair B' Z) := fun o o' h => hgV o o' (congrArg Prod.snd h)
  have h_measurable_7 : measurable_wrt (zmod_from_box_at_up e v B') (shifted_pair B' Z) := fun o o' h => h_ideal_eq_span o o' (congrArg Prod.fst h)
  have hind : Indep (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B') := h_ae_linear.symm.mono hgV h_ideal_eq_span
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_sum_zero : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 / 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ sc.T ^ 2 / 2 := by nlinarith
  have sum_nonneg_2 : H (shifted_pair B' Z) ≤ sc.T ^ 2 := by
    rw [h_omega_bound_2.H, log_card_box_product]
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_N_le_log_Q hC α
    linarith
  have hA := spectral_character_approximation.global_zeta_properties.approximation_bounds_3.tower_sum_and_bound w (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B') (h_omega_bound_2.1.pair_relation_base h_f_property)
    (h_omega_bound_2.1.pair_relation_base h_measurable_7) hind hT power_inequality ((entropy_deterministic_map h_omega_bound_2.1 h_f_property).trans sum_nonneg_2) ((entropy_deterministic_map h_omega_bound_2.1 h_measurable_7).trans sum_nonneg_2) 0
    (by simp only [NNReal.coe_zero]; exact pow_nonneg (by linarith [sc.t_upper_bound]) 3)
  refine ⟨?_, hA.2⟩
  rw [(indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hind).1, smul_dist_add]

end spectral_character_approximation.global_zeta_properties.log_sum_and_norm_bounds
