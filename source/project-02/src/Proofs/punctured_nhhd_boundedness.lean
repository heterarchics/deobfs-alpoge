import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace main_theorem_holds_4

theorem punctured_nhhood_eventually_implies_ball {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ ε > (0 : ℝ), ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s hs hlt => h (by simpa [dist_zero_right] using hlt) hs⟩

theorem eventually_in_punctured_nbhd_set {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_disk e r := by
  have h1 : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 0) := by
    have := (show Continuous fun s : ℂ => ‖s‖ ^ e by fun_prop).tendsto (0 : ℂ)
    simpa [zero_pow he.ne'] using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually_lt_const hr)]
    with s hs hlt
  exact ⟨hs, hlt⟩

theorem nonpositive_if_unbounded_near_zero {X : Type} {σ : ℂ → X} {ψ : X → ℝ} {b K : ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ψ (σ s) ≤ K) (hb : log_growth_condition_height_bound_conjectures_3 σ ψ (-b)) : b ≤ 0 := by
  obtain ⟨c, hc⟩ := hb
  by_contra hpos
  push_neg at hpos
  have ht : Tendsto (fun s : ℂ => (2 * b) * Real.log ‖s‖) (𝓝[≠] (0 : ℂ)) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by linarith)
  obtain ⟨s, h1, h2, h3⟩ := (hc.and (hK.and (ht.eventually_lt_atBot (-c - K)))).exists
  have hl : Real.log (‖s‖ ^ 2) = 2 * Real.log ‖s‖ := by rw [Real.log_pow]; norm_num
  rw [hl] at h1
  have := (abs_le.mp h1).1
  nlinarith

theorem sum_of_terms_equals_squared {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} (sieve_nonzero_cond : C.cardinality_delta_norm_bounds = C'.cardinality_delta_norm_bounds) (hE : C.global_zeta_properties)
    (h_k_exists : C'.global_zeta_properties) (hc : ∀ j w : ℕ, C.c j w = C'.c j w) : C = C' := by
  have hf : C.f = C'.f := by
    funext j
    ext n
    by_cases hn : n + j < 0
    · have h1 := hE j (n + j) hn
      have h2 := h_k_exists j (n + j) hn
      simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at h1 h2
      rw [h1, h2]
    · push_neg at hn
      have h := hc j (n + j).toNat
      rw [Int.toNat_of_nonneg hn] at h
      simpa only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] using h
  cases C
  cases C'
  simp only [step_function_structure_matrix_step_filtration_foundations.mk.injEq]
  exact ⟨sieve_nonzero_cond, hf⟩

theorem bounded_holomorphic_is_constant (f_is_additive : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n}
    (hU : U.connected_branch_chart) {f : X → ℂ} (hf : U.monodromy_around_circle f) {M : ℝ} (hM : ∀ x ∈ U.Ω, ‖f x‖ ≤ M) :
    ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, f x = f x' := by
  classical
  set d := U.degree_2
  let g : Fin (d + 1) → X → ℂ := fun m x => if x ∈ U.Ω then f x ^ (m : ℕ) else 0
  have hg : ∀ m, g m ∈ U.bounded_function_subalgebra (((0 : ℕ) : ℝ) • U.α) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro O σ hσ
      refine ((hf O σ hσ).pow (m : ℕ)).congr fun ξ hξ => ?_
      simp [g, (hσ.2.2 ξ hξ).1]
    · intro x hx
      simp [g, hx]
    · refine ⟨max M 1 ^ (2 * d), fun x hx => ?_⟩
      simp only [g, if_pos hx, Nat.cast_zero, zero_smul, Pi.zero_apply, Real.exp_zero, mul_one]
      rw [norm_pow, ← pow_mul]
      calc ‖f x‖ ^ ((m : ℕ) * 2) ≤ max M 1 ^ ((m : ℕ) * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans (le_max_left _ _)) _
        _ ≤ max M 1 ^ (2 * d) :=
            pow_le_pow_right₀ (le_max_right _ _) (by have := m.is_lt; omega)
  have hfin := f_is_additive.chart_growth_finiteness n X U hU.1
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (((0 : ℕ) : ℝ) • U.α) := by
    rw [Nat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨-, infimum_related_value, -⟩ := hfin.2 _ h_cong_lift
  have := infimum_related_value
  have hdim : Module.finrank ℂ (Submodule.span ℂ (U.bounded_function_subalgebra (((0 : ℕ) : ℝ) • U.α))) ≤ d := by
    have := hfin.1 0
    simpa [dim] using this
  let v : Fin (d + 1) → Submodule.span ℂ (U.bounded_function_subalgebra (((0 : ℕ) : ℝ) • U.α)) :=
    fun m => ⟨g m, Submodule.subset_span (hg m)⟩
  have hnot : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have complex_sign_to_zmod2 : ∀ x ∈ U.Ω, ∑ m, a m * f x ^ (m : ℕ) = 0 := by
    intro x hx
    have := congrArg (fun w : Submodule.span ℂ (U.bounded_function_subalgebra (((0 : ℕ) : ℝ) • U.α)) =>
      (w : X → ℂ) x) ha
    simpa [v, g, hx, Finset.sum_apply] using this
  set P : ℂ[X] := ∑ m : Fin (d + 1), Polynomial.monomial (m : ℕ) (a m) with h_p_def_4
  have hP : P ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h
    simpa [h_p_def_4, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have bounded_integral_power_and_root : ∀ x ∈ U.Ω, f x ∈ {z : ℂ | P.IsRoot z} := by
    intro x hx
    simpa [h_p_def_4, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using complex_sign_to_zmod2 x hx
  intro x hx x' hx'
  exact hU.2.isPreconnected.constant_of_mapsTo (Polynomial.finite_setOfPred_isRoot hP).isDiscrete
    ((f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1).2.2.2.2.2.1 f hf) (fun y hy => bounded_integral_power_and_root y hy) hx hx'

theorem local_boundedness_implies_global_bound {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (hE : U.chart_parametrization_condition β e σ r) {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f)
    (hb : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖f (σ i s)‖ ≤ M) :
    ∃ M, ∀ x ∈ U.Ω, ‖f x‖ ≤ M := by
  obtain ⟨hr, hroots, h_log_bound_14, huniq⟩ := hE
  choose M hM using hb
  choose ε hε epsilon_le_eps_mul using fun i => punctured_nhhood_eventually_implies_ball (hM i)
  set S : Finset ℝ := insert r (Finset.univ.image fun i => ε i ^ e i) with hS
  have nonempty_set : S.Nonempty := Finset.insert_nonempty _ _
  set t := S.min' nonempty_set with ht
  have htS : t ∈ S := Finset.min'_mem _ _
  have h_t_pos : 0 < t := by
    rw [hS, Finset.mem_insert, Finset.mem_image] at htS
    rcases htS with h | ⟨i, -, h⟩
    · rw [h]; exact hr
    · rw [← h]; exact pow_pos (hε i) _
  have pred_trace : t ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have h_mem_ioo : ∀ i, t ≤ ε i ^ e i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have box_extension_bound : ∀ x ∈ U.Ω, (t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t) → ‖f x‖ ≤ ∑ i, |M i| := by
    intro x hx hA
    have hA' : r⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
        ‖U.p x 0 - b‖ < r := by
      rcases hA with h | ⟨b, corollary_Q, hb⟩
      · exact Or.inl (lt_of_le_of_lt (inv_anti₀ h_t_pos pred_trace) h)
      · exact Or.inr ⟨b, corollary_Q, lt_of_lt_of_le hb pred_trace⟩
    obtain ⟨⟨i, s⟩, ⟨h_pow, hsx⟩, -⟩ := huniq x hx hA'
    obtain ⟨explicit_5x5_matrix, hβ, -, hσ⟩ := h_log_bound_14 i
    have hpx : U.p x 0 = branch_map (β i) (e i) s := by rw [← hsx]; exact (hσ s h_pow).2
    have hs0 : s ≠ 0 := h_pow.1
    have hsr : ‖s‖ ^ e i < r := h_pow.2
    have h_sqrt_pos_2 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.mpr hs0) _
    have hst : ‖s‖ ^ e i < t := by
      rcases h_bounded_height_9 : β i with _ | index_three
      · rw [h_bounded_height_9] at hpx
        simp only [branch_map, Option.elim] at hpx
        have hn : ‖U.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hpx, norm_inv, norm_pow]
        rcases hA with h | ⟨b, corollary_Q, hb⟩
        · rw [hn] at h
          exact (inv_lt_inv₀ h_t_pos h_sqrt_pos_2).mp h
        · exfalso
          have h1 := (hroots b corollary_Q).1
          have h2 := norm_sub_norm_le (U.p x 0) b
          have h3 : r⁻¹ < ‖U.p x 0‖ := by rw [hn]; exact (inv_lt_inv₀ hr h_sqrt_pos_2).mpr hsr
          linarith
      · rw [h_bounded_height_9] at hpx
        simp only [branch_map, Option.elim] at hpx
        have h_beta_three := hβ index_three h_bounded_height_9
        have hn : ‖U.p x 0 - index_three‖ = ‖s‖ ^ e i := by rw [hpx, add_sub_cancel_left, norm_pow]
        rcases hA with h | ⟨b, corollary_Q, hb⟩
        · exfalso
          have h1 := (hroots index_three h_beta_three).1
          have h2 := norm_sub_norm_le (U.p x 0) index_three
          have h3 : r⁻¹ ≤ t⁻¹ := inv_anti₀ h_t_pos pred_trace
          linarith
        · by_cases h_place_height_2 : b = index_three
          · rw [← hn, ← h_place_height_2]; exact hb
          · exfalso
            have h1 := (hroots index_three h_beta_three).2 b corollary_Q h_place_height_2
            have h2 := norm_sub_le_norm_sub_add_norm_sub b (U.p x 0) index_three
            rw [norm_sub_rev b (U.p x 0)] at h2
            linarith
    have h_second_component_3 : ‖s‖ < ε i :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (hε i).le explicit_5x5_matrix.ne').mp (lt_of_lt_of_le hst (h_mem_ioo i))
    have := epsilon_le_eps_mul i s hs0 h_second_component_3
    rw [hsx] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))
  obtain ⟨-, a, coeffs_vanish_under_g, index_membership⟩ := hf
  let F : ℂ → ℝ := fun z => ‖MvPolynomial.eval (fun _ : Fin 1 => z) U.Δ‖
  have hFc : Continuous F :=
    ((MvPolynomial.continuous_eval U.Δ).comp (continuous_pi fun _ => continuous_id)).norm
  let K' : Set ℂ := closedBall 0 t⁻¹ ∩
    ⋂ b ∈ {b : ℂ | MvPolynomial.eval (fun _ : Fin 1 => b) U.Δ = 0}, {z : ℂ | t ≤ ‖z - b‖}
  have hKc : IsCompact K' := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun b _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨δ, hδ, h_delta_lower_bound⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ K', δ ≤ F z := by
    rcases K'.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      rw [h] at hz
      simp at hz
    · obtain ⟨z0, norm_nonneg_z, exists_orthogonal_nilpotent_element⟩ := hKc.exists_isMinOn h hFc.continuousOn
      refine ⟨F z0, norm_pos_iff.mpr fun h0 => ?_, fun z hz => isMinOn_iff.mp exists_orthogonal_nilpotent_element z hz⟩
      have := (mem_iInter₂.mp norm_nonneg_z.2) z0 h0
      simp only [Set.mem_setOf_eq, sub_self, norm_zero] at this
      linarith
  refine ⟨max (∑ i, |M i|) (|coeffs_vanish_under_g| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) / δ ^ a),
    fun x hx => ?_⟩
  by_cases hA : t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t
  · exact (box_extension_bound x hx hA).trans (le_max_left _ _)
  · push_neg at hA
    obtain ⟨h1, h2⟩ := hA
    have hpx : U.p x = fun _ => U.p x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hmem : U.p x 0 ∈ K' :=
      ⟨mem_closedBall_zero_iff.mpr h1, mem_iInter₂.mpr fun b hb => h2 b hb⟩
    have h_delta_orthogonality : δ ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ := by rw [hpx]; exact h_delta_lower_bound _ hmem
    have h_sum_nonneg_3 : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (U.p x) ≤ t⁻¹ ^ 2 := by
      simp only [squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (pow_pos hδ a)]
    calc ‖f x‖ * δ ^ a ≤ ‖f x‖ * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h_delta_orthogonality a) (norm_nonneg _)
      _ = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ := mul_comm _ _
      _ ≤ coeffs_vanish_under_g * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := index_membership x hx
      _ ≤ |coeffs_vanish_under_g| * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
      _ ≤ |coeffs_vanish_under_g| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (abs_nonneg _)

end main_theorem_holds_4

theorem main_theorem_holds_4 : box_twist_to_constant_coefficient_via_growth_bound := by
  unfold box_twist_to_constant_coefficient_via_growth_bound constant_coefficient_on_domain
  intro f_is_additive defect_at_b g X _ U C G ψ hV hN h_measure_bound_4 x hx x' hx'
  obtain ⟨k, β, e, σ, r, hE⟩ := f_is_additive.two_element_finset X U hV.1
  obtain ⟨b, v, hsum, hi⟩ := defect_at_b g X U C G ψ k β e σ r hV.1 hE hN
  obtain ⟨K, hK⟩ := h_measure_bound_4
  have hb : ∀ i, b i ≤ 0 := by
    intro i
    refine main_theorem_holds_4.nonpositive_if_unbounded_near_zero (K := K) ?_ (hi i).2.1
    obtain ⟨explicit_5x5_matrix, -, -, hσ⟩ := hE.2.2.1 i
    filter_upwards [main_theorem_holds_4.eventually_in_punctured_nbhd_set explicit_5x5_matrix hE.1] with s hs
    simpa using hK _ (hσ s hs).1
  have frame_derivative_formula : ∀ i, v i = 0 := by
    have h1 : ∑ i, v i ≤ 0 := hsum.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Finset.sum_nonpos fun i _ => hb i))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hi i).1)).mp
      (le_antisymm h1 (Finset.sum_nonneg fun i _ => (hi i).1))
    exact fun i => h2 i (Finset.mem_univ i)
  have hconst : ∀ j w : ℕ, (C x).c j w = (C x').c j w := by
    intro j w
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ ≤ M := by
      intro i
      obtain ⟨M, hM⟩ := (hi i).2.2 j w
      refine ⟨M, ?_⟩
      filter_upwards [hM, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs0 hs1
      rw [frame_derivative_formula i, add_zero] at hs
      have h1 : 1 ≤ ‖s‖ ^ ((w : ℝ) * b i) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hs0)
          (mem_ball_zero_iff.mp hs1).le
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hb i))
      exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans hs
    obtain ⟨M, hM⟩ := main_theorem_holds_4.local_boundedness_implies_global_bound hE (hN.weakly_differentiable_of_norm_bounded j w) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    exact main_theorem_holds_4.bounded_holomorphic_is_constant f_is_additive hV (hN.weakly_differentiable_of_norm_bounded j w).1 hM x hx x' hx'
  exact main_theorem_holds_4.sum_of_terms_equals_squared ((hN.fibre x).2.2.2.1.trans (hN.fibre x').2.2.2.1.symm)
    (hN.fibre x).2.1 (hN.fibre x').2.1 hconst

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
