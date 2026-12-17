module
public import Proofs.valuation_height_framework
public import Proofs.schwarz_lemma_weight_bounds
public import Proofs.monotone_property_growth_bounds
public import Proofs.degree_bound_growth_iterate
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift Real

namespace finsupp_height_abc

variable {F : Type} [Field F] [NumberField F]

theorem finsupp_sum_eq_finset_sum_finsupp_height_abc {f : theory_with_continuous_lub F → ℝ} {S : Set (theory_with_continuous_lub F)} (hS : S.Finite)
    (h : ∀ w, w ∉ S → f w = 0) :
    ∑ᶠ w, f w = ∑ w ∈ hS.toFinset, f w :=
  finsum_eq_sum_of_support_subset f fun w hw => by
    rw [Set.Finite.coe_toFinset]
    by_contra hn
    exact hw (h w hn)

theorem log_height_as_finsupp_sum (hPL : product_formula_axiom) {ι : Type} [Fintype ι] (y : ι → F) :
    (fun w : theory_with_continuous_lub F => Real.log (⨆ i, w.norm (y i))).support.Finite ∧
      ∑ᶠ w : theory_with_continuous_lub F, Real.log (⨆ i, w.norm (y i)) = logHeight y := by
  obtain ⟨hm, -, hp, -, hH⟩ := hPL F
  by_cases hy : y = 0
  · have h0 : ∀ w : theory_with_continuous_lub F, Real.log (⨆ i, w.norm (y i)) = 0 := fun w => by
      have : ∀ i, w.norm (y i) = 0 := fun i => (hm w (y i) (y i)).2.2.2.1.mpr (by simp [hy])
      simp [this]
    refine ⟨Set.finite_empty.subset fun w hw => (hw (h0 w)).elim, ?_⟩
    rw [finsum_congr h0, finsum_zero, hy, logHeight_zero]
  · refine ⟨?_, (hH ι y hy).symm⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have : Nonempty ι := ⟨i₀⟩
    refine (Set.finite_iUnion fun i : {i // y i ≠ 0} => (hp (y i) i.2).1).subset fun w hw => ?_
    by_contra hn
    have hn' : ∀ i, y i ≠ 0 → w.norm (y i) = 1 := fun i hi => by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    apply hw
    have hle : ∀ i, w.norm (y i) ≤ 1 := fun i => by
      by_cases hi : y i = 0
      · rw [(hm w (y i) (y i)).2.2.2.1.mpr hi]
        exact zero_le_one
      · exact (hn' i hi).le
    have h1 : (⨆ i, w.norm (y i)) = 1 :=
      le_antisymm (ciSup_le hle) (le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (hn' i₀ hi₀).ge)
    simp [h1]

theorem log_bound_support_finite (hPL : product_formula_axiom) (R : ℕ+) :
    (fun w : theory_with_continuous_lub F => Real.log (w.bound R)).support.Finite := by
  obtain ⟨-, -, hp, -⟩ := hPL F
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  exact (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [theory_with_continuous_lub.bound, h1, inv_one, max_self, Real.log_one])

theorem finsupp_sum_eq_weighted (hC : height_bound_specialization.bad_place_height_formula) (P : Pair) (y : Fin (P.M + 1) → F) :
    ∑ᶠ w, place_weight_height_bound_valuation_framework P y w = finrank ℚ F * P.height_from_valuations y := by
  classical
  have hsub : (fun w => place_weight_height_bound_valuation_framework P y w).support ⊆ Set.range Sum.inr := fun w hw => by
    by_contra hn
    apply hw
    show place_weight_height_bound_valuation_framework P y w = 0
    unfold place_weight_height_bound_valuation_framework
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, boolean_component_weight, _⟩ => hn ⟨v, boolean_component_weight.symm⟩)
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have left_cancellation_x : ∀ s : ℝ, (finrank ℚ F : ℝ) * (s / finrank ℚ F) = s := fun s => by field_simp
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range Sum.inr)
      (by rw [Set.univ_inter]; exact (Set.inter_eq_right.mpr hsub).symm), finsum_mem_range Sum.inr_injective,
    (hC P F y).1, left_cancellation_x]
  refine finsum_congr fun v => ?_
  rw [finsum_eq_if]
  by_cases h : height_bound_specialization.bad_finite_place_condition P y v
  · have h' : ∃ v', (Sum.inr v : theory_with_continuous_lub F) = .inr v' ∧ height_bound_specialization.bad_finite_place_condition P y v' := ⟨v, rfl, h⟩
    unfold place_weight_height_bound_valuation_framework
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · have h' : ¬ ∃ v', (Sum.inr v : theory_with_continuous_lub F) = .inr v' ∧ height_bound_specialization.bad_finite_place_condition P y v' := by
      rintro ⟨v', boolean_component_weight, h''⟩
      cases boolean_component_weight
      exact h h''
    unfold place_weight_height_bound_valuation_framework
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem support_finite (hC : height_bound_specialization.bad_place_height_formula) (P : Pair) (y : Fin (P.M + 1) → F)
    (h : ∃ j, aeval y (P.g j) ≠ 0) : (fun w => place_weight_height_bound_valuation_framework P y w).support.Finite :=
  (((hC P F y).2.2 h).image Sum.inr).subset fun w hw => by
    classical
    by_contra hn
    apply hw
    show place_weight_height_bound_valuation_framework P y w = 0
    unfold place_weight_height_bound_valuation_framework
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, boolean_component_weight, hm⟩ => hn ⟨v, hm, boolean_component_weight.symm⟩)

omit [NumberField F] in
theorem nonvanishing_under_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) {z : pointed_stalk_hom P.K F}
    (hz : exponent_bound_membership (G (G g)) (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ G (G g) := (hG.lower_tail_sup g).le.trans (hG.lower_tail_sup (G g)).le
  have hx : ∀ b, P.x b ∈ z.A := fun b => hz _ (schwarz_lemma_height_bounds.property_monotone_degree_transcendence_basis_existence_3_3 hg (hP.2.2.1 b))
  have hq : bounded_rational_expression g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have ha : bounded_dependence_with_constant (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hS.2.1 ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩ g (Fin (P.M + 1))).1 P.x _ hP.2.2.1 hq
  have := (schwarz_lemma_height_bounds.valuation_nonzero_on_units_height_bound_algebraic_independence_2 hG hS hP.2.1 hz ha hj).2.2.2
  rwa [(error_bound_with_log_factor.valuation_val_aeval z P.x hx (P.g j)).2] at this

end finsupp_height_abc

namespace finsupp_height_abc

theorem iterate_G_polynomial_bounds {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g ≤ G^[3] g ∧ G (G^[3] g) ≤ G' g ∧ 2 * (g + 1) * G g ≤ G^[3] g ∧ 2 * (g + 1) * g ≤ G' g ∧
      G g ≤ G' g ∧ G (G g) ≤ G' g ∧ 2 * (G (G^[3] g)).factorial + 1 ≤ G' g := by
  have hG := hL.1
  have a1 : 2 ≤ G^[1] g := by
    have := hG.g_lower_bound_linear g
    simp only [Function.iterate_one]
    omega
  have a2 : g + 1 ≤ G^[1] g := hG.iterate_g_sum_bound 1 g
  have a3 : 2 * (g + 1) ≤ G^[2] g := hG.entropy_subadditive a1 a2
  have a_le_t_minus_invR_times_J_with_Q : G g ≤ G^[2] g := hG.up (i := 1) (by simp) (by norm_num)
  have ackermann_bound_by_A : g ≤ G^[2] g := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g
  have exponential_size_bound : G (G^[3] g) ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).ge
  have product_le_exponential : (G (G^[3] g)).factorial ≤ G^[5] g := hG.factorial_le_iterate_succ_iterate_growth_coefficient exponential_size_bound
  have card_le_two_pow_threshold : 2 ≤ G^[5] g := hG.up a1 (by norm_num)
  have complex_expression_le_bound : 2 * (G (G^[3] g)).factorial ≤ G^[6] g := hG.entropy_subadditive card_le_two_pow_threshold product_le_exponential
  have bound_le_two_pow_threshold : 1 ≤ G^[6] g := hG.up (le_trans (by norm_num : 1 ≤ 2) a1) (by norm_num)
  exact ⟨hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 g, hL.le exponential_size_bound (by norm_num), hG.entropy_subadditive a3 a_le_t_minus_invR_times_J_with_Q, hL.le (hG.entropy_subadditive a3 ackermann_bound_by_A) (by norm_num),
    hL.le (i := 1) (by simp) (by norm_num), hL.le (i := 2) (Function.iterate_succ_apply' G 1 g).ge (by norm_num),
    hL.le (hG.c_plus_8_le_C complex_expression_le_bound bound_le_two_pow_threshold) (by norm_num)⟩

end finsupp_height_abc

open finsupp_height_abc in
theorem lift_preserves_height_property : finsupp_height_abc := by
  intro hPL hC G G' hL hS h_weighted_homog_sum h_analytic_3 e err formally_smooth g P T m k N f h_witness_44 hD hf rational_in_zmultiples_implies_zero F _ _ z hz
  have hG := hL.1
  obtain ⟨hg1, one_le_g_g, hc1, norm_inv_two_complex_le_one, h_thousand_le, h_iterate_monotone, hfac⟩ := iterate_G_polynomial_bounds hL g
  generalize G^[3] g = g₁ at hg1 one_le_g_g hc1 hfac
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  have h_z_in_analytic : ∀ {l : ℕ}, l ≤ G' g → exponent_bound_membership l (P.x ∘ T) z := fun hl =>
    schwarz_lemma_height_bounds.condition_antitone_in_exponent (hl.trans (Nat.le_add_left _ _)) hz
  have h_good_index_bound : good_index_and_degree_bound g₁ P T m k f :=
    ⟨error_bound_with_log_factor.pair_bound_monotone hg1 h_witness_44.1, h_witness_44.2.1.trans hg1, fun i => error_bound_with_log_factor.approx_monotone_in_bound_v2 hg1 (h_witness_44.2.2 i)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : theory_with_continuous_lub F → ℝ := fun w => Real.log (⨆ i, w.norm (z.val (f i)))
  set a2 : theory_with_continuous_lub F → ℝ := fun w => Real.log (⨆ b, w.norm (z.val (P.x b)))
  set c : theory_with_continuous_lub F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : theory_with_continuous_lub F → ℝ := fun w => place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w
  set B : theory_with_continuous_lub F → ℝ := fun w => Real.log (w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g₁)))
  have hloc : ∀ w : theory_with_continuous_lub F, ∃ u, matrix_submodule_retraction (G g₁) P T u ∧ a1 w - k * a2 w ≤
      m * (Real.log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u) + mt w) + B w +
        c w / ((g₁ : ℝ) + 1) := fun w => h_analytic_3 g₁ P T m k N f h_good_index_bound hD hf rational_in_zmultiples_implies_zero F z w (h_z_in_analytic one_le_g_g)
  obtain ⟨-, h_second_component⟩ := h_weighted_homog_sum g P T m k N f h_witness_44 hD
  obtain ⟨hcf, hcs⟩ := h_second_component F z (h_z_in_analytic h_thousand_le)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have imaginary_part_inequality : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := log_height_as_finsupp_sum hPL (z.val ∘ f)
  have main_implication_one_holds_number_theoretic_transfer : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) := log_height_as_finsupp_sum hPL (z.val ∘ P.x)
  have support_finite_3 : mt.support.Finite := support_finite hC P _ (nonvanishing_under_bound hG hS h_witness_44.1 (h_z_in_analytic h_iterate_monotone))
  have h_sum_eq_weighted : ∑ᶠ w, mt w = finrank ℚ F * P.height_from_valuations (z.val ∘ P.x) := finsupp_sum_eq_weighted hC P _
  have hBf : B.support.Finite := log_bound_support_finite hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine schwarz_lemma_height_bounds.log_height_nonneg_schwarz_lemma_height_bounds hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, error_bound_with_log_factor.field_val_agrees_with_phi z (one_mem _)]
    exact map_one z.φ
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have h_finite_2 : S.Finite := (((imaginary_part_inequality.1.union main_implication_one_holds_number_theoretic_transfer.1).union hcf).union support_finite_3).union hBf
  have norm_nonneg_z : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ h_finite_2.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_2 fun w hw => (norm_nonneg_z w hw).1]
    exact imaginary_part_inequality.2
  have e2 : ∑ w ∈ h_finite_2.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_2 fun w hw => (norm_nonneg_z w hw).2.1]
    exact main_implication_one_holds_number_theoretic_transfer.2
  have eval_rename_sum_inr_eq_aeval_map : ∑ w ∈ h_finite_2.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_2 fun w hw => (norm_nonneg_z w hw).2.2.1]
    exact hcs'
  have bounded_rational_projection_from_linear_map : ∑ w ∈ h_finite_2.toFinset, mt w = finrank ℚ F * P.height_from_valuations (z.val ∘ P.x) := by
    rw [← finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_2 fun w hw => (norm_nonneg_z w hw).2.2.2.1]
    exact h_sum_eq_weighted
  have bounded_height_and_index_main_implication : ∑ w ∈ h_finite_2.toFinset, B w = 2 * finrank ℚ F * Real.log ((G g₁).factorial : ℝ) := by
    rw [← finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_2 fun w hw => (norm_nonneg_z w hw).2.2.2.2]
    exact hN _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have ha : (G g : ℝ) / (g₁ + 1) ≤ 1 / (2 * (g + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((2 * (g + 1) * G g : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hc1
    push_cast at this
    nlinarith
  have ha0 : 0 ≤ (G g : ℝ) / (g₁ + 1) := by positivity
  have hgp : (1 : ℝ) ≤ G' g := by
    have := (hG.lower_tail_sup g).trans_le h_thousand_le
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have half_r_s_eq : 1 / (2 * ((g : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  set partial_sum_of_derivative_norms := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set matrix_product_identity_implication := P.height_from_valuations (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  set E := err (G' g) (finrank ℚ F) (Real.log |(discr F : ℝ)|)
  set a : ℝ := (G g : ℝ) / (g₁ + 1)
  have degree_bound_eq_2 : (∑ w ∈ h_finite_2.toFinset, c w) / ((g₁ : ℝ) + 1) ≤ a * d + a * X := by
    have : a * ((g₁ : ℝ) + 1) = G g := div_mul_cancel₀ _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc ∑ w ∈ h_finite_2.toFinset, c w ≤ G g * (d + X) := eval_rename_sum_inr_eq_aeval_map
      _ = (a * ((g₁ : ℝ) + 1)) * (d + X) := by rw [this]
      _ = (a * d + a * X) * ((g₁ : ℝ) + 1) := by ring
  have coeff_abs_le_x : a * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right ha hX
  have h_deriv_continuous_2 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | floor_log_pos
  ·
    right
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ h_finite_2.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ h_finite_2.toFinset, (B w + c w / ((g₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        rw [hm0, zero_mul, zero_add] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, bounded_height_and_index_main_implication] at hsum
    have nonvanishing_log_representation : Real.log ((G g₁).factorial : ℝ) ≤ (G g₁).factorial := by
      have := Real.log_le_sub_one_of_pos (x := ((G g₁).factorial : ℝ)) (by positivity)
      linarith
    have w_factorial_bound : 2 * ((G g₁).factorial : ℝ) + 1 ≤ G' g := by exact_mod_cast hfac
    have hdl : d * (2 * Real.log ((G g₁).factorial : ℝ)) ≤ d * (2 * (G g₁).factorial) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h_ad_le_d : a * d ≤ 1 * d := mul_le_mul_of_nonneg_right (ha.trans half_r_s_eq) hd.le
    have hfd : d * (2 * (G g₁).factorial + 1) ≤ d * G' g := mul_le_mul_of_nonneg_left w_factorial_bound hd.le
    have hX2 : 1 / (2 * ((g : ℝ) + 1)) * X ≤ 1 / (g + 1) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [div_le_div_iff₀ (by positivity) hg0]
      linarith
    have key : partial_sum_of_derivative_norms ≤ (k + 1 / (g + 1)) * X + G' g * d := by linarith
    simp only [hm0, zero_mul, zero_div, zero_add]
    rw [div_le_iff₀ hd]
    calc partial_sum_of_derivative_norms ≤ (k + 1 / (g + 1)) * X + G' g * d := key
      _ = (k + 1 / (g + 1)) * (X / d * d) + G' g * d := by rw [h_deriv_continuous_2]
      _ = _ := by ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast floor_log_pos
    have hM : (0 : ℝ) < m := by linarith
    rcases formally_smooth (G' g) P T (error_bound_with_log_factor.pair_bound_monotone ((hG.lower_tail_sup g).le.trans h_thousand_le) h_witness_44.1) hD F z
      (schwarz_lemma_height_bounds.condition_antitone_in_exponent (Nat.le_add_right _ _) hz) with hex | bilinear_form_sub_left
    · exact Or.inl hex
    right
    set ℓ : theory_with_continuous_lub F → ℝ := fun w => (a1 w - k * a2 w - c w / ((g₁ : ℝ) + 1)) / m - mt w with h_has_deriv_at
    have nonneg_l : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := norm_nonneg_z w hw
      simp only [h_has_deriv_at, h1, h2, h3, h4]
      ring
    have orthogonality : ℓ.support.Finite := h_finite_2.subset fun w hw => by
      by_contra hn
      exact hw (nonneg_l w hn)
    have hbound : ∀ w : theory_with_continuous_lub F, ∃ u : Fin P.n → P.K, (∀ i, bounded_dependence_with_constant (G' g) (P.x ∘ T) (u i)) ∧
        P.determinant_ratio u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u) +
          Real.log (w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main (G' g))) := by
      intro w
      obtain ⟨u, ⟨hu, left_kernel_of_one_minus_eps⟩, hw⟩ := hloc w
      refine ⟨u, fun i => schwarz_lemma_height_bounds.property_monotone_degree_transcendence_basis_existence_3_3 one_le_g_g (hu i), left_kernel_of_one_minus_eps, ?_⟩
      have hB1 : 1 ≤ w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g₁)) := (hb w _ 1).1
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have h_lin_form_bound : B w ≤ Real.log (w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main (G' g))) :=
        Real.log_le_log (by linarith) (schwarz_lemma_height_bounds.bound_monotone_in_exponent_schwarz_lemma_height_bounds hPL w one_le_g_g)
      have b_le_approximation : Real.log (w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main (G' g))) ≤ Real.log (w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main (G' g))) * m :=
        le_mul_of_one_le_right (hB0.trans h_lin_form_bound) hM1
      simp only [h_has_deriv_at]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := bilinear_form_sub_left ℓ orthogonality hbound
    rw [finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_2 nonneg_l] at hl
    have hsplit : ∑ w ∈ h_finite_2.toFinset, ℓ w =
        (partial_sum_of_derivative_norms - k * X - (∑ w ∈ h_finite_2.toFinset, c w) / ((g₁ : ℝ) + 1)) / m - d * matrix_product_identity_implication := by
      rw [← e1, ← e2, ← bounded_rational_projection_from_linear_map]
      simp only [h_has_deriv_at, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsplit] at hl
    have q_bracket_bound : partial_sum_of_derivative_norms - k * X - (∑ w ∈ h_finite_2.toFinset, c w) / ((g₁ : ℝ) + 1) ≤
        (d * matrix_product_identity_implication + 1 / ((G' g : ℝ) + 1) * X + E) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((G' g : ℝ) + 1) ≤ 1 / (2 * (g + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (g + 1) * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast norm_inv_two_complex_le_one
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := h_witness_44.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((g : ℝ) + 1))]
    have b_bound : (m : ℝ) / ((G' g : ℝ) + 1) * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have h_dvd_count : 1 / ((G' g : ℝ) + 1) * X * m = (m : ℝ) / ((G' g : ℝ) + 1) * X := by ring
    have h_ad_le_d : a * d ≤ G' g * d := mul_le_mul_of_nonneg_right ((ha.trans half_r_s_eq).trans hgp) hd.le
    have hh : 1 / (2 * ((g : ℝ) + 1)) + 1 / (2 * ((g : ℝ) + 1)) = 1 / (g + 1) := by
      rw [← add_div, div_eq_div_iff (by positivity) hg0.ne']
      ring
    have h_linear_combine : 1 / (2 * ((g : ℝ) + 1)) * X + 1 / (2 * ((g : ℝ) + 1)) * X = 1 / (g + 1) * X := by
      rw [← add_mul, hh]
    have key : partial_sum_of_derivative_norms ≤ m * matrix_product_identity_implication * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := by linarith
    have h_div_mul_cancel : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc partial_sum_of_derivative_norms ≤ m * matrix_product_identity_implication * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := key
      _ = m * matrix_product_identity_implication * d + (k + 1 / (g + 1)) * (X / d * d) + m * E / d * d + G' g * d := by rw [h_deriv_continuous_2, h_div_mul_cancel]
      _ = _ := by ring

end bounded_height_framework.height_bound_valuation_framework
