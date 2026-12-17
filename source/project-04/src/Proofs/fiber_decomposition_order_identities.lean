import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace main_conditional_implication_result

theorem det_differentiable_of_entries_differentiable {κ : Type} [Fintype κ] [DecidableEq κ] {M : ℂ → Matrix κ κ ℂ} {t : ℂ}
    (h : ∀ a b, DifferentiableAt ℂ (fun u => M u a b) t) :
    DifferentiableAt ℂ (fun u => (M u).det) t := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => h _ _

theorem pow_tendsto_zero_at_punctured_nhds {n : ℤ} (hn : 0 < n) :
    Tendsto (fun u : ℂ => u ^ n) (𝓝[≠] 0) (𝓝 0) := by
  lift n to ℕ using hn.le
  have hn' : n ≠ 0 := by exact_mod_cast hn.ne'
  simp only [zpow_natCast]
  have h := (continuous_pow n : Continuous fun u : ℂ => u ^ n).tendsto 0
  rw [zero_pow hn'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_shift_pole {f : ℂ → ℂ} {z c : ℂ} {N : ℤ}
    (h : Tendsto (fun u => f (z + u) / u ^ N) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t => f t / (t - z) ^ N) (𝓝[≠] z) (𝓝 c) := by
  have h1 : Tendsto (fun t : ℂ => t - z) (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    ·       exact ((continuous_sub_right z).tendsto' z 0 (sub_self z)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht => sub_ne_zero.2 ht
  refine (h.comp h1).congr fun t => ?_
  simp only [Function.comp_apply, add_sub_cancel]

theorem pow_sum_eq_prod_pow_valuation_height_bounds_5 {ι : Type} {Z : Finset ι} (N : ι → ℤ) {u : ℂ} (hu : u ≠ 0) :
    ∏ z ∈ Z, u ^ N z = u ^ ∑ z ∈ Z, N z := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

theorem order_balance_identity (D : ℂ → ℂ) (Z : Finset ℂ) (N : ℂ → ℤ) (W M : ℤ)
    (hD : ∀ t ∉ Z, DifferentiableAt ℂ D t ∧ D t ≠ 0)
    (hz : ∀ z ∈ Z, ∃ c ≠ 0, Tendsto (fun u => D (z + u) / u ^ N z) (𝓝[≠] 0) (𝓝 c))
    (hinf : ∃ c ≠ 0, Tendsto (fun u : ℂ => u ^ W * D u⁻¹ / u ^ M) (𝓝[≠] 0) (𝓝 c)) :
    W = M + ∑ z ∈ Z, N z := by
  classical
  choose! c hc0 hct using hz
  obtain ⟨sup_of_set_or_bot, h_inf_bound, sup_or_bot_witness⟩ := hinf
  set P : ℂ → ℂ := fun t => ∏ z ∈ Z, (t - z) ^ N z with h_p_def_3
  set Q : ℂ → ℂ → ℂ := fun z t => ∏ z' ∈ Z.erase z, (t - z') ^ N z' with q_zero_eq
  set G : ℂ → ℂ := fun t => if t ∈ Z then c t / Q t t else D t / P t with h_zero
  have hPQ : ∀ z ∈ Z, ∀ t, P t = (t - z) ^ N z * Q z t := fun z hz t =>
    (Finset.mul_prod_erase Z (fun z' => (t - z') ^ N z') hz).symm
  have hP0 : ∀ t ∉ Z, P t ≠ 0 := fun t ht =>
    Finset.prod_ne_zero_iff.2 fun z hz => zpow_ne_zero _ (sub_ne_zero.2 fun h => ht (h ▸ hz))
  have h_log_height_nonneg_2 : ∀ z, Q z z ≠ 0 := fun z =>
    Finset.prod_ne_zero_iff.2 fun z' hz' =>
      zpow_ne_zero _ (sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hz' h.symm)
  have h_divides : ∀ t ∉ Z, DifferentiableAt ℂ P t := fun t ht =>
    DifferentiableAt.fun_finsetProd fun z hz =>
      (differentiableAt_id.sub_const z).zpow
        (Or.inl (by simp only [id, sub_ne_zero]; rintro rfl; exact ht hz))
  have one_minus_eps_commutes_with_ad : ∀ z, ContinuousAt (Q z) z := fun z =>
    (DifferentiableAt.fun_finsetProd fun z' hz' => (differentiableAt_id.sub_const z').zpow
      (Or.inl (by
        simp only [id, sub_ne_zero]; rintro rfl
        exact Finset.ne_of_mem_erase hz' rfl))).continuousAt
  have eventually_eq_ratio : ∀ t ∉ Z, G =ᶠ[𝓝 t] fun t => D t / P t := fun t ht => by
    filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds ht] with t' ht'
    have ht'' : t' ∉ Z := ht'
    simp only [h_zero, ht'', ↓reduceIte]
  have h_diff_at_4 : ∀ t ∉ Z, DifferentiableAt ℂ G t := fun t ht =>
    ((hD t ht).1.div (h_divides t ht) (hP0 t ht)).congr_of_eventuallyEq (eventually_eq_ratio t ht)
  have h_log_height_bound_10 : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact h_diff_at_4 z hz
    set s : Set ℂ := (↑(Z.erase z) : Set ℂ)ᶜ
    have hs : s ∈ 𝓝 z :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have evaluation_property : ∀ t ∈ s, t ≠ z → t ∉ Z := fun t height_one_spectrum_of_maximal h_height_pair_u_one t_le_z =>
      height_one_spectrum_of_maximal (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h_height_pair_u_one, t_le_z⟩))
    have h1 : DifferentiableOn ℂ G (s \ {z}) := fun t ht =>
      (h_diff_at_4 t (evaluation_property t ht.1 ht.2)).differentiableWithinAt
    have h2 : ContinuousAt G z := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have h_last_component_6 : G z = c z / Q z z := by simp only [h_zero, hz, ↓reduceIte]
      rw [h_last_component_6]
      have hlim := (tendsto_shift_pole (hct z hz)).div
        ((one_minus_eps_commutes_with_ad z).tendsto.mono_left nhdsWithin_le_nhds) (h_log_height_nonneg_2 z)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with t ht height_one_spectrum_of_maximal
      have t_le_z : t ∉ Z := evaluation_property t height_one_spectrum_of_maximal ht
      simp only [Pi.div_apply, h_zero, t_le_z, ↓reduceIte, hPQ z hz t, div_div]
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
      ⟨h1, h2⟩).differentiableAt hs
  have h_min_spec : ∀ t, G t ≠ 0 := by
    intro t
    by_cases ht : t ∈ Z
    · simp only [h_zero, ht, ↓reduceIte]; exact div_ne_zero (hc0 t ht) (h_log_height_nonneg_2 t)
    · simp only [h_zero, ht, ↓reduceIte]; exact div_ne_zero (hD t ht).2 (hP0 t ht)
  set S : ℤ := ∑ z ∈ Z, N z
  set K : ℤ := M + S - W
  set R : ℂ → ℂ := fun u => ∏ z ∈ Z, (1 - z * u) ^ N z with r_def
  have h_transform_set : Tendsto R (𝓝[≠] 0) (𝓝 1) := by
    have : ContinuousAt R 0 := (DifferentiableAt.fun_finsetProd fun z _ =>
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul z)).zpow
        (Or.inl (by simp))).continuousAt
    have h := this.tendsto
    simp only [r_def, mul_zero, sub_zero, one_zpow, Finset.prod_const_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h_combined_conditions : (↑Z : Set ℂ)ᶜ ∈ Bornology.cobounded ℂ :=
    Bornology.isBounded_def.1 (Set.Finite.isBounded Z.finite_toSet)
  have aeval_height_bound_height_valuation_bounds : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ({0}ᶜ : Set ℂ) ∧ u⁻¹ ∈ (↑Z : Set ℂ)ᶜ :=
    eventually_mem_nhdsWithin.and (Filter.tendsto_inv₀_nhdsNE_zero.eventually h_combined_conditions)
  have h_tendsto_7 : Tendsto (fun u => G u⁻¹ / u ^ K) (𝓝[≠] 0) (𝓝 sup_of_set_or_bot) := by
    have h := sup_or_bot_witness.div h_transform_set one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [aeval_height_bound_height_valuation_bounds] with u hu
    have hu0 : u ≠ 0 := hu.1
    have h_matroid_basis : u⁻¹ ∉ Z := hu.2
    simp only [Pi.div_apply]
    have surj_witness : P u⁻¹ = (u ^ S)⁻¹ * R u := by
      simp only [h_p_def_3, r_def, S]
      rw [← pow_sum_eq_prod_pow_valuation_height_bounds_5 N hu0, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [← inv_zpow, ← mul_zpow]
      congr 1
      field_simp
    simp only [h_zero, h_matroid_basis, ↓reduceIte, surj_witness, K]
    rw [zpow_sub₀ hu0, zpow_add₀ hu0]
    rcases eq_or_ne (R u) 0 with hR | hR
    · simp [hR]
    · have h1 := zpow_ne_zero W hu0
      have h2 := zpow_ne_zero M hu0
      have h3 := zpow_ne_zero S hu0
      field_simp
  have h_inv_tendsto : Tendsto (fun t : ℂ => t⁻¹) (Filter.cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded'
  have hK : K = 0 := by
    rcases lt_trichotomy K 0 with hK | hK | hK
    · exfalso
      have h1 : Tendsto (fun u => (G u⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        have h := (h_tendsto_7.inv₀ h_inf_bound).mul (pow_tendsto_zero_at_punctured_nhds (neg_pos.2 hK))
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        rw [inv_div, zpow_neg]
        have := zpow_ne_zero K hu0
        field_simp
      have h2 : Tendsto (fun t => (G t)⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
        refine (h1.comp h_inv_tendsto).congr fun t => ?_
        simp only [Function.comp_apply, inv_inv]
      exact inv_ne_zero (h_min_spec 0) ((h_log_height_bound_10.inv h_min_spec).apply_eq_of_tendsto_cocompact 0 h2)
    · exact hK
    · exfalso
      have h1 : Tendsto (fun u => G u⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        have h := h_tendsto_7.mul (pow_tendsto_zero_at_punctured_nhds hK)
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        have := zpow_ne_zero K hu0
        field_simp
      have h2 : Tendsto G (Filter.cocompact ℂ) (𝓝 0) := by
        refine (h1.comp h_inv_tendsto).congr fun t => ?_
        simp only [Function.comp_apply, inv_inv]
      exact h_min_spec 0 (h_log_height_bound_10.apply_eq_of_tendsto_cocompact 0 h2)
  simp only [K] at hK
  omega

end main_conditional_implication_result

namespace main_conditional_implication_result

theorem mem_pullback_fiber_finset_iff {X : Type} {C : structure_with_polynomial_data X 1} {t : ℂ} {x : X} :
    x ∈ C.fiber_of_p (fun _ => t) ↔ x ∈ C.Ω ∧ C.p x 0 = t := by
  simp only [structure_with_polynomial_data.fiber_of_p, mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine and_congr_right fun _ => ⟨fun h => by rw [h], fun h => funext fun i => ?_⟩
  rw [Subsingleton.elim i 0, h]

theorem root_in_ball_of_small_norm {e : ℕ} {r : ℝ} {s u : ℂ} (he : 0 < e) (hu : u ≠ 0) (nonvanishing_on_closed_ball : ‖u‖ < r)
    (hs : s ^ e = u) : s ∈ punctured_disk e r := by
  refine ⟨fun h => hu (by rw [← hs, h, zero_pow he.ne']), ?_⟩
  rw [← norm_pow, hs]
  exact nonvanishing_on_closed_ball

theorem tsum_indicator_chart_fiber {X : Type} {C : structure_with_polynomial_data X 1} {k : ℕ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X}
    (valuation_adic_condition : Fin k → Prop) [DecidablePred valuation_adic_condition] (t u : ℂ) (hfin : (C.fiber_of_p (fun _ => t)).Finite)
    (hA : ∀ i, valuation_adic_condition i → ∀ s, s ^ e i = u → σ i s ∈ C.fiber_of_p (fun _ => t))
    (hB : ∀ x ∈ C.fiber_of_p (fun _ => t), ∃ i s, valuation_adic_condition i ∧ s ^ e i = u ∧ σ i s = x)
    (hC : ∀ i j s s', valuation_adic_condition i → valuation_adic_condition j → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s')
    (g : X → ℂ) :
    ∑ᶠ x ∈ C.fiber_of_p (fun _ => t), g x =
      ∑ i : {i // valuation_adic_condition i}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u}, g (σ i.1 s) := by
  have hT : C.fiber_of_p (fun _ => t) = ⋃ i : {i // valuation_adic_condition i}, σ i.1 '' {s | s ^ e i.1 = u} := by
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨i, s, hi, hs, rfl⟩ := hB x hx
      exact ⟨⟨i, hi⟩, s, hs, rfl⟩
    · rintro ⟨i, s, hs, rfl⟩
      exact hA _ i.2 _ hs
  rw [hT, finsum_mem_iUnion, finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun i _ => finsum_mem_image fun s hs s' hs' h => ?_
    exact (hC _ _ _ _ i.2 i.2 hs hs' h).2
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    exact hij (Subtype.ext (hC _ _ _ _ i.2 j.2 hs hs' h.symm).1)
  · intro i
    refine hfin.subset ?_
    rintro x ⟨s, hs, rfl⟩
    exact hA _ i.2 _ hs

theorem fiber_decomp_at_shifted_point {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ}
    {σ : Fin k → ℂ → X} {r : ℝ} (hE : C.chart_parametrization_condition β e σ r) {z u : ℂ}
    (hz : MvPolynomial.eval (fun _ => z) C.Δ = 0) (hu : u ≠ 0) (nonvanishing_on_closed_ball : ‖u‖ < r) :
    (∀ i, β i = some z → ∀ s, s ^ e i = u → σ i s ∈ C.fiber_of_p (fun _ => z + u)) ∧
    (∀ x ∈ C.fiber_of_p (fun _ => z + u), ∃ i s, β i = some z ∧ s ^ e i = u ∧ σ i s = x) ∧
    (∀ i j s s', β i = some z → β j = some z → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s') := by
  obtain ⟨hr, hroots, h_log_bound_10, huniq⟩ := hE
  have hA : ∀ i, β i = some z → ∀ s, s ^ e i = u → σ i s ∈ C.fiber_of_p (fun _ => z + u) := by
    intro i hi s hs
    have theorem_aux := root_in_ball_of_small_norm (h_log_bound_10 i).1 hu nonvanishing_on_closed_ball hs
    refine mem_pullback_fiber_finset_iff.2 ⟨((h_log_bound_10 i).2.2.2 s theorem_aux).1, ?_⟩
    rw [((h_log_bound_10 i).2.2.2 s theorem_aux).2, hi]
    simp only [branch_map, Option.elim, hs]
  have box_extension_bound : ∀ x, C.p x 0 = z + u →
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r :=
    fun x hxp => ⟨z, hz, by rw [hxp, add_sub_cancel_left]; exact nonvanishing_on_closed_ball⟩
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨h_sub_eq, hxp⟩ := mem_pullback_fiber_finset_iff.1 hx
    obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := huniq x h_sub_eq (Or.inr (box_extension_bound x hxp))
    have hp := ((h_log_bound_10 i).2.2.2 s hs).2
    rw [hσ, hxp] at hp
    have orthogonal_bracket_yields_scalar : ‖s ^ e i‖ < r := by rw [norm_pow]; exact hs.2
    have hs0 : s ^ e i ≠ 0 := pow_ne_zero _ hs.1
    rcases hb : β i with _ | b
    · exfalso
      simp only [hb, branch_map, Option.elim] at hp
      have h1 : r⁻¹ < ‖z + u‖ := by
        rw [hp, norm_inv]
        exact (inv_lt_inv₀ hr (norm_pos_iff.2 hs0)).2 orthogonal_bracket_yields_scalar
      have h2 : ‖z + u‖ < r⁻¹ :=
        lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hroots z hz).1])
      linarith
    · simp only [hb, branch_map, Option.elim] at hp
      have commutator_in_r := (h_log_bound_10 i).2.1 b hb
      by_cases hbz : b = z
      · subst hbz
        exact ⟨i, s, hb, add_left_cancel hp.symm, hσ⟩
      · exfalso
        have h1 := (hroots z hz).2 b commutator_in_r hbz
        have h2 : ‖b - z‖ < 2 * r := by
          have : b - z = u - s ^ e i := by linear_combination -hp
          rw [this]
          linarith [norm_sub_le u (s ^ e i)]
        linarith
  · intro i j s s' hi hj hs hs' h
    obtain ⟨h_sub_eq, hxp⟩ := mem_pullback_fiber_finset_iff.1 (hA i hi s hs)
    obtain ⟨p, -, h_exists_u⟩ := huniq _ h_sub_eq (Or.inr (box_extension_bound _ hxp))
    have h1 := h_exists_u (i, s) ⟨root_in_ball_of_small_norm (h_log_bound_10 i).1 hu nonvanishing_on_closed_ball hs, rfl⟩
    have h2 := h_exists_u (j, s') ⟨root_in_ball_of_small_norm (h_log_bound_10 j).1 hu nonvanishing_on_closed_ball hs', h.symm⟩
    have := h1.trans h2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem fiber_decomp_at_inverse {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ}
    {σ : Fin k → ℂ → X} {r : ℝ} (hE : C.chart_parametrization_condition β e σ r) {u : ℂ} (hu : u ≠ 0) (nonvanishing_on_closed_ball : ‖u‖ < r) :
    (∀ i, β i = none → ∀ s, s ^ e i = u → σ i s ∈ C.fiber_of_p (fun _ => u⁻¹)) ∧
    (∀ x ∈ C.fiber_of_p (fun _ => u⁻¹), ∃ i s, β i = none ∧ s ^ e i = u ∧ σ i s = x) ∧
    (∀ i j s s', β i = none → β j = none → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s') := by
  obtain ⟨hr, hroots, h_log_bound_10, huniq⟩ := hE
  have hA : ∀ i, β i = none → ∀ s, s ^ e i = u → σ i s ∈ C.fiber_of_p (fun _ => u⁻¹) := by
    intro i hi s hs
    have theorem_aux := root_in_ball_of_small_norm (h_log_bound_10 i).1 hu nonvanishing_on_closed_ball hs
    refine mem_pullback_fiber_finset_iff.2 ⟨((h_log_bound_10 i).2.2.2 s theorem_aux).1, ?_⟩
    rw [((h_log_bound_10 i).2.2.2 s theorem_aux).2, hi]
    simp only [branch_map, Option.elim, hs]
  have h_det_norm_lower_bound : r⁻¹ < ‖u⁻¹‖ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ hr (norm_pos_iff.2 hu)).2 nonvanishing_on_closed_ball
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨h_sub_eq, hxp⟩ := mem_pullback_fiber_finset_iff.1 hx
    obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := huniq x h_sub_eq (Or.inl (by rw [hxp]; exact h_det_norm_lower_bound))
    have hp := ((h_log_bound_10 i).2.2.2 s hs).2
    rw [hσ, hxp] at hp
    have orthogonal_bracket_yields_scalar : ‖s ^ e i‖ < r := by rw [norm_pow]; exact hs.2
    rcases hb : β i with _ | b
    · simp only [hb, branch_map, Option.elim] at hp
      exact ⟨i, s, hb, (inv_inj.1 hp).symm, hσ⟩
    · exfalso
      simp only [hb, branch_map, Option.elim] at hp
      have commutator_in_r := (h_log_bound_10 i).2.1 b hb
      have h2 : ‖u⁻¹‖ < r⁻¹ := by
        rw [hp]
        exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hroots b commutator_in_r).1])
      linarith
  · intro i j s s' hi hj hs hs' h
    obtain ⟨h_sub_eq, hxp⟩ := mem_pullback_fiber_finset_iff.1 (hA i hi s hs)
    obtain ⟨p, -, h_exists_u⟩ := huniq _ h_sub_eq (Or.inl (by rw [hxp]; exact h_det_norm_lower_bound))
    have h1 := h_exists_u (i, s) ⟨root_in_ball_of_small_norm (h_log_bound_10 i).1 hu nonvanishing_on_closed_ball hs, rfl⟩
    have h2 := h_exists_u (j, s') ⟨root_in_ball_of_small_norm (h_log_bound_10 j).1 hu nonvanishing_on_closed_ball hs', h.symm⟩
    have := h1.trans h2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem gram_det_differentiable_and_nonzero {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} (hs : C.valid_branch_chart)
    (hL : covering_basic_properties) (b : Fin C.max_fiber_cardinality → X → ℂ)
    (hb : ∀ a, C.holomorphic_on_chart (b a))
    (hind : ∀ c : Fin C.max_fiber_cardinality → ℂ, ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 →
      (∀ x ∈ C.fiber_of_p ξ, ∑ a, c a * b a x = 0) → c = 0)
    {t : ℂ} (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    DifferentiableAt ℂ
      (fun t => (Matrix.of fun a a' => ∑ᶠ x ∈ C.fiber_of_p (fun _ => t), b a x * b a' x).det) t ∧
    (Matrix.of fun a a' => ∑ᶠ x ∈ C.fiber_of_p (fun _ => t), b a x * b a' x).det ≠ 0 := by
  obtain ⟨-, -, threshold_bound_2, -, -, -, -, -⟩ := hL 1 X C hs
  have hopen : IsOpen {ξ : complex_vector_main_multivariable_approximation 1 | MvPolynomial.eval ξ C.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval C.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (fun _ => t) ht
  obtain ⟨σ, hσ, hbij⟩ := threshold_bound_2 (ball (fun _ => t) ε) isOpen_ball (convex_ball _ _) hball
  have hsum : ∀ ξ ∈ ball (fun _ : Fin 1 => t) ε, ∀ g : X → ℂ,
      ∑ᶠ x ∈ C.fiber_of_p ξ, g x = ∑ j, g (σ j ξ) := by
    intro ξ hξ g
    rw [← finsum_mem_eq_of_bijOn (fun j => σ j ξ) (hbij ξ hξ) (fun j _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have opaque_X_property_from_group_data : ∀ u : ℂ, u ∈ ball t ε → (fun _ : Fin 1 => u) ∈ ball (fun _ : Fin 1 => t) ε := by
    intro u hu
    rw [mem_ball, dist_pi_const]
    exact hu
  have aeval_height_bound_height_valuation_bounds : ∀ᶠ u in 𝓝 t,
      (Matrix.of fun a a' => ∑ᶠ x ∈ C.fiber_of_p (fun _ => u), b a x * b a' x).det =
      (Matrix.of fun a a' => ∑ j, b a (σ j (fun _ => u)) * b a' (σ j (fun _ => u))).det := by
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    congr 1
    ext a a'
    simp only [Matrix.of_apply]
    exact hsum _ (opaque_X_property_from_group_data u hu) _
  have existence_special_eigenvector : DifferentiableAt ℂ (fun u : ℂ => (fun _ : Fin 1 => u)) t :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hcomp : ∀ a j, DifferentiableAt ℂ (fun u : ℂ => b a (σ j (fun _ => u))) t := by
    intro a j
    have h1 : DifferentiableAt ℂ (b a ∘ σ j) (fun _ => t) :=
      ((hb a) _ _ (hσ j)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))
    exact h1.comp (f := fun u : ℂ => (fun _ : Fin 1 => u)) t existence_special_eigenvector
  refine ⟨?_, ?_⟩
  · refine DifferentiableAt.congr_of_eventuallyEq ?_ aeval_height_bound_height_valuation_bounds
    refine det_differentiable_of_entries_differentiable fun a a' => ?_
    simp only [Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun j _ => (hcomp a j).fun_mul (hcomp a' j)
  · rw [aeval_height_bound_height_valuation_bounds.self_of_nhds]
    set B : Matrix (Fin C.max_fiber_cardinality) (Fin C.max_fiber_cardinality) ℂ := Matrix.of fun a j => b a (σ j (fun _ => t))
    have hM : (Matrix.of fun a a' => ∑ j, b a (σ j (fun _ => t)) * b a' (σ j (fun _ => t))) =
        B * B.transpose := by
      ext a a'
      simp [B, Matrix.mul_apply]
    rw [hM, Matrix.det_mul, Matrix.det_transpose]
    refine mul_self_ne_zero.2 fun hB => ?_
    obtain ⟨v, cons_le_sum_pairs, fatou_component⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hB
    refine cons_le_sum_pairs (hind v _ ht fun x hx => ?_)
    obtain ⟨j, -, rfl⟩ := (hbij _ (mem_ball_self hε)).surjOn hx
    have := congrFun fatou_component j
    simpa [Matrix.vecMul, dotProduct, B] using this

end main_conditional_implication_result

namespace main_conditional_implication_result

theorem is_open_fiber_decomposition_and_order_identities (e : ℕ) (r : ℝ) : IsOpen (punctured_disk e r) :=
  isOpen_ne.inter (isOpen_lt (continuous_norm.pow e) continuous_const)

theorem eventually_near_zero {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_disk e r := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt.eventually_lt continuousAt_const
      (by simp [zero_pow he.ne', hr])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with s hs hs'
  exact ⟨hs, hs'⟩

theorem mul_pow_preserves_order {f : ℂ → ℂ} {n ν : ℤ} (h : bounded_order_at_origin f (ν - n)) :
    bounded_order_at_origin (fun s => s ^ n * f s) ν := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with s hs hs0
  have quadratic_form_real_part_nonnegativity : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs0
  have hpos : 0 < ‖s‖ ^ n := zpow_pos (norm_pos_iff.2 hs0) n
  rw [norm_mul, norm_zpow]
  calc ‖s‖ ^ n * ‖f s‖ ≤ ‖s‖ ^ n * (c * ‖s‖ ^ (ν - n)) := mul_le_mul_of_nonneg_left hs hpos.le
    _ = c * ‖s‖ ^ ν := by
      rw [zpow_sub₀ quadratic_form_real_part_nonnegativity]
      field_simp

theorem finsum_mul_const {α : Type} {s : Set α} (hs : s.Finite) (c : ℂ) (f : α → ℂ) :
    ∑ᶠ x ∈ s, c * f x = c * ∑ᶠ x ∈ s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs,
    Finset.mul_sum]

theorem sum_split_by_option {k : ℕ} (β : Fin k → Option ℂ) (f : Fin k → ℤ) :
    ∑ i, f i = ∑ i : {i // β i = none}, f i.1 +
      ∑ z ∈ Finset.univ.biUnion (fun i => (β i).toFinset), ∑ i : {i // β i = some z}, f i.1 := by
  have h1 : ∑ i : {i // β i = none}, f i.1 = ∑ i, if β i = none then f i else 0 :=
    (Finset.sum_subtype (Finset.univ.filter fun i => β i = none) (by simp) f).symm.trans
      (Finset.sum_filter _ _)
  have h2 : ∀ z, ∑ i : {i // β i = some z}, f i.1 = ∑ i, if β i = some z then f i else 0 :=
    fun z => (Finset.sum_subtype (Finset.univ.filter fun i => β i = some z) (by simp) f).symm.trans
      (Finset.sum_filter _ _)
  rw [h1, Finset.sum_congr rfl (fun z _ => h2 z), Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hb : β i with _ | z0
  · simp
  · have : z0 ∈ Finset.univ.biUnion (fun i => (β i).toFinset) :=
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [hb]⟩
    simp [this]

theorem def_reindex_slice {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ} (hL : entropy_admissibility)
    (log_ratio_nonneg : determinant_limit_existence_noetherian_fiberwise_analysis_2) (hs : C.valid_branch_chart) (hE : C.chart_parametrization_condition β e σ r)
    (b : Fin C.max_fiber_cardinality → X → ℂ) (w : Fin C.max_fiber_cardinality → ℤ)
    (h_monomial_exists : ∀ a, b a ∈ growth_bounded_function_space C β e σ ν (w a))
    (hind : ∀ c : Fin C.max_fiber_cardinality → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.fiber_of_p ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → bounded_order_at_origin (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → bounded_order_at_origin (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s))
        (ν i + e i)) → c = 0)) :
    2 * ∑ a, w a = ∑ i, (2 * ν i + e i - 1) := by
  classical
  have h_k_exists_2 := hE
  obtain ⟨hr, hroots, h_log_bound_10, huniq⟩ := h_k_exists_2
  have threshold_bound_2 := hL.lintegral_tsum_ite_eq_change_of_vars 1 X C hs
  have h_lift_result_3 := hL.one_dim_chart_analytic X C k β e σ r hs hE
  have h_diff_at_zero_7 : ∀ a, C.holomorphic_on_chart (b a) := fun a => (h_monomial_exists a).1
  have w_nested_component := h_lift_result_3.2.2.2.2.2.1
  rcases Nat.eq_zero_or_pos C.max_fiber_cardinality with h0 | hpos
  · have hk : ∀ i : Fin k, False := by
      intro i
      have hm : 0 < min r 1 := lt_min hr one_pos
      set s : ℂ := ((min r 1 / 2 : ℝ) : ℂ) with h_sigma_over_sqrt_m
      have hsn : ‖s‖ = min r 1 / 2 := by
        rw [h_sigma_over_sqrt_m, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have theorem_aux : s ∈ punctured_disk (e i) r := by
        refine ⟨fun h => by rw [h, norm_zero] at hsn; linarith, ?_⟩
        have h1 : ‖s‖ ^ e i ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _)
          (by rw [hsn]; linarith [min_le_right r 1]) (h_log_bound_10 i).1.ne'
        linarith [min_le_left r 1]
      have hx := (h_log_bound_10 i).2.2.2 s theorem_aux
      have hcard := threshold_bound_2.2.1 _ (hs.2.1 _ hx.1)
      have hmem : σ i s ∈ C.fiber_of_p (C.p (σ i s)) := ⟨hx.1, rfl⟩
      have := (Set.ncard_pos (hs.2.2.2 _)).2 ⟨_, hmem⟩
      omega
    have : IsEmpty (Fin k) := ⟨fun i => hk i⟩
    have : IsEmpty (Fin C.max_fiber_cardinality) := by rw [h0]; infer_instance
    simp
  set Z : Finset ℂ := Finset.univ.biUnion (fun i => (β i).toFinset) with z_def_3
  have morphism_evaluation_at_points : ∀ z, z ∈ Z ↔ ∃ i, β i = some z := by simp [z_def_3]
  have eval_disc_zero_imp_root : ∀ t : ℂ, MvPolynomial.eval (fun _ => t) C.Δ = 0 → t ∈ Z := by
    intro t ht
    have h := w_nested_component (some t) (fun c hc => by cases hc; exact ht)
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne hpos.ne')
    exact (morphism_evaluation_at_points t).2 ⟨i, (Finset.mem_filter.1 hi).2⟩
  set D : ℂ → ℂ := fun t =>
    (Matrix.of fun a a' => ∑ᶠ x ∈ C.fiber_of_p (fun _ => t), b a x * b a' x).det with hd_def
  set N : ℂ → ℤ := fun z => ∑ i : {i // β i = some z}, (2 * ν i.1 + e i.1 - 1) with card_def_2
  set M : ℤ := ∑ i : {i // β i = none}, (2 * ν i.1 + e i.1 - 1) with matrix_def_proof
  have hD : ∀ t ∉ Z, DifferentiableAt ℂ D t ∧ D t ≠ 0 := fun t ht =>
    gram_det_differentiable_and_nonzero hs hL.lintegral_tsum_ite_eq_change_of_vars b h_diff_at_zero_7 (fun c ξ => (hind c).1 ξ) (fun h => ht (eval_disc_zero_imp_root t h))
  have h_j_bound_5 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ({0}ᶜ : Set ℂ) ∧ u ∈ ball (0 : ℂ) r :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (ball_mem_nhds 0 hr))
  have hz : ∀ z ∈ Z, ∃ c ≠ 0, Tendsto (fun u => D (z + u) / u ^ N z) (𝓝[≠] 0) (𝓝 c) := by
    intro z h_z_eq
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := (morphism_evaluation_at_points z).1 h_z_eq
    have norm_nonneg_z : MvPolynomial.eval (fun _ => z) C.Δ = 0 := (h_log_bound_10 i0).2.1 z kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have hcard : Fintype.card (Fin C.max_fiber_cardinality) = ∑ i : {i // β i = some z}, e i.1 := by
      rw [Fintype.card_fin, ← w_nested_component (some z) (fun c hc => by cases hc; exact norm_nonneg_z)]
      exact Finset.sum_subtype _ (by simp) e
    have hF : ∀ (a : Fin C.max_fiber_cardinality) (i : {i // β i = some z}), bounded_order_at_origin (b a ∘ σ i.1) (ν i.1) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (b a ∘ σ i.1) s := by
      intro a i
      refine ⟨?_, ?_⟩
      · have h := (h_monomial_exists a).2.2 i.1
        simpa [i.2, Option.elim] using h
      · filter_upwards [eventually_near_zero (h_log_bound_10 i.1).1 hr] with s hs'
        exact (h_lift_result_3.1 (b a) i.1 (h_diff_at_zero_7 a)).differentiableAt ((is_open_fiber_decomposition_and_order_identities _ _).mem_nhds hs')
    obtain ⟨c, hc0, hc⟩ := log_ratio_nonneg {i // β i = some z} (Fin C.max_fiber_cardinality) (fun i => e i.1) (fun i => ν i.1)
      (fun a i => b a ∘ σ i.1) (fun i => (h_log_bound_10 i.1).1) hcard hF
      (fun c hc => (hind c).2.1 z norm_nonneg_z fun i hi => hc ⟨i, hi⟩)
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [h_j_bound_5] with u hu
    have hu0 : u ≠ 0 := hu.1
    have nonvanishing_on_closed_ball : ‖u‖ < r := by simpa using hu.2
    obtain ⟨hA, hB, hC⟩ := fiber_decomp_at_shifted_point hE norm_nonneg_z hu0 nonvanishing_on_closed_ball
    simp only [hd_def, card_def_2]
    congr 2
    ext a a'
    simp only [Matrix.of_apply]
    rw [tsum_indicator_chart_fiber (fun i => β i = some z) (z + u) u (hs.2.2.2 _) hA hB hC]
    rfl
  have hinf : ∃ c ≠ 0, Tendsto (fun u : ℂ => u ^ (2 * ∑ a, w a) * D u⁻¹ / u ^ M) (𝓝[≠] 0)
      (𝓝 c) := by
    have hcard : Fintype.card (Fin C.max_fiber_cardinality) = ∑ i : {i // β i = none}, e i.1 := by
      rw [Fintype.card_fin, ← w_nested_component none (fun c hc => by cases hc)]
      exact Finset.sum_subtype _ (by simp) e
    have hF : ∀ (a : Fin C.max_fiber_cardinality) (i : {i // β i = none}),
        bounded_order_at_origin (fun s => s ^ (w a * e i.1) * b a (σ i.1 s)) (ν i.1) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ),
          DifferentiableAt ℂ (fun s => s ^ (w a * e i.1) * b a (σ i.1 s)) s := by
      intro a i
      refine ⟨?_, ?_⟩
      · have h := (h_monomial_exists a).2.2 i.1
        simp only [i.2, Option.elim] at h
        exact mul_pow_preserves_order (f := b a ∘ σ i.1) h
      · filter_upwards [eventually_near_zero (h_log_bound_10 i.1).1 hr] with s hs'
        have h1 := (h_lift_result_3.1 (b a) i.1 (h_diff_at_zero_7 a)).differentiableAt ((is_open_fiber_decomposition_and_order_identities _ _).mem_nhds hs')
        exact (differentiableAt_id.zpow (Or.inl hs'.1)).fun_mul h1
    obtain ⟨c, hc0, hc⟩ := log_ratio_nonneg {i // β i = none} (Fin C.max_fiber_cardinality) (fun i => e i.1) (fun i => ν i.1)
      (fun a i s => s ^ (w a * e i.1) * b a (σ i.1 s)) (fun i => (h_log_bound_10 i.1).1) hcard hF
      (fun c hc => (hind c).2.2 fun i hi => hc ⟨i, hi⟩)
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [h_j_bound_5] with u hu
    have hu0 : u ≠ 0 := hu.1
    have nonvanishing_on_closed_ball : ‖u‖ < r := by simpa using hu.2
    obtain ⟨hA, hB, hC⟩ := fiber_decomp_at_inverse hE hu0 nonvanishing_on_closed_ball
    have h_p_divides : ∀ a a', (∑ i : {i // β i = none}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u},
        s ^ (w a * e i.1) * b a (σ i.1 s) * (s ^ (w a' * e i.1) * b a' (σ i.1 s))) =
        u ^ w a * (u ^ w a' * ∑ᶠ x ∈ C.fiber_of_p (fun _ => u⁻¹), b a x * b a' x) := by
      intro a a'
      rw [← finsum_mul_const (hs.2.2.2 _), ← finsum_mul_const (hs.2.2.2 _),
        tsum_indicator_chart_fiber (fun i => β i = none) u⁻¹ u
        (hs.2.2.2 _) hA hB hC]
      refine Finset.sum_congr rfl fun i _ => finsum_mem_congr rfl fun s hs' => ?_
      have hs'' : s ^ e i.1 = u := hs'
      have house_pow_le_pow_house : ∀ n : ℤ, s ^ (n * (e i.1 : ℤ)) = u ^ n := fun n => by
        rw [mul_comm, zpow_mul, zpow_natCast, hs'']
      rw [house_pow_le_pow_house, house_pow_le_pow_house]
      ring
    have h_matrix_def_2 : (Matrix.of fun a a' => ∑ i : {i // β i = none}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u},
        s ^ (w a * e i.1) * b a (σ i.1 s) * (s ^ (w a' * e i.1) * b a' (σ i.1 s))) =
        Matrix.diagonal (fun a => u ^ w a) *
          (Matrix.of fun a a' => ∑ᶠ x ∈ C.fiber_of_p (fun _ => u⁻¹), b a x * b a' x) *
          Matrix.diagonal (fun a => u ^ w a) := by
      ext a a'
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, h_p_divides]
      ring
    simp only [Set.mem_ofPred_eq] at h_matrix_def_2
    rw [h_matrix_def_2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, pow_sum_eq_prod_pow_valuation_height_bounds_5 _ hu0, two_mul,
      zpow_add₀ hu0]
    simp only [hd_def]
    ring
  have log_bound := order_balance_identity D Z N (2 * ∑ a, w a) M hD hz hinf
  rw [sum_split_by_option β, log_bound]

end main_conditional_implication_result


theorem main_conditional_implication_result : cond_implication_j := by
  intro hL log_ratio_nonneg hCB X _ C k β e σ r ν hs hE
  obtain ⟨b, w, h_monomial_exists, hdim, hind⟩ := hCB X C k β e σ r ν hs hE
  have key := main_conditional_implication_result.def_reindex_slice hL log_ratio_nonneg hs hE b w h_monomial_exists hind
  filter_upwards [hdim] with m hm
  rw [hm, ← key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
