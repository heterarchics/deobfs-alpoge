import Proofs.composite_algebraic_frame

noncomputable section

open Set Filter Topology Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open root_continuation_monodromy

variable {k D : ℕ}

private lemma F_T_explicit_evaluation (u : integral_data k D) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : configuration_type_transcendence_size_parameter_2 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [integral_data.F, eval_finsetSum]

private lemma polynomial_eval_continuous_root_continuity_and_factorization_3 : Continuous fun w : integral_data k D × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [F_T_explicit_evaluation]
  fun_prop

private lemma separability_perturbation (hp : gram_and_fibre_conditions) (hk : 0 < k) (u₀ : integral_data k D) (x δ : ℝ)
    (h : ∀ T : ℂ, |T.re - x| ≤ δ → (u₀.F T).Separable) :
    ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - x| ≤ δ → (u.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hp k D hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -⟩ := hu u₀
  have hK : IsCompact ({T : ℂ | |T.re - x| ≤ δ} ∩ Metric.closedBall 0 ρ) :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (by fun_prop) continuous_const).inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset inter_subset_right)
  have box_extension_bound := hK.eventually_forall_of_forall_eventually (x₀ := u₀)
    (P := fun (u : integral_data k D) (T : ℂ) => (u.F T).Separable) fun T hT => hopen.mem_nhds (h T hT.1)
  filter_upwards [hρ, box_extension_bound] with u h1 h2 T hT
  by_cases hT' : ρ < ‖T‖
  · exact h1 T hT'
  · exact h2 T ⟨hT, by simpa using not_lt.1 hT'⟩

private lemma frame_multiplicity_one (hc : frame_multiplicativity_continuity) (hk : 0 < k) (S : Frame k D) (u : integral_data k D) (a b h : ℝ)
    (hadm : ext_is_good u a b h) (hreg : ∀ x ∈ Icc a b, ∀ t, is_wth_power_form u x t) : S.M u a b h = 1 := by
  obtain ⟨h₀, ideal_restriction_norm_bound, hle⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have good_seq_props_2 : ext_is_good u a b h₀ := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx h₀⟩
  rw [(hc k D S u a b h₀ hk good_seq_props_2).2.1 h hle fun x hx t _ => hreg x hx t]
  exact ideal_restriction_norm_bound a b good_seq_props_2

private lemma separability_local_perturbation {u₀ : integral_data k D} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ}
    (h_k_g_snd : is_valid_configuration u₀ L a β) {t : ℕ} (ht : t < L) (hsep : (u₀.F (β t)).Separable) :
    ∃ δ > 0, ∀ T : ℂ, |T.re - (β t).re| ≤ δ → (u₀.F T).Separable := by
  obtain ⟨hmono, opaque_X_property_from_group_data, homogeneous_submodule_as_span⟩ := h_k_g_snd
  obtain ⟨h1, h2⟩ := opaque_X_property_from_group_data t ht
  refine ⟨min ((β t).re - a t) (a (t + 1) - (β t).re) / 2,
    half_pos (lt_min (by linarith) (by linarith)), fun T hT => ?_⟩
  by_contra hns
  obtain ⟨t', ht', rfl⟩ := homogeneous_submodule_as_span T (Or.inl hns)
  have hT := abs_le.1 hT
  have hm1 := min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)
  have exponential_inverse_for_level_two := min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)
  obtain ⟨h_coeff_eq_15, h2'⟩ := opaque_X_property_from_group_data t' ht'
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have : a (t' + 1) ≤ a t := hmono.monotone (by omega)
    linarith
  · exact hns hsep
  · have : a (t + 1) ≤ a t' := hmono.monotone (by omega)
    linarith

private lemma frame_root_uniqueness (frame_derivative_formula : unique_limit_local_constancy) (hc : frame_multiplicativity_continuity) (hk : 0 < k) (S : Frame k D)
    (u₀ : integral_data k D) (z₀ : ℂ × ℂ) (hz₀ : z₀ ∈ u₀.def_X univ) (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - z₀.1.re| ≤ δ → (u.F T).Separable) :
    ∃ v₀, ∀ᶠ w in 𝓝 (u₀, z₀), w.2 ∈ w.1.def_X univ → ∀ v, right_limit_tendsto_condition S w.1 w.2 v → v = v₀ := by
  obtain ⟨⟨v₀, hv₀, -⟩, analyticity_hyp⟩ := frame_derivative_formula k D S u₀ hk z₀ hz₀
  obtain ⟨b, hb, h_b_in_ideal⟩ :=
    ((analyticity_hyp v₀ hv₀).and (Ioo_mem_nhdsGT (by linarith : z₀.1.re < z₀.1.re + δ))).exists
  refine ⟨v₀, ?_⟩
  have hI : Ioo (z₀.1.re - δ) b ∈ 𝓝 z₀.1.re := isOpen_Ioo.mem_nhds ⟨by linarith, h_b_in_ideal.1⟩
  have hasFDeriv_re_of_hasDerivAt : ∀ᶠ w : integral_data k D × ℂ × ℂ in 𝓝 (u₀, z₀), w.2.1.re ∈ Ioo (z₀.1.re - δ) b :=
    ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).tendsto (u₀, z₀)).eventually hI
  filter_upwards [hb, hasFDeriv_re_of_hasDerivAt, (continuous_fst.tendsto (u₀, z₀)).eventually hreg] with w hw exists_b_prime h_frame_admissible hwc v hvx
  obtain ⟨b', ⟨hadm, hM⟩, hb'⟩ := ((hw hwc v hvx).and (Ioo_mem_nhdsGT exists_b_prime.2)).exists
  have house_one_le_one_house_function_and_theta_polynomials : S.M w.1 b' b w.2.1.im = 1 := frame_multiplicity_one hc hk S w.1 b' b _ hadm fun x hx t => h_frame_admissible ⟨x, t⟩ (by
    show |x - z₀.1.re| ≤ δ
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hb'.1, exists_b_prime.1, h_b_in_ideal.2])
  rw [house_one_le_one_house_function_and_theta_polynomials] at hM
  simpa using hM

theorem main_theorem_root_continuity_and_factorization : cond_a_d_implies_n := by
  intro forall_transfer unique_limit_constancy k d n Q u₀ L a β h_k_g_snd
  have hk := Q.pos
  have valuation_bound_2 : ∀ i i', ∀ᶠ x in 𝓝 u₀, (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
      x.2 i ∈ x.1.def_X univ → x.2 i' ∈ x.1.def_X univ → ∀ v v', right_limit_tendsto_condition Q.S x.1 (x.2 i) v →
        right_limit_tendsto_condition Q.S x.1 (x.2 i') v' → v = v' := by
    intro i i'
    by_cases hs : (u₀.1.F (u₀.2 i).1).Separable
    swap
    · exact Eventually.of_forall fun _ h => absurd h hs
    by_cases he : u₀.2 i = u₀.2 i'
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h he
    have hci : Continuous fun x : resolution_configuration_properties k (d + 2) n => (x.1, x.2 i) := by fun_prop
    have ci_bound : Continuous fun x : resolution_configuration_properties k (d + 2) n => (x.1, x.2 i') := by fun_prop
    by_cases hr : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · obtain ⟨t, ht, hβ⟩ := h_k_g_snd.2 i
      obtain ⟨δ, hδ, h_norm_bound_5⟩ := separability_local_perturbation h_k_g_snd.1 ht (hβ ▸ hs)
      rw [← hβ] at h_norm_bound_5
      obtain ⟨v₀, hv₀⟩ := frame_root_uniqueness unique_limit_constancy forall_transfer.mobius_height hk Q.S u₀.1 (u₀.2 i)
        ⟨mem_univ _, hs, hr⟩ δ hδ (separability_perturbation forall_transfer.gram_fibre_conditions hk u₀.1 _ δ h_norm_bound_5)
      have h_conv_2 : Tendsto (fun x : resolution_configuration_properties k (d + 2) n => (x.1, x.2 i')) (𝓝 u₀) (𝓝 (u₀.1, u₀.2 i)) := by
        rw [he]
        exact ci_bound.tendsto u₀
      filter_upwards [(hci.tendsto u₀).eventually hv₀, h_conv_2.eventually hv₀] with x hx hx' _ _ hc hc' v v' frame_derivative_formula hv'
      rw [hx hc v frame_derivative_formula, hx' hc' v' hv']
    · have hcont : Continuous fun x : resolution_configuration_properties k (d + 2) n => (x.1.F (x.2 i).1).eval (x.2 i).2 :=
        polynomial_eval_continuous_root_continuity_and_factorization_3.comp hci
      filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hr] with x hx _ _ hc
      exact absurd hc.2.2 hx
  obtain ⟨O, hO, h_intro_var_29⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => valuation_bound_2 i i').exists_mem
  refine ⟨O, hO, fun u hu i i' hs he => ?_⟩
  obtain ⟨v, frame_derivative_formula, hε⟩ := (Q.point u i).2
  obtain ⟨v', hv', hε'⟩ := (Q.point u i').2
  rw [hε, hε', h_intro_var_29 u.1 hu i i' hs he (u.2.2.1 i) (u.2.2.1 i') v v' frame_derivative_formula hv']

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
