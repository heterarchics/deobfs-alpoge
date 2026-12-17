module

public import Proofs.decay_integrability

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.decay_step_function
open valued_lattice valued_complete_lattice

variable {L : Type*} [valued_complete_lattice L]

theorem step_indicator_half_line (c : ℝ) : step_function_props (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  refine antitone_convergence_via_top_bottom (fun a b h => ?_) (left_continuous_implies_left_limit_property fun a => ?_) ?_ ?_
  · by_cases hb : b ≤ c
    · simp [h.trans hb]
    · simp [hb]
  · filter_upwards [eventually_le_in_left_nhds_iff a c] with b hb
    simp [hb]
  · filter_upwards [eventually_gt_atTop c] with a ha
    simp [ha.not_ge]
  · filter_upwards [eventually_ge_atTop (-c)] with a ha
    simp [neg_le.1 ha]

theorem step_three_piece (S : L) : step_function_props fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  refine antitone_convergence_via_top_bottom (fun a b h => ?_) (left_continuous_implies_left_limit_property fun a => ?_) ?_ ?_
  · by_cases ha : a ≤ 0
    · simp [ha]
    · have hb : ¬ b ≤ 0 := fun hb => ha (h.trans hb)
      by_cases hb₁ : b ≤ 1
      · simp [ha, hb, hb₁, h.trans hb₁]
      · simp [hb, hb₁]
  · filter_upwards [eventually_le_in_left_nhds_iff a 0, eventually_le_in_left_nhds_iff a 1] with b hb₀ hb₁
    simp [hb₀, hb₁]
  · filter_upwards [eventually_gt_atTop 1] with a ha
    simp [ha.not_ge, (one_pos.trans ha).not_ge]
  · filter_upwards [eventually_ge_atTop 0] with a ha
    simp [ha]

theorem step_finite_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    step_function_props fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := by
  refine antitone_convergence_via_top_bottom (fun a b hab => ?_) (left_continuous_implies_left_limit_property fun a => ?_) ?_ ?_
  · exact iSup₂_mono fun i _ => iSup_const_mono hab.trans
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_le_in_left_nhds_iff a (β i)] with b hb
    exact iSup₂_mono fun i hi => iSup_const_mono (hb i hi).1
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_gt_atTop (β i)] with a ha
    exact iSup₂_eq_bot.2 fun i hi => iSup_neg (ha i hi).not_ge
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_ge_atTop (-β i)] with a ha
    rw [← h]
    exact iSup_congr fun i => iSup_congr fun hi => iSup_pos (neg_le.1 (ha i hi))

theorem shift_step_valid (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : step_function_props fun a => x.step (a - c) := by
  refine step_composition_convergence x (fun a b h => sub_le_sub_right h c) (fun a b hb => ⟨b + c, by linarith, by simp⟩)
    two_pos ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * c)] with a ha
    linarith
  · filter_upwards [eventually_ge_atTop (-(2 * c))] with a ha
    linarith

theorem step_scaling_decay_step_function_2 (x : step_function_structure_entropy_decomposition_determinant L) {t : ℝ} (ht : 0 < t) : step_function_props fun a => x.step (a / t) :=
  step_composition_convergence x (fun _ _ h => div_le_div_of_nonneg_right h ht.le)
    (fun _ b hb => ⟨b * t, (lt_div_iff₀ ht).1 hb, by rw [mul_div_cancel_right₀ _ ht.ne']⟩) ht
    (.of_forall fun _ => le_rfl) (.of_forall fun a => (neg_div t a).le)

theorem step_rounding {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) := by
  have up (a : ℝ) : a ≤ θ + δ * ⌈(a - θ) / δ⌉ := by
    have := (div_le_iff₀' hδ).1 (Int.le_ceil ((a - θ) / δ))
    linarith
  have down (a : ℝ) : θ + δ * ⌈(a - θ) / δ⌉ < a + δ := by
    have := (lt_div_iff₀' hδ).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one ((a - θ) / δ)))
    linarith
  refine step_composition_convergence x (fun a b h => ?_) (fun a b _ => ?_) two_pos ?_ ?_
  · gcongr
  · obtain ⟨c, hc, hca⟩ := exists_between (sub_lt_iff_lt_add.2 (down a))
    have : ⌈(a - θ) / δ⌉ - 1 < ⌈(c - θ) / δ⌉ := by
      rw [Int.lt_ceil, lt_div_iff₀' hδ]
      push_cast
      linarith
    have : (⌈(a - θ) / δ⌉ : ℝ) ≤ ⌈(c - θ) / δ⌉ := by exact_mod_cast Int.sub_one_lt_iff.1 this
    exact ⟨c, hca, by nlinarith⟩
  · filter_upwards [eventually_ge_atTop 0] with a ha
    linarith [up a]
  · filter_upwards [eventually_ge_atTop (2 * δ)] with a ha
    linarith [down (-a)]

theorem map_step_lipschitz_is_monotone {L' : Type*} [valued_complete_lattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => f (x.step a) := by
  refine antitone_convergence_via_upper_lower_bounds (hf.comp_antitone x.anti) (fun a => ?_) ((step_function_val_decays_at_infinity x).decay_condition_scalar_mul C)
    ((reflected_step_val_decays_at_infinity x).decay_condition_scalar_mul C) (.of_forall fun a => ?_) (.of_forall fun a => ?_)
  · rw [step_eq_iInf_Iio x a, lipschitz_monotone_commutes_iInf_public hf boolean_component_weight (step_directed_on_Iio x a), iInf_subtype']
  · simpa only [hb, val_bot, sub_zero] using boolean_component_weight (x.step a) ⊥ bot_le
  · simpa only [ht, top_val] using boolean_component_weight ⊤ (x.step (-a)) le_top

theorem step_sup_satisfies_property (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step a ⊔ y.step a := by
  refine antitone_convergence_via_upper_lower_bounds (x.anti.sup y.anti) (fun a => ?_) ((step_function_val_decays_at_infinity x).add (step_function_val_decays_at_infinity y)) (reflected_step_val_decays_at_infinity x)
    (.of_forall fun a => ?_) (.of_forall fun a => sub_le_sub_left (val_monotone_modular_lattice_metric_2 le_sup_left) _)
  · rw [step_eq_iInf_Iio y a, sup_iInf_distrib (step_directed_on_Iio y a)]
    refine le_iInf fun c => ?_
    rw [sup_comm (x.step a), step_eq_iInf_Iio x a, sup_iInf_distrib (step_directed_on_Iio x a)]
    refine le_iInf fun b => iInf₂_le_of_le (max b.1 c.1) (max_lt b.2 c.2) ?_
    rw [sup_comm (y.step c)]
    exact sup_le_sup (x.anti (le_max_left _ _)) (y.anti (le_max_right _ _))
  · linarith [val_add_lattice (x.step a) (y.step a), val_nonneg_orthogonal_pair_lattice_steps_2 (x.step a ⊓ y.step a)]

theorem step_inf_satisfies_property (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step a ⊓ y.step a := by
  refine antitone_convergence_via_upper_lower_bounds (x.anti.inf y.anti) (fun a => ?_) (step_function_val_decays_at_infinity x) ((reflected_step_val_decays_at_infinity x).add (reflected_step_val_decays_at_infinity y))
    (.of_forall fun a => val_monotone_modular_lattice_metric_2 inf_le_left) (.of_forall fun a => ?_)
  · exact le_inf (step_right_continuous x fun b hb => iInf₂_le_of_le b hb inf_le_left)
      (step_right_continuous y fun b hb => iInf₂_le_of_le b hb inf_le_right)
  · linarith [val_add_lattice (x.step (-a)) (y.step (-a)), val_le_top (x.step (-a) ⊔ y.step (-a))]

theorem truncate_step_is_monotone (A : ℝ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := by
  convert step_sup_satisfies_property (.of_fintype_sum _ (step_indicator_half_line (-A))) (.of_fintype_sum _ (step_inf_satisfies_property x (.of_fintype_sum _ (step_indicator_half_line A)))) using 2 with a
  dsimp only
  split_ifs <;> simp

theorem step_convolution (x y : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  refine antitone_convergence_via_step_bounds (fun a b h => biInf_mono fun c hc => lt_of_lt_of_le hc h) (fun c => ?_)
    (.of_fintype_sum _ (step_sup_satisfies_property x y)) (.of_fintype_sum _ (step_inf_satisfies_property x y)) four_pos ?_ ?_
  · refine le_iInf₂ fun c' hc' => ?_
    obtain ⟨b, hb, hbc⟩ := exists_between (mem_Iio.1 hc')
    exact iInf₂_le_of_le b hbc (iInf₂_le c' hb)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine iInf₂_le_of_le (c / 2) (half_lt_self hc) (iSup_le fun a => ?_)
    rcases le_total a (c / 4) with h | h
    · exact inf_le_right.trans ((y.anti (by linarith)).trans le_sup_right)
    · exact inf_le_left.trans ((x.anti h).trans le_sup_left)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(c / 4)) (inf_le_inf_left _ (y.anti ?_))
    linarith [mem_Iio.1 hc']

theorem step_monotone_reindex {φ : ℝ → ℝ} (mono : Monotone φ) (x : step_function_structure_entropy_decomposition_determinant L) :
    left_continuous_from_below fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  intro a
  have below {b : ℝ} (hb : φ b < a) :
      ⨅ c ∈ Iio a, ⨆ b' ∈ {b' | c ≤ φ b'}, x.step b' ≤ ⨆ b' ∈ Ioi b, x.step b' := by
    obtain ⟨c, hc, hca⟩ := exists_between hb
    exact iInf₂_le_of_le c hca (biSup_mono fun b' hb' => mono.reflect_lt (hc.trans_le hb'))
  have volume_mono {b : ℝ} (hb : φ b < a) : ⨅ c ∈ Iio a, ⨆ b' ∈ {b' | c ≤ φ b'}, x.step b' ≤ x.step b :=
    (below hb).trans (iSup₂_le fun _ h => x.anti (le_of_lt h))
  rcases {b | a ≤ φ b}.eq_empty_or_nonempty with emp | ne
  · refine le_trans ?_ bot_le
    rw [← x.bot]
    exact le_iInf fun b => volume_mono (not_le.1 (eq_empty_iff_forall_notMem.1 emp b))
  by_cases bdd : BddBelow {b | a ≤ φ b}
  · have neighborhood_property_conclusion := isGLB_csInf ne bdd
    rcases le_or_gt a (φ (sInf {b | a ≤ φ b})) with h | h
    · refine le_iSup₂_of_le _ h (step_right_continuous x fun b hb => volume_mono (not_le.1 fun hab => hb.not_ge (neighborhood_property_conclusion.1 hab)))
    · refine (below h).trans (biSup_mono fun b hb => ?_)
      obtain ⟨c, hc, hcb⟩ := (isGLB_lt_iff neighborhood_property_conclusion).1 hb
      exact le_trans hc (mono hcb.le)
  · refine le_top.trans ?_
    rw [← x.top]
    refine iSup_le fun b => ?_
    obtain ⟨c, hc, hcb⟩ := not_bddBelow_iff.1 bdd b
    exact le_iSup₂_of_le c hc (x.anti hcb.le)

theorem compose_step_is_monotone {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (sharp_exponential_growth_rate : ∀ a, |φ a| ≤ C * (1 + |a|)) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (sharp_exponential_growth_rate 0)
  have hk : 0 < 2 * C + 1 := by linarith
  have small : ∀ᶠ a in atTop, |φ (a / (2 * C + 1))| < a ∧ |φ (-(a / (2 * C + 1)))| < a := by
    filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    have pos : 0 ≤ a / (2 * C + 1) := div_nonneg (by linarith) hk.le
    have sup_icIci_family : C * (1 + a / (2 * C + 1)) < a := by
      have : (2 * C + 1) * (a / (2 * C + 1)) = a := mul_div_cancel₀ a hk.ne'
      linarith
    refine ⟨(sharp_exponential_growth_rate _).trans_lt ?_, (sharp_exponential_growth_rate _).trans_lt ?_⟩
    · rwa [abs_of_nonneg pos]
    · rwa [abs_neg, abs_of_nonneg pos]
  refine antitone_convergence_via_step_bounds (fun a b h => biSup_mono fun c hc => h.trans hc) (step_monotone_reindex mono x) x x hk ?_ ?_
  · filter_upwards [small] with a ha
    exact iSup₂_le fun b hb => x.anti (mono.reflect_lt ((abs_lt.1 ha.1).2.trans_le hb)).le
  · filter_upwards [small] with a ha
    exact le_iSup₂_of_le _ (abs_lt.1 ha.2).1.le le_rfl

end entropy_decomposition_determinant.decay_step_function
