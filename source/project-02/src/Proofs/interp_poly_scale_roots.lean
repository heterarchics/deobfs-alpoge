import Proofs.composite_algebraic_frame

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent

variable {k d : ℕ}

private lemma interp_poly_coeff_root_continuity_and_factorization (b : Fin d → ℂ) (n : ℕ) :
    (pad_with_N b).coeff n = if h : n < d then b ⟨n, h⟩ else if n = d then 1 else 0 := by
  simp only [pad_with_N, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < d
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [h, h.ne]
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (Fin.ext hn.symm) hi
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro i _
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (hn ▸ i.2) h

private lemma interp_poly_degree (b : Fin d → ℂ) : (pad_with_N b).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h1 : ¬N < d := by omega
    have h2 : N ≠ d := by omega
    simp [interp_poly_coeff_root_continuity_and_factorization, h1, h2]
  · apply le_natDegree_of_ne_zero
    simp [interp_poly_coeff_root_continuity_and_factorization]

private lemma scale_roots_transform (κ : ℂ) (u : integral_data k d) :
    pad_with_N (integral_data.loc_scale κ u).2 = (pad_with_N u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, interp_poly_degree, interp_poly_coeff_root_continuity_and_factorization, interp_poly_coeff_root_continuity_and_factorization]
  split_ifs with h h'
  · simp only [integral_data.loc_scale]
    rw [← pow_mul]
    ring
  · simp [h']
  · simp

private lemma transformed_poly_degree (u : integral_data k d) (T : ℂ) : (u.F T).natDegree = k := by
  have hle : (u.F T).natDegree ≤ k := by
    unfold integral_data.F
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le _) (by simp))) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans p.1.2.is_lt.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    simp only [integral_data.F, coeff_add, coeff_sub, coeff_X_pow_self, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun p _ => by simp [p.1.2.is_lt.ne']]
    simp [hk.ne']

private lemma power_identity_root_continuity_and_factorization (κ x T Z : ℂ) {a b e : ℕ} (h : e + (a * k + b * (k + 1)) = k * (k + 1)) :
    κ ^ e * x * (κ ^ k * T) ^ a * (κ ^ (k + 1) * Z) ^ b = (κ ^ (k + 1)) ^ k * (x * T ^ a * Z ^ b) := by
  rw [← pow_mul, mul_comm (k + 1) k, ← h]
  ring

private lemma eval_transform_identity (κ T Z : ℂ) (u : integral_data k d) :
    eval (κ ^ (k + 1) * Z) ((integral_data.loc_scale κ u).F (κ ^ k * T)) = (κ ^ (k + 1)) ^ k * eval Z (u.F T) := by
  simp only [integral_data.F, integral_data.loc_scale, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    eval_finsetSum, eval_mul]
  rw [mul_add ((κ ^ (k + 1)) ^ k), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => power_identity_root_continuity_and_factorization _ _ _ _ (Nat.sub_add_cancel p.2.le)

private lemma transformed_poly_scale_roots {κ : ℂ} (hκ : κ ≠ 0) (u : integral_data k d) (T : ℂ) :
    (integral_data.loc_scale κ u).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  refine Polynomial.funext fun W => ?_
  obtain ⟨Z, rfl⟩ : ∃ Z, W = κ ^ (k + 1) * Z := ⟨W / κ ^ (k + 1), by field_simp⟩
  rw [eval_transform_identity, scaleRoots_eval_mul, transformed_poly_degree]

private lemma scale_roots_separable_iff_root_continuity_and_factorization {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) :
    (p.scaleRoots s).Separable ↔ p.Separable := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hq : p.scaleRoots s ≠ 0 := scaleRoots_ne_zero hp s
  rw [← nodup_roots_iff_of_splits hq (IsAlgClosed.splits _),
    ← nodup_roots_iff_of_splits hp (IsAlgClosed.splits _), roots_scaleRoots _ (IsUnit.mk0 _ hs)]
  exact Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hs)

private lemma scale_roots_root_iff {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) (Y : ℂ) :
    (p.scaleRoots s).IsRoot (s * Y) ↔ p.IsRoot Y := by
  simp [IsRoot, scaleRoots_eval_mul, hs]

private def scaled_pair_homeomorph (k : ℕ) {κ : ℂ} (hκ : κ ≠ 0) : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  (Homeomorph.mulLeft₀ (κ ^ k) (pow_ne_zero _ hκ)).prodCongr
    (Homeomorph.mulLeft₀ (κ ^ (k + 1)) (pow_ne_zero _ hκ))

private lemma scaled_pair_homeomorph_apply {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    scaled_pair_homeomorph k hκ z = (κ ^ k * z.1, κ ^ (k + 1) * z.2) := rfl

private lemma scaled_pair_mem_iff {κ : ℂ} (hκ : κ ≠ 0) (u : integral_data k d) (O : Set ℂ) (z : ℂ × ℂ) :
    scaled_pair_homeomorph k hκ z ∈ (integral_data.loc_scale κ u).def_X O ↔ z ∈ u.def_X ((κ ^ k * ·) ⁻¹' O) := by
  obtain ⟨T, Y⟩ := z
  simp only [scaled_pair_homeomorph_apply, integral_data.def_X, Set.mem_ofPred_eq, mem_preimage]
  rw [transformed_poly_scale_roots hκ, scale_roots_separable_iff_root_continuity_and_factorization (pow_ne_zero _ hκ), scale_roots_root_iff (pow_ne_zero _ hκ)]

private lemma scaled_pair_image_eq {κ : ℂ} (hκ : κ ≠ 0) (u : integral_data k d) (O : Set ℂ) :
    (integral_data.loc_scale κ u).def_X O = scaled_pair_homeomorph k hκ '' u.def_X ((κ ^ k * ·) ⁻¹' O) := by
  ext w
  constructor
  · intro hw
    refine ⟨(scaled_pair_homeomorph k hκ).symm w, ?_, (scaled_pair_homeomorph k hκ).apply_symm_apply w⟩
    rw [← scaled_pair_mem_iff hκ, Homeomorph.apply_symm_apply]
    exact hw
  · rintro ⟨z, hz, rfl⟩
    exact (scaled_pair_mem_iff hκ u O z).2 hz

private lemma punctured_ball_preimage_mul {a : ℂ} (ha : a ≠ 0) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' (ball (a * β) r \ {a * β}) = ball β (r / ‖a‖) \ {β} := by
  ext T
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, ← mul_sub, norm_mul,
    mul_right_inj' ha, lt_div_iff₀ ha', mul_comm ‖a‖]

private lemma homeomorph_preserves_connected_components_card {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr ⟨h.continuous.connectedComponentsMap, h.symm.continuous.connectedComponentsMap,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.apply_symm_apply]

private lemma homeomorph_preserves_image_components_card (e : ℂ × ℂ ≃ₜ ℂ × ℂ) (A : Set (ℂ × ℂ)) :
    Nat.card (ConnectedComponents (e '' A)) = Nat.card (ConnectedComponents A) :=
  (homeomorph_preserves_connected_components_card (e.image A)).symm

private lemma eventually_right_nhds_div_const {c : ℝ} (hc : 0 < c) (P : ℝ → Prop) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), P (r / c)) ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r := by
  have gauss_valuation_on_polynomials : Tendsto (· / c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => div_pos hr hc⟩
    exact ((continuous_id.div_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (· * c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => mul_pos hr hc⟩
    exact ((continuous_id.mul_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    filter_upwards [hmul.eventually h] with r hr
    simpa [mul_div_cancel_right₀ r hc.ne'] using hr
  · intro h
    exact gauss_valuation_on_polynomials.eventually h

private lemma scaled_pair_vanishing_order_iff {κ : ℂ} (hκ : κ ≠ 0) (u : integral_data k d) (β : ℂ) (n : ℕ) :
    (integral_data.loc_scale κ u).local_component_count (κ ^ k * β) n ↔ u.local_component_count β n := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hcard : ∀ r : ℝ, Nat.card (ConnectedComponents ((integral_data.loc_scale κ u).def_X (ball (κ ^ k * β) r \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.def_X (ball β (r / ‖κ ^ k‖) \ {β}))) := by
    intro r
    rw [scaled_pair_image_eq hκ, punctured_ball_preimage_mul ha, homeomorph_preserves_image_components_card]
  unfold integral_data.local_component_count
  simp only [hcard]
  exact eventually_right_nhds_div_const (norm_pos_iff.mpr ha) fun r =>
    Nat.card (ConnectedComponents (u.def_X (ball β r \ {β}))) = n

private lemma scaled_pair_root_multiplicity_eq {κ : ℂ} (hκ : κ ≠ 0) (u : integral_data k d) (β : ℂ) :
    (pad_with_N (integral_data.loc_scale κ u).2).rootMultiplicity (κ ^ k * β) = (pad_with_N u.2).rootMultiplicity β := by
  rw [scale_roots_transform, Polynomial.rootMultiplicity_scaleRoots]
  exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (pow_ne_zero k hκ)

private lemma scaled_pair_root_condition_iff {κ : ℂ} (hκ : κ ≠ 0) (u : integral_data k d) (β : ℂ) :
    (integral_data.loc_scale κ u).is_normalized_x (κ ^ k * β) ↔ u.is_normalized_x β := by
  simp only [integral_data.is_normalized_x, scaled_pair_vanishing_order_iff hκ, scaled_pair_root_multiplicity_eq hκ]

private lemma analytic_on_univ_of_scaled_family (hS : root_continuation_monodromy.coherent_pair_property) (k d n : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ × resolution_configuration_properties k d n => w.2.loc_scale w.1) univ := by
  intro w _
  simp only [resolution_configuration_properties.loc_scale]
  refine AnalyticAt.prod ?_ ?_
  · exact AnalyticAt.comp (g := fun p : ℂ × integral_data k d => integral_data.loc_scale p.1 p.2)
      (f := fun w : ℂ × resolution_configuration_properties k d n => (w.1, w.2.1)) ((hS k d).1 _ (mem_univ _))
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  · rw [analyticAt_pi_iff]
    intro i
    have hi : AnalyticAt ℂ (fun w : ℂ × resolution_configuration_properties k d n => w.2.2 i) w :=
      analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) i
    exact ((analyticAt_fst.pow _).mul (analyticAt_fst.comp hi)).prod ((analyticAt_fst.pow _).mul (analyticAt_snd.comp hi))

theorem cond_a_implies_c : composite_algebraic_properties_imply_scalar_action_property := fun C k d n => by
  have hS := C.scale_power_two
  refine ⟨analytic_on_univ_of_scaled_family hS k d n, fun u κ => ⟨?_, fun κ' => ?_, fun hκ => ?_, fun hκ v frame_derivative_formula => ?_⟩⟩
  · exact Prod.ext ((hS k d).2 u.1 1).1 (funext fun i => by simp [resolution_configuration_properties.loc_scale])
  · exact Prod.ext (((hS k d).2 u.1 κ).2.1 κ')
      (funext fun i => Prod.ext (by simp only [resolution_configuration_properties.loc_scale]; ring) (by simp only [resolution_configuration_properties.loc_scale]; ring))
  · have h_closed_bound := ((hS k d).2 u.1 κ).2.2.2.1 hκ
    refine ⟨and_congr h_closed_bound.2.1 ((scaled_pair_homeomorph k hκ).injective.of_comp_iff u.2),
      and_congr h_closed_bound.2.2 (and_congr (forall_congr' fun i => ?_)
        ((mul_right_injective₀ (pow_ne_zero k hκ)).of_comp_iff fun i => (u.2 i).1)),
      imp_congr h_closed_bound.2.1 (forall_congr' fun i => h_closed_bound.1 (u.2 i).1)⟩
    have h := scaled_pair_mem_iff hκ u.1 univ (u.2 i)
    rwa [preimage_univ] at h
  · have h_nonneg_expression : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
    exact ⟨((hS k d).2 u.1 κ).2.2.2.2 hκ (fun s => (v s).1) frame_derivative_formula.1,
      fun i h => frame_derivative_formula.2 i ((scaled_pair_root_condition_iff h_nonneg_expression _ _).2 h)⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
