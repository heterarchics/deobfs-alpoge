import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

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

private lemma scaling_preserves_vanishing_root_continuation_monodromy {κ : ℂ} (hκ : κ ≠ 0) (u : integral_data k d) :
    (integral_data.loc_scale κ u).sub_equiv_mapped_inductive ↔ u.sub_equiv_mapped_inductive := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  constructor
  · intro h β
    exact (scaled_pair_root_condition_iff hκ u β).1 (h _)
  · intro h β
    have := (scaled_pair_root_condition_iff hκ u (β / κ ^ k)).2 (h _)
    rwa [mul_div_cancel₀ _ ha] at this

private lemma scale_preserves_condition {κ : ℂ} (hκ : κ ≠ 0) (u : integral_data k d) :
    (integral_data.loc_scale κ u).good_function_structure_probabilistic_independence_bounds ↔ u.good_function_structure_probabilistic_independence_bounds := by
  unfold integral_data.good_function_structure_probabilistic_independence_bounds
  rw [scaling_preserves_vanishing_root_continuation_monodromy hκ, scale_roots_transform, scale_roots_separable_iff_root_continuity_and_factorization (pow_ne_zero _ hκ)]

private lemma inverse_scale_pair_formula {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    (scaled_pair_homeomorph k hκ).symm z = ((κ ^ k)⁻¹ * z.1, (κ ^ (k + 1))⁻¹ * z.2) := rfl

private lemma unit_mul_preimage_ball {a : ℂ} (ha : ‖a‖ = 1) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' ball (a * β) r = ball β r := by
  ext T
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]

private lemma scaled_config_satisfies_relation {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → integral_data k d} {β : ℂ}
    {b : ℂ × ℂ × ℂ → Fin k → ℂ} (hb : integral_data.base_change_fiber_data v β b) :
    integral_data.base_change_fiber_data (fun s => integral_data.loc_scale κ (v s)) (κ ^ k * β)
      (fun w => b (w.1, (scaled_pair_homeomorph k (norm_ne_zero_iff.mp (hκ ▸ one_ne_zero))).symm w.2)) := by
  have h_nonneg_expression : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ h_nonneg_expression
  have hb' : κ ^ (k + 1) ≠ 0 := pow_ne_zero _ h_nonneg_expression
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨χ, has_compact_support, h_embed_exists, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hb
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ((κ ^ k) ^ d)⁻¹ two_pos
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    rintro rfl
    exact inv_ne_zero (pow_ne_zero d ha) (by simpa using hω.symm)
  have hβ : κ ^ k * β / κ ^ k = β := by field_simp
  refine ⟨fun w => ω * χ (w.1, w.2 / κ ^ k), ?_, ?_, ?_⟩
  · have opaque_X_property_from_group_data : ContinuousAt (fun w : ℂ × ℂ => (w.1, w.2 / κ ^ k)) (0, κ ^ k * β) := by fun_prop
    exact continuousAt_const.mul (has_compact_support.comp_of_eq opaque_X_property_from_group_data (by simp only [hβ]))
  · simpa only [hβ] using mul_ne_zero h_orthogonal_nilpotent h_embed_exists
  · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with s ⟨han, ⟨M, hM⟩, det_bound_divisibility⟩
    refine ⟨?_, ⟨M, ?_⟩, ?_⟩
    · intro z hz
      have hz' : (scaled_pair_homeomorph k h_nonneg_expression).symm z ∈ (v s).def_X univ := by
        have := (scaled_pair_mem_iff h_nonneg_expression (v s) univ ((scaled_pair_homeomorph k h_nonneg_expression).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_univ] at this
      have opaque_X_property_from_group_data : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => (w.1, (scaled_pair_homeomorph k h_nonneg_expression).symm w.2)) (s, z) := by
        simp only [inverse_scale_pair_formula]
        exact analyticAt_fst.prod ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)))
      exact AnalyticAt.comp (g := b) (f := fun w : ℂ × ℂ × ℂ => (w.1, (scaled_pair_homeomorph k h_nonneg_expression).symm w.2))
        (han _ hz') opaque_X_property_from_group_data
    · intro z hz
      have hz' : (scaled_pair_homeomorph k h_nonneg_expression).symm z ∈ (v s).def_X (ball β 1) := by
        have := (scaled_pair_mem_iff h_nonneg_expression (v s) (ball (κ ^ k * β) 1) ((scaled_pair_homeomorph k h_nonneg_expression).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [unit_mul_preimage_ball hna] at this
      exact hM _ hz'
    · intro T hT
      obtain ⟨T₀, rfl⟩ : ∃ T₀, T = κ ^ k * T₀ := ⟨T / κ ^ k, by field_simp⟩
      have hF := transformed_poly_scale_roots h_nonneg_expression (v s) T₀
      have hsep : ((v s).F T₀).Separable := by
        rwa [hF, scale_roots_separable_iff_root_continuity_and_factorization hb'] at hT
      have hsum : ∀ a a' : Fin k,
          ((((integral_data.loc_scale κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (scaled_pair_homeomorph k h_nonneg_expression).symm (κ ^ k * T₀, Y)) a *
              b (s, (scaled_pair_homeomorph k h_nonneg_expression).symm (κ ^ k * T₀, Y)) a').sum) =
          ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        intro a a'
        rw [hF, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hb'), Multiset.map_map]
        congr 2
        ext Y
        simp only [Function.comp_apply, inverse_scale_pair_formula, inv_mul_cancel_left₀ ha,
          inv_mul_cancel_left₀ hb']
      have h_matrix_def_2 : (Matrix.of fun a a' : Fin k =>
          ((((integral_data.loc_scale κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (scaled_pair_homeomorph k h_nonneg_expression).symm (κ ^ k * T₀, Y)) a *
              b (s, (scaled_pair_homeomorph k h_nonneg_expression).symm (κ ^ k * T₀, Y)) a').sum)) =
          Matrix.of fun a a' : Fin k => ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        ext a a'
        exact hsum a a'
      show (Matrix.of fun a a' : Fin k =>
          ((((integral_data.loc_scale κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (scaled_pair_homeomorph k h_nonneg_expression).symm (κ ^ k * T₀, Y)) a *
              b (s, (scaled_pair_homeomorph k h_nonneg_expression).symm (κ ^ k * T₀, Y)) a').sum)).det =
        (pad_with_N (integral_data.loc_scale κ (v s)).2).eval (κ ^ k * T₀) * (ω * χ (s, κ ^ k * T₀ / κ ^ k)) ^ 2
      rw [h_matrix_def_2, det_bound_divisibility T₀ hsep, scale_roots_transform, scaleRoots_eval_mul, interp_poly_degree,
        mul_div_cancel_left₀ _ ha, mul_pow, hω]
      field_simp

private lemma unit_scale_preserves {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → integral_data k d}
    (h : integral_data.separation_condition_fiber_polynomial_separation fun s => integral_data.loc_scale κ (v s)) : integral_data.separation_condition_fiber_polynomial_separation v := by
  have h_nonneg_expression : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ h_nonneg_expression
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨β, n, hnorm, commutator_in_r, h_nonzero_conductor, hsep⟩ := h
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = κ ^ k * β₀ := ⟨β / κ ^ k, by field_simp⟩
  refine ⟨β₀, n, fun β' hβ' => ?_, (scaled_pair_vanishing_order_iff h_nonneg_expression _ _ _).mp commutator_in_r, ?_, fun b hb => ?_⟩
  · exact (scaled_pair_root_condition_iff h_nonneg_expression _ _).mp (hnorm _ fun h => hβ' (mul_left_cancel₀ ha h))
  · rwa [scaled_pair_root_multiplicity_eq h_nonneg_expression] at h_nonzero_conductor
  · obtain ⟨c, hc, hr⟩ := hsep _ (scaled_config_satisfies_relation hκ hb)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hr] with r hr z hz z' hz' z_decomposition hnot
    set e := scaled_pair_homeomorph k h_nonneg_expression with he
    have hS : (integral_data.loc_scale κ (v 0)).def_X (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) =
        e '' (v 0).def_X (ball β₀ r \ {β₀}) := by
      rw [scaled_pair_image_eq h_nonneg_expression, punctured_ball_preimage_mul ha, hna, div_one]
    have hmem : ∀ w ∈ (v 0).def_X (ball β₀ r \ {β₀}),
        e w ∈ (integral_data.loc_scale κ (v 0)).def_X (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) :=
      fun w hw => hS ▸ mem_image_of_mem e hw
    have hout : e z' ∉ connectedComponentIn ((integral_data.loc_scale κ (v 0)).def_X
        (ball (κ ^ k * β₀) r \ {κ ^ k * β₀})) (e z) := by
      rw [hS, ← Homeomorph.image_connectedComponentIn e hz]
      rintro ⟨w, hw, hwe⟩
      exact hnot (e.injective hwe ▸ hw)
    have key := hr (e z) (hmem z hz) (e z') (hmem z' hz')
      (by simp only [he, scaled_pair_homeomorph_apply, z_decomposition]) hout
    simpa only [Homeomorph.symm_apply_apply] using key

private lemma scale_map_analytic :
    AnalyticOnNhd ℂ (fun w : ℂ × integral_data k d => integral_data.loc_scale w.1 w.2) univ := by
  intro w _
  simp only [integral_data.loc_scale]
  refine AnalyticAt.prod ?_ ?_
  · rw [analyticAt_pi_iff]
    intro p
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj p).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)
  · rw [analyticAt_pi_iff]
    intro i
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)

private lemma scalar_one_action_id (u : integral_data k d) : integral_data.loc_scale 1 u = u := by
  exact Prod.ext (funext fun p => by simp [integral_data.loc_scale]) (funext fun i => by simp [integral_data.loc_scale])

private lemma mul_distributes (κ κ' : ℂ) (u : integral_data k d) :
    integral_data.loc_scale (κ' * κ) u = integral_data.loc_scale κ' (integral_data.loc_scale κ u) := by
  exact Prod.ext (funext fun p => by simp only [integral_data.loc_scale]; ring)
    (funext fun i => by simp only [integral_data.loc_scale]; ring)

private lemma scale_roots_distributes_over_product {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (r : ℂ) :
    (∏ i ∈ s, f i).scaleRoots r = ∏ i ∈ s, (f i).scaleRoots r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih]

private lemma scale_roots_of_scaled_roots (κ : ℂ) (u : integral_data k d) (y : Fin d → ℂ)
    (hy : pad_with_N u.2 = ∏ i, (X - C (y i))) : pad_with_N (integral_data.loc_scale κ u).2 = ∏ i, (X - C (κ ^ k * y i)) := by
  rw [scale_roots_transform, hy, scale_roots_distributes_over_product]
  exact Finset.prod_congr rfl fun i _ => by rw [X_sub_C_scaleRoots, mul_comm]

theorem main_result_34 : pair_step_bound_implies_frame_scaling_properties := fun _ k d =>
  ⟨scale_map_analytic, fun u κ => ⟨scalar_one_action_id u, fun κ' => mul_distributes κ κ' u,
    fun y hy => scale_roots_of_scaled_roots κ u y hy,
    fun hκ => ⟨fun T => by rw [transformed_poly_scale_roots hκ, scale_roots_separable_iff_root_continuity_and_factorization (pow_ne_zero _ hκ)],
      scaling_preserves_vanishing_root_continuation_monodromy hκ u, scale_preserves_condition hκ u⟩,
    fun hκ _ h => unit_scale_preserves hκ h⟩⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
