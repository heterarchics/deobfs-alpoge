import Proofs.frame_root_continuity

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.cocycle_weight_difference

open frame_root_continuity

variable {k d : ℕ}

private theorem perm_inv_apply {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := by simp

private theorem complex_mk_continuous_in_real_part (τ : ℝ) : Continuous fun y : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun y : ℝ => (⟨y, τ⟩ : ℂ)) = fun y : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp
  rw [this]
  exact Complex.continuous_ofReal.add continuous_const

private theorem continuous_real_to_complex_fixed_re (y : ℝ) : Continuous fun τ : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) = fun τ : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext τ; apply Complex.ext <;> simp
  rw [this]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem componentwise_in_ball {β : ℂ} {r ε s y τ : ℝ} (hr : 0 ≤ r) (w_nhds_subset : ε ^ 2 + s ^ 2 < r ^ 2)
    (hy : |y - β.re| ≤ ε) (hτ : |τ - β.im| ≤ s) : (⟨y, τ⟩ : ℂ) ∈ ball β r := by
  apply dist_sq_lt_ball hr
  have h1 : (y - β.re) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h2 : (τ - β.im) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  show (y - β.re) ^ 2 + (τ - β.im) ^ 2 < r ^ 2
  linarith

private theorem ball_decomposition {β : ℂ} {r x t : ℝ} (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) :
    ∃ s, |t - β.im| < s ∧ (x - β.re) ^ 2 + s ^ 2 < r ^ 2 := by
  have h : (x - β.re) ^ 2 + (t - β.im) ^ 2 < r ^ 2 := ball_dist_sq_lt hT
  have h' : |t - β.im| < √(r ^ 2 - (x - β.re) ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := exists_between h'
  refine ⟨s, hs1, ?_⟩
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs1.le
  have := (Real.lt_sqrt hs0).mp pfaffian_as_determinant_of_submatrix
  linarith

private theorem equivalence_respects_same_cycle {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (σ : Equiv.Perm α)
    (reduce_polynomial_identity_to_S : ∀ i, R i (σ i)) {i i' : α} (h : σ.SameCycle i i') : R i i' := by
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => simpa using hR.refl i
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hR.trans ih (reduce_polynomial_identity_to_S _)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have := reduce_polynomial_identity_to_S (σ⁻¹ ((σ ^ (-(n : ℤ))) i))
    rw [perm_inv_apply] at this
    exact hR.trans ih (hR.symm this)

private theorem root_in_punctured_ball_component {u : integral_data k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → is_wth_power_form u x t)
    (height_product_bound_height_invariance_and_dependence : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {T y : ℂ} (hT : T ∈ ball β r)
    (kernel_nonzero : T ≠ β) (hy : (u.F T).IsRoot y) : (T, y) ∈ u.def_X (ball β r \ {β}) := by
  refine ⟨⟨hT, kernel_nonzero⟩, ?_, hy⟩
  obtain ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ := height_product_bound_height_invariance_and_dependence T hT
  have := hreg T.re (Ioo_subset_Icc_self hasFDeriv_re_of_hasDerivAt) T.im (by
    by_cases hx : T.re = β.re
    · exact Or.inr ⟨Ioo_subset_Icc_self hasFDeriv_im_of_hasDerivAt, fun hi => kernel_nonzero (Complex.ext hx hi)⟩
    · exact Or.inl hx)
  simpa [is_wth_power_form] using this

private theorem vertical_component_constancy (S : Frame k d) {u : integral_data k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → is_wth_power_form u x t)
    (height_product_bound_height_invariance_and_dependence : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {y τ₁ τ₂ : ℝ} (hy : y ≠ β.re)
    (hτ : τ₁ ≤ τ₂) (gram_schmidt_norm_bound : ∀ τ ∈ Icc τ₁ τ₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.def_X (ball β r \ {β})) (⟨y, τ₁⟩, S.Y i (u, y, τ₁)) =
      connectedComponentIn (u.def_X (ball β r \ {β})) (⟨y, τ₂⟩, S.Y i (u, y, τ₂)) := by
  have y_in_icc : y ∈ Icc a b := Ioo_subset_Icc_self (height_product_bound_height_invariance_and_dependence _ (gram_schmidt_norm_bound τ₁ ⟨le_rfl, hτ⟩)).1
  have hl : ∀ t, is_wth_power_form u y t := fun t => hreg y y_in_icc t (Or.inl hy)
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) :=
    isPreconnected_Icc.image _ (continuous_real_to_complex_fixed_re y).continuousOn
  have hc : ContinuousOn (fun T : ℂ => S.Y i (u, T.re, T.im)) ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) := by
    rintro _ ⟨τ, -, rfl⟩
    exact (frame_Y_continuous_at S u (T := ⟨y, τ⟩) hl i).continuousWithinAt
  have hm : ∀ T ∈ (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂,
      (T, S.Y i (u, T.re, T.im)) ∈ u.def_X (ball β r \ {β}) := by
    rintro _ ⟨τ, hτ', rfl⟩
    exact root_in_punctured_ball_component hreg height_product_bound_height_invariance_and_dependence (gram_schmidt_norm_bound τ hτ') (fun he => hy (congrArg Complex.re he)) (frame_root_at_valid_x S u hl i)
  exact graph_in_same_component hP hc hm ⟨τ₁, ⟨le_rfl, hτ⟩, rfl⟩ ⟨τ₂, ⟨hτ, le_rfl⟩, rfl⟩

private theorem horizontal_component_transport (S : Frame k d) {u : integral_data k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → is_wth_power_form u x t)
    (height_product_bound_height_invariance_and_dependence : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x₁ x₂ τ : ℝ} (hadm : ext_is_good u x₁ x₂ τ)
    (hτ : τ ≠ β.im) (gram_schmidt_norm_bound : ∀ y ∈ Icc x₁ x₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x₁, τ⟩, S.Y i (u, x₁, τ)) =
      connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x₂, τ⟩, S.Y (S.M u x₁ x₂ τ i) (u, x₂, τ)) := by
  obtain ⟨η, hη, bounded_integral_power_and_root, h₁, h₂⟩ := S.cross u x₁ x₂ τ i hadm
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    isPreconnected_Icc.image _ (complex_mk_continuous_in_real_part τ).continuousOn
  have hc : ContinuousOn (fun T : ℂ => η T.re) ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    hη.comp Complex.continuous_re.continuousOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hm : ∀ T ∈ (fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂,
      (T, η T.re) ∈ u.def_X (ball β r \ {β}) := by
    rintro _ ⟨y, hy, rfl⟩
    exact root_in_punctured_ball_component hreg height_product_bound_height_invariance_and_dependence (gram_schmidt_norm_bound y hy) (fun he => hτ (congrArg Complex.im he)) (bounded_integral_power_and_root y hy)
  have key : ((⟨x₂, τ⟩ : ℂ), η x₂) ∈ connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x₁, τ⟩, η x₁) :=
    graph_in_same_component hP hc hm ⟨x₁, ⟨le_rfl, hadm.1⟩, rfl⟩ ⟨x₂, ⟨hadm.1, le_rfl⟩, rfl⟩
  rw [h₁, h₂] at key
  exact key

theorem left_of_beta_component_connectivity (hC : frame_multiplicativity_continuity) (S : Frame k d)
    (u : integral_data k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hasFDeriv_re_of_hasDerivAt : β.re ∈ Ioo a b)
    (hasFDeriv_im_of_hasDerivAt : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → is_wth_power_form u x t)
    (height_product_bound_height_invariance_and_dependence : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : x < β.re)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : ((S.M u a b h)⁻¹ * S.M u a b h').SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, height_one_spectrum_of_maximal, w_nhds_subset⟩ := ball_decomposition hT
  have hs : 0 < s := (abs_nonneg _).trans_lt height_one_spectrum_of_maximal
  have ht := abs_lt.mp height_one_spectrum_of_maximal
  set x₂ := 2 * β.re - x with hx₂
  have hmem : ∀ y ∈ Icc x x₂, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => componentwise_in_ball (ε := β.re - x) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := height_product_bound_height_invariance_and_dependence _ (hmem x ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := height_product_bound_height_invariance_and_dependence _ (hmem x₂ ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := integral_invariance_below_singularity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg (x₁ := x) (x₂ := x₂) (t := β.im - s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := integral_invariance_above_singularity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg (x₁ := x) (x₂ := x₂) (t := β.im + s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le (by linarith) hb2.2.2.le
  have coord_ne_zero : x ≠ β.re := hx.ne
  have support_result : x₂ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.def_X (ball β r \ {β}))
        (⟨x, t⟩, S.Y (((S.M u a b h')⁻¹ * S.M u a b h) i) (u, x, t)) := by
    intro i
    have e1 := vertical_component_constancy S hreg height_product_bound_height_invariance_and_dependence coord_ne_zero (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := horizontal_component_transport S hreg height_product_bound_height_invariance_and_dependence hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) i
    rw [hM₁] at e2
    have eval_one_neg_three_sum_twelve := vertical_component_constancy S hreg height_product_bound_height_invariance_and_dependence support_result (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₂ ⟨by linarith, le_rfl⟩ τ hτ) (S.M u a b h i)
    have eval_one_plus_three_sum_twelve := horizontal_component_transport S hreg height_product_bound_height_invariance_and_dependence hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [hM₂, perm_inv_apply] at eval_one_plus_three_sum_twelve
    have eval_zero_neg_poly_eq_t_minus_three_sq := vertical_component_constancy S hreg height_product_bound_height_invariance_and_dependence coord_ne_zero (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [← e1, e2, eval_one_neg_three_sum_twelve, ← eval_one_plus_three_sum_twelve, ← eval_zero_neg_poly_eq_t_minus_three_sq]
    rfl
  have hj' : ((S.M u a b h')⁻¹ * S.M u a b h).SameCycle j j' := by
    rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, inv_inv]; exact hj
  have hR := equivalence_respects_same_cycle (R := fun i i' => connectedComponentIn (u.def_X (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj'
  have hl : ∀ τ, is_wth_power_form u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb1.1) τ (Or.inl coord_ne_zero)
  rw [hR]
  exact mem_connectedComponentIn (root_in_punctured_ball_component hreg height_product_bound_height_invariance_and_dependence hT (fun he => coord_ne_zero (congrArg Complex.re he))
    (frame_root_at_valid_x S u hl j'))

theorem right_of_beta_component_connectivity (hC : frame_multiplicativity_continuity) (S : Frame k d)
    (u : integral_data k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hasFDeriv_re_of_hasDerivAt : β.re ∈ Ioo a b)
    (hasFDeriv_im_of_hasDerivAt : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → is_wth_power_form u x t)
    (height_product_bound_height_invariance_and_dependence : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : β.re < x)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : (S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, height_one_spectrum_of_maximal, w_nhds_subset⟩ := ball_decomposition hT
  have hs : 0 < s := (abs_nonneg _).trans_lt height_one_spectrum_of_maximal
  have ht := abs_lt.mp height_one_spectrum_of_maximal
  set x₁ := 2 * β.re - x with hx₁
  have hmem : ∀ y ∈ Icc x₁ x, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => componentwise_in_ball (ε := x - β.re) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := height_product_bound_height_invariance_and_dependence _ (hmem x₁ ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := height_product_bound_height_invariance_and_dependence _ (hmem x ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := integral_invariance_below_singularity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg (x₁ := x₁) (x₂ := x) (t := β.im - s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := integral_invariance_above_singularity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg (x₁ := x₁) (x₂ := x) (t := β.im + s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le (by linarith) hb2.2.2.le
  have coord_ne_zero : x ≠ β.re := hx.ne'
  have h_ne_re : x₁ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.def_X (ball β r \ {β}))
        (⟨x, t⟩, S.Y ((S.M u a b h' * (S.M u a b h)⁻¹) i) (u, x, t)) := by
    intro i
    have e1 := vertical_component_constancy S hreg height_product_bound_height_invariance_and_dependence coord_ne_zero (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := horizontal_component_transport S hreg height_product_bound_height_invariance_and_dependence hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₁, perm_inv_apply] at e2
    have eval_one_neg_three_sum_twelve := vertical_component_constancy S hreg height_product_bound_height_invariance_and_dependence h_ne_re (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₁ ⟨le_rfl, by linarith⟩ τ hτ) ((S.M u a b h)⁻¹ i)
    have eval_one_plus_three_sum_twelve := horizontal_component_transport S hreg height_product_bound_height_invariance_and_dependence hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₂] at eval_one_plus_three_sum_twelve
    have eval_zero_neg_poly_eq_t_minus_three_sq := vertical_component_constancy S hreg height_product_bound_height_invariance_and_dependence coord_ne_zero (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      (S.M u a b h' ((S.M u a b h)⁻¹ i))
    rw [← e1, ← e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, ← eval_zero_neg_poly_eq_t_minus_three_sq]
    rfl
  have hR := equivalence_respects_same_cycle (R := fun i i' => connectedComponentIn (u.def_X (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj
  have hl : ∀ τ, is_wth_power_form u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb2.1) τ (Or.inl coord_ne_zero)
  rw [hR]
  exact mem_connectedComponentIn (root_in_punctured_ball_component hreg height_product_bound_height_invariance_and_dependence hT (fun he => coord_ne_zero (congrArg Complex.re he))
    (frame_root_at_valid_x S u hl j'))

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.cocycle_weight_difference
