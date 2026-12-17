import Proofs.symplectic_complex_fundamentals

namespace ring_automorphism_lifting.K.periodic_function_fourier

open Complex Matrix MeasureTheory Filter Topology

variable {n : Type} [Fintype n]

def box_set (a : n → ℝ) : Set (n → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)}

def continuous_inner_product_composition (l : n → ℤ) : n → ℂ := fun i => l i

def range_x_subset_elim_x_y (l : n → ℤ) : n → ℝ := fun i => l i

def equivariant_projection (g : (n → ℝ) → ℂ) : Prop := ∀ x (m : n → ℤ), g (x + range_x_subset_elim_x_y m) = g x

theorem ex_additive_law (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, mul_add, exp_add, ex, ex]

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem exp_complex_nonzero (s : ℂ) : ex s ≠ 0 := exp_ne_zero _

theorem exp_int_one (m : ℤ) : ex (2 * m) = 1 :=
  exp_eq_one_iff.2 ⟨m, by ring⟩

theorem ex_differentiable : Differentiable ℂ ex := by unfold ex; fun_prop

@[fun_prop] theorem ex_continuous : Continuous ex := ex_differentiable.continuous

omit [Fintype n] in
theorem add_periodic_function_fourier (x y : n → ℝ) : cast_to_complex (x + y) = cast_to_complex x + cast_to_complex y := funext fun i => by simp [cast_to_complex]

omit [Fintype n] in
theorem zero_periodic_function_fourier : cast_to_complex (0 : n → ℝ) = 0 := funext fun i => by simp [cast_to_complex]

omit [Fintype n] in
theorem comp_int_map (m : n → ℤ) : cast_to_complex (range_x_subset_elim_x_y m) = continuous_inner_product_composition m := funext fun i => by simp [cast_to_complex, range_x_subset_elim_x_y, continuous_inner_product_composition]

omit [Fintype n] in
@[fun_prop] theorem continuous_periodic_function_fourier : Continuous (cast_to_complex : (n → ℝ) → n → ℂ) := by unfold cast_to_complex; fun_prop

theorem ex_dot_product_int_eq_one (l m : n → ℤ) : ex (2 * (continuous_inner_product_composition l ⬝ᵥ continuous_inner_product_composition m)) = 1 := by
  rw [← exp_int_one (l ⬝ᵥ m)]
  simp [continuous_inner_product_composition, dotProduct]

omit [Fintype n] in
theorem lift {g : (n → ℝ) → ℂ} (h : equivariant_projection g) : ∃ G : UnitAddTorus n → ℂ,
    (∀ x : n → ℝ, G (fun i => x i) = g x) ∧ (Continuous g → Continuous G) := by
  let q : (n → ℝ) → UnitAddTorus n := fun y i => (y i : UnitAddCircle)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have affine_transform : ∀ y z, q y = q z → g y = g z := by
    intro y z e
    have : ∀ i, ∃ m : ℤ, z i = y i + m := fun i => by
      obtain ⟨m, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congrFun e i))
      exact ⟨m, by simp at hn; linarith⟩
    choose m hm using this
    rw [← h y m]
    exact congrArg g (funext hm).symm
  have e : ∀ y, g (Function.surjInv hq.surjective (q y)) = g y :=
    fun y => affine_transform _ _ (Function.surjInv_eq _ _)
  exact ⟨fun t => g (Function.surjInv hq.surjective t), e, fun hc => hq.continuous_comp_iff.1 (by
    rw [show (fun t => g (Function.surjInv hq.surjective t)) ∘ q = g from funext e]; exact hc)⟩

theorem shift {g : (n → ℝ) → ℂ} (h : equivariant_projection g) (y : n → ℝ) :
    ∫ x in box_set 0, g (y + x) = ∫ x in box_set 0, g x := by
  obtain ⟨G, e, -⟩ := lift h
  have h1 := (UnitAddTorus.integral_preimage G y).symm.trans (UnitAddTorus.integral_preimage G 0)
  simp only [e] at h1
  refine Eq.trans ?_ h1
  rw [← (measurePreserving_add_left volume y).setIntegral_preimage_emb
    (measurableEmbedding_addLeft _) g]
  congr 2
  ext x
  simp [box_set]

theorem maps_to_zero {g : (n → ℝ) → ℂ} (h : equivariant_projection g) (hc : Continuous g)
    (h0 : ∀ l : n → ℤ, ∫ x in box_set 0, ex (-(2 * (continuous_inner_product_composition l ⬝ᵥ cast_to_complex x))) * g x = 0) : g = 0 := by
  obtain ⟨G, e, c⟩ := lift h
  have co : UnitAddTorus.mFourierCoeff (⟨G, c hc⟩ : C(UnitAddTorus n, ℂ)) = 0 := funext fun l => by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h0 l)
    simp only [ContinuousMap.coe_mk, e, smul_eq_mul, UnitAddTorus.mFourier, fourier_coe_apply,
      ← exp_sum, ex, dotProduct, continuous_inner_product_composition, cast_to_complex, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  funext x
  have := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := ⟨G, c hc⟩)
    (by rw [co]; exact summable_zero) fun i => x i
  rw [co] at this
  simp only [Pi.zero_apply, zero_smul, ContinuousMap.coe_mk, e] at this
  exact this.unique hasSum_zero

omit [Fintype n] in
theorem fundamental_domain_subset_Icc : box_set (0 : n → ℝ) ⊆ Set.Icc 0 1 :=
  fun _ h => ⟨fun i => (h i).1.le, fun i => by simpa using (h i).2⟩

theorem int {g : (n → ℝ) → ℂ} (hc : Continuous g) : IntegrableOn g (box_set 0) :=
  (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set fundamental_domain_subset_Icc

theorem atom_2 : volume (box_set (0 : n → ℝ)) = 1 := by
  rw [show box_set (0 : n → ℝ) = Set.univ.pi fun _ => Set.Ioc 0 1 from Set.ext fun x => by simp [box_set],
    volume_pi_pi]
  simp

open Classical in
theorem greedy_orthogonal_outside (j : n → ℤ) :
    ∫ x in box_set 0, ex (2 * (continuous_inner_product_composition j ⬝ᵥ cast_to_complex x)) = if j = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, continuous_inner_product_composition, dotProduct, ex_zero, measureReal_def, atom_2]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have h1 := shift (g := fun x => ex (2 * (continuous_inner_product_composition j ⬝ᵥ cast_to_complex x))) (fun x m => by
      simp only [add_periodic_function_fourier, comp_int_map, dotProduct_add, mul_add, ex_additive_law, ex_dot_product_int_eq_one, mul_one])
      (Pi.single i (1 / (2 * j i)))
    have h2 : ex (2 * (continuous_inner_product_composition j ⬝ᵥ cast_to_complex (Pi.single i (1 / (2 * j i) : ℝ)))) = -1 := by
      have : (j i : ℂ) ≠ 0 := Int.cast_ne_zero.2 hi
      rw [dotProduct, Finset.sum_eq_single i (fun k _ hk => by simp [cast_to_complex, hk]) (by simp), ex,
        ← exp_pi_mul_I]
      congr 1
      simp only [continuous_inner_product_composition, cast_to_complex, Pi.single_eq_same]
      push_cast
      field_simp
    simp only [add_periodic_function_fourier, dotProduct_add, mul_add, ex_additive_law, h2, integral_const_mul] at h1
    linear_combination (-1 / 2 : ℂ) * h1

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set ℂ} {Φ : ℂ × E → ℂ}

theorem has_deriv_at_analytic_partial (h : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ)) {s : ℂ} (hs : s ∈ U) (e : E) :
    HasDerivAt (fun s => Φ (s, e)) (fderiv ℂ Φ (s, e) (1, 0)) s :=
  (h (s, e) ⟨hs, trivial⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s e))

theorem continuous_partial_derivative (h : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ)) :
    ContinuousOn (fun z => fderiv ℂ Φ z (1, 0)) (U ×ˢ Set.univ) :=
  h.fderiv.continuousOn.clm_apply continuousOn_const

theorem differentiate_integral_analytic_periodic_function_fourier (hU : IsOpen U) (h : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ)) {p : (n → ℝ) → E}
    (hp : Continuous p) {w : (n → ℝ) → ℂ} (hw : Continuous w) {τ : ℂ} (hτ : τ ∈ U) :
    HasDerivAt (fun s => ∫ x in box_set 0, w x * Φ (s, p x))
      (∫ x in box_set 0, w x * fderiv ℂ Φ (τ, p x) (1, 0)) τ := by
  obtain ⟨r, poly_f, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hτ)
  have c1 : ∀ s ∈ U, Continuous fun x => w x * Φ (s, p x) := fun s hs =>
    hw.mul (h.continuousOn.comp_continuous (by fun_prop) fun _ => ⟨hs, trivial⟩)
  have c2 : ContinuousOn (fun z : ℂ × (n → ℝ) => w z.2 * fderiv ℂ Φ (z.1, p z.2) (1, 0))
      (U ×ˢ Set.univ) := (hw.comp continuous_snd).continuousOn.mul
    ((continuous_partial_derivative h).comp (f := fun z : ℂ × (n → ℝ) => (z.1, p z.2)) (by fun_prop)
      fun z hz => ⟨hz.1, trivial⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall τ r).prod (isCompact_Icc (a := (0 : n → ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn (c2.mono (Set.prod_mono hr (Set.subset_univ _)))
  have : IsFiniteMeasure (volume.restrict (box_set (0 : n → ℝ))) := ⟨by simp [atom_2]⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (box_set 0))
    (F := fun s x => w x * Φ (s, p x)) (F' := fun s x => w x * fderiv ℂ Φ (s, p x) (1, 0))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds τ poly_f)
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun s hs => (c1 s hs).aestronglyMeasurable)
    (int (c1 τ hτ)) (c2.comp_continuous (f := fun x => (τ, x)) (by fun_prop)
      fun _ => ⟨hτ, trivial⟩).aestronglyMeasurable
    (ae_restrict_of_forall_mem (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
      fun x hx s hs => hC (s, x) ⟨hs, fundamental_domain_subset_Icc hx⟩) (integrable_const C)
    (.of_forall fun x s hs => (has_deriv_at_analytic_partial h (hr hs) _).const_mul _)).2

end

theorem const {h : (n → ℂ) → ℂ} (ha : AnalyticOnNhd ℂ h Set.univ)
    (hp : ∀ z m, h (z + continuous_inner_product_composition m) = h z) (z : n → ℂ) :
    ∫ x in box_set 0, h (z + cast_to_complex x) = ∫ x in box_set 0, h (cast_to_complex x) := by
  have h1 (z : n → ℂ) (y : n → ℝ) : ∫ x in box_set 0, h (z + cast_to_complex y + cast_to_complex x) = ∫ x in box_set 0, h (z + cast_to_complex x) := by
    simpa only [add_periodic_function_fourier, add_assoc] using shift (g := fun x => h (z + cast_to_complex x))
      (fun x m => by simp only [add_periodic_function_fourier, comp_int_map, ← add_assoc, hp]) y
  have h2 (w : n → ℝ) (s : ℂ) : HasDerivAt (fun s : ℂ => ∫ x in box_set 0, h (s • cast_to_complex w + cast_to_complex x)) 0 s := by
    have d := differentiate_integral_analytic_periodic_function_fourier (Φ := fun q : ℂ × (n → ℂ) => h (q.1 • cast_to_complex w + q.2)) isOpen_univ
      (fun q _ => (ha _ trivial).comp ((analyticAt_fst.smul analyticAt_const).add analyticAt_snd)) continuous_periodic_function_fourier (w := fun _ => 1) continuous_const
      (Set.mem_univ s)
    simp only [one_mul] at d
    have d' := HasDerivAt.comp_ofReal (z := 0) (HasDerivAt.comp_const_add s ((0 : ℝ) : ℂ)
      (by rw [ofReal_zero, add_zero]; exact d))
    have e (t : ℝ) : (t : ℂ) • cast_to_complex w = cast_to_complex (t • w) := funext fun i => by simp [cast_to_complex]
    simp only [add_smul, e, h1] at d'
    rwa [d'.unique (hasDerivAt_const _ _)] at d
  have h3 := is_const_of_deriv_eq_zero (fun s => (h2 (fun i => (z i).im) s).differentiableAt)
    (fun s => (h2 _ s).deriv) I 0
  rw [zero_smul, ← h1 _ fun i => (z i).re] at h3
  simp only [zero_add] at h3
  rwa [show ((I • cast_to_complex fun i => (z i).im) + cast_to_complex fun i => (z i).re) = z from funext fun i => by
    simp [cast_to_complex, mul_comm I, add_comm]] at h3

theorem gaussian_summable_posdef {Y : Matrix n n ℝ} (h : Y.PosDef) :
    Summable fun l : n → ℤ => Real.exp (-(Real.pi * (range_x_subset_elim_x_y l ⬝ᵥ Y *ᵥ range_x_subset_elim_x_y l))) := by
  classical
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    (f := fun x => x ⬝ᵥ Y *ᵥ x) (by fun_prop) fun x hx =>
      h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  have h1 (x : n → ℝ) : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    by_cases h0 : x = 0
    · simp [h0]
    have n0 := norm_pos_iff.2 h0
    have := hc (‖x‖⁻¹ • x) (by simp [norm_smul, n0.ne'])
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
    rw [← le_div_iff₀ (by positivity)]
    refine this.trans_eq ?_
    field_simp
  obtain ⟨b, index_three, hb⟩ : ∃ b : ℝ, 0 < b ∧ Fintype.card n * b ≤ c :=
    ⟨c / (Fintype.card n + 1), by positivity, by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith⟩
  have s1 : Summable fun m : ℤ => Real.exp (-(b * |(m : ℝ)|)) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 index_three)
    exact Summable.of_nat_of_neg (by simpa [mul_comm] using this) (by simpa [mul_comm] using this)
  have h2 (l : n → ℤ) : Real.exp (-(Real.pi * (range_x_subset_elim_x_y l ⬝ᵥ Y *ᵥ range_x_subset_elim_x_y l))) ≤
      ∏ i, Real.exp (-(b * |(l i : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h3 : ∑ i, b * |(l i : ℝ)| ≤ ∑ _i : n, b * ‖range_x_subset_elim_x_y l‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      have a1 : |(l i : ℝ)| ≤ ‖range_x_subset_elim_x_y l‖ := norm_le_pi_norm (range_x_subset_elim_x_y l) i
      have a2 : |(l i : ℝ)| ≤ |(l i : ℝ)| ^ 2 := by
        exact_mod_cast Int.le_self_sq |l i|
      exact mul_le_mul_of_nonneg_left (a2.trans (by gcongr)) index_three.le
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h3
    have h4 := h1 (range_x_subset_elim_x_y l)
    have h5 : 0 ≤ c * ‖range_x_subset_elim_x_y l‖ ^ 2 := by positivity
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right hb (sq_nonneg ‖range_x_subset_elim_x_y l‖)]
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) h2 (summable_of_sum_le
    (c := ∏ _i : n, ∑' m : ℤ, Real.exp (-(b * |(m : ℝ)|)))
    (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) fun s => ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun l hl => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hl)
    fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ (m : ℤ) => Real.exp (-(b * |(m : ℝ)|))]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    fun _ _ => s1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

theorem product_upper_set {D : Matrix n n ℂ} (hs : D.IsSymm) (h : ∀ a : n → ℝ, cast_to_complex a ⬝ᵥ D *ᵥ cast_to_complex a = 0) : D = 0 := by
  classical
  have e (i : n) : cast_to_complex (Pi.single i 1) = Pi.single i 1 := funext fun j => by
    by_cases k : j = i <;> simp [cast_to_complex, k]
  ext i j
  have h1 := h (Pi.single i 1)
  have h2 := h (Pi.single j 1)
  have h3 := h (Pi.single i 1 + Pi.single j 1)
  simp only [add_periodic_function_fourier, e, mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one,
    single_one_dotProduct, col_apply] at h1 h2 h3
  rw [hs.apply i j] at h3
  rw [Matrix.zero_apply]
  linear_combination (h3 - h1 - h2) / 2

end ring_automorphism_lifting.K.periodic_function_fourier
