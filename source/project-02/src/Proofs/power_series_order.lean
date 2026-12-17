import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace prop_chain_b_final_result
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry NumberField
open LaurentSeries (derivative)
open scoped LaurentSeries

section Series
variable {F : Type} [Field F]

theorem laurent_derivative_coeff_laurent_series_map_coefficients (f : F⸨X⸩) (n : ℤ) :
    (derivative F f).coeff n = ((n + 1 : ℤ) : F) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    zsmul_eq_mul]
  simp

theorem order_coeff_nonzero {w : F⸨X⸩} (hw : w ≠ 0) : w.coeff w.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact mt HahnSeries.leadingCoeff_eq_zero.1 hw

theorem order_eq_zero_iff_x {w : F⸨X⸩} (hneg : ∀ n < 0, w.coeff n = 0) (h0 : w.coeff 0 ≠ 0) :
    w.order = 0 := by
  have hw : w ≠ 0 := fun h => h0 (by simp [h])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  exact order_coeff_nonzero hw (hneg _ (not_le.1 hlt))

theorem product_order_zero_coeff {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0) (hg : 0 ≤ g.order) :
    (∀ n < 0, (g * w).coeff n = 0) ∧ (g * w).coeff 0 = g.coeff 0 * w.coeff 0 := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  have add_order_eq_n : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [add_order_eq_n]; omega), ?_⟩
  rcases hg.lt_or_eq with hlt | heq
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := g) hlt,
      HahnSeries.coeff_eq_zero_of_lt_order (x := g * w) (by rw [add_order_eq_n]; exact hlt), zero_mul]
  · have := HahnSeries.coeff_mul_order_add_order g w
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← heq, hw0, add_zero] at this
    exact this

theorem product_order_nonneg_converse {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0)
    (hneg : ∀ n < 0, (g * w).coeff n = 0) (h0 : (g * w).coeff 0 ≠ 0) : 0 ≤ g.order := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at h0
  have add_order_eq_n : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  by_contra hlt
  exact order_coeff_nonzero (mul_ne_zero hg0 hw) (by rw [add_order_eq_n]; exact hneg _ (not_le.1 hlt))

theorem derivative_power_order_one {f : F⸨X⸩} (hf : f.order = 1) (m : ℕ) :
    (derivative F f ^ m).order = 0 ∧ derivative F f ^ m ≠ 0 ∧
      (derivative F f ^ m).coeff 0 = f.coeff 1 ^ m ∧ f.coeff 1 ≠ 0 := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : f.coeff 1 ≠ 0 := by
    have := order_coeff_nonzero rational_in_zmultiples_implies_zero
    rwa [hf] at this
  have hneg : ∀ n < 0, (derivative F f).coeff n = 0 := fun n hn => by
    rw [laurent_derivative_coeff_laurent_series_map_coefficients, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf]; omega), mul_zero]
  have moller_character_formula : (derivative F f).coeff 0 = f.coeff 1 := by
    rw [laurent_derivative_coeff_laurent_series_map_coefficients]
    simp
  have hu0 : (derivative F f).order = 0 := order_eq_zero_iff_x hneg (by rw [moller_character_formula]; exact hc)
  have hu : derivative F f ≠ 0 := fun h => hc (by rw [← moller_character_formula, h]; simp)
  refine ⟨by rw [HahnSeries.order_pow, hu0, smul_zero], pow_ne_zero _ hu, ?_, hc⟩
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : 0 ≤ (derivative F f ^ k).order := by rw [HahnSeries.order_pow, hu0, smul_zero]
    rw [pow_succ, (product_order_zero_coeff hu0 hu hk).2, ih, moller_character_formula, pow_succ]

end Series

section valuation_transfer_main
variable {F : Type} [Field F]

theorem infinite_place_log_mul_pow (v : InfinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (InfinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (InfinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

variable [NumberField F]

theorem finite_place_log_mul_pow (v : FinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (FinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (FinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

theorem product_formula_log_sum_zero {c : F} (hc : c ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) +
      ∑ᶠ v : FinitePlace F, Real.log (v c) = 0 := by
  have h := NumberField.prod_abs_eq_one hc
  have h1 : ∀ w : InfinitePlace F, 0 < w c ^ w.mult :=
    fun w => pow_pos (InfinitePlace.pos_iff.2 hc) _
  have h2 : ∀ w : FinitePlace F, 0 < w c := fun w => FinitePlace.pos_iff.2 hc
  have hA : ∏ w : InfinitePlace F, w c ^ w.mult ≠ 0 := (Finset.prod_pos fun w _ => h1 w).ne'
  have hB : ∏ᶠ w : FinitePlace F, w c ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have := congrArg Real.log h
  rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun w _ => (h1 w).ne'),
    Real.log_finprod h2] at this
  simpa [Real.log_pow] using this

theorem finite_set_finite_place_equiv {c : F} (hc : c ≠ 0) (m : ℕ) (a' : FinitePlace F → F) :
    {v : FinitePlace F | v (a' v * c ^ m) ≠ 1}.Finite ↔
      {v : FinitePlace F | v (a' v) ≠ 1}.Finite := by
  have hC : (Function.mulSupport fun v : FinitePlace F => v c).Finite :=
    FinitePlace.hasFiniteMulSupport hc
  constructor
  · intro hf
    refine (hf.union hC).subset fun v frame_derivative_formula => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn frame_derivative_formula
    apply frame_derivative_formula
    rw [← hn.1, map_mul, map_pow, hn.2, one_pow, mul_one]
  · intro hf
    refine (hf.union hC).subset fun v frame_derivative_formula => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn frame_derivative_formula
    apply frame_derivative_formula
    rw [map_mul, map_pow, hn.1, hn.2, one_pow, mul_one]

theorem product_formula_invariance {c : F} (hc : c ≠ 0) (m : ℕ) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hfin : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v * c ^ m)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v * c ^ m)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) := by
  have hP := product_formula_log_sum_zero hc
  simp only [infinite_place_log_mul_pow _ (ha _) hc, finite_place_log_mul_pow _ (ha' _) hc]
  have hs1 : Function.HasFiniteSupport fun v : FinitePlace F => Real.log (v (a' v)) := by
    refine hfin.subset fun v frame_derivative_formula => ?_
    simp only [Function.mem_support] at frame_derivative_formula
    simp only [Set.mem_ofPred_eq]
    intro h1
    rw [h1, Real.log_one] at frame_derivative_formula
    exact frame_derivative_formula rfl
  have pfaffian_as_determinant_of_submatrix : Function.HasFiniteSupport fun v : FinitePlace F => (m : ℝ) * Real.log (v c) := by
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun v frame_derivative_formula => ?_
    simp only [Function.mem_support] at frame_derivative_formula
    simp only [Function.mem_mulSupport]
    intro h1
    rw [h1, Real.log_one, mul_zero] at frame_derivative_formula
    exact frame_derivative_formula rfl
  rw [finsum_add_distrib hs1 pfaffian_as_determinant_of_submatrix, ← mul_finsum]
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (a v)) + m * Real.log (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hI]
  linear_combination (m : ℝ) * hP

end valuation_transfer_main

section step_function_structure_matrix_step_filtration_foundations
variable {F : Type} [Field F] {C : smooth_proper_integral_curve F}

theorem valuation_subring_membership_equiv (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = stalk_image_subring x) {n : ℕ} (y : Fin n → C.X) (m : ℕ) :
    ∀ ω, ω ∈ C.submodule_infimum_outside_set (Set.range y) m ↔
      ∀ W ∉ Set.range fun i => (e (y i)).1, Over F W → ω ∈ submodule_span_differential F m (W : Set C.field) := by
  intro ω
  have h_set_eq_singleton : ∀ x, (((e x).1 : ValuationSubring C.field) : Set C.field) =
      ((stalk_image_subring x : Subring C.field) : Set C.field) := fun x => by
    rw [← he x]
    rfl
  simp only [submodule_infimum_outside_set, Submodule.mem_iInf]
  constructor
  · intro h W hW hO
    have hx : e.symm ⟨W, hO⟩ ∉ Set.range y := by
      rintro ⟨i, hi⟩
      exact hW ⟨i, by simp only [hi, Equiv.apply_symm_apply]⟩
    have := h _ hx
    rwa [← h_set_eq_singleton, Equiv.apply_symm_apply] at this
  · intro h x hx
    have hW : (e x).1 ∉ Set.range fun i => (e (y i)).1 := by
      rintro ⟨i, hi⟩
      exact hx ⟨i, e.injective (Subtype.ext hi)⟩
    have := h _ hW (e x).2
    rwa [h_set_eq_singleton] at this

theorem valuation_lt_one_from_condition (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = stalk_image_subring x) (x : C.X) {g : C.field}
    (h : integral_element_at_point x g) : (e x).1.valuation g < 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  have hmem : ∀ z : C.field, z ∈ (e x).1 ↔ ∃ b, algebraMap _ C.field b = z := fun z => by
    change z ∈ (e x).1.toSubring ↔ _
    rw [he x]
    rfl
  have mem : algebraMap _ C.field a ∈ (e x).1 := (hmem _).2 ⟨a, rfl⟩
  refine ((e x).1.valuation_lt_one_iff ⟨_, mem⟩).1 ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := (hmem _).1 ((u⁻¹ : ((e x).1)ˣ) : (e x).1).2
  have ha' := (IsLocalRing.mem_maximalIdeal a).1 ha
  apply ha'
  have hab : a * b = 1 := IsFractionRing.injective _ C.field ?_
  · exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  have h1 : (((⟨_, mem⟩ : (e x).1) * ((u⁻¹ : ((e x).1)ˣ) : (e x).1) : (e x).1) : C.field) = 1 := by
    rw [← hu, u.mul_inv]
    rfl
  rw [map_mul, map_one, hb]
  exact h1

end step_function_structure_matrix_step_filtration_foundations

theorem h_vanishes_on_U (G : cone_hypotheses) (hm_applied : lindelof_matches_concrete_definition) (h_integral : lindelof_complex_bound) (h_finrank_le_s : lindelof_absolute_value_equivalence)
    (h_weighted_homog_sum : valuation_characterization_via_embeddings) (h_intro_var_19 : order_and_coefficient_characterization) : height_equality_condition := by
  intro F _ _ C x j n m y χ h hx hm hχ
  have : PerfectField F := PerfectField.ofCharZero
  have h_le_hi : purely_transcendental F C.field := (G.words' F C).1
  obtain ⟨-, e, coroot_commutes_with_other_e⟩ := G.valuation_local_props F C
  have he : ∀ x, (e x).1.toSubring = stalk_image_subring x := fun x => (coroot_commutes_with_other_e x).1
  have hPx := h_intro_var_19 F C x j hx
  have pred_trace : ∀ t : C.field, (j t).order = 1 → Transcendental F t := by
    intro t ht halg
    obtain ⟨c, rfl⟩ := h_le_hi.2 t halg
    rw [AlgHom.commutes] at ht
    apply (derivative_power_order_one ht 0).2.2.2
    rw [HahnSeries.algebraMap_apply']
    simp
  let P : Fin n → ValuationSubring C.field := fun i => (e (y i).sequence_term).1
  have hPc : ∀ i, Over F (P i) ∧ ∀ f (c : valuation_adjoin_subalgebra j), j f = c.1 →
      (P i).valuation (f - algebraMap F C.field (χ i c)) < 1 := fun i =>
    ⟨(e (y i).sequence_term).2, fun f c hf => valuation_lt_one_from_condition e he _ (hχ i f c hf)⟩
  have intertwining_structured_decomposition_partition_3 := valuation_subring_membership_equiv e he (fun i => (y i).sequence_term) m
  constructor
  · intro hC η θ hη hθ hfin
    obtain ⟨t, ht⟩ := hx.1
    obtain ⟨hw0, hw, hwc, hc⟩ := derivative_power_order_one (F := F) ht m
    have h_norm_sq_nonneg := pred_trace t ht
    have h_main_bound := h_weighted_homog_sum F C.field h_le_hi j t m ⟨t, ht⟩ h_norm_sq_nonneg hm n χ P hPc
    have applied_2 := h_integral F C.field h_le_hi j t m ⟨t, ht⟩ h_norm_sq_nonneg hm
    have h_result_40 := h_finrank_le_s F C.field h_le_hi j t m ⟨t, ht⟩ h_norm_sq_nonneg hm
    choose s hs1 pfaffian_as_determinant_of_submatrix using fun v => (h_main_bound (η v)).1 (hη v).1
    choose s' h_s1_ne_zero h_respects_complexes using fun v => (h_main_bound (θ v)).1 (hθ v).1
    have key : ∀ (g : C.field) (ζ : F⸨X⸩), ζ = j g * derivative F (j t) ^ m →
        (∀ k < 0, ζ.coeff k = 0) → ζ.coeff 0 ≠ 0 →
          0 ≤ (j g).order ∧ ζ.coeff 0 = (j g).coeff 0 * (j t).coeff 1 ^ m ∧ (j g).coeff 0 ≠ 0 := by
      intro g ζ hζ h1 h2
      subst hζ
      have hg := product_order_nonneg_converse hw0 hw h1 h2
      have h3 := (product_order_zero_coeff hw0 hw hg).2
      rw [hwc] at h3
      refine ⟨hg, h3, fun h0 => h2 (by rw [h3, h0, zero_mul])⟩
    have eta_bound := fun v => key (s v) (η v) (hs1 v) (hη v).1.1 (hη v).2.1
    have h_theta_2 := fun v => key (s' v) (θ v) (h_s1_ne_zero v) (hθ v).1.1 (hθ v).2.1
    have h_frobenius : {v : FinitePlace F | v ((j (s' v)).coeff 0) ≠ 1}.Finite := by
      refine (finite_set_finite_place_equiv hc m _).1 ?_
      simpa only [(h_theta_2 _).2.1] using hfin
    have hle := hC t s (fun v => (j (s v)).coeff 0) s' (fun v => (j (s' v)).coeff 0)
      ((hPx.1 t).2 ht)
      (fun v => ⟨⟨(intertwining_structured_decomposition_partition_3 _).2 (pfaffian_as_determinant_of_submatrix v), (hPx.2 _ _).2 ⟨(eta_bound v).1, rfl⟩, (eta_bound v).2.2⟩,
        fun σ hσ => by
          rw [hm_applied]
          exact (applied_2 σ (s v)).1 (by rw [← hs1 v]; exact (hη v).2.2 σ hσ)⟩)
      (fun v => ⟨⟨(intertwining_structured_decomposition_partition_3 _).2 (h_respects_complexes v), (hPx.2 _ _).2 ⟨(h_theta_2 v).1, rfl⟩, (h_theta_2 v).2.2⟩,
        (h_result_40 v.1 (s' v)).1 (by rw [← h_s1_ne_zero v]; exact (hθ v).2.2)⟩) h_frobenius
    simp only [(eta_bound _).2.1, (h_theta_2 _).2.1]
    rw [product_formula_invariance hc m _ _ (fun v => (eta_bound v).2.2) (fun v => (h_theta_2 v).2.2) h_frobenius]
    exact hle
  · intro hP t s a s' a' ht hs hs' hfin
    have height_eq_one_when_in_ring := (hPx.1 t).1 ht
    obtain ⟨hw0, hw, hwc, hc⟩ := derivative_power_order_one (F := F) height_eq_one_when_in_ring m
    have h_norm_sq_nonneg := pred_trace t height_eq_one_when_in_ring
    have h_main_bound := h_weighted_homog_sum F C.field h_le_hi j t m ⟨t, height_eq_one_when_in_ring⟩ h_norm_sq_nonneg hm n χ P hPc
    have applied_2 := h_integral F C.field h_le_hi j t m ⟨t, height_eq_one_when_in_ring⟩ h_norm_sq_nonneg hm
    have h_result_40 := h_finrank_le_s F C.field h_le_hi j t m ⟨t, height_eq_one_when_in_ring⟩ h_norm_sq_nonneg hm
    have key : ∀ (g : C.field) (b : F), integral_element_at_point x.sequence_term (g - algebraMap F _ b) →
        (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
      intro g b frame_derivative_formula
      obtain ⟨h1, h2⟩ := (hPx.2 g b).1 frame_derivative_formula
      rw [(product_order_zero_coeff hw0 hw h1).2, hwc, h2]
    have h_frobenius : {v : FinitePlace F |
        v ((j (s' v) * derivative F (j t) ^ m).coeff 0) ≠ 1}.Finite := by
      simp only [key _ _ (hs' _).1.2.1]
      exact (finite_set_finite_place_equiv hc m a').2 hfin
    have hle := hP (fun v => j (s v) * derivative F (j t) ^ m)
      (fun v => j (s' v) * derivative F (j t) ^ m)
      (fun v => ⟨(h_main_bound _).2 ⟨s v, rfl, (intertwining_structured_decomposition_partition_3 _).1 (hs v).1.1⟩,
        by rw [key _ _ (hs v).1.2.1]; exact mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc),
        fun σ hσ => (applied_2 σ (s v)).2 (by rw [← hm_applied]; exact (hs v).2 σ hσ)⟩)
      (fun v => ⟨(h_main_bound _).2 ⟨s' v, rfl, (intertwining_structured_decomposition_partition_3 _).1 (hs' v).1.1⟩,
        by rw [key _ _ (hs' v).1.2.1]; exact mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc),
        (h_result_40 v.1 (s' v)).2 (hs' v).2⟩) h_frobenius
    simp only [key _ _ (hs _).1.2.1, key _ _ (hs' _).1.2.1] at hle
    rwa [product_formula_invariance hc m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle

end prop_chain_b_final_result

theorem prop_chain_b_final_result : algebraic_independence_chain_to_order_coefficient_characterization := by
  intro G hm_applied _ h_integral h_finrank_le_s h_weighted_homog_sum h_intro_var_19
  exact prop_chain_b_final_result.h_vanishes_on_U G hm_applied h_integral h_finrank_le_s h_weighted_homog_sum h_intro_var_19

end bounded_height_framework.smooth_proper_integral_curve
