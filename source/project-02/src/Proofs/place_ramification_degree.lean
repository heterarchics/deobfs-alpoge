import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open NumberField Module IsDedekindDomain

variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

variable (E) in
private def place_under (w : FinitePlace E₁) : FinitePlace E :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 E))

variable (E) in
private def finite_place_local_degree (w : FinitePlace E₁) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 E) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 E)

private theorem place_of_algebra_map_eq_power (w : FinitePlace E₁) (x : E) :
    w (algebraMap E E₁ x) = place_under E w x ^ finite_place_local_degree E w := by
  have : w.maximalIdeal.asIdeal.LiesOver (w.maximalIdeal.under (𝓞 E)).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (K := E) (L := E₁)
    (w.maximalIdeal.under (𝓞 E)) w.maximalIdeal x
  have h1 : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w := FinitePlace.mk_maximalIdeal w
  rw [h1] at h
  exact h

private theorem place_under_lies_over {w : FinitePlace E₁} {v : FinitePlace E} (h : place_under E w = v) :
    w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := by
  subst h
  exact ⟨by simp [place_under, FinitePlace.maximalIdeal_mk]⟩

private theorem fiber_of_place_under_finite (v : FinitePlace E) : {w : FinitePlace E₁ | place_under E w = v}.Finite := by
  refine Set.Finite.of_finite_image (f := fun w : FinitePlace E₁ => w.maximalIdeal.asIdeal) ?_ ?_
  · refine (IsDedekindDomain.primesOver_finite v.maximalIdeal.asIdeal (𝓞 E₁)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.maximalIdeal.isPrime, place_under_lies_over hw⟩
  · intro w₁ _ w₂ _ h
    exact (FinitePlace.maximalIdeal_inj w₁ w₂).1 (HeightOneSpectrum.ext h)

private theorem sum_ef_equals_degree_cone_fundamental_theory (v : FinitePlace E) :
    ∑ w ∈ (fiber_of_place_under_finite (E₁ := E₁) v).toFinset, finite_place_local_degree E w = finrank E E₁ := by
  rw [IsFractionRing.finrank_eq (𝓞 E) E (𝓞 E₁) E₁, ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal]
  refine Finset.sum_bij' (fun w hw => ⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, place_under_lies_over
      ((fiber_of_place_under_finite v).mem_toFinset.1 hw)⟩)
    (fun q _ => FinitePlace.mk ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro w _
    exact Finset.mem_univ _
  · intro q _
    rw [Set.Finite.mem_toFinset]
    show FinitePlace.mk ((FinitePlace.mk _).maximalIdeal.under (𝓞 E)) = v
    rw [FinitePlace.maximalIdeal_mk]
    conv_rhs => rw [← FinitePlace.mk_maximalIdeal v]
    congr 1
    ext1
    exact (q.2.2.over).symm
  · intro w _
    exact FinitePlace.mk_maximalIdeal w
  · intro q _
    ext1
    simp [FinitePlace.maximalIdeal_mk]
  · intro w _
    rfl

private theorem sum_ef_times_function (f : FinitePlace E → ℝ) (hf : f.support.Finite) :
    (fun w : FinitePlace E₁ => (finite_place_local_degree E w : ℝ) * f (place_under E w)).support.Finite ∧
      ∑ᶠ w : FinitePlace E₁, (finite_place_local_degree E w : ℝ) * f (place_under E w) = finrank E E₁ * ∑ᶠ v, f v := by
  classical
  have hU : (place_under E ⁻¹' f.support : Set (FinitePlace E₁)).Finite :=
    hf.preimage' fun v _ => fiber_of_place_under_finite v
  have hsub : (fun w : FinitePlace E₁ => (finite_place_local_degree E w : ℝ) * f (place_under E w)).support ⊆ hU.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    exact right_ne_zero_of_mul hw
  refine ⟨hU.subset (by simpa using hsub), ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp),
    ← Finset.sum_fiberwise_of_maps_to (g := place_under E) (t := hf.toFinset) (fun w hw => by simpa using hw),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v frame_derivative_formula => ?_
  have h_filter_eq : hU.toFinset.filter (fun w => place_under E w = v) = (fiber_of_place_under_finite (E₁ := E₁) v).toFinset := by
    ext w
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      simpa using frame_derivative_formula
  rw [h_filter_eq, ← sum_ef_equals_degree_cone_fundamental_theory (E₁ := E₁) v, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(fiber_of_place_under_finite v).mem_toFinset.1 hw]

open Classical in
private theorem sum_multiplicity_over_fiber (v : InfinitePlace E) :
    ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁) = v), (w.mult : ℝ) =
      finrank E E₁ * v.mult := by
  have h_set_eq_singleton : ∀ w : InfinitePlace E₁, w.comap (algebraMap E E₁) = v ↔ w.LiesOver v := by
    intro w
    constructor
    · rintro rfl
      exact ⟨rfl⟩
    · intro h
      exact InfinitePlace.LiesOver.comap_eq w v
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank (L := E₁) v
  set s := Finset.univ.filter (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁) = v)
  have hu : (InfinitePlace.unramifiedPlacesOver E₁ v).ncard = (s.filter (fun w => w.IsUnramified E)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [s, InfinitePlace.unramifiedPlacesOver, h_set_eq_singleton]
  have hr : (InfinitePlace.ramifiedPlacesOver E₁ v).ncard = (s.filter (fun w => ¬ w.IsUnramified E)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [s, InfinitePlace.ramifiedPlacesOver, h_set_eq_singleton]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun w => w.IsUnramified E)]
  have h1 : ∀ w ∈ s.filter (fun w => w.IsUnramified E), (w.mult : ℝ) = v.mult := by
    intro w hw
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [← hw.1, hw.2.eq]
  have h2 : ∀ w ∈ s.filter (fun w => ¬ w.IsUnramified E), (w.mult : ℝ) = 2 ∧ v.IsReal := by
    intro w hw
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨?_, hw.1 ▸ (InfinitePlace.isRamified_iff.1 hw.2).2⟩
    have hc := InfinitePlace.not_isReal_iff_isComplex.2 (InfinitePlace.isRamified_iff.1 hw.2).1
    simp [InfinitePlace.mult, hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl (fun w hw => (h2 w hw).1), Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← key, hu, hr]
  by_cases frame_derivative_formula : v.IsReal
  · simp only [InfinitePlace.mult, frame_derivative_formula, ↓reduceIte]
    push_cast
    ring
  · have : s.filter (fun w => ¬ w.IsUnramified E) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      exact fun w hw => frame_derivative_formula (h2 w hw).2
    rw [this]
    simp

private theorem sum_infinite_place_weighted (f : InfinitePlace E → ℝ) :
    ∑ w : InfinitePlace E₁, (w.mult : ℝ) * f (w.comap (algebraMap E E₁)) = finrank E E₁ * ∑ v, (v.mult : ℝ) * f v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← sum_multiplicity_over_fiber v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.1 hw).2]

private lemma sum_split_infinite_finite_places {F : Type} [Field F] [NumberField F] (g : valuation_subring_data_reduced_basis_valuation F → ℝ) (hg : g.support.Finite) :
    ∑ᶠ w, g w = ∑ v : InfinitePlace F, g (.inl v) + ∑ᶠ v : FinitePlace F, g (.inr v) := by
  classical
  have ht : (fun v : FinitePlace F => g (.inr v)).support.Finite :=
    hg.preimage Sum.inr_injective.injOn
  have hs : g.support ⊆ (Finset.univ.disjSum ht.toFinset : Finset (valuation_subring_data_reduced_basis_valuation F)) := by
    rintro (v | v) frame_derivative_formula
    · simp
    · simpa using frame_derivative_formula
  rw [finsum_eq_sum_of_support_subset g hs, Finset.sum_disjSum,
    finsum_eq_sum_of_support_subset _ (s := ht.toFinset) (by simp)]

private lemma system_approximation_transfer (Q : System) {E E₁ : Type} [Field E] [Field E₁] (ρ : E →+* E₁) (x' : Fin Q.N → E)
    {ν : E₁} (hν : ν ≠ 0)
    (h_bound_97 : Q.triple_from_pair (Q.loc_scale ν (ρ ∘ x')) = (fun z => (z.1, Q.loc_scale ν (ρ ∘ z.2))) '' Q.triple_from_pair x')
    (v : AbsoluteValue E ℝ) (w : AbsoluteValue E₁ ℝ) (hmono : ∀ y y', v y ≤ v y' → w (ρ y) ≤ w (ρ y')) {c : E}
    (h : Q.weighted_homogeneous_support_condition x' v c) : Q.weighted_homogeneous_support_condition (Q.loc_scale ν (ρ ∘ x')) w (ν * ρ c) := by
  obtain ⟨hc, z, hz, hle⟩ := h
  refine ⟨mul_ne_zero hν ((map_ne_zero ρ).2 hc), (z.1, Q.loc_scale ν (ρ ∘ z.2)), h_bound_97 ▸ ⟨z, hz, rfl⟩, fun p hp => ?_⟩
  simp only [System.loc_scale, Function.comp_apply]
  rw [map_mul, map_zpow₀, mul_zpow, map_mul, map_zpow₀ w ν, ← map_zpow₀ ρ]
  exact mul_le_mul_of_nonneg_left (hmono _ _ (hle p hp)) (zpow_nonneg (apply_nonneg w ν) _)

theorem main_theorem_50 : cone_property_2 := by
  intro hPL _ sl_condition _ Q F E _ _ _ _ _ x x' h hQ hM hS
  obtain ⟨existence_special_eigenvector, h_splits_2, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨a, b, ha, hb, hbf, hsum⟩ := hS
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, ?_⟩
  have h_bound_97 := ((sl_condition Q E E₁ (algebraMap E E₁) x' ν hQ existence_special_eigenvector hν).2.2 h_splits_2).2.1
  rw [hx]
  have remaining_component : ∀ w : FinitePlace E₁, w ν ≠ 0 := fun w => (map_ne_zero w).2 hν
  have hc_applied : ∀ w : InfinitePlace E₁, w ν ≠ 0 := fun w => (map_ne_zero w).2 hν
  have H_product_rule := ((hPL E₁).2.2.1 ν hν)
  have h_measure_bound_6 : {w : FinitePlace E₁ | w ν ≠ 1}.Finite :=
    H_product_rule.1.preimage (f := Sum.inr) Sum.inr_injective.injOn
  have h_log_bound_support : (fun v : FinitePlace E => Real.log (v (b v))).support.Finite :=
    hbf.subset fun v frame_derivative_formula h1 => frame_derivative_formula (by simp [h1])
  obtain ⟨bilinear_form_sub_left, h_f_property_5⟩ := sum_ef_times_function (E₁ := E₁) _ h_log_bound_support
  refine ⟨fun w => ν * algebraMap E E₁ (a (w.comap (algebraMap E E₁))),
    fun w => ν * algebraMap E E₁ (b (place_under E w)), fun w => ?_, fun w => ?_, ?_, ?_⟩
  · refine system_approximation_transfer Q _ x' hν h_bound_97 _ _ (fun y y' hy => ?_) (ha _)
    show w (algebraMap E E₁ y) ≤ w (algebraMap E E₁ y')
    rwa [← InfinitePlace.comap_apply, ← InfinitePlace.comap_apply]
  · refine system_approximation_transfer Q _ x' hν h_bound_97 _ _ (fun y y' hy => ?_) (hb _)
    show w _ ≤ w _
    rw [place_of_algebra_map_eq_power, place_of_algebra_map_eq_power]
    exact pow_le_pow_left₀ (apply_nonneg _ _) hy _
  · refine (h_measure_bound_6.union (hbf.preimage' fun v _ => fiber_of_place_under_finite v)).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hc
    apply hw
    show w (ν * algebraMap E E₁ (b (place_under E w))) = 1
    rw [map_mul, place_of_algebra_map_eq_power, hc.1, hc.2, one_pow, one_mul]
  · have hinf : ∑ w : InfinitePlace E₁,
        (w.mult : ℝ) * Real.log (w (ν * algebraMap E E₁ (a (w.comap (algebraMap E E₁))))) =
        ∑ w : InfinitePlace E₁, (w.mult : ℝ) * Real.log (w ν) +
          finrank E E₁ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (a v)) := by
      rw [← sum_infinite_place_weighted (fun v => Real.log (v (a v))), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul, Real.log_mul (hc_applied w) ((map_ne_zero w).2 ((map_ne_zero _).2 (ha _).1)), mul_add,
        InfinitePlace.comap_apply]
    have h_log_support_finite : (fun w : FinitePlace E₁ => Real.log (w ν)).support.Finite :=
      h_measure_bound_6.subset fun w hw h1 => hw (by simp [h1])
    have hfin : ∑ᶠ w : FinitePlace E₁, Real.log (w (ν * algebraMap E E₁ (b (place_under E w)))) =
        ∑ᶠ w : FinitePlace E₁, Real.log (w ν) +
          ∑ᶠ w : FinitePlace E₁, (finite_place_local_degree E w : ℝ) * Real.log (place_under E w (b (place_under E w))) := by
      rw [← finsum_add_distrib h_log_support_finite bilinear_form_sub_left]
      refine finsum_congr fun w => ?_
      rw [map_mul, place_of_algebra_map_eq_power,
        Real.log_mul (remaining_component w) (pow_ne_zero _ ((map_ne_zero _).2 (hb _).1)), Real.log_pow]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ w : InfinitePlace E₁, (w.mult : ℝ) * Real.log (w ν) +
        ∑ᶠ w : FinitePlace E₁, Real.log (w ν) = 0 := by
      rw [← H_product_rule.2, sum_split_infinite_finite_places _ (H_product_rule.1.subset fun w hw h1 => hw (by simp [h1]))]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      show _ = Real.log (w ν ^ w.mult)
      rw [Real.log_pow]
    rw [hinf, hfin, h_f_property_5, ← Module.finrank_mul_finrank F E E₁]
    have hle := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) (finrank E E₁))
    push_cast
    linarith

end bounded_height_framework.height_bound_conjectures_2.Cone
