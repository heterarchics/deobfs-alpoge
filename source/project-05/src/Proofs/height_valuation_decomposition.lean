module
public import Proofs.derivation_height_basis

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.valuations_heights
open NumberField Height MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

private theorem finite_exceptional_places_for_nonvanishing {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra kernel_nonzero
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi kernel_nonzero))

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem finite_place_sup_positive_valuations_heights {F ι : Type} [Field F] [NumberField F] [Finite ι] {y : ι → F} {i₀ : ι}
    (hy : y i₀ ≠ 0) (w : FinitePlace F) : 0 < ⨆ i, w (y i) :=
  lt_of_lt_of_le (FinitePlace.pos_iff.2 hy) (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)

private theorem infinite_place_sup_positive {F ι : Type} [Field F] [NumberField F] [Finite ι] {y : ι → F} {i₀ : ι}
    (hy : y i₀ ≠ 0) (v : InfinitePlace F) : 0 < ⨆ i, v (y i) :=
  lt_of_lt_of_le (InfinitePlace.pos_iff.2 hy) (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)

private theorem finite_place_sup_eq_one_when_units {F ι : Type} [Field F] [NumberField F] [Finite ι] {y : ι → F} {i₀ : ι}
    (hy : y i₀ ≠ 0) (w : FinitePlace F) (h : ∀ i, y i ≠ 0 → w (y i) = 1) : (⨆ i, w (y i)) = 1 := by
  have : Nonempty ι := ⟨i₀⟩
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · by_cases hi : y i = 0
    · rw [hi, map_zero]; exact zero_le_one
    · rw [h i hi]
  · rw [← h i₀ hy]
    exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀

private theorem logHeight_formula {F ι : Type} [Field F] [NumberField F] [Finite ι] {y : ι → F} {i₀ : ι}
    (hy : y i₀ ≠ 0) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, (⨆ i, w (y i)) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra h_w_mem_t
      exact hw (hT w h_w_mem_t))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (infinite_place_sup_positive hy v) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => finite_place_sup_positive_valuations_heights hy w
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (infinite_place_sup_positive hy v) _).ne'),
    Real.log_prod (fun w _ => (finite_place_sup_positive_valuations_heights hy w).ne')]
  simp only [Real.log_pow]

theorem existence_bounded_place_set (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [NumberField F] [Algebra k F] {ι' : Type} [Finite ι']
    (σ : ι' → MvPolynomial (Fin (r + 1)) k) {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e) (x : Fin (r + 1) → F)
    {o : Fin (r + 1)} (hxo : x o = 1) (i₀ : ι') (hi₀ : aeval x (σ i₀) ≠ 0) :
    ∃ (T₀ S : Finset (FinitePlace F)) (c : FinitePlace F → Fin (r + 1)),
      (∀ w ∈ T₀, ∀ o', ω.Λ o' = ∅ → ∃ j, w (x o') < w (x j)) ∧
      (∀ w ∈ S, ω.Λ (c w) = ∅ ∧ x (c w) ≠ 0 ∧ (∀ l, w (x l / x (c w)) ≤ 1) ∧
        (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) < 1) ∧
      (e : ℝ) * logHeight x - logHeight (fun i => aeval x (σ i)) ≤
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) +
        ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) := by
  classical
  have hx0 : x o ≠ 0 := by rw [hxo]; exact one_ne_zero
  obtain ⟨T1, analytic_approx⟩ := finite_exceptional_places_for_nonvanishing x
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := finite_exceptional_places_for_nonvanishing fun i => aeval x (σ i)
  set T := T1 ∪ iterated_tower_bounds with hT
  have hM1 : ∀ w ∉ T, (⨆ l, w (x l)) = 1 := fun w hw =>
    finite_place_sup_eq_one_when_units hx0 w (analytic_approx w fun h => hw (Finset.mem_union_left _ h))
  have hN1 : ∀ w ∉ T, (⨆ i, w (aeval x (σ i))) = 1 := fun w hw =>
    finite_place_sup_eq_one_when_units (y := fun i => aeval x (σ i)) hi₀ w (iterated_tower_bounds_2 w fun h => hw (Finset.mem_union_right _ h))
  set P : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (x o') < w (x j) with hP
  set c : FinitePlace F → Fin (r + 1) := fun w =>
    if h : ∃ o', ω.Λ o' = ∅ ∧ ∀ j, w (x j) ≤ w (x o') then h.choose else o with h_c_def_3
  have hc : ∀ w, ¬ P w → ω.Λ (c w) = ∅ ∧ ∀ j, w (x j) ≤ w (x (c w)) := by
    intro w hw
    have h : ∃ o', ω.Λ o' = ∅ ∧ ∀ j, w (x j) ≤ w (x o') := by
      simp only [hP, not_forall, not_exists, not_lt] at hw
      obtain ⟨o', ho', h⟩ := hw
      exact ⟨o', ho', h⟩
    simp only [h_c_def_3, dif_pos h]
    exact h.choose_spec
  have hxc : ∀ w, ¬ P w → 0 < w (x (c w)) := fun w hw =>
    lt_of_lt_of_le (FinitePlace.pos_iff.2 hx0) ((hc w hw).2 o)
  set s : FinitePlace F → ℝ := fun w => ⨆ i, w (aeval (fun l => x l / x (c w)) (σ i)) with hs
  have hloc : ∀ w, ¬ P w →
      Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) = -Real.log (s w) := by
    intro w hw
    have hpos := hxc w hw
    have h_witt_zero : x (c w) ≠ 0 := FinitePlace.pos_iff.1 hpos
    have hM : (⨆ l, w (x l)) = w (x (c w)) :=
      le_antisymm (ciSup_le (hc w hw).2) (le_ciSup (f := fun l => w (x l)) (Finite.bddAbove_range _) (c w))
    have h_sum_elim_eq_2 : (fun l => x l / x (c w)) = (x (c w))⁻¹ • x := by
      funext l
      simp [div_eq_inv_mul]
    have theta_series_eq : s w = (w (x (c w)))⁻¹ ^ e * ⨆ i, w (aeval x (σ i)) := by
      rw [Real.mul_iSup_of_nonneg (pow_nonneg (inv_nonneg.2 hpos.le) _)]
      simp only [hs, h_sum_elim_eq_2]
      congr 1
      funext i
      rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hσ i), map_mul, map_pow, map_inv₀]
    have hN := finite_place_sup_positive_valuations_heights (y := fun i => aeval x (σ i)) hi₀ w
    rw [hM, theta_series_eq, ← Real.log_inv]
    congr 1
    rw [inv_pow, mul_inv, inv_inv, div_eq_mul_inv]
  refine ⟨T.filter P, (T.filter fun w => ¬ P w).filter fun w => s w < 1, c, fun w hw => (Finset.mem_filter.1 hw).2,
    fun w hw => ?_, ?_⟩
  · obtain ⟨hw1, hws⟩ := Finset.mem_filter.1 hw
    have hwP := (Finset.mem_filter.1 hw1).2
    have hpos := hxc w hwP
    refine ⟨(hc w hwP).1, FinitePlace.pos_iff.1 hpos, fun l => ?_, hws⟩
    rw [map_div₀, div_le_one hpos]
    exact (hc w hwP).2 l
  · set lam : FinitePlace F → ℝ := fun w => Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) with is_homogeneous_2
    have hinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) =
        (e : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ l, v (x l)) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (aeval x (σ i))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Real.log_div (pow_pos (infinite_place_sup_positive hx0 v) _).ne'
        (infinite_place_sup_positive (y := fun i => aeval x (σ i)) hi₀ v).ne', Real.log_pow]
      ring
    have hfin : ∑ w ∈ T, lam w = (e : ℝ) * ∑ w ∈ T, Real.log (⨆ l, w (x l)) -
        ∑ w ∈ T, Real.log (⨆ i, w (aeval x (σ i))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [is_homogeneous_2]
      rw [Real.log_div (pow_pos (finite_place_sup_positive_valuations_heights hx0 w) _).ne'
        (finite_place_sup_positive_valuations_heights (y := fun i => aeval x (σ i)) hi₀ w).ne', Real.log_pow]
    have hsplit : ∑ w ∈ T, lam w = ∑ w ∈ T.filter P, lam w +
        (∑ w ∈ (T.filter fun w => ¬ P w).filter fun w => s w < 1, lam w +
          ∑ w ∈ (T.filter fun w => ¬ P w).filter fun w => ¬ s w < 1, lam w) := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not]
    have hneg : ∑ w ∈ (T.filter fun w => ¬ P w).filter fun w => ¬ s w < 1, lam w ≤ 0 := by
      refine Finset.sum_nonpos fun w hw => ?_
      obtain ⟨hw1, hws⟩ := Finset.mem_filter.1 hw
      rw [is_homogeneous_2]
      simp only
      rw [hloc w (Finset.mem_filter.1 hw1).2, neg_nonpos]
      exact Real.log_nonneg (not_lt.1 hws)
    have hS : ∑ w ∈ (T.filter fun w => ¬ P w).filter fun w => s w < 1, lam w =
        ∑ w ∈ (T.filter fun w => ¬ P w).filter fun w => s w < 1, -Real.log (s w) :=
      Finset.sum_congr rfl fun w hw => hloc w (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2
    rw [logHeight_formula hx0 T hM1, logHeight_formula (y := fun i => aeval x (σ i)) hi₀ T hN1, hinf]
    have := hfin
    rw [hsplit, hS] at this
    simp only [hs] at this hneg ⊢
    linarith

end valuation_height_bounds_4.derivation_height_main.valuations_heights
