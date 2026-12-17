import Proofs.dixon_abc_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.composite_algebraic_properties_structure

open NumberField Height Module Polynomial
open adelic_structure
open bounded_height_framework.height_bound_conjectures_2.adelic_structure

namespace sum_log_bound_holds

open IsDedekindDomain

theorem abs_norm_le_place_value {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K)
    (h : 1 < w x) : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  have hk := Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero _)
    (by aesop)]
  push_cast
  conv_lhs => rw [← zpow_one ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm _).le)
  simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
    WithZero.lt_unzero_iff] using hk

theorem place_extension_formula {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (w : FinitePlace F) (v : FinitePlace E)
    (h : v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal) (x : F) :
    v (algebraMap F E x) = w x ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  have : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := ⟨h.symm⟩
  have := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal v.maximalIdeal x
  simpa [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal] using this

def finite_place_of_prime_over {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (q : w.maximalIdeal.asIdeal.primesOver (𝓞 E)) : FinitePlace E :=
  FinitePlace.mk ⟨q.1, q.2.1, by
    have := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q.1⟩

theorem lies_over_iff_under {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) :
    v ∈ gen_set_at_j E {w} ↔ v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal := by
  simp [gen_set_at_j]

open Classical in
theorem sum_log_bound_over_places {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (t : F) (height_of_finite_family_nonneg : t ≠ 0) (h_const_apply : w t < 1) (u : FinitePlace E → ℝ)
    (T : Finset (FinitePlace E)) (hT : ∀ v, u v ≠ 0 → v ∈ T)
    (hu : ∀ v ∈ gen_set_at_j E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) :
    (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ v ∈ T.filter (· ∈ gen_set_at_j E {w}), u v := by
  classical
  set p := w.maximalIdeal.asIdeal with hp
  set L := Real.log (Ideal.absNorm p) with hL
  have hN1 : (1 : ℝ) < Ideal.absNorm p := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h_pow_pos_4 : 0 < L := Real.log_pos hN1
  have wt_nonneg : 0 < w t := FinitePlace.pos_iff.mpr height_of_finite_family_nonneg
  have hinv : (Ideal.absNorm p : ℝ) ≤ w t⁻¹ :=
    abs_norm_le_place_value w t⁻¹ (by rw [map_inv₀]; exact one_lt_inv₀ wt_nonneg |>.mpr h_const_apply)
  have w_log_t : L ≤ -Real.log (w t) := by
    rw [← Real.log_inv, ← map_inv₀]
    exact Real.log_le_log (by linarith) hinv
  have hbound : ∀ v ∈ gen_set_at_j E {w}, ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L ≤ u v := by
    intro v frame_derivative_formula
    refine le_trans ?_ (hu v frame_derivative_formula)
    rw [place_extension_formula w v ((lies_over_iff_under w v).mp frame_derivative_formula) t, Real.log_pow]
    have : (0 : ℝ) ≤ ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos : ∀ v ∈ gen_set_at_j E {w}, 0 < v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) := by
    intro v frame_derivative_formula
    have : v.maximalIdeal.asIdeal.LiesOver p := ⟨((lies_over_iff_under w v).mp frame_derivative_formula).symm⟩
    exact Nat.mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
      (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))
  have : Fintype (p.primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at hsum
  have h_algebra_map_in_e : ∀ v ∈ gen_set_at_j E {w}, v ∈ T := fun v frame_derivative_formula ↦ hT v (by
    have h1 := hbound v frame_derivative_formula
    have h2 : (0 : ℝ) < ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by exact_mod_cast hpos v frame_derivative_formula
    have := mul_pos h2 h_pow_pos_4
    linarith)
  have main_conjunction_third_group_holds : ∀ q : p.primesOver (𝓞 E), (finite_place_of_prime_over w q).maximalIdeal.asIdeal = q.1 := by
    intro q
    simp [finite_place_of_prime_over, FinitePlace.maximalIdeal_mk]
  have hcast : (finrank F E : ℝ) * L = ∑ q : p.primesOver (𝓞 E),
      ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
    rw [← Finset.sum_mul, ← hsum]
    push_cast
    rfl
  rw [hcast]
  calc ∑ q : p.primesOver (𝓞 E), ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L
      = ∑ v ∈ T.filter (· ∈ gen_set_at_j E {w}), ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
        refine Finset.sum_bij (fun q _ ↦ finite_place_of_prime_over w q) ?_ ?_ ?_ ?_
        · intro q _
          have frame_derivative_formula : finite_place_of_prime_over w q ∈ gen_set_at_j E {w} := by
            rw [lies_over_iff_under, main_conjunction_third_group_holds]
            exact q.2.2.over.symm
          exact Finset.mem_filter.mpr ⟨h_algebra_map_in_e _ frame_derivative_formula, frame_derivative_formula⟩
        · intro q₁ _ q₂ _ h
          apply Subtype.ext
          rw [← main_conjunction_third_group_holds q₁, ← main_conjunction_third_group_holds q₂, h]
        · intro v frame_derivative_formula
          have hv' := (lies_over_iff_under w v).mp (Finset.mem_filter.mp frame_derivative_formula).2
          refine ⟨⟨v.maximalIdeal.asIdeal, v.maximalIdeal.isPrime, ⟨hv'.symm⟩⟩,
            Finset.mem_univ _, ?_⟩
          simp only [finite_place_of_prime_over]
          exact FinitePlace.mk_maximalIdeal v
        · intro q _
          rw [main_conjunction_third_group_holds]
    _ ≤ ∑ v ∈ T.filter (· ∈ gen_set_at_j E {w}), u v :=
        Finset.sum_le_sum fun v frame_derivative_formula ↦ hbound v (Finset.mem_filter.mp frame_derivative_formula).2

end sum_log_bound_holds

theorem sum_log_bound_holds : sum_log_bound_dixon_abc_height_bounds := by
  intro F E _ _ _ _ _ S u hS hu0 hsupp ht
  classical
  set T := hsupp.toFinset with ht_def
  have hT : ∀ v, u v ≠ 0 → v ∈ T := fun v h ↦ hsupp.mem_toFinset.mpr h
  have hfin : ∑ᶠ v, u v = ∑ v ∈ T, u v :=
    finsum_eq_sum_of_support_subset u (by simp [ht_def])
  rw [hfin, sum_log_abs_norm_places, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.mul_sum]
  calc ∑ w ∈ hS.toFinset, (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ hS.toFinset, ∑ v ∈ T.filter (· ∈ gen_set_at_j E {w}), u v := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨t, height_of_finite_family_nonneg, h_const_apply, htu⟩ := ht w (hS.mem_toFinset.mp hw)
        exact sum_log_bound_holds.sum_log_bound_over_places w t height_of_finite_family_nonneg h_const_apply u T hT htu
    _ = ∑ v ∈ hS.toFinset.biUnion (fun w ↦ T.filter (· ∈ gen_set_at_j E {w})), u v := by
        rw [Finset.sum_biUnion]
        intro w₁ _ w₂ _ kernel_nonzero
        simp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro v _ h₁ h₂
        apply kernel_nonzero
        rw [sum_log_bound_holds.lies_over_iff_under] at h₁ h₂
        exact FinitePlace.maximalIdeal_injective
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h₁.symm.trans h₂))
    _ ≤ ∑ v ∈ T, u v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦ hu0 v
        intro v frame_derivative_formula
        obtain ⟨w, -, frame_derivative_formula⟩ := Finset.mem_biUnion.mp frame_derivative_formula
        exact (Finset.mem_filter.mp frame_derivative_formula).1

end bounded_height_framework.height_bound_conjectures_2.composite_algebraic_properties_structure
