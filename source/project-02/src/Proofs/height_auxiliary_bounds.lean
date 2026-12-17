import Proofs.algebraic_integer_height_bound

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data

open differential_operator_structure (valuation_transfer_main)

private lemma log_50_lt_4 : Real.log 50 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc (50 : ℝ) < 2.7182818283 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4

theorem height_bound_from_auxiliary_hahn_series_main_theorems : height_bound_from_auxiliary_prop := by
  intro intertwining_structured_decomposition_partition_3 hfin hinf F _ _ g n m A χ h hg hm hr_intro hh
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_measure_bound_6, hsum⟩ := hh
  intro η θ hη hθ h_eta_theta
  obtain ⟨infinite_place_sum, r, hr, h_partition_bound⟩ := intertwining_structured_decomposition_partition_3 F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      ((η (w.comap (algebraMap F E))).coeff 0)) ≤ w.mult * (m * Real.log 50 - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : approximation_property_height_bound_conjectures_3 g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf F E g n m A χ w.embedding ι (μ w) (η (w.comap (algebraMap F E))) hg hm hr_intro hdisc
      (hη _).1 ((hη _).2.2 _ hσ)
    rw [map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E ((η (w.comap (algebraMap F E))).coeff 0)) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (hη _).2.1)
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E ((θ (r w)).coeff 0))) ≤
      -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin F E g n m A χ (r w).1 w ι (ν w) (θ (r w)) hg hm hr_intro (fun x => hr w x) hι (hθ (r w)).1
      (hθ (r w)).2.2
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E ((θ (r w)).coeff 0)) :=
      FinitePlace.pos_iff.2 ((map_ne_zero _).2 (hθ (r w)).2.1)
    have hb' : w (ν w) ^ m * w (algebraMap F E ((θ (r w)).coeff 0)) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := h_partition_bound (fun v => (θ v).coeff 0) h_eta_theta
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have h_sum_log : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E ((θ (r w)).coeff 0))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ h_measure_bound_6 fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have h_sum_log_2 : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      ((η (w.comap (algebraMap F E))).coeff 0)) ≤
      m * Real.log 50 * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h_log_val := infinite_place_sum fun v => Real.log (v ((η v).coeff 0))
  have total_coeff_degree : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have h_house_bound_m : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  have h4 : 0 ≤ (m : ℝ) * finrank F E * finrank ℚ F * (4 - Real.log 50) := by
    have := log_50_lt_4
    have : (0 : ℝ) ≤ m * finrank F E * finrank ℚ F := by positivity
    nlinarith
  rw [total_coeff_degree] at h_sum_log_2
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
