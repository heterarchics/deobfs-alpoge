import Proofs.bounded_growth_main_bundle

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size

open Set Filter Topology Metric
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)

namespace analytic_norm_bounds

theorem analytic_norm_bound_near_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (kernel_nonzero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (kernel_nonzero.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz coordinate_satisfies_H hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem punctured_nhdb_image_power {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht height_of_finite_family_nonneg => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at height_of_finite_family_nonneg ⊢
    rintro rfl
    exact height_of_finite_family_nonneg (zero_pow hN.ne')

theorem real_pow_exponent_split {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem real_pow_exponent_rearrangement {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

theorem twist_laurent_series {N : ℕ} (hN : 0 < N) {e : ℤ} {m k : ℕ} {a B : ℝ} (ha : 0 < a)
    {y sigma_fst_is_nat_fn sp : ℂ → ℂ} (homogeneous_submodule_as_span : ∀ s : ℂ, s ≠ 0 → ‖sp s‖ = ‖s‖ ^ (e : ℝ))
    (hB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(sp s * sigma_fst_is_nat_fn s) ^ k * y (s ^ N)‖ ≤ B)
    (hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖sigma_fst_is_nat_fn s‖) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y t‖ * ‖t‖ ^ ((k : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) ≤ B / a ^ k := by
  refine punctured_nhdb_image_power hN ?_
  filter_upwards [hB, hmi, self_mem_nhdsWithin] with s hs hab hs0
  have h_derivation_7 : s ≠ 0 := hs0
  have hq : 0 < ‖s‖ := norm_pos_iff.mpr h_derivation_7
  rw [norm_pow, real_pow_exponent_split hq hN, le_div_iff₀ (by positivity)]
  calc ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ k * a ^ k
      = ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ k := by ring
    _ ≤ ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖sigma_fst_is_nat_fn s‖) ^ k := by gcongr
    _ = ‖(sp s * sigma_fst_is_nat_fn s) ^ k * y (s ^ N)‖ := by
        rw [norm_mul, norm_pow, norm_mul, homogeneous_submodule_as_span s h_derivation_7]; ring
    _ ≤ B := hs

end analytic_norm_bounds

theorem analytic_norm_bounds : weight_bound_to_coefficient_determinant_implication := by
  intro hE bounded_analytic g n N e M M' hg hM hC
  obtain ⟨hN, r, hr, hdiff, complex_sign_to_zmod2, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have one_minus_n_le_mu : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have valuation_compat_4 : M ((0 : ℂ) ^ N) = M 0 := by rw [zero_pow hN.ne']
  have box_extension_bound : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have term_mshdkm : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (M (s ^ N)).matroid_isomorphism (M' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : diophantine_approximation_main_3.analytic_family_of_curves fun s => (M' s).tostep_function_structure_matrix_step_filtration_foundations :=
    ⟨r, hr, fun j w => hdiff (Sum.inl (j, w)), fun s hs => ⟨(complex_sign_to_zmod2 s hs).1, (complex_sign_to_zmod2 s hs).2.1⟩⟩
  have h_cardinality_bound_3 := fun j w => hE.h_main_bound_6 g (fun s => (M (s ^ N)).tostep_function_structure_matrix_step_filtration_foundations)
    (fun s => (M' s).tostep_function_structure_matrix_step_filtration_foundations) μ j w hg hdisc (by
      filter_upwards [box_extension_bound] with s hs
      have hf := (hC (s ^ N)).1.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, Φ s, (term_mshdkm s hs.1 hs.2).1⟩
      simp only [valuation_compat_4]; exact hf.2.2.2)
  obtain ⟨han, -⟩ := h_cardinality_bound_3 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := analytic_norm_bounds.analytic_norm_bound_near_zero han (by
    obtain ⟨B, hB⟩ := (h_cardinality_bound_3 0 0).2
    exact hB.mono fun s hs => hs.1)
  simp only [valuation_compat_4] at hab
  have hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖reindexed_matrix_det (M' s).tostep_function_structure_matrix_step_filtration_foundations (M 0).tostep_function_structure_matrix_step_filtration_foundations‖ := by
    filter_upwards [nhdsWithin_le_nhds hab] with s hs using hs.1
  have matrix_entry := fun i j => bounded_analytic g n (fun s => M (s ^ N)) M' μ r i j hg hr hdiff complex_sign_to_zmod2 (by
      filter_upwards [box_extension_bound] with s hs
      refine ⟨?_, Φ s, term_mshdkm s hs.1 hs.2⟩
      simp only [valuation_compat_4]; exact (hC _).1)
  have h_det_formula : ∀ s, reindexed_matrix_det (M' s).tostep_function_structure_matrix_step_filtration_foundations (M (s ^ N)).tostep_function_structure_matrix_step_filtration_foundations =
      reindexed_matrix_det (M' s).tostep_function_structure_matrix_step_filtration_foundations (M 0).tostep_function_structure_matrix_step_filtration_foundations := by
    intro s; simp only [reindexed_matrix_det, to_nat_primrec, (hC (s ^ N)).1.1.2.2.2]
  have hpos : ∀ s, ∑ a, to_nat_primrec (M (s ^ N)).tostep_function_structure_matrix_step_filtration_foundations a = ∑ a, to_nat_primrec (M 0).tostep_function_structure_matrix_step_filtration_foundations a := by
    intro s; simp only [to_nat_primrec, (hC (s ^ N)).1.1.2.2.2]
  refine ⟨(m : ℝ) / N, by positivity, fun p => ?_, ?_⟩
  · rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · rcases lt_or_ge w 0 with hw | hw
      · refine ⟨0, Filter.Eventually.of_forall fun s => ?_⟩
        have h0 : (M s).indicator_map (Sum.inl (j, w)) = 0 := (hC s).1.1.2.1 j w hw
        rw [h0, norm_zero, zero_mul]
      · obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le hw
        obtain ⟨-, B, hB⟩ := h_cardinality_bound_3 j w'
        have hw' : (index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions (Sum.inl (j, (w' : ℤ)) : index_type_resolution_approximation_system n)).toNat = w' := by
          simp [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions]
        refine ⟨B / a ^ w', ?_⟩
        rw [hw']
        refine analytic_norm_bounds.twist_laurent_series hN ha (y := fun t => (M t).indicator_map (Sum.inl (j, (w' : ℤ))))
          (sp := fun s => ((μ s : ℂˣ) : ℂ)) one_minus_n_le_mu ?_ hmi
        filter_upwards [hB] with s hs
        simp only [valuation_compat_4] at hs
        exact hs.2
    · obtain ⟨B, hB⟩ := matrix_entry i j
      have hw' : (index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions (Sum.inr (i, j) : index_type_resolution_approximation_system n)).toNat = j := by
        simp [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions]
      refine ⟨B / a ^ j, ?_⟩
      rw [hw']
      refine analytic_norm_bounds.twist_laurent_series hN ha (y := fun t => (M t).indicator_map (Sum.inr (i, j)))
        (sp := fun s => ((μ s : ℂˣ) : ℂ)) one_minus_n_le_mu ?_ hmi
      filter_upwards [hB] with s hs
      simp only [valuation_compat_4] at hs
      exact hs
  · obtain ⟨c, hc, h_card_mul_le⟩ := hE.determinant_lower_bound g (fun s => (M' s).tostep_function_structure_matrix_step_filtration_foundations) hg hdisc
    refine ⟨c / b ^ 2, by positivity, analytic_norm_bounds.punctured_nhdb_image_power hN ?_⟩
    obtain ⟨-, B, hB⟩ := h_cardinality_bound_3 0 0
    filter_upwards [hB, box_extension_bound, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds h_card_mul_le]
      with s hs hs' hab' h_conditional H hH
    simp only [valuation_compat_4] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hf := (hC (s ^ N)).1.1
    have hiS := term_mshdkm s hs'.1 hs'.2
    have hint' : IsIntegrallyClosed (M' s).ring := by
      have h1 := (hC (s ^ N)).2
      rw [← hiS.1.2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (M (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', h_apply_27⟩ := (hE.main_implication_13 g (M' s).tostep_function_structure_matrix_step_filtration_foundations (complex_sign_to_zmod2 s hsr).2.1 hint').1
    have heq := (hE.main_implication_13 g (M (s ^ N)).tostep_function_structure_matrix_step_filtration_foundations hf.1 (hC _).2).2 (M' s).tostep_function_structure_matrix_step_filtration_foundations (μ s) (Φ s)
      H H' hf.2.1 (complex_sign_to_zmod2 s hsr).2.1 hiS.1 hH h_apply_27
    rw [h_det_formula, hpos, one_minus_n_le_mu s hs'.1] at heq
    have hc' := h_conditional H' h_apply_27
    have floor_log_pos : 0 < ‖reindexed_matrix_det (M' s).tostep_function_structure_matrix_step_filtration_foundations (M 0).tostep_function_structure_matrix_step_filtration_foundations‖ := norm_pos_iff.mpr hs.1
    have key := analytic_norm_bounds.real_pow_exponent_rearrangement hq hN (∑ a, to_nat_primrec (M 0).tostep_function_structure_matrix_step_filtration_foundations a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, to_nat_primrec (M 0).tostep_function_structure_matrix_step_filtration_foundations a : ℕ) : ℝ) * ((e : ℝ) / N)
      - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, to_nat_primrec (M 0).tostep_function_structure_matrix_step_filtration_foundations a)
    set sigma_fst_is_nat_fn := ‖reindexed_matrix_det (M' s).tostep_function_structure_matrix_step_filtration_foundations (M 0).tostep_function_structure_matrix_step_filtration_foundations‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have h_fst_sq_le_prod_sq : sigma_fst_is_nat_fn ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have corollary_Q : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos floor_log_pos 2)
    calc c / b ^ 2 * X * sigma_fst_is_nat_fn ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * sigma_fst_is_nat_fn ^ 2 := heq.symm

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size
