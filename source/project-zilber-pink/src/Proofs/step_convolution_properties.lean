module

public import Proofs.lattice_step_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
variable {L : Type*} [valued_complete_lattice L]

theorem step_inf_le_convolution_step (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (height_sum_le_bounded_arithmetic_instances_3 x y).step (a + b) := by
  rw [sum_decomposition_sum_elim]
  exact le_iInf₂ fun c hc => le_iSup_of_le a
    (inf_le_inf_left _ (y.anti (by have := Set.mem_Iio.1 hc; linarith)))

theorem sum_beta_bound {x y z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    height_sum_le_bounded_arithmetic_instances_3 x y ≤ z := by
  intro c
  rw [sum_decomposition_sum_elim, z.left c]
  exact iInf₂_mono fun c' _ => iSup_le fun a =>
    (h a (c' - a)).trans_eq (congrArg z.step (by ring))

theorem convolution_monotone {x x' y y' : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ x') (h' : y ≤ y') : height_sum_le_bounded_arithmetic_instances_3 x y ≤ height_sum_le_bounded_arithmetic_instances_3 x' y' :=
  sum_beta_bound fun a b => (inf_le_inf (h a) (h' b)).trans (step_inf_le_convolution_step x' y' a b)

theorem convolution_const_eq_scale (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : height_sum_le_bounded_arithmetic_instances_3 x (const c) = x.translate_step c := by
  refine le_antisymm (sum_beta_bound fun a b => ?_) fun d => ?_
  · rw [shift_step_eq_translate, const_step_eq_ite]
    split_ifs with hb
    · exact inf_le_left.trans (x.anti (by linarith))
    · simp
  · simpa [shift_step_eq_translate, const_step_value] using step_inf_le_convolution_step x (const c) (d - c) c

theorem convolution_scale_le (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : height_sum_le_bounded_arithmetic_instances_3 (x.translate_step c) y ≤ (height_sum_le_bounded_arithmetic_instances_3 x y).translate_step c :=
  sum_beta_bound fun a b => by
    rw [shift_step_eq_translate, shift_step_eq_translate]
    exact (step_inf_le_convolution_step x y (a - c) b).trans_eq (congrArg (height_sum_le_bounded_arithmetic_instances_3 x y).step (by ring))

theorem convolution_scale_eq (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : height_sum_le_bounded_arithmetic_instances_3 (x.translate_step c) y = (height_sum_le_bounded_arithmetic_instances_3 x y).translate_step c := by
  refine le_antisymm (convolution_scale_le x y c) fun d => ?_
  simpa [step_add_compose] using convolution_scale_le (x.translate_step c) y (-c) (d - c)

section Comp
variable {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) {a : ℝ}

theorem comp_step_le_of_preimage_bound {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a := by
  rw [comp_step_formula]
  exact le_iSup₂_of_le b hb le_rfl

theorem comp_step_eq_when_galois {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [comp_step_formula, hc]
  exact le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le c (le_refl c) le_rfl)

theorem comp_step_top_when_unbounded (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ := by
  simp [comp_step_formula, ha, x.top]

theorem comp_step_bot_when_bounded (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ := by
  simp [comp_step_formula, fun b => not_le.2 (ha b)]

theorem comp_step_inf_le_inner_product_integral_identities_3 {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) :
    (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step_formula, iSup_subtype', inf_comm]
  rcases isEmpty_or_nonempty {b // b ∈ {b : ℝ | a ≤ φ b}} with hB | hB
  · simp
  exact (valued_complete_lattice.inf_distrib_iSup_directed (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    S).trans_le (iSup_le fun b => (inf_comm _ _).trans_le (hS b b.2))

end Comp

private theorem comp_step_inf_le_max {φ ψ χ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (hχ : chain_threshold_structure χ) (x : step_function_structure_entropy_decomposition_determinant L)
    {a b c : ℝ} (hc : ∀ s t, a ≤ φ s → b ≤ ψ t → c ≤ χ (max s t)) :
    (comp φ hφ x).step a ⊓ (comp ψ hψ x).step b ≤ (comp χ hχ x).step c :=
  comp_step_inf_le_inner_product_integral_identities_3 hφ x fun s hs => by
    rw [inf_comm]
    refine comp_step_inf_le_inner_product_integral_identities_3 hψ x fun t ht => ?_
    refine le_trans ?_ (comp_step_le_of_preimage_bound hχ x (hc s t hs ht))
    rcases le_total s t with hst | hst <;> simp [hst]

theorem comp_identity (h : chain_threshold_structure id) (x : step_function_structure_entropy_decomposition_determinant L) : comp id h x = x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => comp_step_eq_when_galois h x (c := a) fun _ => Iff.rfl)

theorem comp_scalar_mul_eq (t : ℝ≥0) (h : chain_threshold_structure fun a => t * a) (x : step_function_structure_entropy_decomposition_determinant L) : scaling t x = comp _ h x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [scale_step_eq_div, const_step_eq_ite]
  split_ifs with ht ha
  · exact (comp_step_top_when_unbounded h x fun b => by simpa [ht] using ha).symm
  · exact (comp_step_bot_when_bounded h x fun b => by simpa [ht] using not_le.1 ha).symm
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    exact (comp_step_eq_when_galois h x fun b => (div_le_iff₀' ht').symm).symm

theorem comp_clamp_eq (A : ℝ≥0) (h : chain_threshold_structure fun a => max (-A) (min A a)) (x : step_function_structure_entropy_decomposition_determinant L) :
    is_rat_trunc A x = comp _ h x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [restrict_step_eq_ite]
  have hA : (0 : ℝ) ≤ A := A.coe_nonneg
  split_ifs with h1 h2
  · exact (comp_step_top_when_unbounded h x fun b => le_max_of_le_left h1).symm
  · refine (comp_step_eq_when_galois h x fun b => ⟨fun hb => ?_, fun hb => ?_⟩).symm
    · exact ((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _)
    · exact le_max_of_le_right (le_min h2 hb)
  · exact (comp_step_bot_when_bounded h x fun b =>
      (max_le (by linarith) (min_le_left _ _)).trans_lt (not_le.1 h2)).symm

theorem step_one_eq_floor_comp {δ θ : ℝ} (hδ : 0 < δ) (h : chain_threshold_structure fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : step_function_structure_entropy_decomposition_determinant L) :
    quantize_step δ θ hδ x = comp _ h x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [ceil_shift_step_eq]
  refine (comp_step_eq_when_galois h x fun b => ?_).symm
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ,
    le_sub_iff_add_le']

theorem almost_everywhere_bound_from_le_shift {x y : step_function_structure_entropy_decomposition_determinant L} {δ : ℝ} (h : x ≤ y.translate_step δ) :
    ∀ᵐ p ∂joint_step_measure x y, p.1 ≤ p.2 + δ := by
  have h0 : ∀ q : ℚ, joint_step_measure x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := fun q => by
    have hs : Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ) =
        Ici (q : ℝ) ×ˢ univ \ Ici (q : ℝ) ×ˢ Ici ((q : ℝ) - δ) := by
      ext; simp +contextual [Prod.le_def, lt_sub_iff_add_lt]
    rw [← measureReal_eq_zero_iff, hs, measureReal_sdiff (prod_mono subset_rfl (subset_univ _))
      (measurableSet_Ici.prod measurableSet_Ici), joint_measure_marginal_fst, joint_cdf_quadrant_formula,
      inf_eq_left.2 ((h q).trans_eq (by simp)), sub_self]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_iUnion_null h0))
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, norm_inv_two_rat_le_one.le, mem_Iio.2 (by linarith)⟩

theorem pair_fst_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1) (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).integrable one_le_two

theorem pair_snd_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.2) (joint_step_measure x y) :=
  (snd_memLp_two_product_measure x y).integrable one_le_two

theorem x_mean_via_measure (x y : step_function_structure_entropy_decomposition_determinant L) : x.step_mean = ∫ p, p.1 ∂joint_step_measure x y := by
  rw [step_mean, ← joint_measure_fst_marginal_eq x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem y_mean_via_measure (x y : step_function_structure_entropy_decomposition_determinant L) : y.step_mean = ∫ p, p.2 ∂joint_step_measure x y := by
  rw [step_mean, ← product_measure_snd_eq_second x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem antisymmetry_with {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) (hm : y.step_mean ≤ x.step_mean) : x = y := by
  have hle : ∀ᵐ p ∂joint_step_measure x y, p.1 ≤ p.2 := by
    simpa using almost_everywhere_bound_from_le_shift (x := x) (y := y) (δ := 0) (by simpa using h)
  have heq := (integral_eq_iff_of_ae_le (pair_fst_integrable x y) (pair_snd_integrable x y) hle).1
    (le_antisymm (integral_mono_ae (pair_fst_integrable x y) (pair_snd_integrable x y) hle)
      (by rwa [← x_mean_via_measure, ← y_mean_via_measure]))
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => valued_lattice.antisymmetry_of_val (h a) ?_)
  rw [← joint_measure_marginal_snd x y a, ← joint_measure_marginal_fst x y a]
  exact (congrArg ENNReal.toReal (measure_congr
    (eventuallyEqSet_iff.2 (heq.mono fun p hp => by simp [hp])))).symm.le

theorem add_hom_first_component (x y : step_function_structure_entropy_decomposition_determinant L) : (height_sum_le_bounded_arithmetic_instances_3 x y).step_mean = x.step_mean + y.step_mean := by
  rw [step_mean, eq_map_sum, integral_map (by fun_prop) (by fun_prop),
    integral_add (pair_fst_integrable x y) (pair_snd_integrable x y), ← x_mean_via_measure, ← y_mean_via_measure]

theorem comp_equals_map {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : (comp φ h x).measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  rw [measure_m_equals_opaque_constant, joint_measure_map_under_composition φ φ h h x x, Measure.map_map measurable_fst (by fun_prop), measure_m_equals_opaque_constant,
    Measure.map_map hφ measurable_fst]
  rfl

theorem integrable_of_condition {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : Integrable φ x.measure_m_equals_opaque_constant := by
  obtain ⟨C, hC⟩ := h.function_growth_bounds
  refine Integrable.mono'
    (((integrable_const 1).add ((identity_memLp_two x).integrable one_le_two).abs).const_mul C)
    h.mono.measurable.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  simpa [Real.norm_eq_abs] using hC a

theorem comp_integral_value {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : (comp φ h x).step_mean = ∫ a, φ a ∂x.measure_m_equals_opaque_constant := by
  rw [step_mean, comp_equals_map, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

private theorem comp_additive_inner_product_integral_identities_2 {φ ψ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ))
    (x : step_function_structure_entropy_decomposition_determinant L) : (comp (φ + ψ) h x).step_mean = (comp φ hφ x).step_mean + (comp ψ hψ x).step_mean := by
  rw [comp_integral_value, comp_integral_value, comp_integral_value]
  exact integral_add (integrable_of_condition hφ x) (integrable_of_condition hψ x)

theorem comp_additive_inner_product_integral_identities_3 (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ)) (V x : step_function_structure_entropy_decomposition_determinant L) :
    height_sum_le_bounded_arithmetic_instances_3 (comp φ hφ V) (height_sum_le_bounded_arithmetic_instances_3 (comp ψ hψ V) x) = height_sum_le_bounded_arithmetic_instances_3 (comp (φ + ψ) h V) x := by
  refine (antisymmetry_with (sum_beta_bound fun a b => comp_step_inf_le_inner_product_integral_identities_3 h V fun s hs => ?_) ?_).symm
  · have hs' : a ≤ φ s + ψ s := hs
    refine le_trans ?_ ((step_inf_le_convolution_step _ _ (φ s) (ψ s + b)).trans ((height_sum_le_bounded_arithmetic_instances_3 _ _).anti (by linarith)))
    exact le_inf (inf_le_left.trans (comp_step_le_of_preimage_bound hφ V le_rfl))
      ((inf_le_inf_right _ (comp_step_le_of_preimage_bound hψ V le_rfl)).trans (step_inf_le_convolution_step _ x (ψ s) b))
  · rw [add_hom_first_component, add_hom_first_component, add_hom_first_component, comp_additive_inner_product_integral_identities_2 hφ hψ, add_assoc]

theorem comp_sum_eq_comp_sum (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ)) (x : step_function_structure_entropy_decomposition_determinant L) :
    height_sum_le_bounded_arithmetic_instances_3 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  refine antisymmetry_with (sum_beta_bound fun a b => comp_step_inf_le_max hφ hψ h x fun s t hs ht => ?_) ?_
  · exact add_le_add (hs.trans (hφ.mono (le_max_left s t))) (ht.trans (hψ.mono (le_max_right s t)))
  · rw [add_hom_first_component, comp_additive_inner_product_integral_identities_2 hφ hψ]

end step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
end entropy_decomposition_determinant
