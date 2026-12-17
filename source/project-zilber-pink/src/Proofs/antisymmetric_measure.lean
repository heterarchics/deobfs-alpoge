module

public import Proofs.step_coupling_integral_bounds
public import Proofs.antipodal_normed_cone

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

variable {x x' : step_function_structure_entropy_decomposition_determinant L}

theorem antisymmetry_iff_sum_zero_ae : is_orthogonal_pair x x' ↔ ∀ᵐ p ∂joint_step_measure x x', p.1 + p.2 = 0 := by
  have hi : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (joint_step_measure x x') :=
    ((fst_memLp_two_product_measure x x').add (snd_memLp_two_product_measure x x')).integrable_sq
  rw [is_orthogonal_pair, ← norm_eq_zero_iff_normed_cone_structure, ← pow_eq_zero_iff two_ne_zero, second_moment_as_integral, sup_convolution_marginal_sum,
    integral_map (by fun_prop) (by fun_prop),
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp [EventuallyEq]

theorem antisymmetric_coupling_is_diagonal_map (h : is_orthogonal_pair x x') : joint_step_measure x x' = x.measure_m_equals_opaque_constant.map fun a => (a, -a) := by
  rw [← joint_measure_fst_marginal_eq x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [antisymmetry_iff_sum_zero_ae.1 h] with p hp
  exact Prod.ext rfl (by simp; linarith)

theorem dual_step_map_neg (h : is_orthogonal_pair x x') : x'.measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant.map Neg.neg := by
  rw [← product_measure_snd_eq_second x x', antisymmetric_coupling_is_diagonal_map h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem antisymmetric_measure_negation (h : is_orthogonal_pair x x') : x'.step_mean = -x.step_mean := by
  rw [y_mean_via_measure x x', x_mean_via_measure x x', ← integral_neg]
  exact integral_congr_ae (by filter_upwards [antisymmetry_iff_sum_zero_ae.1 h] with p hp; linarith)

theorem inf_step_value_as_interval_measure (h : is_orthogonal_pair x x') (a b : ℝ) :
    val (x.step a ⊓ x'.step (-b)) = x.measure_m_equals_opaque_constant.real (Icc a b) := by
  rw [← joint_cdf_quadrant_formula, antisymmetric_coupling_is_diagonal_map h,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext
  simp

theorem sum_step_values_lower_bound (h : is_orthogonal_pair x x') (a : ℝ) : lift_sum_formula L ≤ val (x.step a) + val (x'.step (-a)) := by
  have h2 : val (x'.step (-a)) = x.measure_m_equals_opaque_constant.real (Iic a) := by
    rw [← real_icI_eq_val_step, dual_step_map_neg h, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  linarith [real_iio_eq_total_minus_step x a, measureReal_mono (μ := x.measure_m_equals_opaque_constant) (Iio_subset_Iic_self (a := a))]

theorem zero_measure_implies_disjoint_steps (h : is_orthogonal_pair x x') {a b : ℝ} (hab : x.measure_m_equals_opaque_constant (Icc a b) = 0) :
    x.step a ⊓ x'.step (-b) = ⊥ :=
  valued_complete_lattice.nonpositive_implies_bot (by rw [inf_step_value_as_interval_measure h, measureReal_def, hab]; simp)

private theorem val_additive_on_disjoint {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, valued_complete_lattice.val_bot] using valued_lattice.val_add_modular S T

theorem zero_point_measure_implies_complementary_steps (h : is_orthogonal_pair x x') {a : ℝ} (ha : x.measure_m_equals_opaque_constant {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd : x.step a ⊓ x'.step (-a) = ⊥ := zero_measure_implies_disjoint_steps h (by rwa [Icc_self])
  exact IsCompl.of_eq hd
    (valued_complete_lattice.val_ge_diameter_eq_top ((sum_step_values_lower_bound h a).trans (val_additive_on_disjoint hd).ge))

private def gen_set_at_j (c : ℝ) : ℝ → ℝ := fun b => if c < b then 1 else 0

private theorem indicator_above_is_monotone (c : ℝ) : chain_threshold_structure (gen_set_at_j c) where
  mono b d _ := by
    unfold gen_set_at_j
    split_ifs <;> linarith
  function_growth_bounds := ⟨1, fun b => by
    unfold gen_set_at_j
    split_ifs <;> simp
    positivity⟩

private theorem indicator_above_one_iff {c b : ℝ} : 1 ≤ gen_set_at_j c b ↔ c < b := by
  unfold gen_set_at_j
  split_ifs <;> simp [*]

private theorem identity_satisfies_ultrafilter_limit_structure_3 : chain_threshold_structure (id : ℝ → ℝ) :=
  ⟨monotone_id, 1, fun a => by simp only [id, one_mul]; linarith⟩

theorem complementary_step_and_sup_over_open_interval (h : is_orthogonal_pair x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := indicator_above_is_monotone (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [comp_step_formula, indicator_above_one_iff]
  have key := joint_measure_map_under_composition id _ identity_satisfies_ultrafilter_limit_structure_3 hl x x'
  rw [comp_identity, antisymmetric_coupling_is_diagonal_map h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.measure_m_equals_opaque_constant.real (Iio a) := by
    rw [← hT, ← joint_measure_marginal_snd x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [indicator_above_one_iff]
  have hinf : val (x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b) = 0 := by
    rw [← hT, ← joint_cdf_quadrant_formula x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert measureReal_empty (μ := x.measure_m_equals_opaque_constant)
    ext
    simp [indicator_above_one_iff]
  have hd := valued_complete_lattice.nonpositive_implies_bot hinf.le
  refine IsCompl.of_eq hd (valued_complete_lattice.val_ge_diameter_eq_top ?_)
  rw [val_additive_on_disjoint hd, hT']
  linarith [real_iio_eq_total_minus_step x a]

private theorem compl_step_ae_exclusion {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂joint_step_measure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (joint_step_measure x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [joint_cdf_quadrant_formula, h.inf_eq_bot, valued_complete_lattice.val_bot]
  have hu := measureReal_union_add_inter (μ := joint_step_measure x x') (s := Ici a ×ˢ (univ : Set ℝ))
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, hinf, joint_measure_marginal_fst, joint_measure_marginal_snd] at hu
  have hc : (joint_step_measure x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    rw [measureReal_compl
      ((measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)), product_measure_real_univ_eq_base]
    linarith [h.sup_eq_top ▸ val_additive_on_disjoint h.inf_eq_bot, show val (⊤ : L) = lift_sum_formula L from rfl]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 hinf),
    mem_ae_iff.2 ((measureReal_eq_zero_iff).1 hc)] with p h1 h2
  exact ⟨h1, by simpa using h2⟩

theorem neg_relation_dense_criterion {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : is_orthogonal_pair x x' := by
  obtain ⟨t, h_theta_zero, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [antisymmetry_iff_sum_zero_ae]
  filter_upwards [ae_all_iff.2 fun a : t => compl_step_ae_exclusion (h a (h_theta_zero a.2))] with p hp
  by_contra kernel_nonzero
  rcases lt_or_gt_of_ne kernel_nonzero with hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show p.1 < -p.2 by linarith)
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show -p.2 < p.1 by linarith)
    exact (hp ⟨a, ha⟩).1 ⟨h2.le, by simp only; linarith⟩

theorem relation_preserved_under_composition_dual_step_coupling_integrals (h : is_orthogonal_pair x x') (φ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hφ' : chain_threshold_structure fun a => -φ (-a)) :
    is_orthogonal_pair (comp φ hφ x) (comp _ hφ' x') := by
  have h_max_ideal_prop := hφ.mono.measurable
  have phi_measurable := hφ'.mono.measurable
  rw [antisymmetry_iff_sum_zero_ae, joint_measure_map_under_composition,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [antisymmetry_iff_sum_zero_ae.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]

theorem atom_measure_vanishes_almost_everywhere (x : step_function_structure_entropy_decomposition_determinant L) : ∀ᵐ a, x.measure_m_equals_opaque_constant {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.measure_m_equals_opaque_constant {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun a b hab => disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
