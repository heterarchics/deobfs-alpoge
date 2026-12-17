module
public import Proofs.submodule_index_structure
import Proofs.gaussian_moment_bounds
import Proofs.finsum_cone_properties
import Proofs.measure_valuation_moments

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space

theorem gaussian_projection_from_nonneg {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v) (c : ι → ℝ) :
    μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal :=
  integral_closure_condition_integral_closure_valuation_correspondence.gaussian_projection_from_nonneg (X := fun i (x : ι → ℝ) => x i) measurable_pi_apply h c

theorem gaussian_projections_imply_independent_gaussians {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v : ι → ℝ≥0)
    (h : ∀ c : ι → ℝ, μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c : ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form : ⇑φ = fun x => ∑ i, c i * x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hc, mul_comm]
  have single : ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]

variable {L : Type} [valued_complete_lattice L]

theorem sub_equiv_mapped_inductive.bounded_respects {y : step_function_structure_entropy_decomposition_determinant L} {v : ℝ≥0} (h : y.C_measure_equals = gaussianReal 0 v) : sub_equiv_mapped_inductive y := by
  rw [sub_equiv_mapped_inductive, step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, h, integral_closure_condition_integral_closure_valuation_correspondence.gaussian_second_moment_gaussian_moments_2, Real.toNNReal_coe]
theorem sub_equiv_mapped_inductive.zeta_map_vanishes_at_point {y : step_function_structure_entropy_decomposition_determinant L} (h : sub_equiv_mapped_inductive y) (h0 : y ≠ 0) (a : ℝ) : y.C_measure_equals {a} = 0 := by
  have pos : 0 < norm_from_origin y ^ 2 := pow_pos ((norm_nonneg_normed_cone_structure_2 y).lt_of_ne' (mt norm_eq_zero_iff_normed_cone_structure.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
theorem sub_equiv_mapped_inductive.top_val {y : step_function_structure_entropy_decomposition_determinant L} (h : sub_equiv_mapped_inductive y) : top_val L = 1 := by
  rw [← step_function_structure_entropy_decomposition_determinant.real_univ_eq_total y, h, probReal_univ]
theorem sub_equiv_mapped_inductive.lift_output_integrality {y : step_function_structure_entropy_decomposition_determinant L} (h : sub_equiv_mapped_inductive y) : probabilistic_independence_bounds.moment_bound_double_factorial y := fun k => by
  rw [h, integral_closure_condition_integral_closure_valuation_correspondence.gaussian_scaling_gaussian_moments_2, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment_formula]
  exact ⟨(integrable_zpow_gaussian _).const_mul _, (mul_comm _ _).le⟩

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : measure_cell_structure Ω L)

private theorem char_fn_finite_sum {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.tag_of (∑ j ∈ s, g j) = probabilistic_independence_bounds.box_finset_sum s fun j => C.tag_of (g j) := by
  rw [probabilistic_independence_bounds.box_finset_sum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.to_stepFunction_zero
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.to_stepFunction_add, ih, List.map_cons, List.foldr_cons]

private theorem is_probability_measure_of_total_mass_one (h : top_val L = 1) : IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.cell_measure_eq _ .univ, C.cell_univ_eq_top]; exact h)

variable {C} {z : step_function_structure_entropy_decomposition_determinant L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (coupling_measure : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include coupling_measure hg eg

private theorem char_fn_map_pair : step_function_structure_entropy_decomposition_determinant.joint_step_measure (C.tag_of g) z = μ.map fun q => (g' q.1, q.2) :=
  step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.to_stepFunction_ae_eq g hg eg]
    exact coupling_measure _ _ (hg measurableSet_Ici)

private theorem of_sup_is_mapped_measure (b : ℝ≥0) : (b • z ⊞₂ C.tag_of g).C_measure_equals = μ.map fun q => g' q.1 + b * q.2 := by
  have scale := step_function_structure_entropy_decomposition_determinant.scaled_product_measure 1 b (C.tag_of g) z
  rw [step_function_structure_entropy_decomposition_determinant.scalar_one_action_id, ← step_function_structure_entropy_decomposition_determinant.admissible_smul_unfold, char_fn_map_pair coupling_measure hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [add2_comm, step_function_structure_entropy_decomposition_determinant.sup_convolution_vdistribution_formula, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]

end Cells

section unit_ratio_condition
variable {J : Type} [Fintype J] (C : measure_cell_structure (J → ℝ) L) {x : J → step_function_structure_entropy_decomposition_determinant L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.tag_of (f j) = x j)
include hf hx

private theorem exists_Lp_function_for_linear_combination_module_map_teichmuller_2 (a : J → ℝ≥0) : ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.tag_of g = probabilistic_independence_bounds.box_finset_sum Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j : ℝ) • f j, ?_, by simp only [char_fn_finite_sum, C.to_stepFunction_smul, hx]⟩
  have term : ∀ j, ⇑((a j : ℝ) • f j) =ᵐ[C.ν] fun q => (a j : ℝ) * q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j : ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j : ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j

omit [Fintype J] in
private theorem covariance_integral (j k : J) : ∫ q, q j * q k ∂C.ν = inner_product_form (x j) (x k) := by
  rw [← hx, ← hx, step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, C.char_fn_map_pair, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]

end unit_ratio_condition

theorem existence_of_coupling_measure_module_map_teichmuller {J : Type} [Fintype J] (C : measure_cell_structure (J → ℝ) L) {x : J → step_function_structure_entropy_decomposition_determinant L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.tag_of (f j) = x j) {z : step_function_structure_entropy_decomposition_determinant L} (hz : ∀ a, C.is_orthogonal_at_level (z.step a))
    (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0), sub_equiv_mapped_inductive (b • z ⊞₂ probabilistic_independence_bounds.box_finset_sum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * inner_product_form (x j) (x k) + 2 * b * ∑ j, c j * inner_product_form (x j) z + b ^ 2 * norm_from_origin z ^ 2).toNNReal := by
  obtain ⟨μ, _, fst, snd, coupling_measure, -⟩ := C.nonvanishing_extension_lemma hz
  have normalized_squared_norm : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).top_val, ← step_function_structure_entropy_decomposition_determinant.real_univ_eq_total z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, normalized_squared_norm, fst, coupling_measure, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have lp_element_measurable : ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, tag_of⟩ := exists_Lp_function_for_linear_combination_module_map_teichmuller_2 C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [sub_equiv_mapped_inductive, ← tag_of, of_sup_is_mapped_measure coupling_measure (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have par_or_unit : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = inner_product_form (x j) (x k) := fun j k => by
    rw [← covariance_integral C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz : ∀ j, ∫ q, q.1 j * q.2 ∂μ = inner_product_form (x j) z := fun j => by
    rw [← hx, step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, char_fn_map_pair coupling_measure (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have variable_radius_two : ∀ j, ∫ q, q.2 * q.1 j ∂μ = inner_product_form (x j) z := fun j => by simpa only [mul_comm] using xz j
  have off_diagonal_block : ∫ q, q.2 * q.2 ∂μ = norm_from_origin z ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := integral_closure_condition_integral_closure_valuation_correspondence.gaussian_projection_from_nonneg lp_element_measurable cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, par_or_unit, xz, variable_radius_two, off_diagonal_block, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j * _) (b * _)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring

theorem independence_implies_product_measure {J : Type} [Fintype J] (C : measure_cell_structure (J → ℝ) L) {x : J → step_function_structure_entropy_decomposition_determinant L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.tag_of (f j) = x j)
    (h : ∀ a : J → ℝ≥0, sub_equiv_mapped_inductive (probabilistic_independence_bounds.box_finset_sum Finset.univ fun j => a j • x j))
    (greedy_orthogonal_outside : ∀ j k, j ≠ k → inner_product_form (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (norm_from_origin (x j) ^ 2).toNNReal := by
  have := is_probability_measure_of_total_mass_one C (h 0).top_val
  refine gaussian_projections_imply_independent_gaussians _ _ fun c => (gaussian_projection_from_nonneg C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, tag_of⟩ := exists_Lp_function_for_linear_combination_module_map_teichmuller_2 C hf hx a
    have normal := h a
    rw [sub_equiv_mapped_inductive, ← tag_of, C.to_stepFunction_marginal_measure, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag : ∀ j, ∑ k, c j * c k * inner_product_form (x j) (x k) = c j ^ 2 * norm_from_origin (x j) ^ 2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [greedy_orthogonal_outside j k hk.symm, mul_zero],
        dist_self_eq_norm_sq, ← sq]
    simp only [covariance_integral C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]

theorem free_convolution_transfer {V V' z : step_function_structure_entropy_decomposition_determinant L} (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V') (k : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element V V' z)
    (h : ∀ a b : ℝ≥0, sub_equiv_mapped_inductive (a • z ⊞₂ b • V)) (c : ℝ≥0) : sub_equiv_mapped_inductive (z ⊞₂ c • V') := by
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun _ : Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.mirror_point_n, o.mirror_point_n_prime⟩⟩
  obtain ⟨C, coord, step_bound_transfer⟩ := comm.pairing_extension
  obtain ⟨f, eval_shifted, tag_of, relation_degree_bound_general⟩ := step_function_structure_entropy_decomposition_determinant.flat_data_existence C coord ()
  obtain ⟨μ, _, -, coupling_measure, law⟩ := existence_of_coupling_measure_module_map_teichmuller C (x := fun _ => V) (f := fun _ => f) (fun _ => eval_shifted) (fun _ => tag_of)
    (fun a => step_bound_transfer _ fun _ => k a) fun a b => by simpa using h b (a ())
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c : ℝ) * q j := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, eval_shifted] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := of_sup_is_mapped_measure coupling_measure (by fun_prop) eg 1
  rw [one_smul, C.to_stepFunction_smul, relation_degree_bound_general] at box
  exact .bounded_respects (box.trans (law (fun _ => -c) _))

end entropy_decomposition_determinant.module_map_teichmuller
