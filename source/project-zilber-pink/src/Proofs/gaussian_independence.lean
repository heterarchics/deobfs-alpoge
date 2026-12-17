module
public import Proofs.submodule_index_structure
import Proofs.gaussian_moment_properties
import Proofs.finset_sum_cone_lemmas
import Proofs.orthogonal_pair_moments

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space

theorem gaussian_map_linear_combination {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v)
    (c : ι → ℝ) : μ.map (fun x => ∑ i, c i * x i) =
      gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal := by
  exact height_bound_system.gaussian_map_linear_combination (X := fun i (x : ι → ℝ) => x i) (fun i => measurable_pi_apply i) h c

theorem independent_gaussian_characterization {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (h : ∀ c : ι → ℝ,
      μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : ι → ℝ := fun i => L (Pi.single i 1)
  have hc : ∀ i, ⇑(L.comp (.single ℝ (fun _ : ι => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [c, mul_comm,
      show (Pi.single i t : ι → ℝ) = t • Pi.single i 1 by ext j; by_cases j = i <;> simp [*]]
  have hL : ⇑L = fun x => ∑ i, c i * x i := funext fun x => by
    rw [← ContinuousLinearMap.sum_comp_single (L := L) (v := x)]
    exact Finset.sum_congr rfl fun i _ => congrFun (hc i) (x i)
  rw [charFunDual_pi]
  simp_rw [charFunDual_eq_charFun_map_one, hc, hL, h, charFun_map_mul, charFun_gaussianReal,
    ← Complex.exp_sum]
  congr 1
  push_cast [Real.coe_toNNReal _ (sq_nonneg _)]
  simp [Finset.sum_div, mul_comm]

variable {L : Type} [valued_complete_lattice L]

theorem sub_equiv_mapped_inductive.ultraconvergent_congr {y : step_function_structure_entropy_decomposition_determinant L} {v : ℝ≥0} (h : y.measure_m_equals_opaque_constant = gaussianReal 0 v) : sub_equiv_mapped_inductive y := by
  have boolean_component_weight : p_adic_norm_formula y ^ 2 = v := by rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, h, height_bound_system.gaussian_second_moment_gaussian_moments_3]
  rw [sub_equiv_mapped_inductive, h, boolean_component_weight, Real.toNNReal_coe]

theorem sub_equiv_mapped_inductive.le_of_le_R {y : step_function_structure_entropy_decomposition_determinant L} (h : sub_equiv_mapped_inductive y) (h0 : y ≠ 0) (a : ℝ) : y.measure_m_equals_opaque_constant {a} = 0 := by
  have : (p_adic_norm_formula y ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (pow_pos (dist_pos.2 h0) 2)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) this
  rw [h]; exact measure_singleton a

theorem sub_equiv_mapped_inductive.lift_sum_formula {y : step_function_structure_entropy_decomposition_determinant L} (h : sub_equiv_mapped_inductive y) : lift_sum_formula L = 1 := by
  rw [← step_function_structure_entropy_decomposition_determinant.marginal_total_mass y, h]; simp

theorem sub_equiv_mapped_inductive.lift_pair_integrality {y : step_function_structure_entropy_decomposition_determinant L} (h : sub_equiv_mapped_inductive y) : probabilistic_independence_bounds.subgaussian_moment_bound y := by
  intro k
  have hm := memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
  rw [ENNReal.coe_natCast] at hm
  rw [h, ← Real.sq_sqrt (sq_nonneg (p_adic_norm_formula y)), Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 y), height_bound_system.gaussian_scaling_gaussian_moments_3,
    integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussian_even_moment]
  refine ⟨?_, le_of_eq (mul_comm _ _)⟩
  refine (hm.integrable_norm_pow'.const_mul (p_adic_norm_formula y ^ (2 * k))).congr (.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, (even_two_mul k).pow_abs]

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : measure_cell_structure Ω L)

private theorem tail_sum_finset_sum {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.tag_of (∑ j ∈ s, g j) = probabilistic_independence_bounds.span_of_finset_pairwise s fun j => C.tag_of (g j) := by
  rw [probabilistic_independence_bounds.span_of_finset_pairwise, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp [C.lp_to_step_zero]
  | cons a l ih => simp [C.lp_to_step_additive, ih]

private theorem unit_variance_implies_probability_measure (h : lift_sum_formula L = 1) : IsProbabilityMeasure C.ν := by
  have : C.ν.real Set.univ = 1 := by rw [← C.cell_measure_eq _ .univ, C.cell_univ_eq_top]; exact h
  exact ⟨by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using this⟩

variable {C} {z : step_function_structure_entropy_decomposition_determinant L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (coupling_measure : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include coupling_measure hg eg

private theorem pair_map_eq_pushforward : step_function_structure_entropy_decomposition_determinant.joint_step_measure (C.tag_of g) z = μ.map fun q => (g' q.1, q.2) := by
  refine step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.step_function_eq_cell_ae g hg eg a,    ← coupling_measure {ω | a ≤ g' ω} b (hg measurableSet_Ici)]
  congr 1

private theorem of_smul_sup (b : ℝ≥0) :
    (b • z ⊞₂ C.tag_of g).measure_m_equals_opaque_constant = μ.map fun q => g' q.1 + b * q.2 := by
  have h2 : step_function_structure_entropy_decomposition_determinant.joint_step_measure z (C.tag_of g) = μ.map fun q => (q.2, g' q.1) := by
    rw [step_function_structure_entropy_decomposition_determinant.joint_measure_swap, pair_map_eq_pushforward coupling_measure hg eg, Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [step_function_structure_entropy_decomposition_determinant.sup_convolution_marginal_sum, step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← step_function_structure_entropy_decomposition_determinant.scale_one (C.tag_of g), step_function_structure_entropy_decomposition_determinant.scaled_product_measure, h2,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext q; simp [add_comm]

end Cells

section matrix_equivalence
variable {J : Type} [Fintype J] (C : measure_cell_structure (J → ℝ) L) {x : J → step_function_structure_entropy_decomposition_determinant L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.tag_of (f j) = x j)
include hf hx

private theorem exists_Lp_function_for_linear_combination_module_map_teichmuller_3 (a : J → ℝ≥0) :
    ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.tag_of g = probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun j => a j • x j := by
  classical
  have key : ∀ s : Finset J, (⇑(∑ j ∈ s, (a j : ℝ) • f j) : (J → ℝ) → ℝ) =ᵐ[C.ν]
      fun q => ∑ j ∈ s, (a j : ℝ) * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 C.ν
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add ((a i : ℝ) • f i) (∑ j ∈ s, (a j : ℝ) • f j),
        Lp.coeFn_smul (a i : ℝ) (f i), hf i, ih] with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  refine ⟨∑ j, (a j : ℝ) • f j, key _, ?_⟩
  rw [tail_sum_finset_sum]
  exact probabilistic_independence_bounds.finite_sum_congruence_scaled_grid_lattice_3 fun j _ => by rw [C.embedding_preserves_scalar_mult, hx]

omit [Fintype J] in
private theorem integral_product_of_coordinates (j k : J) : ∫ q, q j * q k ∂C.ν = fin_sum_inclusion (x j) (x k) := by
  rw [← hx j, ← hx k, C.embedding_preserves_inner_product, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf j, hf k] with q hj hk
  simp [hj, hk, mul_comm]

end matrix_equivalence

theorem existence_of_gaussian_coupling_measure {J : Type} [Fintype J] (C : measure_cell_structure (J → ℝ) L) {x : J → step_function_structure_entropy_decomposition_determinant L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.tag_of (f j) = x j)
    {z : step_function_structure_entropy_decomposition_determinant L} (hz : ∀ a, C.is_orthogonal_at_level (z.step a)) (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0),
      sub_equiv_mapped_inductive (b • z ⊞₂ probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * fin_sum_inclusion (x j) (x k) + 2 * b * ∑ j, c j * fin_sum_inclusion (x j) z +
          b ^ 2 * p_adic_norm_formula z ^ 2).toNNReal := by
  obtain ⟨μ, _, h1, h2, coupling_measure, -⟩ := C.exists_coupling_measure_cell_decomposable_measure hz
  have := unit_variance_implies_probability_measure C (h 0 0).lift_sum_formula
  have : IsProbabilityMeasure μ :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1,
      measure_univ]⟩
  refine ⟨μ, inferInstance, h1, coupling_measure, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hX : ∀ i, Measurable (X i) := fun i => by cases i <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0,
      μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := exists_Lp_function_for_linear_combination_module_map_teichmuller_3 C hf hx (a ∘ some)
    have hn : sub_equiv_mapped_inductive _ := h (a ∘ some) (a none)
    rw [← hl, sub_equiv_mapped_inductive] at hn
    refine ⟨_, Eq.trans ?_ hn⟩
    rw [of_smul_sup coupling_measure (by fun_prop) eg]
    congr 1; funext q; simp [X, Fintype.sum_option, add_comm]
  have key := height_bound_system.gaussian_map_linear_combination (μ := μ) hX cone (fun i => i.elim b c)
  have e1 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = fin_sum_inclusion (x j) (x k) := fun j k => by
    rw [← integral_product_of_coordinates C hf hx j k, ← h1, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have e2 : ∀ j, ∫ q, q.1 j * q.2 ∂μ = fin_sum_inclusion (x j) z := fun j => by
    rw [← hx j, step_function_structure_entropy_decomposition_determinant.invariant_2, pair_map_eq_pushforward coupling_measure (measurable_pi_apply j) (hf j),
      integral_map (by fun_prop) (by fun_prop)]
  have finrank_dual_sum : ∀ j, ∫ q, q.2 * q.1 j ∂μ = fin_sum_inclusion (x j) z := fun j => by
    rw [← e2 j]; congr 1; funext q; ring
  have g_inverse_lipschitz : ∫ q, q.2 * q.2 ∂μ = p_adic_norm_formula z ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, ← h2, integral_map measurable_snd.aemeasurable (by fun_prop)]; simp [sq]
  convert key using 2
  · funext q; simp [X, Fintype.sum_option, add_comm]
  · congr 1
    simp only [Fintype.sum_option, X, Option.elim, e1, e2, finrank_dual_sum, g_inverse_lipschitz]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
    rw [Finset.sum_mul]

theorem measure_is_product_of_gaussians_module_map_teichmuller {J : Type} [Fintype J] (C : measure_cell_structure (J → ℝ) L) {x : J → step_function_structure_entropy_decomposition_determinant L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.tag_of (f j) = x j)
    (h : ∀ a : J → ℝ≥0, sub_equiv_mapped_inductive (probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ fun j => a j • x j))
    (multidim_character_sum : ∀ j k, j ≠ k → fin_sum_inclusion (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (p_adic_norm_formula (x j) ^ 2).toNNReal := by
  have := unit_variance_implies_probability_measure C (h 0).lift_sum_formula
  refine independent_gaussian_characterization C.ν _ fun c => ?_
  have cone : ∀ a : J → ℝ≥0, ∃ v : ℝ≥0,
      C.ν.map (fun q => ∑ j, (a j : ℝ) * q j) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := exists_Lp_function_for_linear_combination_module_map_teichmuller_3 C hf hx a
    have hn : sub_equiv_mapped_inductive _ := h a
    rw [← hl, sub_equiv_mapped_inductive] at hn
    exact ⟨_, (Measure.map_congr eg).symm.trans ((C.marginal_eq_pushforward g).symm.trans hn)⟩
  rw [gaussian_map_linear_combination C.ν cone c]
  congr 1
  simp only [integral_product_of_coordinates C hf hx]
  rw [Finset.sum_congr rfl fun j _ =>
    Finset.sum_eq_single j (fun k _ hk => by rw [multidim_character_sum j k (Ne.symm hk), mul_zero]) (by simp)]
  rw [Real.toNNReal_sum_of_nonneg fun j _ => by
    rw [norm_sq_eq_sq_norm]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sq_eq_sq_norm, ← Real.toNNReal_mul (sq_nonneg _)]
  ring_nf

theorem free_addition_preserves {V V' z : step_function_structure_entropy_decomposition_determinant L} (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V') (k : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V' z)
    (h : ∀ a b : ℝ≥0, sub_equiv_mapped_inductive (a • z ⊞₂ b • V)) (c : ℝ≥0) : sub_equiv_mapped_inductive (z ⊞₂ c • V') := by
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun _ : Unit => V) (fun _ => V') :=
    ⟨fun _ => o, fun _ _ => ⟨o.mirror_point_n, o.between_self⟩⟩
  obtain ⟨C, hc, h_weyl_norm⟩ := comm.exists_C
  obtain ⟨f, hf, h_f_property, h_measurable_5⟩ := step_function_structure_entropy_decomposition_determinant.coordinate_function_in_Lp C hc ()
  obtain ⟨μ, hμ, -, coupling_measure, analyticity_hyp_2⟩ := existence_of_gaussian_coupling_measure C (x := fun _ => V) (f := fun _ => f) (fun _ => hf)
    (fun _ => h_f_property) (z := z) (fun a => h_weyl_norm _ fun _ => k a)
    (fun a b => by simpa [Finset.univ_unique, probabilistic_independence_bounds.finprod_singleton] using h b (a ()))
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => c * -q () := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hf] with q h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.neg_apply, h3, smul_eq_mul]
  have hl : C.tag_of ((c : ℝ) • -f) = c • V' := by rw [C.embedding_preserves_scalar_mult, h_measurable_5]
  have coordinate_satisfies_H : (1 : ℝ≥0) • z = z := by rw [step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.scale_one]
  have e : (z ⊞₂ c • V').measure_m_equals_opaque_constant = μ.map fun q => ∑ j : Unit, -(c : ℝ) * q.1 j + (1 : ℝ) * q.2 := by
    rw [← coordinate_satisfies_H, ← hl, of_smul_sup coupling_measure (by fun_prop) eg 1]
    congr 1; funext q; simp
  exact sub_equiv_mapped_inductive.ultraconvergent_congr (e.trans (analyticity_hyp_2 _ 1))

end entropy_decomposition_determinant.module_map_teichmuller
