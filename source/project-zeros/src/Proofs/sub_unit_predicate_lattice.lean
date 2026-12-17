module

public import Proofs.step_function_convolution_2
public import Proofs.step_function_lattice_metric
public import Proofs.step_function_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L] {x x' n n' y : step_function_structure_entropy_decomposition_determinant L} {S T : L}

private theorem is_symmetric_sum_of_rel (a b : L) : D1_lt_d a b = rel a b + rel b a := by
  have := valued_lattice.val_add_modular a b
  simp only [valued_lattice.D1_lt_d, valued_lattice.rel, inf_comm b a]; linarith

theorem is_orthogonal_pair.equivalence_respects_pairing (hx : is_orthogonal_pair x x') (hn : is_orthogonal_pair n n') (h : good_matrix_predicate n n' x) (h' : good_matrix_predicate n n' x') :
    good_matrix_predicate x x' n ∧ good_matrix_predicate x x' n' := by
  constructor <;> refine (hx.step_partition_characterization _).2 ?_ <;> linarith [(hn.step_partition_characterization x).1 h,
    (hn.step_partition_characterization x').1 h', hx.determinant_increases_distance n, hx.determinant_increases_distance n', inner_symm_normed_cone_structure x n, inner_symm_normed_cone_structure x n', inner_symm_normed_cone_structure x' n,
    inner_symm_normed_cone_structure x' n']

theorem is_orthogonal_pair.closed_under_sup_and_inf (h : is_orthogonal_pair x x') (hS : is_orthogonal_at_level x x' S) (hT : is_orthogonal_at_level x x' T) :
    is_orthogonal_at_level x x' (S ⊔ T) ∧ is_orthogonal_at_level x x' (S ⊓ T) :=
  ⟨h.sublattice_structure.2.2.1 hS hT, h.sublattice_structure.2.2.2.1 hS hT⟩

theorem bottom_element_is_related (x x' : step_function_structure_entropy_decomposition_determinant L) : is_orthogonal_at_level x x' ⊥ := by
  simp [is_orthogonal_at_level, step_bot_eq_zero]

theorem is_orthogonal_pair.negation_sum_is_zero (h : is_orthogonal_pair x x') : x.step_mean + x'.step_mean = 0 := by
  rw [h.step_mean]; ring

theorem is_orthogonal_pair.disjoint_implies_top_le (h : is_orthogonal_pair x x') : is_orthogonal_at_level x x' ⊤ := h.sublattice_structure.2.1

theorem is_orthogonal_pair.disjoint_implies_sup_predicate (h : is_orthogonal_pair x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, is_orthogonal_at_level x x' (A j)) : is_orthogonal_at_level x x' (s.sup A) :=
  Finset.sup_induction (bottom_element_is_related x x')
    (fun _ ha _ hb => h.sublattice_structure.2.2.1 ha hb) hA

theorem is_orthogonal_at_level.smul (h : is_orthogonal_at_level x x' S) (c : ℝ≥0) : is_orthogonal_at_level (c • x) (c • x') S := by
  simp_all [is_orthogonal_at_level, inner_smul_right_normed_cone_structure, ← mul_add]

theorem is_orthogonal_pair.disjoint_unique_complement (h : is_orthogonal_pair x x') (h' : is_orthogonal_pair x y) (hy : good_matrix_predicate x x' y) : y = x' :=
  h.of_stab hy h.between_self
    ((h'.symm : y ⊞₂ x = 0).trans (Eq.symm h.symm))

theorem is_orthogonal_pair.inf_step_distrib (h : is_orthogonal_pair x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  refine disjoint_iff.1 ((h.neg_relation_step_sup_compl a).disjoint.mono_right ?_)
  exact le_biSup _ (mem_Ioi.2 (by linarith))

theorem step_inf_bot_implies_disjoint (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥)
    (hm : 0 ≤ x.step_mean + x'.step_mean) : is_orthogonal_pair x x' := by
  refine convolution_eq_of_step_bound (fun a b => ?_) (by rwa [F_map_mean_zero])
  rw [zero_step_in_distinguished_subset]; split_ifs with hab
  exacts [le_top, (h a b (not_le.1 hab)).le]

theorem is_orthogonal_pair.translate_step (h : is_orthogonal_pair x x') (c : ℝ) : is_orthogonal_pair (x.translate_step c) (x'.translate_step (-c)) := by
  refine step_inf_bot_implies_disjoint (fun a b hab => ?_) ?_
  · simp only [shift_step_eq_translate, sub_neg_eq_add]; exact h.inf_step_distrib (by linarith)
  · rw [shift_mean_adds_constant, shift_mean_adds_constant]; linarith [h.negation_sum_is_zero]

theorem is_orthogonal_pair.dist_low_eq_up (hx : is_orthogonal_pair x x') (hn : is_orthogonal_pair n n') (h : good_matrix_predicate n n' x') (h' : good_matrix_predicate x x' n) :
    dist x' n' = dist x n := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_expansion_normed_cone_structure x' n', dist_sq_expansion_normed_cone_structure x n, (antipodal_properties hx).1,
    (antipodal_properties hn).1]
  linarith [(hn.step_partition_characterization x').1 h, (hx.step_partition_characterization n).1 h', inner_symm_normed_cone_structure x' n, inner_symm_normed_cone_structure n x]

theorem smul_commute_orthogonal_pair_lattice_steps_3 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    (c • x).is_rat_trunc (c * A) = c • x.is_rat_trunc A := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [restrict_step_eq_ite, smul_step_eq_apply hc, NNReal.coe_mul, div_le_iff₀ (NNReal.coe_pos.2 hc.bot_lt),
    neg_mul, mul_comm (A : ℝ)]

private theorem integral_abs_diff_eq_step_integral (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫ p, |p.1 - p.2| ∂joint_step_measure x y = ∫ a, D1_lt_d (x.step a) (y.step a) := by
  have hyx := integral_max_difference_equals_integral_relative y x
  rw [joint_measure_swap x y, integral_map measurable_swap.aemeasurable (by fun_prop)] at hyx
  simp only [← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, is_symmetric_sum_of_rel]
  rw [integral_add (rel_integrable x y) (rel_integrable y x), ← integral_max_difference_equals_integral_relative,
    ← hyx]
  exact integral_add ((pair_fst_integrable x y).sub (pair_snd_integrable x y)).pos_part
    ((pair_snd_integrable x y).sub (pair_fst_integrable x y)).pos_part

theorem dist_bound_via_step_overlap {R η : ℝ} (hR : 0 ≤ R) (hx : bounded_support_step x R) (hy : bounded_support_step y R)
    (h : ∀ a, D1_lt_d (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (dist_nonneg_modular_lattice_metric _ _).trans (h 0)
  have moller_column_decomposition : ∀ a, a ∉ Ioc (-R) R → D1_lt_d (x.step a) (y.step a) = 0 := fun a ha => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with h | h
    · simp [hx.low a h, hy.low a h, valued_lattice.D1_lt_d]
    · simp [hx.high a h, hy.high a h, valued_lattice.D1_lt_d]
  have hI : ∫ a, D1_lt_d (x.step a) (y.step a) ≤ 2 * R * η := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero moller_column_decomposition]
    refine (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const (C := η) measure_Ioc_lt_top fun a _ => ?_).trans_eq ?_)
    · exact (Real.norm_of_nonneg (dist_nonneg_modular_lattice_metric _ _)).trans_le (h a)
    · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hsq := integral_abs_diff_eq_step_integral x y ▸ (distance_bound_by_relative_integral hx hy).1
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hη]; nlinarith

theorem dist_bound_via_truncation_orthogonal_pair_lattice_steps_3 {η : ℝ} (h : ∀ a, D1_lt_d (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.is_rat_trunc A) + dist y (y.is_rat_trunc A) + 2 * A * √η := by
  have hc : dist (x.is_rat_trunc A) (y.is_rat_trunc A) ≤ 2 * A * √η := by
    refine dist_bound_via_step_overlap A.2 (shift_preserves_orthogonal_pair_lattice_steps x A) (shift_preserves_orthogonal_pair_lattice_steps y A) (fun a => ?_)
    rw [restrict_step_eq_ite, restrict_step_eq_ite]
    split_ifs <;> first | exact h a | simpa [valued_lattice.D1_lt_d] using (dist_nonneg_modular_lattice_metric _ _).trans (h 0)
  linarith [dist_triangle4 x (x.is_rat_trunc A) (y.is_rat_trunc A) y, dist_comm (y.is_rat_trunc A) y]

theorem dist_truncation_invariant_orthogonal_pair_lattice_steps {L' : Type*} [valued_complete_lattice L'] {y : step_function_structure_entropy_decomposition_determinant L'} (h : x.pushforward_measure = y.pushforward_measure) (A : ℝ≥0) :
    dist x (x.is_rat_trunc A) = dist y (y.is_rat_trunc A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, soft_threshold_distance_squared, soft_threshold_distance_squared, h]

private theorem continuous_orthogonal_pair_lattice_steps_4 (w : step_function_structure_entropy_decomposition_determinant L) : Continuous fun z : step_function_structure_entropy_decomposition_determinant L => inner_product_form z w := by
  simp only [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.norm_from_origin]
  fun_prop

private theorem ae_zero_left_limit_implies_zero_orthogonal_pair_lattice_steps_3 {g : ℝ → ℝ} (ae : g =ᵐ[volume] 0) {a : ℝ}
    (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : g a = 0 := by
  by_contra kernel_nonzero_2
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.eventually_ne kernel_nonzero_2)
  have h0 : volume (Ioo l a) = 0 := measure_mono_null hsub (ae_iff.1 ae)
  simp at h0; linarith [mem_Iio.1 hl]

section Map
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem step_commutation {V : step_function_structure_entropy_decomposition_determinant L}
    (h : inner_product_form (map_step_function f boolean_component_weight ht V) (map_step_function f boolean_component_weight ht y) ≤ inner_product_form V y) (a : ℝ) :
    inner_product_form (of_submodule (f (V.step a))) (map_step_function f boolean_component_weight ht y) = inner_product_form (of_submodule (V.step a)) y := by
  set g : ℝ → ℝ := fun b => inner_product_form (of_submodule (f (V.step b))) (map_step_function f boolean_component_weight ht y) - inner_product_form (of_submodule (V.step b)) y
  have g_at_base : ∀ b, 0 ≤ g b := fun b =>
    sub_nonneg.2 (by simpa [f_preserves_step] using (map_distance_and_norm_preserved f boolean_component_weight ht (of_submodule (V.step b)) y).1)
  have hA := inner_product_step_integrable (map_step_function f boolean_component_weight ht V) (map_step_function f boolean_component_weight ht y)
  have hB := inner_product_step_integrable V y
  have reduced_matrix_entry_is_integer : Integrable g :=
    (hA.sub hB).congr (ae_of_all _ fun b => by simp [g, map_step_eq_apply, map_preserves_mean])
  have h_ae_zero : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_at_base reduced_matrix_entry_is_integer).1 (le_antisymm ?_ (integral_nonneg g_at_base))
    have := sub_nonpos.2 h
    rw [pairing_integral_formula_orthogonal_pair_lattice_steps (map_step_function f boolean_component_weight ht V), pairing_integral_formula_orthogonal_pair_lattice_steps V y, ← integral_sub hA hB] at this
    simpa [g, map_step_eq_apply, map_preserves_mean] using this
  have gc : Tendsto g (𝓝[<] a) (𝓝 (g a)) := by
    simpa only [Function.comp_def, map_step_eq_apply, g] using
      (((continuous_orthogonal_pair_lattice_steps_4 _).tendsto _).comp (step_step_left_continuous (map_step_function f boolean_component_weight ht V) a)).sub
        (((continuous_orthogonal_pair_lattice_steps_4 y).tendsto _).comp (step_step_left_continuous V a))
  exact sub_eq_zero.1 (ae_zero_left_limit_implies_zero_orthogonal_pair_lattice_steps_3 h_ae_zero gc)

theorem step_preservation_orthogonal_pair_lattice_steps {V : step_function_structure_entropy_decomposition_determinant L}
    (h : inner_product_form (map_step_function f boolean_component_weight ht V) (map_step_function f boolean_component_weight ht y) ≤ inner_product_form V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    inner_product_form (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = inner_product_form x y := by
  rw [pairing_integral_formula_orthogonal_pair_lattice_steps (map_step_function f boolean_component_weight ht x), pairing_integral_formula_orthogonal_pair_lattice_steps x y]
  simp only [map_step_eq_apply, map_preserves_mean]
  congr 1; funext a; congr 1
  rcases hx a with e | e | ⟨b, e⟩
  · simp [e, ht, eval_top_equals_norm, map_preserves_mean]
  · simp [e, f_maps_bot_to_bot_orthogonal_pair_lattice_steps f boolean_component_weight, step_bot_eq_zero]
  · rw [e]; exact step_commutation f boolean_component_weight ht h b
end Map

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
