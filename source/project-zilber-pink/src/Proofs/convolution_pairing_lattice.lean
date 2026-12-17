module
public import Proofs.jacobian_normalization_convergence
import Proofs.quadrant_measure_gaussian

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem convolution_is_probability_measure_orthogonal_pair_lattice_steps_3 (hm : lift_sum_formula L = 1) (x y : step_function_structure_entropy_decomposition_determinant L) : IsProbabilityMeasure (joint_step_measure x y) :=
  ⟨by rw [← ofReal_measureReal (measure_ne_top _ _), product_measure_real_univ_eq_base, hm, ENNReal.ofReal_one]⟩

theorem convolution_scales_linearly {t : ℝ≥0} (ht : t ≠ 0) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (t • x) (t • y) = (joint_step_measure x y).map fun z => (t : ℝ) • z := by
  rw [smul_eq_smul_def, smul_eq_smul_def, scaled_product_measure]
  rfl

theorem zero_convolution_is_dirac (hm : lift_sum_formula L = 1) : joint_step_measure (0 : step_function_structure_entropy_decomposition_determinant L) 0 = Measure.dirac 0 :=
  joint_measure_uniqueness _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), zero_step_in_distinguished_subset, zero_step_in_distinguished_subset]
    by_cases h : a ≤ 0 ∧ b ≤ 0
    · rw [Set.indicator_of_mem (show (0 : ℝ × ℝ) ∈ Ici a ×ˢ Ici b from h)]
      simp only [h.1, h.2, ↓reduceIte, inf_idem, Pi.one_apply, ENNReal.toReal_one]
      exact hm.symm
    · rw [Set.indicator_of_notMem (show (0 : ℝ × ℝ) ∉ Ici a ×ˢ Ici b from h), ENNReal.toReal_zero]
      rcases not_and_or.1 h with h | h <;> simp [h, valued_complete_lattice.val_bot]
end step_function_structure_entropy_decomposition_determinant

private theorem disjoint_scaled_images {c c' : ℕ} (h : c ≠ c') (I : Finset pair_index_type_entropy_decomposition_determinant) :
    Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c')) :=
  Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
    exact h (pair_index_type_entropy_decomposition_determinant.bool_inj_injective e).1.symm

namespace valuation_model_structure_entropy_decomposition_determinant
variable (P : valuation_model_structure_entropy_decomposition_determinant) {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}

instance (x x' : path_x pair_index_type_entropy_decomposition_determinant) : IsProbabilityMeasure (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')) :=
  step_function_structure_entropy_decomposition_determinant.convolution_is_probability_measure_orthogonal_pair_lattice_steps_3 (L := P.M.Sub Unit) P.rep.mass _ _

theorem convolution_invariant_under_move (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F (x.move g.1)) (P.F (x'.move g.1)) = step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x') := by
  obtain ⟨a, hlg, ha⟩ := P.rep.pi_group_action_lift is_entropy_decomposition_determinant_3 P.model P.gen
  refine step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness _ _ fun s t => ?_
  rw [step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula, ← ha g x s hx, ← ha g x' t hx', ← map_inf ((a.hom g).app Unit)]
  exact (hlg g Unit _).symm

theorem pairing_scaled_shift_commutes (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F ((x.support_image c).scaling w)) (P.F ((x'.support_image c).scaling w)) =
      (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')).map fun z => w • z := by
  obtain ⟨g, -, -, hg⟩ := exists_move_matching_shifted_image c I
  have ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hw).ne'
  have F_map_scaling : ∀ y : path_x pair_index_type_entropy_decomposition_determinant, y.is_valid_path I → P.F ((y.support_image c).scaling w) = w.toNNReal • P.F (y.move g.1) :=
    fun y hy => by
      have h := P.rep.F_map_scaling is_entropy_decomposition_determinant_3 P.model (is_entropy_decomposition_determinant_3.move ⟨I, hy⟩ g.2) ne
      rw [hg y hy]
      rwa [Real.coe_toNNReal _ hw.le] at h
  rw [F_map_scaling x hx, F_map_scaling x' hx', step_function_structure_entropy_decomposition_determinant.convolution_scales_linearly ne, P.convolution_invariant_under_move ⟨I, hx⟩ ⟨I, hx'⟩, Real.coe_toNNReal _ hw.le]

theorem pairing_add_disjoint_decomposes {I' : Finset pair_index_type_entropy_decomposition_determinant} {y y' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) (hy : y.is_valid_path I')
    (hy' : y'.is_valid_path I') (hd : Disjoint I I') : step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F (x.add y)) (P.F (x'.add y')) =
      ((step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')).prod (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have gen : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant} {A : Finset pair_index_type_entropy_decomposition_determinant}, z.is_valid_path A → ∀ a,
      (P.F z).step a ∈ {S | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure P.F A) Unit S} :=
    fun hz a => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add I I' x y hx hy hd, P.add I I' x' y' hx' hy' hd]
  exact finite_strict_complete_distance.Indep.coupling_with_convolution (P.prod.indep_2 hd) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) P.rep.mass (gen hx) (gen hy) (gen hx')
    (gen hy')

theorem measure_map_sum_coordinates (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F (path_x.height_sum_le_bounded_arithmetic_instances_3 s fun k => (x.support_image (c k)).scaling (w k)))
        (P.F (path_x.height_sum_le_bounded_arithmetic_instances_3 s fun k => (x'.support_image (c k)).scaling (w k))) =
      (Measure.pi fun _ : J => step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have on : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_valid_path I → ∀ t : Finset J,
      (path_x.height_sum_le_bounded_arithmetic_instances_3 t fun k => (z.support_image (c k)).scaling (w k)).is_valid_path (t.biUnion fun k => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift (c k))) :=
    fun hz t => path_x.bind_support_subset _ _ _ (fun k _ => (hz.support_image _).scaling (hw k))
      fun k _ k' _ hk => disjoint_scaled_images (hc.ne hk) I
  induction s using Finset.induction_on with
  | empty =>
    rw [path_x.bind_empty_eq_zero, path_x.bind_empty_eq_zero, P.rep.zero, step_function_structure_entropy_decomposition_determinant.zero_convolution_is_dirac (L := P.M.Sub Unit) P.rep.mass]
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
  | insert k t hk ih =>
    rw [path_x.bind_insert_eq_add, path_x.bind_insert_eq_add, pi_measure_split_sum _ w hk, ← ih, ← P.pairing_scaled_shift_commutes hx hx' (c k) (hw k)]
    refine P.pairing_add_disjoint_decomposes ((hx.support_image _).scaling (hw k)) ((hx'.support_image _).scaling (hw k)) (on hx t) (on hx' t) ?_
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjoint_scaled_images (hc.ne ?_) I
    rintro rfl
    exact hk hk'
end valuation_model_structure_entropy_decomposition_determinant

theorem weighted_finset_structure.weighted_sum_decomposition_entropy_decomposition_determinant (W : weighted_finset_structure) (x : path_x pair_index_type_entropy_decomposition_determinant) :
    W.cauchy_approximation x = path_x.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun c : W.s => (x.support_image c).scaling (W.w c) := by
  funext t
  simp only [weighted_finset_structure.cauchy_approximation, path_x.height_sum_le_bounded_arithmetic_instances_3, Finset.univ_eq_attach]
  split_ifs
  · exact (Finset.sup_attach W.s fun c => path_x.scaling (W.w c) (path_x.support_image c x) t).symm
  · exact (Finset.inf_attach W.s fun c => path_x.scaling (W.w c) (path_x.support_image c x) t).symm

end entropy_decomposition_determinant
