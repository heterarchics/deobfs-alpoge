module

public import Proofs.jacobian_normalization_convergence
import Proofs.gaussian_measure_approximation

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem convolution_is_probability_measure_orthogonal_pair_lattice_steps_2 (hm : top_val L = 1) (x y : step_function_structure_entropy_decomposition_determinant L) : IsProbabilityMeasure (joint_step_measure x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [coupling_real_univ_eq_total, hm])

theorem convolution_scaling_orthogonal_pair_lattice_steps {t : ℝ≥0} (ht : t ≠ 0) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (t • x) (t • y) = (joint_step_measure x y).map fun z => (t : ℝ) • z :=
  pair_measure_unique _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), smul_step_eq_step_div ht, smul_step_eq_step_div ht,
      ← pair_measure_quadrant_formula]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem convolution_zero_is_dirac (hm : top_val L = 1) : joint_step_measure (0 : step_function_structure_entropy_decomposition_determinant L) 0 = Measure.dirac 0 :=
  pair_measure_unique _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), zero_step_eq_ite, zero_step_eq_ite]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, valued_complete_lattice.val_bot, Prod.le_def, ← hm, top_val]
end step_function_structure_entropy_decomposition_determinant

namespace valuation_model_structure_entropy_decomposition_determinant
variable (P : valuation_model_structure_entropy_decomposition_determinant) {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}

instance (x x' : path_x pair_index_type_entropy_decomposition_determinant) : IsProbabilityMeasure (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')) :=
  step_function_structure_entropy_decomposition_determinant.convolution_is_probability_measure_orthogonal_pair_lattice_steps_2 (L := P.M.Sub Unit) P.rep.mass _ _

theorem f_invariant_under_move (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F (x.move g.1)) (P.F (x'.move g.1)) = step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x') := by
  obtain ⟨act, log_cubed_bound, step⟩ := P.rep.exists_action_lift is_closed_entropy_decomposition_determinant_3 P.model P.gen
  refine step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => ?_
  rw [step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula, ← step g x a hx, ← step g x' b hx']
  exact (log_cubed_bound g Unit _).symm.trans (congrArg finite_strict_complete_distance.log_cubed_bound ((act.hom g).hom_map_inf_hom_submodule_lattice_action_2 _ _))

theorem f_scales_under_scaling (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F ((x.indicator_embed c).loc_scale w)) (P.F ((x'.indicator_embed c).loc_scale w)) =
      (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := exists_move_preserving_setoids c I
  rw [P.rep.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 P.model ⟨_, hx.indicator_embed c⟩ ne, P.rep.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 P.model ⟨_, hx'.indicator_embed c⟩ ne,
    step_function_structure_entropy_decomposition_determinant.convolution_scaling_orthogonal_pair_lattice_steps ne, hg x hx, hg x' hx', P.f_invariant_under_move ⟨I, hx⟩ ⟨I, hx'⟩]

theorem f_additive_on_disjoint_supports {I' : Finset pair_index_type_entropy_decomposition_determinant} {y y' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) (hy : y.is_valid_path I')
    (hy' : y'.is_valid_path I') (hd : Disjoint I I') : step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F (x.add y)) (P.F (x'.add y')) =
      ((step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')).prod (step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset pair_index_type_entropy_decomposition_determinant} {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_valid_path A → ∀ a,
      matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact finite_strict_complete_distance.Indep.indep_pairing_additive (P.prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem map_sum_coordinates (hx : x.is_valid_path I) (hx' : x'.is_valid_path I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F (path_x.eval_finset_sum_valuation_height_bounds_5 s fun k => (x.indicator_embed (c k)).loc_scale (w k)))
        (P.F (path_x.eval_finset_sum_valuation_height_bounds_5 s fun k => (x'.indicator_embed (c k)).loc_scale (w k))) =
      (Measure.pi fun _ : J => step_function_structure_entropy_decomposition_determinant.joint_step_measure (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have disjoint_spans_preserved : ∀ {k k'}, k ≠ k' → Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift (c k))) (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (pair_index_type_entropy_decomposition_determinant.pair_shift_injective e).1).symm
  have on : ∀ {z : path_x pair_index_type_entropy_decomposition_determinant}, z.is_valid_path I → ∀ s : Finset J, (path_x.eval_finset_sum_valuation_height_bounds_5 s fun k => (z.indicator_embed (c k)).loc_scale (w k)).is_valid_path
      (s.biUnion fun k => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift (c k))) := fun hz s =>
    path_x.sup_inf_support_union s _ _ (fun k _ => (hz.indicator_embed _).loc_scale (hw k)) fun _ _ _ _ ne => disjoint_spans_preserved ne
  induction s using Finset.induction_on with
  | empty =>
    rw [path_x.sup_inf_empty_eq_zero, path_x.sup_inf_empty_eq_zero, P.rep.zero,
      step_function_structure_entropy_decomposition_determinant.convolution_zero_is_dirac (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [path_x.sup_inf_insert_eq_add, path_x.sup_inf_insert_eq_add, weighted_sum_splitting _ w hk, ← ih, ← P.f_scales_under_scaling hx hx' (c k) (hw k)]
    exact P.f_additive_on_disjoint_supports ((hx.indicator_embed _).loc_scale (hw k)) ((hx'.indicator_embed _).loc_scale (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjoint_spans_preserved fun e => hk (e ▸ hk'))
end valuation_model_structure_entropy_decomposition_determinant

theorem weighted_finset_structure.weight_decomposition_entropy_decomposition_determinant (W : weighted_finset_structure) (x : path_x pair_index_type_entropy_decomposition_determinant) :
    W.frame_sum x = path_x.eval_finset_sum_valuation_height_bounds_5 Finset.univ fun c : W.s => (x.indicator_embed c).loc_scale (W.w c) := by
  funext t
  simp only [weighted_finset_structure.frame_sum, path_x.eval_finset_sum_valuation_height_bounds_5, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.indicator_embed c).loc_scale (W.w c) t,
    Finset.inf_attach W.s fun c => (x.indicator_embed c).loc_scale (W.w c) t]

end entropy_decomposition_determinant
