module

public import Proofs.mass_distribution_entropy
import Proofs.gaussian_distance_preservation
import Proofs.weighted_sum_additivity
import Proofs.doubly_stochastic_compactness
import Proofs.piecewise_update_adapted

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

theorem normed_smul_metric_space.midpoint_characterization_entropy_decomposition_determinant_2 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have sup_icIci_family : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_ofNat]
    ring
  rw [box, mid, normed_smul_metric_space.geodesic_smul_compat _ _ _ (by norm_num)]
  exact geodesic_uniqueness (by norm_num) (by rw [sup_icIci_family, dist_comm, h₁]) (by rw [h₂, ← sup_icIci_family]; norm_num)
theorem intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} (hm : M.top_val = 1) {Q : path_x N → Prop}
    (hQ : closed_property Q) {F : path_x N → M.F} (h : intersection_formula Q F) :
    F path_x.zero_2 = 0 ∧ (∀ x, Q x → (F x).step_mean = 0 ∧ norm_from_origin (F x) = x.norm ∧
      (∀ b, finite_strict_complete_distance.log_cubed_bound ((F x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.loc_scale ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' →
      inner_product_form (F x) (F x') = path_x.step_repr_inner_product_formula I x x' ∧ dist (F x) (F x') = path_x.distance_x I x x' ∧
      ∀ ϑ, integrated_step_function F (zeta_function_structure.shifted_pair x x' ϑ) = ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ := by
  refine ⟨gaussian_map_distance_preservation.B_F_zero h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨gaussian_map_distance_preservation.up_n_eq_low_iff h hx hx' hc, gaussian_map_distance_preservation.lift_dist_eq_dist h hx hx' hc, gaussian_map_distance_preservation.F_step_function_integral_identity h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨gaussian_map_distance_preservation.F_image_has_zero_mean h hx hI, gaussian_map_distance_preservation.F_variance_equals_norm h hx hI, gaussian_map_distance_preservation.step_norm_identity h hx hI, fun _ => gaussian_map_distance_preservation.scaling_commutes_with_embedding h hQ hx⟩
private theorem lift_preserves_property_entropy_decomposition_determinant {I : Finset N} {x : path_x N} (hx : x.shift_admissible_point) (h : x.is_valid_path I) {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) :
    (x.lift ϱ I).shift_admissible_point :=
  ⟨⟨I, h.lift h_kernel_cond⟩, fun t ht => by
    rw [path_x.lift, ite_eq_left ht, path_x.mv_to_adjoin, hx.2 _ (by linarith), bot_sup_eq, step_function_integral.agreement_relations_complementary]⟩
theorem mass_distribution_structure_entropy_decomposition_determinant_3.lift_map_decomposition_entropy_decomposition_determinant_2 (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {I : Finset N} {x : path_x N} (hx : x.shift_admissible_point) (h : x.is_valid_path I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (path_x.F (setoid_ker_on_subset I))) ⊞₂ m.F x := by
  have below := (h.lift_self_relation_and_properties ϱ.2 le_rfl).1
  have top := (h.lift_self_relation_and_properties le_rfl le_rfl).2.1
  rw [h.lift_zero_eq_self] at below top
  exact gaussian_map_distance_preservation.F_additive_decomposition_gaussian_map_distance_preservation_2 m.normal (lift_preserves_property_entropy_decomposition_determinant hx h ϱ.2) hx (path_x.F_preserves_property_admissible_path_inner_product (I := I) le_rfl) below
    (h.lift_self_relation_and_properties ϱ.2 le_rfl).2.1 top fun u hu => path_x.inner_lift_linearity h hu ϱ.2
theorem mass_distribution_structure_entropy_decomposition_determinant_3.rep (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) : homogeneous_eval_membership_relation path_x.shift_admissible_point (integrated_step_function m.F) m.M m.F :=
  ⟨m.mass, (intersection_formula.isometry_embedding_properties_entropy_decomposition_determinant_2 m.mass is_closed_entropy_decomposition_determinant_2 m.normal).1, fun _ _ => rfl⟩
private theorem mass_distribution_structure_entropy_decomposition_determinant_3.f_invariant_under_permutation (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : zeta_function_structure N ρ κ)
    (g : Equiv.Perm (coordinate_function_space N)) (hs : ∀ i, (s.x i).shift_admissible_point) (hg : is_renaming_perm g) :
    integrated_step_function m.F (s.map_tuples (path_x.move g)) = integrated_step_function m.F s := by
  rw [integral_equiv_reindex, integral_equiv_reindex]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem mass_distribution_structure_entropy_decomposition_determinant_3.f_invariant_under_disjoint_shift_entropy_decomposition_determinant (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : zeta_function_structure N ρ κ) (I I' : Finset N) (x' : path_x N) (hs : s.good_hypotheses path_x.shift_admissible_point) (on : s.is_pull_family I) (hx' : x'.shift_admissible_point)
    (h_valid_index : x'.is_valid_path I') (hd : Disjoint I I') : integrated_step_function m.F (s.map_tuples fun x => x.add x') = integrated_step_function m.F s := by
  have box := gaussian_map_distance_preservation.additivity_of_weighted_sum m.mass hs.2 (m.prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', h_valid_index, rfl⟩) s.β
  rw [gaussian_map_distance_preservation.F_image_has_zero_mean m.normal hx' h_valid_index, mul_zero, add_zero] at box
  rw [integral_equiv_reindex, integral_equiv_reindex, ← box]
  simp only [zeta_function_structure.map_tuples, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) h_valid_index hd]
private theorem mass_distribution_structure_entropy_decomposition_determinant_3.f_is_additive (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) : entropy_admissibility path_x.shift_admissible_point (integrated_step_function m.F) where
  add := step_function_additivity m.mass _ _
  diag x β hx := by
    rw [integral_equiv_reindex]
    refine (discrete_weighted_sum_formula m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (zeta_function_structure.u_idempotent x β).x j = x j from rfl, gaussian_map_distance_preservation.F_image_has_zero_mean m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := step_function_monotonicity_under_refinement m.mass _ _
  triangular_map := step_function_bound_via_combination m.mass _ _
  move s g hs := m.f_invariant_under_permutation s g hs.1
  context := m.f_invariant_under_disjoint_shift_entropy_decomposition_determinant
  raise := step_function_beta_shift m.mass _ _
theorem mass_distribution_structure_entropy_decomposition_determinant_3.J_delta_satisfy (m : mass_distribution_structure_entropy_decomposition_determinant_3 N) : entropy_axioms_full path_x.shift_admissible_point (integrated_step_function m.F) m.Δ where
  f_is_additive := m.f_is_additive
  limit_of_primewise_limit := m.limit_of_primewise_limit
  unit s i q hq _ _ := step_function_column_operation_invariance m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).loc_scale ξ) = ξ • m.F (s.x i) := fun i =>
      gaussian_map_distance_preservation.scaling_commutes_with_embedding m.normal is_closed_entropy_decomposition_determinant_2 (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [integral_equiv_reindex, integral_equiv_reindex, ← weighted_sum_homogeneous m.mass hs.2]
    simp only [zeta_function_structure.loc_scale, smul]
  convex s hs := (weighted_sum_convex m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (integral_equiv_reindex m.F (s.replace_coefficients_basis_system_property_preservation β)).symm
  pair _ _ _ ϑ hx hx' hc := gaussian_map_distance_preservation.F_step_function_integral_identity m.normal m.mass hx hx' hc ϑ

theorem limit_preserves_subgradient_bound_entropy_decomposition_determinant_2 {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (left_kernel_of_one_minus_eps : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ doubly_stochastic_support v sh w ∧
      d i ≤ entropy_like_sum v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ doubly_stochastic_support v sh w ∧ d' ≤ entropy_like_sum v w := by
  refine gaussian_map_distance_preservation.subgradient_limit_inequality (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (left_kernel_of_one_minus_eps β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem matrix_log_det_bound {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, doubly_stochastic_support v sh w → entropy_like_sum v w ≤ C :=
  let ⟨C, hC⟩ := gaussian_map_distance_preservation.doubly_stochastic_set_is_compact.bddAbove_image (gaussian_map_distance_preservation.objective_function_continuous v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, gaussian_map_distance_preservation.mem_box_set_iff h, rfl⟩⟩
theorem bool_matrix_cost_le_log_two {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : doubly_stochastic_support (fun _ _ => 1) sh w) :
    entropy_like_sum (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [entropy_like_sum, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem entropy_admissibility.sum_beta_le_f {Q : path_x N → Prop} {f : functional_on_states_type N} (h : entropy_admissibility Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ) (c : ρ → κ) (hs : s.good_hypotheses Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [zeta_function_structure.u_idempotent, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end entropy_decomposition_determinant
