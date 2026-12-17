module

public import Proofs.isometry_lift_additivity
import Proofs.gaussian_integral_characterization
import Proofs.matrix_eval_convergence
import Proofs.path_step_valuation
import Proofs.convex_stieltjes_moments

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

namespace homogeneous_eval_membership_relation
variable {Q : path_x N → Prop} {J : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N} {M : finite_strict_complete_distance.{0} ℚ} {F : path_x N → M.F}
  (r : homogeneous_eval_membership_relation Q J M F) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ)

omit [DecidableEq N] in
private theorem intermediate_point_in_set {x x' : path_x N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ).valid_basis_conditions Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem matrix_functional_identity {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v)
    {x : κ → path_x N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : integrated_counting_function v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (integral_equiv_reindex F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, boolean_component_weight⟩)

include r h in
private theorem mass_zero {x : path_x N} (hx : Q x) : (F x).step_mean = 0 := by
  have deg := r.matrix_functional_identity (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.f_is_additive.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [discrete_weighted_sum_formula r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem J_integral_formula {x x' : path_x N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x') := by
  have snd := step_function_structure_entropy_decomposition_determinant.pair_snd_integrable (F x) (F x')
  have crt_truncation_map : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x')) := snd.add (integrable_const ϑ)
  have defect_at_b : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x')) :=
    call_option_measure_moments.integrable_prod_x ((step_function_structure_entropy_decomposition_determinant.pair_fst_integrable (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x') := by
    rw [← r.deg _ (intermediate_point_in_set hx hx' ϑ), integral_equiv_reindex, ← two_point_integral_formula r.mass]
    simp only [zeta_function_structure.computable_pair_computable_function_closure_5_2, apply_ite F]
  simp only [deg, split]
  rw [integral_add crt_truncation_map defect_at_b, integral_add snd (integrable_const ϑ), ← step_function_structure_entropy_decomposition_determinant.y_mean_via_measure, r.mass_zero h hx',
    integral_const, step_function_structure_entropy_decomposition_determinant.coupling_real_univ_eq_total, finite_strict_complete_distance.val_eq_M_val, r.mass, one_smul, zero_add]

private theorem F_image_is_scaled_gaussian {x : path_x N} (hx : Q x) :
    (F x).C_measure_equals = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine gaussian_integral_characterization.gaussian_characterization_by_put_option fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← gaussian_integral_characterization.pair_difference_integral_reduction, ← r.zero, ← r.J_integral_formula hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.relation_to_default_element,
    hI.norm_eq_of_orthogonal_basis]

theorem step_norm_identity {x : path_x N} (hx : Q x) (b : ℝ) : finite_strict_complete_distance.log_cubed_bound ((F x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b := by
  rw [← finite_strict_complete_distance.val_unfold, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, r.F_image_is_scaled_gaussian hQ h hx, gaussian_integral_characterization.gaussian_scaled_real_cdf_upper]
theorem no_atom_at_point {x : path_x N} (hx : Q x) (h0 : x ≠ path_x.zero_2) (b : ℝ) : (F x).C_measure_equals {b} = 0 := by
  rw [r.F_image_is_scaled_gaussian hQ h hx, gaussian_integral_characterization.gaussian_scaled_singleton_measure_zero (mt (hQ.plus hx).val_norm_eq_zero_iff.1 h0)]

private theorem jensen_minus_theta_identity {x x' : path_x N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ) :
    J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - ϑ = step_function_structure_entropy_decomposition_determinant.cross_rel (F x) (F x') ϑ := by
  rw [r.J_integral_formula hQ h hx hx', step_function_structure_entropy_decomposition_determinant.dist_eq_drop _ _ _ h_threshold_pos, add_sub_cancel_left]

theorem dist_sq_formula_geodesic_square_embedding {x x' : path_x N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - ϑ) + (J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - ϑ) + (J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => step_function_structure_entropy_decomposition_determinant.cross_rel (F x) (F x') ϑ + step_function_structure_entropy_decomposition_determinant.cross_rel (F x') (F x) ϑ)
      (fun ϑ => (J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - ϑ) + (J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ h_threshold_pos => by
    simp only [r.jensen_minus_theta_identity hQ h hx hx' (le_of_lt h_threshold_pos), r.jensen_minus_theta_identity hQ h hx' hx (le_of_lt h_threshold_pos)]
  refine ⟨((step_function_structure_entropy_decomposition_determinant.integrable_on_positive_reals_of_pair_function _ _).add (step_function_structure_entropy_decomposition_determinant.integrable_on_positive_reals_of_pair_function _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ step_function_structure_entropy_decomposition_determinant.cross_rel y y' ϑ := fun _ _ _ => integral_nonneg fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, step_function_structure_entropy_decomposition_determinant.dist_integral_formula,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem pairing_bound_from_hypothesis {x x' : path_x N} (hx : Q x) (hx' : Q x') : J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' 0) ≤ dist (F x) (F x') := by
  have e := r.jensen_minus_theta_identity hQ h hx hx' le_rfl
  simp only [sub_zero, step_function_structure_entropy_decomposition_determinant.cross_rel] at e
  exact e.trans_le (step_function_structure_entropy_decomposition_determinant.integral_rel_bounded_by_dist (L := M.Sub Unit) r.mass _ _)
theorem distance_equals_finite_sum {I : Finset N} {x x' : path_x N} (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    dist (F x) (F x') = path_x.distance_x I x x' := by
  have comm : path_x.distance_x I x' x = path_x.distance_x I x x' := by
    simp only [path_x.distance_x, sub_sq_comm (x.step_three I _)]
  have sq := (r.dist_sq_formula_geodesic_square_embedding hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    gaussian_integral_characterization.double_integral_equals_d_squared] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem F_image_has_zero_mean {x : path_x N} (hx : Q x) : (F x).step_mean = 0 ∧ norm_from_origin (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.mass_zero h hx, by rw [norm_from_origin, ← r.zero, r.distance_equals_finite_sum hQ h hx hQ.zero hI.relation_to_default_element, hI.norm_eq_of_orthogonal_basis]⟩
theorem scaling_commutes_with_embedding {x : path_x N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.loc_scale ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.scaling_preserves_relation_admissible_path_inner_product pos one_pos
  have reduced_matrix_construction := hI.inner_smul_same_element pos one_pos
  rw [path_x.scalar_one_action_id] at chain reduced_matrix_construction
  refine gaussian_integral_characterization.norm_eq_scalar_mul_implies_proportional ?_ ?_
  · rw [(r.F_image_has_zero_mean hQ h (hQ.scale hx pos)).2, (r.F_image_has_zero_mean hQ h hx).2, (hQ.plus hx).norm_smul_admissible_path_inner_product_2 pos]
  · rw [r.distance_equals_finite_sum hQ h (hQ.scale hx pos) hx chain, reduced_matrix_construction, (r.F_image_has_zero_mean hQ h hx).2]
theorem polynomial_eval_tendsto {I : Type*} (l : Filter I) (Q' : path_x N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' path_x.zero_2)
    (M' : I → finite_strict_complete_distance.{0} ℚ) (hM' : ∀ i, (M' i).top_val = 1) (F' : ∀ i, path_x N → (M' i).F)
    (h0 : ∀ i, F' i path_x.zero_2 = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ), s.valid_basis_conditions Q' →
      Tendsto (fun i => integrated_step_function (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : SubmoduleExpression ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => finite_strict_complete_distance.log_cubed_bound (M := M' i) (w.eval (step_of_pair Q' (F' i)))) l
      (𝓝 (finite_strict_complete_distance.log_cubed_bound (M := M) (w.eval (step_of_pair Q' F)))) := by
  refine SubmoduleExpression.weight_eval_tendsto l M' _ M _ (fun v a => ?_) w
  refine gaussian_integral_characterization.tendsto_limit_of_constrained_evaluations l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = path_x.zero_2) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.no_atom_at_point hQ h (le _ x.2) hx) (fun v c β boolean_component_weight => ?_) v a
  rw [r.matrix_functional_identity boolean_component_weight fun k => le _ (c k).2]
  simpa only [integral_equiv_reindex] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, boolean_component_weight⟩

private theorem sub_eval_equality_under_jensen_swap {infinite_place_coefficient_data : Type} (x x' : infinite_place_coefficient_data → path_x N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : infinite_place_coefficient_data} (z : x a₀ = path_x.zero_2) (z' : ∀ a, x a = path_x.zero_2 → x' a = path_x.zero_2)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (β : κ → ℝ),
      has_standard_column_property v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (infinite_place_coefficient_data × ℝ)) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => (a i).elim ⊤ (step_sub_unit fun c => F (x' c))) =
      finite_strict_complete_distance.log_cubed_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => (a i).elim ⊤ (step_sub_unit fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (gaussian_integral_characterization.tendsto_limit_of_constrained_evaluations (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = path_x.zero_2) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.no_atom_at_point hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.matrix_functional_identity hw fun k => hx (c k), r.matrix_functional_identity hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem step_sub_eval_equality_under_jensen_swap {infinite_place_coefficient_data : Type} (x x' : infinite_place_coefficient_data → path_x N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = path_x.zero_2 ∧ x' a = path_x.zero_2) (z' : ∀ a, x a = path_x.zero_2 ↔ x' a = path_x.zero_2)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (β : κ → ℝ),
      has_standard_column_property v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → infinite_place_coefficient_data) (b : κ → ℝ) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => (F (x' (a i))).step (b i)) =
      finite_strict_complete_distance.log_cubed_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => (F (x (a i))).step (b i)) :=
  r.sub_eval_equality_under_jensen_swap hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem gen_from_step_converse : ∃ (M' : finite_strict_complete_distance.{0} ℚ) (F' : path_x N → M'.F), homogeneous_eval_membership_relation Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.approximable_set_matroid_filtration_valuation (step_set_of_sub Q F') ι = Set.univ := by
  have step_bound_transfer := finite_strict_complete_distance.identity_hom_is_admissible (M := M) (𝒰 := step_set_of_sub Q F)
  have lift : ∀ x, ∃ y, Q x → finite_strict_complete_distance.cone_maps_to_cone (M.place_hom_to_valuation (step_set_of_sub Q F)) (step_bound_transfer Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := finite_strict_complete_distance.range_step_characterization.ge fun a =>
        finite_strict_complete_distance.admissible_implies_in_generated_family (𝒰 := step_set_of_sub Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.place_hom_to_valuation (step_set_of_sub Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, finite_strict_complete_distance.isometry_step_commutes]
  refine ⟨M.gen (step_set_of_sub Q F), F', ⟨r.mass, (finite_strict_complete_distance.isometry_is_isometry _ (step_bound_transfer Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation]
  · rw [← r.deg s hs, integral_equiv_reindex, integral_equiv_reindex, ← gaussian_integral_characterization.evaluation_invariance_under_homomorphism step_bound_transfer]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← finite_strict_complete_distance.gen_generated_family_is_univ]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, step_bound_transfer.nat_cast_injective_up_to_bound (e.trans (step x a hx).symm)⟩⟩
theorem exists_action_lift (gen : ∀ (ι : Type) [Fintype ι], M.approximable_set_matroid_filtration_valuation (step_set_of_sub Q F) ι = Set.univ) :
    ∃ a : matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid (exists_renaming_subgroup N) M.tomatroid_structure_entropy_decomposition_determinant_2,
      (∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) ((a.hom g).app ι S) = finite_strict_complete_distance.log_cubed_bound S) ∧
      ∀ (g : exists_renaming_subgroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (exists_renaming_subgroup N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (step_of_pair Q F) = step_set_of_sub Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.exists_action_lift (G := exists_renaming_subgroup N) (step_of_pair Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← finite_strict_complete_distance.matrix_image_eq_iSup, ← finite_strict_complete_distance.matrix_image_eq_iSup]
    exact (r.sub_eval_equality_under_jensen_swap hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, path_x.move_zero_eq_zero])
      (fun v c β boolean_component_weight => h.f_is_additive.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, boolean_component_weight⟩ g.2) t c).symm
  exact ⟨a.togroup_action_on_matroid, a.log_cubed_bound, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end homogeneous_eval_membership_relation

end entropy_decomposition_determinant
