module
public import Proofs.isometric_embedding_lift
import Proofs.gaussian_hinge_integral
import Proofs.quadratic_form_decompose
import Proofs.step_function_integral_3
import Proofs.convex_integral_squeeze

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

namespace structure_lt_m
variable {Q : path_x N → Prop} {J : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N} {M : finite_strict_complete_distance.{0} ℚ} {F : path_x N → M.F}
  (r : structure_lt_m Q J M F) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ)

omit [DecidableEq N] in
private theorem scaled_pair_preserves_Q {x x' : path_x N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    (zeta_measure_structure.pair_height_add x x' ϑ).is_basis_x Q :=
  ⟨fun b => by cases b <;> simpa [zeta_measure_structure.pair_height_add], fun _ => ⟨true, fun _ => by simp [zeta_measure_structure.pair_height_add]⟩⟩

include r in
private theorem matrix_J_identity {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (boolean_component_weight : has_standard_column_property v) {x : κ → path_x N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) :
    integrated_counting_function v (fun i => F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : zeta_measure_structure N ρ κ) ⟨hx, boolean_component_weight⟩, eval_eq_integral_decomposition]

include r h in
private theorem F_map_mean_zero {x : path_x N} (hx : Q x) : (F x).step_mean = 0 := by
  have boolean_component_weight : (zeta_measure_structure.sup_of_scaled_elements (fun _ : Unit => x) fun _ => 0).is_basis_x Q :=
    ⟨fun _ => hx, fun j => ⟨j, fun j' => by simp [zeta_measure_structure.sup_of_scaled_elements]⟩⟩
  have e := h.f_prime_additive.diag (fun _ : Unit => x) (fun _ => 0) fun _ => hx
  rw [← r.deg _ boolean_component_weight, eval_eq_integral_decomposition] at e
  simpa [zeta_measure_structure.sup_of_scaled_elements, identity_matrix_entropy_decomposition_determinant r.mass] using e

include r hQ h
theorem delta_equals_jacobian {x x' : path_x N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (zeta_measure_structure.pair_height_add x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x') := by
  have hm : (step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x')).real Set.univ = 1 := by rw [step_function_structure_entropy_decomposition_determinant.product_measure_real_univ_eq_base]; exact r.mass
  have i₂ := step_function_structure_entropy_decomposition_determinant.pair_snd_integrable (F x) (F x')
  calc J (zeta_measure_structure.pair_height_add x x' ϑ) = integrated_counting_function (fun _ _ => 1) (fun b => if b = true then F x' else F x)
        (fun b => if b = true then ϑ else 0) := by
        rw [← r.deg _ (scaled_pair_preserves_Q hx hx' ϑ), eval_eq_integral_decomposition]
        congr 1
        funext b
        cases b <;> rfl
    _ = ∫ p, (p.2 + ϑ + max (p.1 - p.2 - ϑ) 0) ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x') := by
        rw [binary_max_integral_formula r.mass]
        refine integral_congr_ae (.of_forall fun p =>
          show max p.1 (p.2 + ϑ) = p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from ?_)
        rw [← max_add_add_left]
        congr 1 <;> ring
    _ = _ := by
        have i₁ : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x')) :=
          i₂.add (integrable_const ϑ)
        have i₃ : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x')) :=
          ((((step_function_structure_entropy_decomposition_determinant.fst_memLp_two_product_measure _ _).sub (step_function_structure_entropy_decomposition_determinant.snd_memLp_two_product_measure _ _)).integrable one_le_two).sub
            (integrable_const ϑ)).pos_part
        rw [integral_add i₁ i₃, integral_add i₂ (integrable_const ϑ), integral_const, hm,
          ← step_function_structure_entropy_decomposition_determinant.y_mean_via_measure, F_map_mean_zero r h hx', one_smul, zero_add]

private theorem F_map_gaussian {x : path_x N} (hx : Q x) :
    (F x).measure_m_equals_opaque_constant = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine gaussian_integral_characterization.gaussian_call_integral_characterizes_scaled_gaussian fun ϑ => ?_
  have e := h.pair I x path_x.integrable_zero_2 ϑ hx hQ.zero hI.is_admissible_implies_is_equivalent
  rw [delta_equals_jacobian r hQ h hx hQ.zero, hI.inner_self_zero, r.zero, gaussian_integral_characterization.difference_integral_reduction] at e
  linarith

private theorem x_coord_subtraction_formula {x x' : path_x N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ) :
    J (zeta_measure_structure.pair_height_add x x' ϑ) - ϑ = step_function_structure_entropy_decomposition_determinant.cross_rel (F x) (F x') ϑ := by
  rw [delta_equals_jacobian r hQ h hx hx', step_function_structure_entropy_decomposition_determinant.eq_drop _ _ _ h_threshold_pos]
  ring
theorem step_norm_identity {x : path_x N} (hx : Q x) (b : ℝ) : finite_strict_complete_distance.theta_log_map ((F x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b := by
  rw [← finite_strict_complete_distance.val_unfold, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, F_map_gaussian r hQ h hx, gaussian_integral_characterization.gaussian_scaled_real_cdf_upper]
theorem F_map_no_atom {x : path_x N} (hx : Q x) (h0 : x ≠ path_x.integrable_zero_2) (b : ℝ) : (F x).measure_m_equals_opaque_constant {b} = 0 := by
  rw [F_map_gaussian r hQ h hx]
  exact gaussian_integral_characterization.scaled_gaussian_singleton_measure_zero (fun e => h0 ((hQ.plus hx).norm_eq_zero_iff_eq_zero_x.1 e)) b
theorem dist_sq_expansion_normed_cone_structure {x x' : path_x N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (zeta_measure_structure.pair_height_add x x' ϑ) - ϑ) + (J (zeta_measure_structure.pair_height_add x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (zeta_measure_structure.pair_height_add x x' ϑ) - ϑ) + (J (zeta_measure_structure.pair_height_add x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => (J (zeta_measure_structure.pair_height_add x x' ϑ) - ϑ) + (J (zeta_measure_structure.pair_height_add x' x ϑ) - ϑ))
      (fun ϑ => step_function_structure_entropy_decomposition_determinant.cross_rel (F x) (F x') ϑ + step_function_structure_entropy_decomposition_determinant.cross_rel (F x') (F x) ϑ) (Set.Ioi 0) := fun ϑ h_threshold_pos => by
    simp only [x_coord_subtraction_formula r hQ h hx hx' (le_of_lt h_threshold_pos), x_coord_subtraction_formula r hQ h hx' hx (le_of_lt h_threshold_pos)]
  have i₁ := step_function_structure_entropy_decomposition_determinant.integrable_on (F x) (F x')
  have i₂ := step_function_structure_entropy_decomposition_determinant.integrable_on (F x') (F x)
  refine ⟨(i₁.add i₂).congr_fun e.symm measurableSet_Ioi, ?_⟩
  have nn : 0 ≤ ∫ ϑ in Set.Ioi 0, (step_function_structure_entropy_decomposition_determinant.cross_rel (F x) (F x') ϑ + step_function_structure_entropy_decomposition_determinant.cross_rel (F x') (F x) ϑ) :=
    integral_nonneg fun _ => add_nonneg (integral_nonneg fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)
      (integral_nonneg fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi e, step_function_structure_entropy_decomposition_determinant.dist_eq_integral_sqrt,
    Real.sq_sqrt (mul_nonneg zero_le_two nn)]
theorem J_at_zero_le_dist {x x' : path_x N} (hx : Q x) (hx' : Q x') : J (zeta_measure_structure.pair_height_add x x' 0) ≤ dist (F x) (F x') := by
  simp only [delta_equals_jacobian r hQ h hx hx', zero_add, sub_zero, step_function_structure_entropy_decomposition_determinant.integral_max_difference_equals_integral_relative]
  exact step_function_structure_entropy_decomposition_determinant.rel_integral_bounded_by_dist (L := M.Sub Unit) r.mass _ _
theorem dist_via_support {I : Finset N} {x x' : path_x N} (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    dist (F x) (F x') = path_x.distance_x I x x' := by
  have sym : path_x.distance_x I x' x = path_x.distance_x I x x' := by
    simp only [path_x.distance_x, ← neg_sub (x.threshold_time I _), neg_sq]
  have e : Set.EqOn (fun ϑ => (J (zeta_measure_structure.pair_height_add x x' ϑ) - ϑ) + (J (zeta_measure_structure.pair_height_add x' x ϑ) - ϑ))
      (fun ϑ => gaussian_truncated_expectation (path_x.distance_x I x x') ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ)
      (Set.Ioi 0) := fun ϑ _ => by
    simp only [h.pair I x x' ϑ hx hx' hc, h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left]
  have d := (dist_sq_expansion_normed_cone_structure r hQ h hx hx').2
  rw [setIntegral_congr_fun measurableSet_Ioi e, gaussian_integral_characterization.integrated_hinge_loss_equals_d_squared] at d
  exact (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 d
theorem eq_integral_step {x : path_x N} (hx : Q x) : (F x).step_mean = 0 ∧ p_adic_norm_formula (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨F_map_mean_zero r h hx, ?_⟩
  rw [p_adic_norm_formula, ← r.zero, dist_via_support r hQ h hx hQ.zero hI.is_admissible_implies_is_equivalent, hI.inner_self_zero]
theorem F_map_scaling {x : path_x N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.scaling ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have neg_varpi_le_xi : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hs : Q (x.scaling ξ) := hQ.scale hx neg_varpi_le_xi
  have s₁ : x.scaling 1 = x := funext fun t => by simp [path_x.scaling]
  have c := hI.of_positive_scalars neg_varpi_le_xi one_pos
  have d := hI.inner_smul_smul_admissible_path_inner_product neg_varpi_le_xi one_pos
  rw [s₁] at c d
  refine gaussian_integral_characterization.norm_scalar_multiple_from_norm_and_distance ?_ ?_
  · rw [(eq_integral_step r hQ h hs).2, (eq_integral_step r hQ h hx).2, (hQ.plus hx).norm_smul_admissible_path_inner_product_3 neg_varpi_le_xi]
  · rw [dist_via_support r hQ h hs hx c, d, (eq_integral_step r hQ h hx).2]
theorem tendsto_eval_convergence {I : Type*} (l : Filter I) (Q' : path_x N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' path_x.integrable_zero_2)
    (M' : I → finite_strict_complete_distance.{0} ℚ) (hM' : ∀ i, (M' i).lift_sum_formula = 1) (F' : ∀ i, path_x N → (M' i).F)
    (h0 : ∀ i, F' i path_x.integrable_zero_2 = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ), s.is_basis_x Q' →
      Tendsto (fun i => integrated_step_function (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : SubmoduleExpression ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => finite_strict_complete_distance.theta_log_map (M := M' i) (w.eval (step_of_pair Q' (F' i)))) l
      (𝓝 (finite_strict_complete_distance.theta_log_map (M := M) (w.eval (step_of_pair Q' F)))) := by
  refine SubmoduleExpression.weak_word_continuity l M' (fun i => step_of_pair Q' (F' i)) M (step_of_pair Q' F) (fun v a => ?_) w
  refine gaussian_integral_characterization.tendsto_quadratic_form l M' hM' (fun i (c : {x // Q' x}) => F' i c.1) M r.mass
    (fun c => F c.1) (fun c => c.1 = path_x.integrable_zero_2) (a₀ := ⟨path_x.integrable_zero_2, z⟩) rfl
    (fun i c (hc : c.1 = _) => show F' i c.1 = 0 by rw [hc, h0])
    (fun c (hc : c.1 = _) => show F c.1 = 0 by rw [hc, r.zero])
    (fun c hc b => F_map_no_atom r hQ h (le _ c.2) hc b) (fun v a β boolean_component_weight => ?_) v a
  have t := lim ⟨v, fun k => (a k).1, β⟩ ⟨fun k => (a k).2, boolean_component_weight⟩
  rw [← matrix_J_identity r boolean_component_weight (fun k => le _ (a k).2) β] at t
  simpa only [eval_eq_integral_decomposition] using t

private theorem sub_eval_invariance {infinite_place_coefficient_data : Type} (x x' : infinite_place_coefficient_data → path_x N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : infinite_place_coefficient_data} (z : x a₀ = path_x.integrable_zero_2)
    (z' : ∀ a, x a = path_x.integrable_zero_2 → x' a = path_x.integrable_zero_2)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data)
      (β : κ → ℝ), has_standard_column_property v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (infinite_place_coefficient_data × ℝ)) :
    finite_strict_complete_distance.theta_log_map (M := M) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => (a i).elim ⊤ (step_sub_unit fun c => F (x' c))) =
      finite_strict_complete_distance.theta_log_map (M := M) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => (a i).elim ⊤ (step_sub_unit fun c => F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (gaussian_integral_characterization.tendsto_quadratic_form (⊤ : Filter Unit)
    (fun _ => M) (fun _ => r.mass) (fun _ c => F (x' c)) M r.mass (fun c => F (x c))
    (fun c => x c = path_x.integrable_zero_2) z
    (fun _ c hc => show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc => show F (x c) = 0 by rw [hc, r.zero])
    (fun c hc b => F_map_no_atom r hQ h (hx c) hc b) (fun v a β boolean_component_weight => ?_) v a)
  show Tendsto (fun _ => integrated_counting_function v (fun k => F (x' (a k))) β) ⊤ (𝓝 (integrated_counting_function v (fun k => F (x (a k))) β))
  rw [matrix_J_identity r boolean_component_weight (fun k => hx' (a k)), matrix_J_identity r boolean_component_weight (fun k => hx (a k)), e v a β boolean_component_weight]
  exact tendsto_const_nhds

theorem integral_invariance_under_index_swap {infinite_place_coefficient_data : Type} (x x' : infinite_place_coefficient_data → path_x N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = path_x.integrable_zero_2 ∧ x' a = path_x.integrable_zero_2) (z' : ∀ a, x a = path_x.integrable_zero_2 ↔ x' a = path_x.integrable_zero_2)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (β : κ → ℝ),
      has_standard_column_property v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → infinite_place_coefficient_data) (b : κ → ℝ) :
    finite_strict_complete_distance.theta_log_map (M := M) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => (F (x' (a i))).step (b i)) =
      finite_strict_complete_distance.theta_log_map (M := M) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => (F (x (a i))).step (b i)) := by
  obtain ⟨a₀, h₀, -⟩ := z
  exact sub_eval_invariance r hQ h x x' hx hx' h₀ (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem bounded_factorization : ∃ (M' : finite_strict_complete_distance.{0} ℚ) (F' : path_x N → M'.F), structure_lt_m Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.compatible_subring_structure (z_is_positive Q F') ι = Set.univ := by
  classical
  let φ := finite_strict_complete_distance.lift_filter_from_submodule (M.place_hom_to_valuation (z_is_positive Q F)) (finite_strict_complete_distance.app_is_homomorphism Unit)
  have mem : ∀ x, Q x → F x ∈ Set.range φ := fun x hx => by
    rw [finite_strict_complete_distance.cover_range_characterization]
    exact fun a => finite_strict_complete_distance.cover_membership_implies_cover_op (.gen ⟨x, a, hx, rfl⟩)
  let F' : path_x N → (M.gen (z_is_positive Q F)).F := fun x => if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx => by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨finite_strict_complete_distance.app_is_homomorphism.lift_sum_formula.symm.trans r.mass, ?_, fun s hs => ?_⟩, fun ι _ => ?_⟩
  · refine (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ _).injective (?_ : φ (F' path_x.integrable_zero_2) = φ 0)
    exact (hF' _ hQ.zero).trans (r.zero.trans (finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _).symm)
  · rw [← r.deg s hs, eval_eq_integral_decomposition, eval_eq_integral_decomposition,
      ← gaussian_integral_characterization.hom_preserves_quadratic_form finite_strict_complete_distance.app_is_homomorphism s.v (fun i => F' (s.x i)) s.β]
    exact congrArg (integrated_counting_function s.v · s.β) (funext fun i => hF' _ (hs.1 i))
  · refine Set.eq_univ_of_univ_subset ?_
    rw [← finite_strict_complete_distance.gen_cover_at_unit_is_universal (𝒰 := z_is_positive Q F) (ι := ι)]
    refine finite_strict_complete_distance.compatible_subring_structure.mono fun U hU => finite_strict_complete_distance.cover_membership_implies_cover_op (.gen ?_)
    obtain ⟨x, a, hx, e⟩ := hU
    refine ⟨x, a, hx, finite_strict_complete_distance.app_is_homomorphism.implies_injective_at_zero ?_⟩
    rw [e, ← hF' x hx, finite_strict_complete_distance.isometry_step_commutes]
theorem pi_group_action_lift (gen : ∀ (ι : Type) [Fintype ι], M.compatible_subring_structure (z_is_positive Q F) ι = Set.univ) :
    ∃ a : matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid (exists_renaming_subgroup N) M.tomatroid_structure_entropy_decomposition_determinant_4,
      (∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := M) ((a.hom g).app ι S) = finite_strict_complete_distance.theta_log_map S) ∧
      ∀ (g : exists_renaming_subgroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (exists_renaming_subgroup N) ({x // Q x} × ℝ) :=
    { smul := fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have height_range_card : Set.range (step_of_pair Q F) = z_is_positive Q F := Set.ext fun U =>
    ⟨fun ⟨p, e⟩ => ⟨p.1.1, p.2, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨b, hb⟩ := finite_strict_complete_distance.pi_group_action_lift (G := exists_renaming_subgroup N) M (step_of_pair Q F)
      (fun ι _ => by rw [height_range_card]; exact gen ι) (by
    intro g ι κ _ _ a t
    rw [← finite_strict_complete_distance.sub_as_sup_of_columns, ← finite_strict_complete_distance.sub_as_sup_of_columns]
    exact (sub_eval_invariance r hQ h (fun c : {x // Q x} => c.1) (fun c => c.1.move g.1)
      (fun c => c.2) (fun c => hQ.move c.2 g.2) (a₀ := ⟨path_x.integrable_zero_2, hQ.zero⟩) rfl
      (fun c (hc : c.1 = _) => show c.1.move g.1 = _ by rw [hc, path_x.move_zero_fixed])
      (fun v a' β boolean_component_weight => h.f_prime_additive.move ⟨v, fun i => (a' i).1, β⟩ g.1 ⟨fun i => (a' i).2, boolean_component_weight⟩ g.2)
      t a).symm)
  exact ⟨b.togroup_action_on_matroid, b.theta_log_map, fun g x c hx => hb g (⟨x, hx⟩, c)⟩
end structure_lt_m

end entropy_decomposition_determinant
