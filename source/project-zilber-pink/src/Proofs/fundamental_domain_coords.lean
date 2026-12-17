import Proofs.extremal_growth_subalgebra
import Proofs.matrix_transition_characteristic
import Proofs.group_action_composition
import Proofs.uniform_norm_bounds

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_coordinate_subalgebra
open Matrix Complex almost_complex_lattice_automorphic Filter Topology augmented_filter_structure automorphic_transfer_framework.L
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (sym restrict_upper antisym_to_sym_linear sym_is_symm_inv sym_inv_x)
variable {g r M : ℕ} {B : augmented_filter_structure g} {x z : B.P r} {l : B.L r} {γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)} {δ : gl_int B.D.n}

structure combined_structural_conditions_analytic_coordinate_subalgebra : Prop where
  (delta_eq_difference : matrix_quadratic_form_bounds.good_uniformization_hypotheses.group_action_analytic_cocycle) (unit_shift_lemma : matrix_quadratic_form_bounds.good_uniformization_hypotheses.analytic_image_bound) (main_implication_9 : theta_series_lie_algebra.good_uniformization_hypotheses.matrix_entry_growth_bound) (units_map_matrix : theta_series_lie_algebra.good_uniformization_hypotheses.injective_fderiv_and_chart_existence) (primitive_root_conjugacy : theta_series_lie_algebra.good_uniformization_hypotheses.exponential_growth_bound_good_uniformization_hypotheses) (stabilizer_axioms : theta_series_lie_algebra.good_uniformization_hypotheses.inverse_coefficient_subalgebra)
variable (M) in
structure isomorphism_data_affine_map_intertwining (W : Set (B.P r)) (G : group_action_analytic_solution.main_structure_unitary_approximation_setup) (Φ : group_action_analytic_solution.upper_triangle_function G → B.P r) (π : group_action_analytic_solution.multiplicative_submultiplicative G →* matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n) : Prop where
  cocycle_image_convex : Convex ℝ G.X
  im : Φ '' G.X = W ∧ W ⊆ B.X r
  height_range_card : ∀ h, h ∈ π.range ↔ (h.1 ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M ∧ h.2 ∈ B.D.tag_of M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ map_submodule_by_linear h.1 h.2 z ∈ W
  analytic : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => to_lex_ordering (Φ v)) v ∧ Function.Injective (fderiv ℂ (fun v => to_lex_ordering (Φ v)) v) ∧
    ∀ h, Φ (group_action_analytic_solution.extend_action h v) = map_submodule_by_linear (π h).1 (π h).2 (Φ v)
  coannihilator_map_to_series : ∀ K ⊆ B.X r, IsCompact K → ∃ K' ⊆ G.X ∩ Φ ⁻¹' jet_universe_contains_special_set M K, IsCompact K' ∧ ∀ v ∈ G.X, ∀ γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∀ δ ∈ B.D.tag_of M,
    map_submodule_by_linear γ δ (Φ v) ∈ K → ∃ h, group_action_analytic_solution.extend_action h v ∈ K'
theorem element_of_set_in_domain (h : z ∈ shifted_set l x) : z ∈ B.X r := membership_X_r_iff h.1.1 h.2.1
theorem coordinate_map_continuous_analytic_coordinate_subalgebra (y : full_theorem_hypotheses) : ContinuousOn to_lex_ordering (B.X r) := continuousOn_pi.2 (Sum.rec
  (fun i => (continuous_fst.matrix_elem i.1 i.2).continuousOn)
  fun i => continuousOn_pi.1 ((y.domain_topo B.D).1.comp continuousOn_snd fun _ m => m.2) i)
theorem split (c : group_action_analytic_solution.chart_data_structure B.D) : ∃ (L₁ : _ →L[ℂ] matrix_quadratic_form_bounds.good_uniformization_hypotheses.upper_triangle_function (g + r)) (L₂ : _ →L[ℂ] Fin c.N → ℂ) (R : _ × _ →L[ℂ] _),
    ∀ z ∈ B.X r, L₁ (to_lex_ordering z) = restrict_upper z.1 ∧ L₂ (to_lex_ordering z) = c.cd z.2 ∧ R (restrict_upper z.1, c.cd z.2) = to_lex_ordering z := by
  obtain ⟨L, h⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  refine ⟨LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ fun p => Sum.inl p.1),
    LinearMap.toContinuousLinearMap (L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr), LinearMap.toContinuousLinearMap (LinearMap.pi (Sum.elim
      (fun p : theta_series_lie_algebra.grid_pair (g + r) => entryLinearMap ℂ ℂ p.1 p.2 ∘ₗ antisym_to_sym_linear ∘ₗ .fst ℂ _ _) fun i => .proj i ∘ₗ c.B.mulVecLin ∘ₗ .snd ℂ _ _)),
    fun z m => ⟨rfl, (congrArg L (c.bij.2 _ m.2).2.2).symm.trans (LinearMap.congr_fun h _), funext (Sum.rec
      (fun p => congrFun (congrFun (sym_is_symm_inv m.1.1) p.1) p.2) (congrFun (c.bij.2 _ m.2).2.2))⟩⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem positive_det_nonzero_entry (h : theta_series_lie_algebra.fixes_low_vectors γ) {T : triplet_structure (g + r)} (m : T ∈ theta_series_lie_algebra.extended_siegel_domain g r) : (matrix_quadratic_form_bounds.den γ.1 T).det ≠ 0 := by
  obtain ⟨-, γ₀, -, -, e, -⟩ := (a.l.symplectic_embedding_axioms_2 g r).2.2.1 γ h
  rw [(a.l.orbit_decomposition_axioms_2 g r).2.2.1 γ h, ← e]
  exact (((a.G.f.gram_det_bounds g).2.1 γ₀).2 _ m.2).1
variable (y : full_theorem_hypotheses)
include y
theorem group_action_preserves_set_analytic_coordinate_subalgebra (h : γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M) (h' : δ ∈ B.D.tag_of M) (m : z ∈ B.X r) : map_submodule_by_linear γ δ z ∈ B.X r :=
  ⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l (theta_series_lie_algebra.bounded_element_satisfies_condition a.l h) m.1, (((y.lv _ M).1 δ).1 h').1.2.le ⟨_, m.2, rfl⟩⟩
omit y in
theorem action_image_equiv_inverse (h : γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M) (m : z ∈ B.X r) : z ∈ map_submodule_by_linear γ δ '' shifted_set l x ↔ map_submodule_by_linear γ⁻¹ δ⁻¹ z ∈ shifted_set l x :=
  ⟨fun ⟨_, u, e⟩ => by rwa [← e, inverse_cancels a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l h) _ (element_of_set_in_domain u)],
    fun u => ⟨_, u, by simpa only [inv_inv] using inverse_cancels a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l (inv_mem h)) δ⁻¹ m⟩⟩
theorem exists_analytic_extension (j : matrix_quadratic_form_bounds.good_uniformization_hypotheses.group_action_analytic_cocycle) (h : γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M) (h' : δ ∈ B.D.tag_of M) : ∃ ψ : _ → theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ,
    ∀ z ∈ B.X r, AnalyticAt ℂ ψ (to_lex_ordering z) ∧ ψ (to_lex_ordering z) = to_lex_ordering (map_submodule_by_linear γ δ z) := by
  obtain ⟨c, -⟩ := y.chart_data_nonempty B.D
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) c
  refine ⟨fun u => R (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ (L₁ u), c.cd (multiplicative_action_instance δ (c.pt (L₂ u)))), fun z m => ⟨(R.analyticAt _).comp (.prod
    (((j _ _).2 γ ((sym_is_symm_inv m.1.1).symm ▸ positive_det_nonzero_entry a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l h) m.1)).1.comp_of_eq (L₁.analyticAt _) (s z m).1)
    ((c.jet_implies δ (((y.lv _ M).1 δ).1 h').1 _ (c.bij.2 _ m.2).1).comp_of_eq (L₂.analyticAt _) (s z m).2.1)), ?_⟩⟩
  simp only [(s z m).1, (s z m).2.1, (c.bij.2 _ m.2).2.1, matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action, sym_is_symm_inv m.1.1]
  exact (s _ (group_action_preserves_set_analytic_coordinate_subalgebra a y h h' m)).2.2
variable (M) in
def lift_matrix_invariance (W : Set (B.P r)) : Subgroup (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n) where
  carrier := {h | (h.1 ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M ∧ h.2 ∈ B.D.tag_of M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ map_submodule_by_linear h.1 h.2 z ∈ W}
  one_mem' := ⟨⟨one_mem _, one_mem _⟩, fun z _ => (one_one_id z).symm.subst (motive := fun u => z ∈ W ↔ u ∈ W) .rfl⟩
  mul_mem' := fun u v => ⟨⟨mul_mem u.1.1 v.1.1, mul_mem u.1.2 v.1.2⟩, fun z m => ((v.2 z m).trans (u.2 _ (group_action_preserves_set_analytic_coordinate_subalgebra a y v.1.1 v.1.2 m))).trans
    (by rw [← transitivity_of a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l v.1.1) (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u.1.1) _ _ m]; rfl)⟩
  inv_mem' := fun u => ⟨⟨inv_mem u.1.1, inv_mem u.1.2⟩, fun z m => ((u.2 _ (group_action_preserves_set_analytic_coordinate_subalgebra a y (inv_mem u.1.1) (inv_mem u.1.2) m)).trans
    (by rw [← transitivity_of a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l (inv_mem u.1.1)) (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u.1.1) _ _ m, mul_inv_cancel, mul_inv_cancel, one_one_id])).symm⟩
theorem to_transfer_data (d : submodule_correspondence_property) (t : local_contractibility) (lc : compact_intersection_finiteness) (j : matrix_quadratic_form_bounds.good_uniformization_hypotheses.group_action_analytic_cocycle) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (n : compatible_tau_lie l x) :
    ∃ G Φ π, isomorphism_data_affine_map_intertwining M (shifted_set l x) G Φ π := by
  obtain ⟨m, ch, V₀, V, φ, -, A, -, s⟩ := existence_of_characterization_data a y d (membership_X_r_iff n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  obtain ⟨Ω, Φ, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no, no_divides_two_pow_l_plus_one, K_mul_no_le_two_pow, b, K_Co_no_mul_le_D_one⟩ := A.p_adic_lift_bound w k
  rw [← e] at n0_mul_pow_three_le_no
  obtain ⟨ψ, p⟩ := A.min_gap_nnreal
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun u e => K_mul_no_le_two_pow 0 positive_definite_preserved_by
    (((error_bound_for_injective_evaluation (no_divides_two_pow_l_plus_one 0 positive_definite_preserved_by) (row_update_single 0 u) (by simp)).unique ((hasDerivAt_const 0 (to_lex_ordering x)).congr_of_eventuallyEq (.of_forall fun q =>
      congrArg to_lex_ordering ((K_Co_no_mul_le_D_one _ x A.mem).2 (A.zero.trans (show Fintype.linearCombination ℂ b _ = 0 by simp [e]).symm)).2))).trans
        (map_zero _).symm))
  have i_two_ge_one : ∀ v ∈ Ω, Φ v ∈ shifted_set l x := fun v m => n0_mul_pow_three_le_no.le ⟨v, m, rfl⟩
  have inv_gamma_mul_eq_one : ∀ v ∈ Ω, L (ψ (to_lex_ordering (Φ v))) = v := fun v m => by
    rw [(p _ (element_of_set_in_domain (i_two_ge_one v m))).2, (K_Co_no_mul_le_D_one v _ (element_of_set_in_domain (i_two_ge_one v m))).1 ⟨m, rfl⟩]; exact LinearMap.congr_fun hL v
  have iterate_three_eq_compose : ∀ z ∈ shifted_set l x, L (ψ (to_lex_ordering z)) ∈ Ω ∧ Φ (L (ψ (to_lex_ordering z))) = z := fun z m => by
    obtain ⟨v, m', rfl⟩ := n0_mul_pow_three_le_no.ge m
    rw [inv_gamma_mul_eq_one v m']; exact ⟨m', rfl⟩
  have iterate_four_eq_compose := fun (h : lift_matrix_invariance M a y (shifted_set l x)) v m => iterate_three_eq_compose _ ((h.2.2 _ (element_of_set_in_domain (i_two_ge_one v m))).1 (i_two_ge_one v m))
  have analytic : ∀ γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∀ δ ∈ B.D.tag_of M, ∃ ρ : _ → Fin (product_height l x) → ℂ, ∀ z ∈ B.X r, AnalyticAt ℂ ρ (to_lex_ordering z) ∧
      ρ (to_lex_ordering z) = L (ψ (to_lex_ordering (map_submodule_by_linear γ δ z))) := fun γ u δ v =>
    let ⟨ρ, h⟩ := exists_analytic_extension a y j u v
    ⟨fun q => L (ψ (ρ q)), fun z m => ⟨((LinearMap.toContinuousLinearMap L).analyticAt _).comp
      ((p _ (group_action_preserves_set_analytic_coordinate_subalgebra a y u v m)).1.comp_of_eq (h z m).1 (h z m).2), congrArg (L ∘ ψ) (h z m).2⟩⟩
  let G : group_action_analytic_solution.main_structure_unitary_approximation_setup := ⟨_, Empty, lift_matrix_invariance M a y (shifted_set l x), Ω, fun h v => L (ψ (to_lex_ordering (map_submodule_by_linear h.1.1 h.1.2 (Φ v)))), 1, 1, 1, 1, one_le_I_one, fun v m =>
    ⟨(congrArg (L ∘ ψ ∘ to_lex_ordering) (one_one_id _)).trans (inv_gamma_mul_eq_one v m), fun h => ⟨(iterate_four_eq_compose h v m).1,
      let ⟨ρ, k⟩ := analytic _ h.2.1.1 _ h.2.1.2
      ((k _ (element_of_set_in_domain (i_two_ge_one v m))).1.comp (f := fun v => to_lex_ordering (Φ v)) (no_divides_two_pow_l_plus_one v m)).congr ((one_le_I_one.eventually_mem m).mono fun v m =>
        (k _ (element_of_set_in_domain (i_two_ge_one v m))).2), fun h' => by
      rw [(iterate_four_eq_compose h v m).2, ← transitivity_of a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l h.2.1.1) (theta_series_lie_algebra.bounded_element_satisfies_condition a.l h'.2.1.1) _ _ (element_of_set_in_domain (i_two_ge_one v m))]; rfl⟩⟩,
    one_mul _, one_mul _⟩
  refine ⟨G, Φ, Subgroup.subtype _, one_le_two_pow_nat, ⟨n0_mul_pow_three_le_no, fun _ => element_of_set_in_domain⟩, Subgroup.ext_iff.1 (Subgroup.range_subtype _), fun v m => ⟨no_divides_two_pow_l_plus_one v m, K_mul_no_le_two_pow v m, fun h =>
    (congrArg Φ (group_action_analytic_solution.extend_action_on_domain (g := G) h m)).trans (iterate_four_eq_compose h v m).2⟩, fun K s k => ?_⟩
  have f := (lc g r B M l x M0 n K s k).1
  choose! β u δ v e using fun Z (h : Z ∈ {Z | (∃ γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∃ δ ∈ B.D.tag_of M, Z = map_submodule_by_linear γ δ '' shifted_set l x) ∧ (Z ∩ K).Nonempty}) => h.1
  have choice_cubic_bound := fun Z h z m => (Set.ext_iff.1 (e Z h) z).trans (action_image_equiv_inverse a (u Z h) m)
  refine ⟨⋃ Z ∈ _, (fun z => L (ψ (to_lex_ordering (map_submodule_by_linear (β Z)⁻¹ (δ Z)⁻¹ z)))) '' (Z ∩ K), Set.iUnion₂_subset fun Z h => Set.image_subset_iff.2
    fun z m => ?_, f.isCompact_biUnion fun Z h => IsCompact.image_of_continuousOn ?_ ?_, fun w m γ' u' δ' v' q => ?_⟩
  · have := iterate_three_eq_compose _ ((choice_cubic_bound Z h z (s m.2)).1 m.1)
    exact ⟨this.1, _, inv_mem (u Z h), _, inv_mem (v Z h), z, m.2, this.2⟩
  · obtain ⟨η, -, -, -, t⟩ := (t g r B).1 _ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l (u Z h)) _ (set_antitone_in_M y.lv _ block_matrix_type (v Z h))
    obtain ⟨l', -, -, -, t⟩ := t l
    rw [e Z h, (t x n).2.2.1]
    exact k.of_isClosed_subset (lc g r B M l' _ M0 (t x n).1 K s k).2 Set.inter_subset_right
  · obtain ⟨ρ, k⟩ := analytic _ (inv_mem (u Z h)) _ (inv_mem (v Z h))
    exact ContinuousOn.congr (f := fun z => ρ (to_lex_ordering z)) (fun z m => (k z (s m.2)).1.continuousAt.comp_continuousWithinAt
      ((coordinate_map_continuous_analytic_coordinate_subalgebra y z (s m.2)).mono fun _ m => s m.2)) fun z m => (k z (s m.2)).2.symm
  · have h : map_submodule_by_linear γ' δ' '' shifted_set l x ∈ {Z | (∃ γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∃ δ ∈ B.D.tag_of M, Z = map_submodule_by_linear γ δ '' shifted_set l x) ∧ (Z ∩ K).Nonempty} :=
      ⟨⟨γ', u', δ', v', rfl⟩, _, ⟨_, i_two_ge_one w m, rfl⟩, q⟩
    have mu := fun z m => transitivity_of a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u') (theta_series_lie_algebra.bounded_element_satisfies_condition a.l (inv_mem (u _ h))) δ' (δ (map_submodule_by_linear γ' δ' '' shifted_set l x))⁻¹ (x := z) m
    refine ⟨⟨(_, _), ⟨mul_mem (inv_mem (u _ h)) u', mul_mem (inv_mem (v _ h)) v'⟩, fun z m => ?_⟩,
      Set.mem_biUnion h ⟨_, ⟨⟨_, i_two_ge_one w m, rfl⟩, q⟩, by rw [group_action_analytic_solution.extend_action_on_domain (g := G) _ m]; simp only [G, mu _ (element_of_set_in_domain (i_two_ge_one w m))]⟩⟩
    rw [mu z m, ← choice_cubic_bound _ h _ (group_action_preserves_set_analytic_coordinate_subalgebra a y u' v' m), action_image_equiv_inverse a u' (group_action_preserves_set_analytic_coordinate_subalgebra a y u' v' m), inverse_cancels a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u') _ m]
end automorphic_transfer_framework.analytic_coordinate_subalgebra
