module

public import Proofs.scaled_eval_closure

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : finite_strict_complete_distance.{0} K}

variable (p) in
structure convex_cone_relation (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (evaluate_at_infty z (proportional_entries_from p s), evaluate_at_infty z' (proportional_entries_from p s)) ∈ 𝒦

theorem morphism_commutes_with_limit (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    evaluate_at_infty (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ h (z v)) t = finite_strict_complete_distance.lift_filter_from_submodule φ h (evaluate_at_infty z t) :=
  commorphism_preserves_weighted_sum (N := Finset.univ.map (proportional_entries_from p)) (z := fun v => z (Function.invFun (proportional_entries_from p) v))
      (s := t) p φ h

private theorem support_not_bounded_below_degree {v : finsupp_zmod_p p} {i l : ℕ} (boolean_component_weight : v l ≠ 0) (hl : i ≤ l) :
    ¬ v.support ⊆ Finset.range i := fun h =>
  absurd hl (Nat.not_le.2 (Finset.mem_range.1 (h (Finsupp.mem_support_iff.2 boolean_component_weight))))

private theorem e_function_is_kronecker_delta (m l : ℕ) : e p m l = if m = l then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private theorem evaluation_vanishes_beyond_support {d : finsupp_zmod_p p} {i : ℕ} (hi : d.support ⊆ Finset.range i) :
    dual_eval_map p i d = 0 := by
  by_contra h
  exact support_not_bounded_below_degree (i := i) (l := i) (by simpa [dual_eval_map] using h) le_rfl hi

private theorem linear_independence_with_kronecker {d : finsupp_zmod_p p} {i : ℕ} (h₀ : d ≠ 0) (hd : dual_eval_map p i d = 0) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ht : t = 0 := by simpa [hd, basis_eval_at_index_probabilistic_independence_bounds] using congrArg (dual_eval_map p i) hst
  subst ht
  exact ⟨(smul_eq_zero.1 (by simpa using hst)).resolve_right h₀, rfl⟩

private theorem support_lower_bound_from_basis_element {i m : ℕ} (hm : i ≤ m) (s : ZMod p) :
    ∀ l ∈ (e p i + s • e p m).support, i ≤ l := fun l hl => by
  by_contra h
  simp [e_function_is_kronecker_delta, show i ≠ l by omega, show m ≠ l by omega] at hl

namespace convex_cone_relation

variable {𝒦 : Set (M.F × N.F)} (cone_indep_bounds : convex_cone_relation p 𝒦)

include cone_indep_bounds

theorem preimage_2 (φ : M'.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ A : M'.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
    (ψ : N'.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (k : ∀ A : N'.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (ψ.app Unit A) = finite_strict_complete_distance.theta_log_map A) :
    convex_cone_relation p {x : M'.F × N'.F | (finite_strict_complete_distance.lift_filter_from_submodule φ h x.1, finite_strict_complete_distance.lift_filter_from_submodule ψ k x.2) ∈ 𝒦} := by
  refine ⟨cone_indep_bounds.closed.preimage (((finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation φ h).continuous.comp continuous_fst).prodMk
    ((finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation ψ k).continuous.comp continuous_snd)), fun c x hx => ?_,
    fun x hx y hy => ?_, fun z z' s hz => ?_⟩
  · simpa only [Set.mem_ofPred_eq, finite_strict_complete_distance.map_preserves_smul] using cone_indep_bounds.smul c _ hx
  · simpa only [Set.mem_ofPred_eq, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation] using cone_indep_bounds.box _ hx _ hy
  · simpa only [Set.mem_ofPred_eq, morphism_commutes_with_limit] using
      cone_indep_bounds.fib (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ h (z v)) (fun v => finite_strict_complete_distance.lift_filter_from_submodule ψ k (z' v)) s hz

theorem midpoint_stays_in_convex_set {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (iterative_convex_combination x n, iterative_convex_combination y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / ((n:ℝ) + 2)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩
    rw [iterative_convex_combination, iterative_convex_combination, normed_smul_metric_space.geodesic_eq_op _ _ ht, normed_smul_metric_space.geodesic_eq_op _ _ ht]
    exact cone_indep_bounds.box (_ • iterative_convex_combination x n, _ • iterative_convex_combination y n) (cone_indep_bounds.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
      (cone_indep_bounds.smul _ _ (h (n + 1)))

theorem limit_preserves_kalouza {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F}
    {v : N.F} (hx : Tendsto (iterative_convex_combination x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (iterative_convex_combination y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have h2 := cone_indep_bounds.smul 2 _ (cone_indep_bounds.closed.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall (midpoint_stays_in_convex_set cone_indep_bounds h)))
  norm_num [← mul_smul] at h2
  exact h2

variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}

theorem multiplicative_action_instance (g g' : eventually_basis_fixing_subgroup p) : convex_cone_relation p {x : M.F × N.F | (a.to_module_map g x.1, b.to_module_map g' x.2) ∈ 𝒦} :=
  cone_indep_bounds.preimage_2 _ (a.theta_log_map g Unit) _ (b.theta_log_map g' Unit)

variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (hN : N.lift_sum_formula = 1) {X : full_equivalence_data a} {X' : full_equivalence_data b}
  (B : hilbert_space_like_structure X) (B' : hilbert_space_like_structure X')

include hM hN

theorem sum_type_family (g : eventually_basis_fixing_subgroup p) (hF : ∀ s, (X.F (g.1 (one_point_to_finsupp s)), X'.F (g.1 (one_point_to_finsupp s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (twist_by_subgroup_element g (one_point_embedding s)), X'.H (twist_by_subgroup_element g (one_point_embedding s))) ∈ 𝒦) (γ s) :
    (a.to_module_map g ((B.is_orthogonal_to_span_generalized γ).half_sum_def s), b.to_module_map g ((B'.is_orthogonal_to_span_generalized γ).half_sum_def s)) ∈ 𝒦 := by
  have hg := multiplicative_action_instance cone_indep_bounds (a := a) (b := b) g g
  have h_witness_6 : ∀ s, (X.half_sum_def s, X'.half_sum_def s) ∈ {x : M.F × N.F | (a.to_module_map g x.1, b.to_module_map g x.2) ∈ 𝒦} :=
    fun s => hg.smul _ _ (hg.box (X.F (one_point_to_finsupp s), X'.F (one_point_to_finsupp s))
      (by change (a.to_module_map g _, b.to_module_map g _) ∈ 𝒦
          rw [X.module_map_equiv g _ (one_point_embedding_nonzero s), X'.module_map_equiv g _ (one_point_embedding_nonzero s)]; exact hF s)
      (X.H (one_point_embedding s), X'.H (one_point_embedding s))
      (by change (a.to_module_map g _, b.to_module_map g _) ∈ 𝒦
          rw [X.module_map_eq g _ (one_point_pairing_finite_support s), X'.module_map_eq g _ (one_point_pairing_finite_support s)]; exact hH s))
  exact hilbert_space_like_structure.pairing_membership_transfer hM hN B B' _ hg.closed hg.smul hg.box h_witness_6
    (fun l t => hg.fib _ _ _ fun v => hg.smul l _ (h_witness_6 v)) γ s

theorem param_matrix (g : eventually_basis_fixing_subgroup p) (n : ℕ)
    (hF : ∀ m > n, ∀ s,
      (X.F ((g * swap_as_eventually_basis_fixing_element p 1 m).1 (one_point_to_finsupp s)), X'.F ((g * swap_as_eventually_basis_fixing_element p 1 m).1 (one_point_to_finsupp s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s,
      (X.H (twist_by_subgroup_element (g * swap_as_eventually_basis_fixing_element p 1 m) (one_point_embedding s)), X'.H (twist_by_subgroup_element (g * swap_as_eventually_basis_fixing_element p 1 m) (one_point_embedding s))) ∈ 𝒦)
    (γ) : ((B.is_orthogonal_to_span_generalized γ).F (g.1 (e p 0)), (B'.is_orthogonal_to_span_generalized γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.is_orthogonal_to_span_generalized γ).H (twist_by_subgroup_element g (dual_eval_map p 0)), (B'.is_orthogonal_to_span_generalized γ).H (twist_by_subgroup_element g (dual_eval_map p 0))) ∈ 𝒦 := by
  have hg := multiplicative_action_instance cone_indep_bounds (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.is_orthogonal_to_span_generalized γ).limit_convergence_bounded_linear_combination_extremality n
  obtain ⟨hf', hh'⟩ := (B'.is_orthogonal_to_span_generalized γ).limit_convergence_bounded_linear_combination_extremality n
  have has_deriv_at_smul_single := limit_preserves_kalouza hg ?_ hf hf'
  have h_intro_var3 := limit_preserves_kalouza hg ?_ hh hh'
  · change (a.to_module_map g _, b.to_module_map g _) ∈ 𝒦 at has_deriv_at_smul_single h_intro_var3
    rw [full_equivalence_data.module_map_equiv _ g _ (basis_ne_zero_x 0), full_equivalence_data.module_map_equiv _ g _ (basis_ne_zero_x 0)] at has_deriv_at_smul_single
    rw [full_equivalence_data.module_map_eq _ g _ (basis_vector_is_finite_support 0), full_equivalence_data.module_map_eq _ g _ (basis_vector_is_finite_support 0)] at h_intro_var3
    exact ⟨has_deriv_at_smul_single, h_intro_var3⟩
  all_goals
    intro l
    change (a.to_module_map g _, b.to_module_map g _) ∈ 𝒦
    rw [← group_action_on_matroid.group_action_mul_group_action_on_filtration, ← group_action_on_matroid.group_action_mul_group_action_on_filtration]
    exact sum_type_family cone_indep_bounds hM hN B B' _ (hF _ (by omega)) (hH _ (by omega)) γ _

end convex_cone_relation

theorem convex_cone_relation.pair_height_add {𝒦 : Set (M.F × N.F)} (cone_indep_bounds : convex_cone_relation p 𝒦) {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
    {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (hN : N.lift_sum_formula = 1) {X : full_equivalence_data a}
    {X' : full_equivalence_data b} (B : hilbert_space_like_structure X) (B' : hilbert_space_like_structure X') {d : finsupp_zmod_p p} {φ : complex_structure_matrix p}
    (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - dual_eval_map p m), X'.H (s • φ - dual_eval_map p m)) ∈ 𝒦)
    (h_mem_ideal : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.is_orthogonal_to_span_generalized γ).F d, (B'.is_orthogonal_to_span_generalized γ).F d) ∈ 𝒦 ∧ ((B.is_orthogonal_to_span_generalized γ).H φ, (B'.is_orthogonal_to_span_generalized γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![d] ![φ] (by simpa using hφ) (by simpa using hd)
  obtain ⟨hg₀, h_g_property_2⟩ : g.1 (e p 0) = d ∧ twist_by_subgroup_element g (dual_eval_map p 0) = φ := by simpa using hg 0
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and hH).and
    (((show ∀ᶠ m in atTop, g.1 (e p m) = e p m from g.2).and (eventually_basis_fixing_subgroup.g_fixes_basis_eventually g)).and
      (eventually_gt_atTop 1)))
  have key := convex_cone_relation.param_matrix cone_indep_bounds hM hN B B' g n ?_ ?_ γ
  · rwa [hg₀, h_g_property_2] at key
  · intro m hm s
    obtain ⟨⟨⟨h_measurable_3, hFs⟩, -⟩, ⟨hgm, -⟩, hm₁⟩ := hn m hm.le
    induction s using OnePoint.rec with
    | infty =>
      rwa [show (g * swap_as_eventually_basis_fixing_element p 1 m).1 (one_point_to_finsupp OnePoint.infty) = e p m by
        change g.1 ((swap_as_eventually_basis_fixing_element p 1 m).1 (e p 1)) = e p m
        rw [swap_as_eventually_basis_fixing_element, group_element_maps_basis, Equiv.swap_apply_left, hgm]]
    | coe s =>
      have : (g * swap_as_eventually_basis_fixing_element p 1 m).1 (one_point_to_finsupp (s : OnePoint (ZMod p))) = d + s • e p m := by
        change g.1 ((swap_as_eventually_basis_fixing_element p 1 m).1 (e p 0 + s • e p 1)) = d + s • e p m
        rw [map_add, map_smul, swap_as_eventually_basis_fixing_element, group_element_maps_basis, group_element_maps_basis, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega) (show (0:ℕ) ≠ m by omega),
          map_add, map_smul, hg₀, hgm]
      exact this ▸ hFs s
  · intro m hm s
    obtain ⟨⟨-, h_log_height_bound_5⟩, ⟨-, preservation⟩, hm₁⟩ := hn m hm.le
    have h₀ : twist_by_subgroup_element (g * swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 0) = φ := by
      change twist_by_subgroup_element g (twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 0)) = φ
      rw [swap_as_eventually_basis_fixing_element, group_element_maps_dual_basis, Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega)
          (show (0:ℕ) ≠ m by omega), h_g_property_2]
    induction s using OnePoint.rec with
    | infty =>
      change (X.H (twist_by_subgroup_element (g * swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 0)),
        X'.H (twist_by_subgroup_element (g * swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 0))) ∈ 𝒦
      exact h₀ ▸ h_mem_ideal
    | coe s =>
      have : twist_by_subgroup_element (g * swap_as_eventually_basis_fixing_element p 1 m) (one_point_embedding (s : OnePoint (ZMod p))) = s • φ - dual_eval_map p m := by
        change (s • dual_eval_map p 0 - dual_eval_map p 1) ∘ₗ (g * swap_as_eventually_basis_fixing_element p 1 m).1.symm.toLinearMap =
          s • φ - dual_eval_map p m
        rw [LinearMap.sub_comp, LinearMap.smul_comp]
        change s • twist_by_subgroup_element (g * swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 0) -
          twist_by_subgroup_element g (twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 1)) = _
        rw [h₀, swap_as_eventually_basis_fixing_element, group_element_maps_dual_basis, Equiv.swap_apply_left, preservation]
      exact this ▸ h_log_height_bound_5 s

theorem is_nonzero_vanishing_eventually.coordinate_function_in_Lp {φ : complex_structure_matrix p} (h : is_nonzero_vanishing_eventually p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra h'
  push Not at h'
  refine h.1 (Finsupp.lhom_ext fun l c => ?_)
  have : (Finsupp.single l c : finsupp_zmod_p p) = c • e p l := by simp [e]
  simp [this, h' l]

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem full_equivalence_data.filtration_additivity_on_independent {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (X : full_equivalence_data a) {d d' : finsupp_zmod_p p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' := by
  obtain ⟨φ, hφ, h_phi_eq_sum⟩ := dual_basis_exists_for_independent ![d, d'] h
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![d, d'] φ hφ h_phi_eq_sum
  obtain ⟨hg₀, -⟩ := hg 0
  obtain ⟨hg₁, -⟩ := hg 1
  simp at hg₀ hg₁
  have height_product_bound_height_invariance_and_dependence : ∀ x y, a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y := fun x y => finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ x y
  have h_sum_ne_zero : e p 0 + e p 1 ≠ 0 := fun h => by
    simpa [e_function_is_kronecker_delta] using congrArg (fun v : finsupp_zmod_p p => v 0) h
  have key := congrArg (a.to_module_map g) X.f_add_indep_swap
  rw [height_product_bound_height_invariance_and_dependence, height_product_bound_height_invariance_and_dependence, X.module_map_equiv g _ h_sum_ne_zero, X.module_map_equiv g _ (basis_ne_zero_x 1), X.module_map_equiv g _ (basis_ne_zero_x 0), map_add, hg₀,
    hg₁] at key
  exact key

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem F_additive {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (X : full_equivalence_data a) {d : finsupp_zmod_p p} {i : ℕ} (h₀ : d ≠ 0)
    (hd : dual_eval_map p i d = 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (dual_eval_map p i) := by
  rw [full_equivalence_data.filtration_additivity_on_independent X (linear_independence_with_kronecker h₀ hd)]
  exact ((X.F_H_compatibility (basis_vector_is_finite_support i) (by simp [basis_eval_at_index_probabilistic_independence_bounds])).between_add_n_identity
    (X.reflexive_bounded_linear_combination_extremality.equiv_relation_F_H_pairing (basis_vector_is_finite_support i) (by simp [basis_eval_at_index_probabilistic_independence_bounds]) h₀ (Or.inl hd))).symm

namespace convex_cone_relation

variable {𝒦 : Set (M.F × N.F)} (cone_indep_bounds : convex_cone_relation p 𝒦) {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
  [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (hN : N.lift_sum_formula = 1) {X : full_equivalence_data a} {X' : full_equivalence_data b}
  (B : hilbert_space_like_structure X) (B' : hilbert_space_like_structure X') {i : ℕ}
  (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include cone_indep_bounds hM hN hH

theorem kalouza_at_truncated_functional {d : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.is_orthogonal_to_span_generalized γ).F d, (B'.is_orthogonal_to_span_generalized γ).F d) ∈ 𝒦 ∧ ((B.is_orthogonal_to_span_generalized γ).H φ, (B'.is_orthogonal_to_span_generalized γ).H φ) ∈ 𝒦 := by
  refine convex_cone_relation.pair_height_add cone_indep_bounds hM hN B B' hφ hd hF ?_ (hH φ hφ hi) γ
  filter_upwards [hφ.2, eventually_ge_atTop i] with m h_max_ideal_prop hasFDeriv_im_of_hasDerivAt s
  refine hH _ ⟨fun h₀ => ?_, ?_⟩ fun l hl => ?_
  · have := LinearMap.congr_fun h₀ (e p m)
    simp [h_max_ideal_prop, basis_eval_at_index_probabilistic_independence_bounds] at this
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n phi_coeff_eq hmn
    simp [phi_coeff_eq, basis_eval_at_index_probabilistic_independence_bounds, hmn.ne]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, hi l hl, basis_eval_at_index_probabilistic_independence_bounds]
    simp [(hl.trans_le hasFDeriv_im_of_hasDerivAt).ne']

theorem row_update_single {d₀ : finsupp_zmod_p p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : finsupp_zmod_p p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.is_orthogonal_to_span_generalized γ).F d₀, (B'.is_orthogonal_to_span_generalized γ).F d₀) ∈ 𝒦 := by
  have hd₀ := evaluation_vanishes_beyond_support hi
  have over_field : ∀ l < i, dual_eval_map p i (e p l) = 0 := fun l hl => by simp [basis_eval_at_index_probabilistic_independence_bounds, hl.ne']
  have h_lift_preserves_pair := fun c : ZMod p =>
    kalouza_at_truncated_functional cone_indep_bounds hM hN B B' hH (d := c • d₀ + e p i) (basis_vector_is_finite_support i) over_field
      (by simp [hd₀, basis_eval_at_index_probabilistic_independence_bounds])
      (Filter.eventually_atTop.2 ⟨i + 1, fun m hm => ⟨by
        have h := hF 0 (e p m) (basis_ne_zero_x m) fun l hl => by
          simp [e] at hl; omega
        rwa [zero_smul, zero_add] at h, fun s => by
        have hne' : e p i + s • e p m ≠ 0 := fun h => by
          simpa [basis_eval_at_index_probabilistic_independence_bounds, show i ≠ m by omega] using congrArg (dual_eval_map p i) h
        have h := hF c _ hne' (support_lower_bound_from_basis_element (by omega) s)
        rwa [← add_assoc] at h⟩⟩) γ
  obtain ⟨h₁, h₂⟩ := h_lift_preserves_pair 1
  have h₀' := (h_lift_preserves_pair 0).1
  simp only [one_smul, zero_smul, zero_add] at h₁ h₀'
  rw [F_additive (B.is_orthogonal_to_span_generalized γ) h₀ hd₀, F_additive (B'.is_orthogonal_to_span_generalized γ) h₀ hd₀]
  have h3 := cone_indep_bounds.box _ (cone_indep_bounds.box _ h₁ _ h₀') _ h₂
  dsimp only at h3
  exact h3

theorem all (hF : ∀ d : finsupp_zmod_p p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.is_orthogonal_to_span_generalized γ).F d, (B'.is_orthogonal_to_span_generalized γ).F d) ∈ 𝒦) ∧
      ∀ φ, is_nonzero_vanishing_eventually p φ → (∀ l < i, φ (e p l) = 0) → ((B.is_orthogonal_to_span_generalized γ).H φ, (B'.is_orthogonal_to_span_generalized γ).H φ) ∈ 𝒦 := by
  have h_integrable_10 : ∀ {v : finsupp_zmod_p p} {l : ℕ}, i ≤ l → v l ≠ 0 → ∀ᶠ m in Filter.atTop,
      (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧ ∀ s : ZMod p,
          (X.F (v + s • e p m), X'.F (v + s • e p m)) ∈ 𝒦 :=
    fun {v l} hl boolean_component_weight => Filter.eventually_atTop.2 ⟨l + 1, fun m hm =>
      ⟨hF _ (support_not_bounded_below_degree (l := m) (by simp [e_function_is_kronecker_delta]) (by omega)),
        fun s => hF _ (support_not_bounded_below_degree (l := l)
          (by simpa [e_function_is_kronecker_delta, show m ≠ l by omega] using boolean_component_weight) hl)⟩⟩
  refine ⟨fun d h₀ => ?_, fun φ hφ h_phi => ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine row_update_single cone_indep_bounds hM hN B B' hH h₀ hsub (fun c d' hd' hsupp => hF _ ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd'
      have hdl : d l = 0 := by_contra fun h => support_not_bounded_below_degree h (hsupp l hl) hsub
      exact support_not_bounded_below_degree (l := l) (by simpa [hdl] using Finsupp.mem_support_iff.1 hl)
        (hsupp l hl)
    · obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 hsub
      have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≤ l := by simpa using hli
      have boolean_component_weight : d l ≠ 0 := Finsupp.mem_support_iff.1 hl
      exact (kalouza_at_truncated_functional cone_indep_bounds hM hN B B' hH ((basis_vector_is_finite_support l).smul (inv_ne_zero boolean_component_weight))
        (fun k hk => by simp [basis_eval_at_index_probabilistic_independence_bounds, show l ≠ k by omega]) (by simp [dual_eval_map, boolean_component_weight])
            (h_integrable_10 zero_set_degree_bound_degree_bounds_and_linear_dependence boolean_component_weight) γ).1
  · obtain ⟨l, hl⟩ := is_nonzero_vanishing_eventually.coordinate_function_in_Lp hφ
    have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≤ l := by_contra fun h => hl (h_phi l (by omega))
    exact (kalouza_at_truncated_functional cone_indep_bounds hM hN B B' hH (d := (φ (e p l))⁻¹ • e p l) hφ h_phi
      (by simp [hl]) (h_integrable_10 zero_set_degree_bound_degree_bounds_and_linear_dependence (by simpa [e_function_is_kronecker_delta] using hl)) γ).2

end convex_cone_relation

end entropy_decomposition_determinant.probabilistic_independence_bounds
