module

public import Proofs.star_frobenius_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N' : finite_strict_complete_distance.{0} K}

variable (p) in
structure convex_cone_relation (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (evaluate_at_infty z (onepoint_embedding_zmodp_to_k p s), evaluate_at_infty z' (onepoint_embedding_zmodp_to_k p s)) ∈ 𝒦

theorem fib_commutes_with_hom (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (h : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    evaluate_at_infty (fun v => finite_strict_complete_distance.cone_maps_to_cone φ h (z v)) t = finite_strict_complete_distance.cone_maps_to_cone φ h (evaluate_at_infty z t) :=
  agg_commutes_with_hom p _ (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) t φ h

namespace convex_cone_relation
variable {𝒦 : Set (M.F × N.F)} (cone_indep_bounds : convex_cone_relation p 𝒦)
include cone_indep_bounds
theorem reindex_T (φ : M'.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (h : ∀ A : M'.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
    (ψ : N'.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (k : ∀ A : N'.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (ψ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) :
    convex_cone_relation p {x : M'.F × N'.F | (finite_strict_complete_distance.cone_maps_to_cone φ h x.1, finite_strict_complete_distance.cone_maps_to_cone ψ k x.2) ∈ 𝒦} where
  closed := cone_indep_bounds.closed.preimage ((linear_map_is_isometry φ h).continuous.prodMap (linear_map_is_isometry ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, isometry_preserves_smul_matroid_filtration_valuation] using cone_indep_bounds.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, isometry_preserves_addition_matroid_filtration_valuation] using cone_indep_bounds.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, fib_commutes_with_hom] using cone_indep_bounds.fib _ _ s hz

theorem iterative_map_stays_in_set {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (iterative_convex_combination x n, iterative_convex_combination y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [iterative_convex_combination, iterative_convex_combination, convex_combo_eq_nnnreal_smul _ _ ht, convex_combo_eq_nnnreal_smul _ _ ht]
    exact cone_indep_bounds.box (_, _) (cone_indep_bounds.smul _ (iterative_convex_combination x n, iterative_convex_combination y n) ih) (_, _) (cone_indep_bounds.smul _ (x _, y _) (h (n + 1)))

theorem convex_cone_relation_limit {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F} {v : N.F}
    (hx : Tendsto (iterative_convex_combination x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (iterative_convex_combination y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have pair_of_fin2 := cone_indep_bounds.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (cone_indep_bounds.iterative_map_stays_in_set h))
  simpa [← mul_smul] using cone_indep_bounds.smul 2 _ pair_of_fin2

variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
theorem base_tag_true (g g' : eventually_basis_fixing_subgroup p) : convex_cone_relation p {x : M.F × N.F | (a.to_module_map g x.1, b.to_module_map g' x.2) ∈ 𝒦} :=
  cone_indep_bounds.reindex_T _ (a.log_cubed_bound g Unit) _ (b.log_cubed_bound g' Unit)

variable [IsAlgClosed K] (hM : M.top_val = 1) (hN : N.top_val = 1) {X : full_equivalence_data a} {X' : full_equivalence_data b}
  (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (B' : measure_supported_on_interval_with_add_smul_inner_product_axioms X')
include hM hN
theorem sum_type_family (g : eventually_basis_fixing_subgroup p) (hF : ∀ s, (X.F (g.1 (one_point_to_finsupp s)), X'.F (g.1 (one_point_to_finsupp s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (finite_support_shift g (one_point_to_dual s)), X'.H (finite_support_shift g (one_point_to_dual s))) ∈ 𝒦) (γ s) :
    (a.to_module_map g ((B.invariant_extends_to_all_levels γ).midpoint_def s), b.to_module_map g ((B'.invariant_extends_to_all_levels γ).midpoint_def s)) ∈ 𝒦 := by
  have h := cone_indep_bounds.base_tag_true (a := a) (b := b) g g
  have midpoint_def : ∀ s, (X.midpoint_def s, X'.midpoint_def s) ∈ {x : M.F × N.F | (a.to_module_map g x.1, b.to_module_map g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, full_equivalence_data.module_map_equiv _ g _ (one_point_map_nonzero_probabilistic_independence_bounds s)] using hF s
    · simpa only [Set.mem_ofPred_eq, full_equivalence_data.module_map_eq _ g _ (bilinear_form_is_unit s)] using hH s
  exact B.pull_extend_from_level_one_symmetric hM hN B' _ h.closed h.smul h.box midpoint_def
    (fun l s => h.fib _ _ s fun v => h.smul l _ (midpoint_def v)) γ s

theorem build_frame (g : eventually_basis_fixing_subgroup p) (n : ℕ)
    (hF : ∀ m > n, ∀ s, (X.F ((g * swap_as_eventually_basis_fixing_element p 1 m).1 (one_point_to_finsupp s)), X'.F ((g * swap_as_eventually_basis_fixing_element p 1 m).1 (one_point_to_finsupp s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s, (X.H (finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 m) (one_point_to_dual s)), X'.H (finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 m) (one_point_to_dual s))) ∈ 𝒦)
    (γ) : ((B.invariant_extends_to_all_levels γ).F (g.1 (e p 0)), (B'.invariant_extends_to_all_levels γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.invariant_extends_to_all_levels γ).H (finite_support_shift g (dual_eval_map p 0)), (B'.invariant_extends_to_all_levels γ).H (finite_support_shift g (dual_eval_map p 0))) ∈ 𝒦 := by
  have h := cone_indep_bounds.base_tag_true (a := a) (b := b) g g
  have midpoint_def : ∀ s l, (a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (l + n + 1)) ((B.invariant_extends_to_all_levels γ).midpoint_def s), b.to_module_map (swap_as_eventually_basis_fixing_element p 1 (l + n + 1))
      ((B'.invariant_extends_to_all_levels γ).midpoint_def s)) ∈ {x : M.F × N.F | (a.to_module_map g x.1, b.to_module_map g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← group_action_on_matroid.action_map_mul] using
      cone_indep_bounds.sum_type_family hM hN B B' _ (hF (l + n + 1) (by omega)) (hH (l + n + 1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, full_equivalence_data.module_map_equiv _ g _ (basis_ne_zero_x 0)] using
      h.convex_cone_relation_limit (midpoint_def _) ((B.invariant_extends_to_all_levels γ).tendsto_at_boundary n).1 ((B'.invariant_extends_to_all_levels γ).tendsto_at_boundary n).1
  · simpa only [Set.mem_ofPred_eq, full_equivalence_data.module_map_eq _ g _ (dual_basis_finite_support 0)] using
      h.convex_cone_relation_limit (midpoint_def _) ((B.invariant_extends_to_all_levels γ).tendsto_at_boundary n).2 ((B'.invariant_extends_to_all_levels γ).tendsto_at_boundary n).2
end convex_cone_relation

private theorem group_element_shift_formula (g : eventually_basis_fixing_subgroup p) {m : ℕ} (hm : 0 < m) (h : g.1 (e p m) = e p m)
    (h' : finite_support_shift g (dual_eval_map p m) = dual_eval_map p m) :
    (∀ s : ZMod p, (g * swap_as_eventually_basis_fixing_element p 1 m).1 (one_point_to_finsupp s) = g.1 (e p 0) + s • e p m) ∧
    (g * swap_as_eventually_basis_fixing_element p 1 m).1 (one_point_to_finsupp OnePoint.infty) = e p m ∧
    (∀ s : ZMod p, finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 m) (one_point_to_dual s) = s • finite_support_shift g (dual_eval_map p 0) - dual_eval_map p m) ∧
    finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 m) (one_point_to_dual OnePoint.infty) = finite_support_shift g (dual_eval_map p 0) := by
  have s0 : Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v : ∀ i, (g * swap_as_eventually_basis_fixing_element p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← perm_action_on_basis_probabilistic_independence_bounds _ (swap_eventually_identity_probabilistic_independence_bounds_3 1 m)]; rfl
  have f : ∀ i, finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p i) = finite_support_shift g (dual_eval_map p (Equiv.swap 1 m i)) := fun i => by
    rw [← perm_action_on_coeff _ (swap_eventually_identity_probabilistic_independence_bounds_3 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g * swap_as_eventually_basis_fixing_element p 1 m).1 (e p 0 + s • e p 1) = _
    rw [map_add, _root_.map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g * swap_as_eventually_basis_fixing_element p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 0) - finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change finite_support_shift (g * swap_as_eventually_basis_fixing_element p 1 m) (dual_eval_map p 0) = _
    rw [f, s0]

theorem convex_cone_relation.computable_pair_computable_function_closure_5_2 {𝒦 : Set (M.F × N.F)} (cone_indep_bounds : convex_cone_relation p 𝒦) {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
    [IsAlgClosed K] (hM : M.top_val = 1) (hN : N.top_val = 1) {X : full_equivalence_data a} {X' : full_equivalence_data b}
    (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (B' : measure_supported_on_interval_with_add_smul_inner_product_axioms X') {d : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - dual_eval_map p m), X'.H (s • φ - dual_eval_map p m)) ∈ 𝒦)
    (h_mem_ideal : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.invariant_extends_to_all_levels γ).F d, (B'.invariant_extends_to_all_levels γ).F d) ∈ 𝒦 ∧ ((B.invariant_extends_to_all_levels γ).H φ, (B'.invariant_extends_to_all_levels γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ : g.1 (e p 0) = d ∧ finite_support_shift g (dual_eval_map p 0) = φ := hg 0
  have tail_span : ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((tail_span.and (eventually_basis_fixing_subgroup.gl_eventually_fixes_basis g)).and (hF.and hH))
  refine cone_indep_bounds.build_frame hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := group_element_shift_formula g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s

theorem is_nonzero_vanishing_eventually.nonzero_fibonacci_coefficient {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))

private theorem fibonacci_shift_vanishing {i : ℕ} {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hi : ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s : ZMod p, is_nonzero_vanishing_eventually p (s • φ - dual_eval_map p m) ∧ ∀ l < i, (s • φ - dual_eval_map p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm hasFDeriv_im_of_hasDerivAt s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le hasFDeriv_im_of_hasDerivAt).ne']

private theorem shift_vanishing_low_degree {i l : ℕ} (h : i ≤ l) (c : ZMod p) : ∀ k < i, (c • dual_eval_map p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']

private theorem monomial_evaluation_probabilistic_independence_bounds (l m : ℕ) : e p l m = if m = l then 1 else 0 := dual_basis_eval_probabilistic_independence_bounds m l

private theorem monomial_sum_nonzero_support {i m : ℕ} (h : i < m) (s : ZMod p) :
    e p i + s • e p m ≠ 0 ∧ ∀ l ∈ (e p i + s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [monomial_evaluation_probabilistic_independence_bounds, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [monomial_evaluation_probabilistic_independence_bounds, hlt.ne, (hlt.trans h).ne] at hl

private theorem monomial_support_bound {i m : ℕ} (h : i ≤ m) : ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have : l = m := by simpa [monomial_evaluation_probabilistic_independence_bounds] using hl
  omega

private theorem linear_independent_poly_unit_pair {i : ℕ} {d : finsupp_zmod_p p} (h₀ : d ≠ 0) (hi : d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd : d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by simpa [monomial_evaluation_probabilistic_independence_bounds, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem full_equivalence_data.filter_additivity_over_independent_pair {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (X : full_equivalence_data a) {d d' : finsupp_zmod_p p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' :=
  (X.f_sum_span_invariant h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem filter_decomposition_with_unit_shift {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (X : full_equivalence_data a) {i : ℕ} {d : finsupp_zmod_p p} (h₀ : d ≠ 0)
    (hi : d.support ⊆ Finset.range i) : X.F d = X.F (d + e p i) ⊞₂ X.f i ⊞₂ X.h i := by
  have hd : dual_eval_map p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have kernel_nonzero : dual_eval_map p i (e p i) ≠ 0 := by simp
  have H_dominates_image := X.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support i) kernel_nonzero
  rw [X.filter_additivity_over_independent_pair (linear_independent_poly_unit_pair h₀ hi)]
  exact (sieve_parameter_conditions.relation_descend H_dominates_image ((H_dominates_image.step_decomposition_iff _).1 (X.equiv_relation_reflexive.equiv_f_v_orthogonality (dual_basis_finite_support i) kernel_nonzero h₀ (.inl hd)))).symm

namespace convex_cone_relation
variable {𝒦 : Set (M.F × N.F)} (cone_indep_bounds : convex_cone_relation p 𝒦) {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
  [IsAlgClosed K] (hM : M.top_val = 1) (hN : N.top_val = 1) {X : full_equivalence_data a} {X' : full_equivalence_data b}
  (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (B' : measure_supported_on_interval_with_add_smul_inner_product_axioms X') {i : ℕ}
  (hH : ∀ φ, is_nonzero_vanishing_eventually p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include cone_indep_bounds hM hN hH

theorem transfer_membership_under_linear_functional {d : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (hi : ∀ l < i, φ (e p l) = 0) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.invariant_extends_to_all_levels γ).F d, (B'.invariant_extends_to_all_levels γ).F d) ∈ 𝒦 ∧ ((B.invariant_extends_to_all_levels γ).H φ, (B'.invariant_extends_to_all_levels γ).H φ) ∈ 𝒦 :=
  cone_indep_bounds.computable_pair_computable_function_closure_5_2 hM hN B B' hφ hd hF ((fibonacci_shift_vanishing hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ

theorem span_single {d₀ : finsupp_zmod_p p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : finsupp_zmod_p p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.invariant_extends_to_all_levels γ).F d₀, (B'.invariant_extends_to_all_levels γ).F d₀) ∈ 𝒦 := by
  have hd : dual_eval_map p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main : ∀ c : ZMod p, ((B.invariant_extends_to_all_levels γ).F (c • d₀ + e p i), (B'.invariant_extends_to_all_levels γ).F (c • d₀ + e p i)) ∈ 𝒦 ∧
      ((B.invariant_extends_to_all_levels γ).h i, (B'.invariant_extends_to_all_levels γ).h i) ∈ 𝒦 := fun c => by
    refine cone_indep_bounds.transfer_membership_under_linear_functional hM hN B B' hH (dual_basis_finite_support i) (by simpa using shift_vanishing_low_degree (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (basis_ne_zero_x m) (monomial_support_bound hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (monomial_sum_nonzero_support hm s).1 (monomial_sum_nonzero_support hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [_root_.zero_smul, zero_add, one_smul] at m₀ m₁
  rw [filter_decomposition_with_unit_shift (B.invariant_extends_to_all_levels γ) h₀ hi, filter_decomposition_with_unit_shift (B'.invariant_extends_to_all_levels γ) h₀ hi]
  exact cone_indep_bounds.box (_, _) (cone_indep_bounds.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2

theorem all (hF : ∀ d : finsupp_zmod_p p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.invariant_extends_to_all_levels γ).F d, (B'.invariant_extends_to_all_levels γ).F d) ∈ 𝒦) ∧
      ∀ φ, is_nonzero_vanishing_eventually p φ → (∀ l < i, φ (e p l) = 0) → ((B.invariant_extends_to_all_levels γ).H φ, (B'.invariant_extends_to_all_levels γ).H φ) ∈ 𝒦 := by
  have out : ∀ (d : finsupp_zmod_p p) (l : ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have tail_span : ∀ (d : finsupp_zmod_p p) (l : ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [monomial_evaluation_probabilistic_independence_bounds]), fun s => out _ l hl (by simpa [monomial_evaluation_probabilistic_independence_bounds, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi : d.support ⊆ Finset.range i
    · refine cone_indep_bounds.span_single hM hN B B' hH hd hi (fun c v boolean_component_weight hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 boolean_component_weight
      have hdl : d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, zero_set_degree_bound_degree_bounds_and_linear_dependence⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≤ l := by simpa using zero_set_degree_bound_degree_bounds_and_linear_dependence
      exact (cone_indep_bounds.transfer_membership_under_linear_functional hM hN B B' hH ((dual_basis_finite_support l).smul (inv_ne_zero hl)) (shift_vanishing_low_degree zero_set_degree_bound_degree_bounds_and_linear_dependence _)
        (inv_mul_cancel₀ hl) (tail_span d l zero_set_degree_bound_degree_bounds_and_linear_dependence hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.nonzero_fibonacci_coefficient
    have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (cone_indep_bounds.transfer_membership_under_linear_functional hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (tail_span _ l zero_set_degree_bound_degree_bounds_and_linear_dependence (by simp [monomial_evaluation_probabilistic_independence_bounds, hl])) γ).2
end convex_cone_relation

end entropy_decomposition_determinant.probabilistic_independence_bounds
