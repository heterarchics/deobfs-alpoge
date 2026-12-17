module

public import Proofs.dense_module_evaluation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
namespace dense_module_embedding
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {ι : ℕ ↪ ℕ}

theorem bounded_support_step.mono {s t : Finset ℕ} {φ : monic_homogeneous_degree_condition p} (h : bounded_support_step s φ) (hst : s ⊆ t) : bounded_support_step t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem eventually_all_ranges {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) : ∀ᶠ n in atTop, bounded_support_step (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => vanishes_outside_range_iff_dense_module_evaluation_2.2
theorem bounded_support_step.support_implies_nonzero {s : Finset ℕ} {φ : monic_homogeneous_degree_condition p} (h : bounded_support_step s φ) (h₀ : φ ≠ 0) : is_nonzero_vanishing_eventually p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem singleton_support_indicator (l : ℕ) : bounded_support_step {l} (dual_eval_map p l) := fun m hm => by
  simp [dual_eval_map, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def canonical_finite_support_map (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (φ : monic_homogeneous_degree_condition p) : W.M.F :=
  build_module_element W ι (Finset.range (sInf {n | bounded_support_step (Finset.range n) φ})) φ
theorem canonical_map_equals_given_support [W.IsDense] {s : Finset ℕ} {φ : monic_homogeneous_degree_condition p} (h : bounded_support_step s φ) : canonical_finite_support_map W ι φ = build_module_element W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact independent_of_finset (Nat.sInf_mem (s := {n | bounded_support_step (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem canonical_map_indicator [W.IsDense] (l : ℕ) : canonical_finite_support_map W ι (dual_eval_map p l) = indexed_module_construction W (identity_basis p ι {l}) := by
  rw [canonical_map_equals_given_support (singleton_support_indicator l), build_module_element, singleton_span_module_eq (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    invariant_under_mutual_refinement (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, gaussian_measure_constant_zero, midpoint_zero_left]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem e_map_compatibility (l : ℕ) : kernel_quotient_path_construction W (submodule_x p ι (e p l)) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (identity_basis p ι {l})) := by
  rw [e, eval_single_basis]
  exact invariant_under_mutual_refinement (fun _ _ h => (set_eval_eq_iff ι).1 h l (by simp)) fun _ _ h => (set_eval_eq_iff ι).2 (by simpa using h)

def multi_poly_index_map (ι : ℕ ↪ ℕ) : eventually_basis_fixing_subgroup p →* equiv_relabeling_as_monodromy_matrix :=
  (density_x p ι).comp (Subgroup.inclusion (show eventually_basis_fixing_subgroup p ≤ eventually_stabilizing_equiv (ZMod p) from fun _ h => h))
theorem hom_action_on_divisors (g : eventually_basis_fixing_subgroup p) (d : finsupp_zmod_p p) : loc_rename (multi_poly_index_map ι g) (submodule_x p ι d) = submodule_x p ι (g.1 d) :=
  renaming_hom_commutes_with_eval ι prime_at_least_two ⟨g.1, g.2⟩ d
def base_tag_true (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) : group_action_on_matroid (eventually_basis_fixing_subgroup p) W.M where
  hom := (W.act.reindex_T (multi_poly_index_map ι)).hom
  one := (W.act.reindex_T (multi_poly_index_map ι)).one
  mul := (W.act.reindex_T (multi_poly_index_map ι)).mul
  log_cubed_bound g := W.log_bound_invariant (multi_poly_index_map ι g)
theorem action_smul_eq_hom_smul (g : eventually_basis_fixing_subgroup p) (y : W.M.F) : (base_tag_true W ι).to_module_map g y = multi_poly_index_map ι g • y := rfl

theorem order_preserving_action {g : eventually_stabilizing_equiv (ZMod p)} {n : ℕ} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g n) {d : finsupp_zmod_p p} (hd : support_bounded_by_range_probabilistic_independence_bounds_2 p n d) : support_bounded_by_range_probabilistic_independence_bounds_2 p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem equivariance_canonical_map [W.IsDense] (g : eventually_basis_fixing_subgroup p) {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) :
    multi_poly_index_map ι g • canonical_finite_support_map W ι φ = canonical_finite_support_map W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((eventually_all_ranges hφ).and
    ((eventually_stabilizing_equiv.stabilized_up_to_eventually ⟨g.1, g.2⟩).and (eventually_stabilizing_equiv.stabilized_up_to_eventually ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : bounded_support_step (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := vanishes_outside_range_iff_dense_module_evaluation_2.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (vanishes_outside_range_iff_dense_module_evaluation_2.1 hn l hl)
  rw [canonical_map_equals_given_support hn, canonical_map_equals_given_support hn', group_action_hyp_product, build_module_element,
    renaming_fixes_set (g := multi_poly_index_map ι g) (I := identity_basis p ι (Finset.range n)) (renaming_hom_respects_renaming ι prime_at_least_two hg)]
  have val : ∀ ω d, loc_rename (multi_poly_index_map ι g) (eval_finsupp_at_omega ι (hyp (Finset.range n) φ)) ω d = submodule_x p ι (g.1 d) ω :=
    fun ω d => congrFun (hom_action_on_divisors g d.1) ω
  refine congrArg (· ⊞₂ _) (invariant_under_mutual_refinement (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, order_preserving_action hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, order_preserving_action hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem scalar_invariance_canonical_map {c : ZMod p} (hc : c ≠ 0) (φ : monic_homogeneous_degree_condition p) : canonical_finite_support_map W ι (c • φ) = canonical_finite_support_map W ι φ := by
  have exists_bounded : ∀ s, bounded_support_step s (c • φ) ↔ bounded_support_step s φ := fun s => by simp [bounded_support_step, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [canonical_finite_support_map, exists_bounded]
  rw [build_module_element, ker, build_module_element]

theorem nonzero_divisor_has_property {d : finsupp_zmod_p p} (hd : d ≠ 0) : uniform_random_variable (submodule_x p ι d) :=
  (indep_pi_family_iff.1 (linear_independent_over_ZMod_p_implies_evaluation ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem indep_pair_join_finite {d d' : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![d, d']) :
    uniform_random_variable (shifted_pair (submodule_x p ι d) (submodule_x p ι d')) :=
  (linear_independent_over_ZMod_p_implies_evaluation ι _ h).comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv _))
theorem linear_independent_two_basis_vectors : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem scale_invariance_dense_module_evaluation {c : ZMod p} (hc : c ≠ 0) (E : product_finite_type → ZMod p) : kernel_quotient_path_construction W (fun ω => c * E ω) = kernel_quotient_path_construction W E :=
  invariant_under_mutual_refinement (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem add_swap {d d' : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![d, d']) :
    kernel_quotient_path_construction W (submodule_x p ι (d + d')) ⊞₂ kernel_quotient_path_construction W (submodule_x p ι d') = kernel_quotient_path_construction W (submodule_x p ι d) ⊞₂ kernel_quotient_path_construction W (submodule_x p ι d') := by
  rw [eval_poly_add_gl2_transform_polynomials]
  exact le_const_map _ _ (indep_pair_join_finite h)

variable [W.IsDense]
theorem decomposition_dense_module_evaluation {φ : monic_homogeneous_degree_condition p} (hφ : bounded_support_step {0, 1} φ) {d : finsupp_zmod_p p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    canonical_finite_support_map W ι φ = kernel_quotient_path_construction W (submodule_x p ι d) ⊞₂ indexed_module_construction W (identity_basis p ι {0, 1}) := by
  rw [canonical_map_equals_given_support hφ, build_module_element, singleton_span_module_eq hd]
  rintro d' ⟨sub, ker⟩
  have half_module : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [half_module] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem sum_swap : canonical_finite_support_map W ι (dual_eval_map p 0 + dual_eval_map p 1) ⊞₂ canonical_finite_support_map W ι (dual_eval_map p 1) =
    canonical_finite_support_map W ι (dual_eval_map p 0) ⊞₂ canonical_finite_support_map W ι (dual_eval_map p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : bounded_support_step {0, 1} (dual_eval_map p 0) := (singleton_support_indicator 0).mono (by simp)
  have w₁ : bounded_support_step {0, 1} (dual_eval_map p 1) := (singleton_support_indicator 1).mono (by simp)
  have w₂ : bounded_support_step {0, 1} (dual_eval_map p 0 + dual_eval_map p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have H_dominates_image := measure_outer_measure_finset_relation (W := W) (identity_basis p ι {0, 1})
  have f_h_orthogonality_nonzero_coeff := (add2_comm _ _).trans H_dominates_image
  have par : ∀ {d : finsupp_zmod_p p}, d.support ⊆ {0, 1} → normed_smul_metric_space.sieve_parameter_conditions _ _ (kernel_quotient_path_construction W (submodule_x p ι d)) := fun hd =>
    sieve_parameter_conditions.symm ((H_dominates_image.step_decomposition_iff _).1 (support_subset_divisibility hd).step_bound_transfer)
  have LT_no_boundary_negative_pair : ∀ {d d' : finsupp_zmod_p p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (kernel_quotient_path_construction W (submodule_x p ι d) ⊞₂ indexed_module_construction W (identity_basis p ι {0, 1})) ⊞₂ (kernel_quotient_path_construction W (submodule_x p ι d') ⊞₂ indexed_module_construction W (identity_basis p ι {0, 1})) =
      kernel_quotient_path_construction W (submodule_x p ι d) ⊞₂ kernel_quotient_path_construction W (submodule_x p ι d') ⊞₂ indexed_module_construction W (identity_basis p ι {0, 1}) ⊞₂ indexed_module_construction W (identity_basis p ι {0, 1}) :=
    fun hd hd' => by
      rw [← sieve_parameter_conditions.shift_assoc f_h_orthogonality_nonzero_coeff (sieve_parameter_conditions.box f_h_orthogonality_nonzero_coeff (par hd) (zero_mem_congruence_set f_h_orthogonality_nonzero_coeff)) (par hd'), add2_comm _ (kernel_quotient_path_construction W _),
        ← sieve_parameter_conditions.shift_assoc f_h_orthogonality_nonzero_coeff (par hd') (par hd), add2_comm (kernel_quotient_path_construction W _) (kernel_quotient_path_construction W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [decomposition_dense_module_evaluation w₂ ⟨s₂, by simp [e, dual_eval_map]⟩, decomposition_dense_module_evaluation w₁ ⟨s₀, by simp [e, dual_eval_map]⟩,
    decomposition_dense_module_evaluation w₀ ⟨s₁, by simp [e, dual_eval_map]⟩, LT_no_boundary_negative_pair s₂ s₀, LT_no_boundary_negative_pair s₁ s₀, add_swap indep, ← neg_one_smul (ZMod p) (e p 1),
    eval_smul_probabilistic_independence_bounds_2, scale_invariance_dense_module_evaluation (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, dual_eval_map] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, dual_eval_map] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, dual_eval_map] using h)]
      module⟩

def good_pair_to_element (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (ι : ℕ ↪ ℕ) : full_equivalence_data (base_tag_true W ι) where
  F d := kernel_quotient_path_construction W (submodule_x p ι d)
  H := canonical_finite_support_map W ι
  module_map_equiv g d _ := by rw [action_smul_eq_hom_smul, group_action_on _ (eval_is_loc d), hom_action_on_divisors]
  module_map_eq g _ hφ := equivariance_canonical_map g hφ
  F_nnreal_smul c d hc := by rw [eval_smul_probabilistic_independence_bounds_2, scale_invariance_dense_module_evaluation hc]
  H_nnreal_smul _ φ hc := scalar_invariance_canonical_map hc φ
  mean := (loc_implies_of_map (eval_is_loc _)).step_mean
  H_dominates_image := by
    rw [e_map_compatibility, canonical_map_indicator]
    exact measure_outer_measure_finset_relation _
  inner_product_zero := (independent_gaussian_additivity (indep_pair_iff_probabilistic_independence_bounds_2.1 (indep_pair_join_finite linear_independent_two_basis_vectors)).2.2).2
  inner_product_zero_2 := by
    rw [canonical_map_indicator]
    exact inner_prod_disjoint_supports (image_disjoint ι (by simp)) (loc_implies_of_map (eval_is_loc _))
      (support_subset_divisibility Finsupp.support_single_subset) (finite_set_is_measurable _)
  orthogonality_eq := by
    rw [canonical_map_indicator, canonical_map_indicator]
    exact inner_prod_disjoint_supports (image_disjoint ι (by simp)) (constructed_element_is_normal _) (finite_set_is_measurable _) (finite_set_is_measurable _)
  f_add_d_shifts_under_independent_pair := add_swap linear_independent_two_basis_vectors
  h_entropy_sum_eq := sum_swap
end dense_module_embedding

end entropy_decomposition_determinant.probabilistic_independence_bounds
