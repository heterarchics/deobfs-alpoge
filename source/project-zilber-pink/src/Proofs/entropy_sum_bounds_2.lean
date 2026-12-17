module
public import Proofs.field_element_sum_def
public import Proofs.field_isometry_surjection
public import Proofs.galois_ideal_short_vector
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution
public import Proofs.weighted_entropy_sections
public import Proofs.kernel_equivariance_local
public import Proofs.convex_sum_rearrangement
public import Proofs.step_membership_equiv
public import Proofs.coordinate_convexity_inequality
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.entropy_dependence_restriction
public import Proofs.renaming_dependent_functions
public import Proofs.coordinate_dependence_reindex
public import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} (Z : ∀ k, saturation_set → Γ k) (s : κ → ℝ≥0)

theorem zero_is_in : convex_cone_with_addition {y : h.W.M.F | y.step_mean = 0} where
  zero := step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  smul c x hx := by
    show (c • x).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, show x.step_mean = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, show x.step_mean = 0 from hx, show y.step_mean = 0 from hy, add_zero]

theorem zero_coboundary_is_identity {y : h.W.M.F} (hy : y.step_mean = 0) : y.is_rat_of = y := by
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [hy, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]

theorem of_local_is_zero (hL : ∀ k, Loc (Z k)) : (convex_combination_probabilistic_independence_bounds_3 h.W Z s).step_mean = 0 :=
  (zero_is_in h).span_of_finset_pairwise fun k _ => (zero_is_in h).smul _ _ (h.W.F_d_vanishes (kernel_quotient_valid (hL k))).1

theorem product_decomposition_entropy_energy_bounds (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) {Θ : κ → Type} {A : ∀ k, saturation_set → Θ k} (h_witness_60 : ∀ k, Loc (A k))
    (h_free_eval : ∀ k, measurable_wrt (A k) (Z k)) :
    gamma_condition h.W (fun o k => A k o) = span_of_finset_pairwise Finset.univ fun k => gamma_condition h.W (A k) := by
  obtain ⟨g, I, hd, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.exists_disjoint_pair
  apply MulAction.injective g
  beta_reduce
  rw [smul_finite_sum, W_equivariance g (locality_of_product_family h_witness_60)]
  have h1 : (fun k => g • gamma_condition h.W (A k)) = fun k => gamma_condition h.W (loc_action g (A k)) :=
    funext fun k => W_equivariance g (h_witness_60 k)
  rw [h1]
  exact integral_over_finset_factorization h.W (Z := fun k => loc_action g (A k))
    (fun k => fun _ _ hxy => h_free_eval k _ _ (not_indep_x k hxy)) hd

theorem entropy_sum_upper_bound (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, saturation_set → Θ k} (hA : ∀ k, proper_analytic_action_data (A k)) (h_free_eval : ∀ k, measurable_wrt (A k) (Z k)) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤ fin_sum_inclusion (gamma_condition h.W (fun o k => A k o)) (convex_combination_probabilistic_independence_bounds_3 h.W Z s) := by
  have h_witness_60 : ∀ k, Loc (A k) := fun k => (hL k).pair_relation_base (h_free_eval k)
  rw [product_decomposition_entropy_energy_bounds h Z one_point_weighted_sum_probabilistic_independence_bounds h_witness_60 h_free_eval, show convex_combination_probabilistic_independence_bounds_3 h.W Z s = span_of_finset_pairwise Finset.univ (fun k => s k • gamma_condition h.W (Z k)) from rfl]
  haveI : h.W.IsDense := h.toExt.is_dense_field_ext
  have key := (full_fold_box_metric_identities (W := h.W) one_point_weighted_sum_probabilistic_independence_bounds (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.loc_implies_indep_trivial (locality_of_product_family hL))
    (𝒦 := fun k => {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (Z k) y}) (fun k => zero_in_measurable_set (h := h) (Z k))
    (fun k y hy => hy) (x := fun k => gamma_condition h.W (A k)) (x' := fun k => s k • gamma_condition h.W (Z k))
    (fun k => ⟨loc_implies_of_construction (h_witness_60 k), (W_Z_satisfies_predicate (h_witness_60 k)).mono (h_free_eval k)⟩)
    (fun k => scaled_tower_in_set (h := h) (hL k) (fun _ _ e => e) (s k))
    ((fixed_set_of_cocycle_nonempty_closed _).1.zero) ((fixed_set_of_cocycle_nonempty_closed _).1.zero)).2.2.1
  simp only [op_zero_right, zero_cone_shift_subtraction_properties, add_zero] at key
  rw [key]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric, inner_W_eq_H (hL k) (h_free_eval k), (hA k).H]

theorem entropy_sum_upper_bound_pointwise (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, saturation_set → Θ k} (hA : ∀ k, proper_analytic_action_data (A k)) (h_free_eval : ∀ k, measurable_wrt (A k) (Z k)) (p : transcendental_witness L) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤
      (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (gamma_condition h.W (fun o k => A k o)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 h.W Z s)) := by
  have h_witness_60 : ∀ k, Loc (A k) := fun k => (hL k).pair_relation_base (h_free_eval k)
  have h1 := equivariant_group_action_distance.distance_bound_by_bilinear_form h p (gamma_condition h.W (fun o k => A k o)) (convex_combination_probabilistic_independence_bounds_3 h.W Z s)
  have hm : (gamma_condition h.W (fun o k => A k o)).step_mean = 0 := (h.W.F_d_vanishes (kernel_quotient_valid (locality_of_product_family h_witness_60))).1
  rw [zero_coboundary_is_identity h hm, zero_coboundary_is_identity h (of_local_is_zero h Z s hL)] at h1
  exact (entropy_sum_upper_bound h Z s one_point_weighted_sum_probabilistic_independence_bounds hL hA h_free_eval).trans h1

theorem entropy_sum_is_bounded (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ k, Loc (Z k)) : is_nonpositive_on_special_set (convex_combination_probabilistic_independence_bounds_3 h.W Z s) :=
  ((zero_in_measurable_set (h := h) (fun o k => Z k o)).span_of_finset_pairwise fun k _ =>
    scaled_tower_in_set (h := h) (locality_of_product_family hL) (fun _ _ e => congrFun e k) (s k)).1

theorem entropy_sum_is_measurable (hL : ∀ k, Loc (Z k)) : stabilizer_of_coloring (fun o k => Z k o) (convex_combination_probabilistic_independence_bounds_3 h.W Z s) :=
  (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun k _ => (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate (hL k)).mono fun _ _ e => congrFun e k)

theorem disjoint_support_decomposition {ι : Type} [DecidableEq ι] (I : ι → Finset pair_index_type_entropy_decomposition_determinant)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (t : ι → ℝ≥0) (y : ι → path_x pair_index_type_entropy_decomposition_determinant)
    (hy : ∀ a, (y a).is_valid_path (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => t a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨path_x.integrable_zero_2, path_x.monotone_on_empty, h.W.B_F_zero_is_zero⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun e => ha (e ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : path_x pair_index_type_entropy_decomposition_determinant, xa.is_valid_path (I a) ∧ h.W.F xa = t a • h.W.F (y a) := by
      by_cases h0 : t a = 0
      · exact ⟨path_x.integrable_zero_2, path_x.monotone_on_empty, by rw [h0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]; exact h.W.B_F_zero_is_zero⟩
      · exact ⟨(y a).scaling (t a), (hy a).scaling (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (t a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem tower_eval_bound (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ k, Loc (Z k)) : field_surj_onto h (convex_combination_probabilistic_independence_bounds_3 h.W Z s) := by
  classical
  obtain ⟨g, I, hd, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.exists_disjoint_pair
  have hy : ∀ k, (path_x.F (Setoid.ker (loc_action g (Z k)))).is_valid_path (I k) :=
    fun k => path_x.map_F_preserves_support (depends_on_iff_ker_partition.mp (not_indep_x k))
  obtain ⟨x, hx, hF⟩ := disjoint_support_decomposition h I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • convex_combination_probabilistic_independence_bounds_3 h.W Z s = span_of_finset_pairwise Finset.univ fun k => s k • h.W.F (path_x.F (Setoid.ker (loc_action g (Z k)))) := by
    unfold convex_combination_probabilistic_independence_bounds_3
    rw [smul_finite_sum]
    congr 1
    funext k
    rw [smul_comm g (s k), W_equivariance g (hL k)]
    rfl
  have hP : x.exact_normal_structure := ⟨_, hx⟩
  have hx' : h.W.F x = g • convex_combination_probabilistic_independence_bounds_3 h.W Z s := by
    rw [hg, hF]
    rfl
  have hr : is_renaming_perm (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.action_commutes_with_embedding_admissible_group_action (g⁻¹) hP, ← h.W.smul_eq_smul_def, hx', inv_smul_smul]

theorem scaled_function_integral_identity (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ k, Loc (Z k)) :
    p_adic_norm_formula (convex_combination_probabilistic_independence_bounds_3 h.W Z s) ^ 2 = ∑ k, (s k : ℝ) ^ 2 * H (Z k) := by
  rw [← norm_sq_eq_sq_norm, lift_pairing_formula_lift_interpolation_and_zmod_reduction h.W ⟨2, two_ne_zero, by norm_num⟩ one_point_weighted_sum_probabilistic_independence_bounds hL s s]
  exact Finset.sum_congr rfl fun k _ => by ring

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
