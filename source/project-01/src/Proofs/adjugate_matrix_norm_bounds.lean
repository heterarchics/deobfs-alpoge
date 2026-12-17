module

public import Proofs.zmod_p_pow_embeddings
import Proofs.character_orthogonality_galois
import Proofs.fiber_function_shift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space index_pairing_independence
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem independent_family_from_embedding_probabilistic_independence_bounds_2 (g : transfer_structure_congruence p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    proper_analytic_action_data fun ω α => lift_to_zmod_p_pow (adjugate_matrix_from_b g (i α)) ω := lifted_eval_independent_family even_embedding g i
theorem truncation_is_of (g : transfer_structure_congruence p j) (l : ℕ) : (mk_pair_via_embedding even_embedding g l).Is (lift_to_zmod_p_pow (adjugate_matrix_from_b g l)) := lifted_eval_is_characteristic even_embedding g l
theorem nonzero_a_gives_independent {a : localization_at_prime_derivation_existence_localization p j} (h : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : proper_analytic_action_data (lift_to_zmod_p_pow a) :=
  (indep_pi_family_iff.1 (linear_independent_implies_vandermonde_nonvanishing even_embedding (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_basis_data D η l j G)
include h hG
theorem span_equality_implies_G_equality (g g' : transfer_structure_congruence p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (adjugate_matrix_from_b g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (adjugate_matrix_from_b g' '' s')) :
    mf_from_group_finset G g s = mf_from_group_finset G g' s' := V_span_invariance (up_successor_bound h hG) e
theorem eventually_G_d_matches (g : transfer_structure_congruence p j) : ∀ᶠ d in atTop, (chosen_scalar_action_map W j).to_module_map g (mf_truncation G d) = mf_truncation G d ∧ mf_truncation G d = mf_from_group_finset G g (Finset.range d) :=
  (eventually_stabilizing_equiv.stabilized_up_to_eventually g).mono fun d hd => have range := V_unit_generator_range (ι := even_embedding) (up_successor_bound h hG) hd
    ⟨(module_action_eq_smul g _).trans ((V_equivariance_under_group_action (up_successor_bound h hG).Z_equiv.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem norm_of_formula {d : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    inner_product_def (mf_truncation G d) (V_sum W even_embedding g β) = (β.sum fun _ b => b) * (j * eval_option_pl_u η) :=
  (congrArg (inner_product_def · _) (V_unit_generator_range (up_successor_bound h hG) hg)).trans (V_finsupp_evaluation (up_successor_bound h hG) hβ)
theorem eventually_norm_of (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, inner_product_def (mf_truncation G d) (V_sum W even_embedding g β) = (β.sum fun _ b => b) * (j * eval_option_pl_u η) :=
  (eventually_support_and_condition g β).mono fun _ hd => norm_of_formula h hG hd.1 hd.2
theorem norm_maximality_of {d : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : approximation_condition_probabilistic_independence_bounds d g β u) : inner_product_def (mf_truncation G d) u ≤ inner_product_def (mf_truncation G d) (V_sum W even_embedding g β) :=
  (valuation_upper_bound_character_orthogonality_independence (up_successor_bound h hG) hg hβ hu).trans_eq (norm_of_formula h hG hg hβ).symm
private theorem norm_additive_over_finsupp_sum {d : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    inner_product_def (mf_truncation G d) (V_sum W even_embedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, inner_product_def (mf_truncation G d) (V_sum W even_embedding g (β v)) := by
  have eval_with_bound : mf_truncation G d ∈ common_fixed_set W even_embedding g :=
    Set.mem_of_eq_of_mem (V_unit_generator_range (up_successor_bound h hG) hg) (V_in_family (up_successor_bound h hG).Z_equiv.eqv)
  rw [(transformed_finsupp_relation even_embedding g C β).up_n_eq_low_iff _ eval_with_bound]
  exact Finset.sum_congr rfl fun v _ => ((general_finsupp_image_decomposition even_embedding g (β v)).up_n_eq_low_iff _ eval_with_bound).symm
theorem additive_compatibility {d : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : approximation_condition_probabilistic_independence_bounds d g β u) (hu' : approximation_condition_probabilistic_independence_bounds d g β' u')
    (e : inner_product_def (mf_truncation G d) u = inner_product_def (mf_truncation G d) (V_sum W even_embedding g β)) (e' : inner_product_def (mf_truncation G d) u' = inner_product_def (mf_truncation G d) (V_sum W even_embedding g β')) :
    approximation_condition_probabilistic_independence_bounds d g (β + β') (u ⊞₂ u') ∧ inner_product_def (mf_truncation G d) (u ⊞₂ u') = inner_product_def (mf_truncation G d) (V_sum W even_embedding g (β + β')) ∧
      inner_product_def (mf_truncation G d) (u ⊞₂ u') = inner_product_def (mf_truncation G d) u + inner_product_def (mf_truncation G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := norm_maximality_of h hG hg supp (index_pairing_independence.additive_compatibility hu hu')
  have lower := inner_add_le_right (mf_truncation G d) u u'
  have add : inner_product_def (mf_truncation G d) (V_sum W even_embedding g (β + β')) = inner_product_def (mf_truncation G d) u + inner_product_def (mf_truncation G d) u' := by
    rw [e, e', norm_of_formula h hG hg supp, norm_of_formula h hG hg hβ, norm_of_formula h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨index_pairing_independence.additive_compatibility hu hu', by linarith, by linarith⟩
theorem is_probabilistic_independence_bounds_2 (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) : eventually_approximation_probabilistic_independence_bounds G g β (V_sum W even_embedding g β) :=
  (eventually_support_and_condition g β).mono fun _ hd => ⟨finsupp_support_bound hd.1 hd.2, rfl⟩
theorem base_case_box_relation_zero (g : transfer_structure_congruence p j) {y : W.M.F} (hy : independent_of_all p j y) : eventually_approximation_probabilistic_independence_bounds G g 0 y :=
  (eventually_stabilizing_equiv.stabilized_up_to_eventually g).mono fun d hd => ⟨zero_satisfies_relation_character_orthogonality_independence hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := up_successor_bound h hG
    rw [map_zero_is_zero_character_orthogonality_independence, inner_zero_left_normed_cone_structure_2]
    exact inner_prod_disjoint_supports (disjoint_supports_for_distinct_embeddings (fun l => off _) d).symm (V_has_property nice.Z_equiv)
      ((V_unit_generator_range nice hd).symm ▸ V_satisfies_divisibility_condition nice.Z_equiv.eqv hd) on⟩
theorem single_index_box_relation (g : transfer_structure_congruence p j) (i : ℕ) {x : reduction_structure_residue_map_module_structure W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • algebraic_zeros_property W E)
    (hip : ∀ L, proper_analytic_action_data L → inner_product_def (x L) (G.up (j + 1) L) = ϱ * (j * eval_option_pl_u η)) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i ϱ) (x (lift_to_zmod_p_pow (adjugate_matrix_from_b g i))) := by
  filter_upwards [eventually_support_and_condition g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨single_finsupp_bound hd.1 hi hx hle, ?_⟩
  have nice := up_successor_bound h hG
  rw [norm_of_formula h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (single_lifted_eval_independent even_embedding g i), dist_symm_normed_cone_structure (x _),
    ← V_coefficient_extraction nice.Z_equiv (Finset.mem_range.2 hi) (hx.holds_operator_norm_indicator_properties (single_lifted_eval_independent even_embedding g i)), ← V_unit_generator_range nice hd.1]
  rfl
theorem eventually_approximation_probabilistic_independence_bounds.box {g : transfer_structure_congruence p j} {β β'} {u u' : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) (hu' : eventually_approximation_probabilistic_independence_bounds G g β' u') :
    eventually_approximation_probabilistic_independence_bounds G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_support_and_condition g β, eventually_support_and_condition g β'] with d a a' b b'
  exact (additive_compatibility h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem eventually_approximation_probabilistic_independence_bounds.smul {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) (c : ℝ≥0) : eventually_approximation_probabilistic_independence_bounds G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨scalar_compatibility_character_orthogonality_independence hd.1 c, by rw [map_nonneg_scalar_mul, bregman_smul_right, bregman_smul_right, hd.2]⟩
theorem eventually_approximation_probabilistic_independence_bounds.step_mem_chain {g : transfer_structure_congruence p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, eventually_approximation_probabilistic_independence_bounds G g β (u i)) (N : ℕ) : eventually_approximation_probabilistic_independence_bounds G g β (d_minus u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, eventually_support_and_condition g β] with d a b
  have prec := finite_sum_preserves_relation_character_orthogonality_independence (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (norm_maximality_of h hG b.1 b.2 prec) ?_⟩
  have lower := (barycenter_inequalities u N).1 (mf_truncation G d)
  rw [Finset.sum_congr rfl fun i hi => (dist_symm_normed_cone_structure _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (dist_symm_normed_cone_structure _ _)
theorem eventually_approximation_probabilistic_independence_bounds.ef {g : transfer_structure_congruence p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (∑ v ∈ C, β v) (map_fiber_function p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, eventually_support_and_condition g (∑ v ∈ C, β v)] with d a b
  have prec := finsupp_sum_relation (fun v ratio_le_sum_cross => (a v ratio_le_sum_cross).1) s
  refine ⟨prec, le_antisymm (norm_maximality_of h hG b.1 b.2 prec) ?_⟩
  rw [norm_additive_over_finsupp_sum h hG b.1, ← Finset.sum_congr rfl fun v ratio_le_sum_cross => (a v ratio_le_sum_cross).2]
  exact sum_le_total _
theorem eventually_approximation_probabilistic_independence_bounds.move {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) (g' : transfer_structure_congruence p j) :
    eventually_approximation_probabilistic_independence_bounds G (g' * g) β (sq_2 _ even_embedding g' • u) := by
  filter_upwards [hu, eventually_support_and_condition g β, eventually_stabilizing_equiv.stabilized_up_to_eventually g', eventually_G_d_matches h hG g'] with d a b hg' fix
  refine ⟨multiplicative_compatibility b.1 b.2 hg' a.1, ?_⟩
  rw [← equivariant_action_compatibility, ← fix.1, module_action_eq_smul, smul_invariant_pairing, smul_invariant_pairing, a.2]
theorem eventually_approximation_probabilistic_independence_bounds.congr {g g' : transfer_structure_congruence p j} {β β'} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) (e : V_sum W even_embedding g β = V_sum W even_embedding g' β') :
    eventually_approximation_probabilistic_independence_bounds G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((eventually_support_and_condition g β).and (eventually_support_and_condition g' β')).exists
  obtain ⟨τ, flip⟩ := uniform_scalar_equivalence W j d
  have e' : V_sum W odd_embedding g β = V_sum W odd_embedding g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [eventually_approximation_probabilistic_independence_bounds, approximation_condition_probabilistic_independence_bounds, e, e'] using hu
theorem span_equal_implies_map_equal (g g' : transfer_structure_congruence p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (adjugate_matrix_from_b g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (adjugate_matrix_from_b g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : V_sum W even_embedding g β = V_sum W even_embedding g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', map_nonneg_scalar_mul, map_nonneg_scalar_mul, sum_single_eq_product_integral, sum_single_eq_product_integral]
  refine congrArg _ (invariant_under_mutual_refinement (fun _ _ equiv_centers => funext fun i => character_orthogonality_on_span ?_ _ _ equiv_centers)
    fun _ _ equiv_centers => funext fun i => character_orthogonality_on_span ?_ _ _ equiv_centers)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem range_is_closed_set (g : transfer_structure_congruence p j) : cone_structure_probabilistic_independence_bounds (closure_approximable_set G g) ∧ IsClosed (closure_approximable_set G g) :=
  ⟨cone_structure_probabilistic_independence_bounds.convex_closure ⟨⟨0, map_zero_is_zero_character_orthogonality_independence (W := W) ▸ is_probabilistic_independence_bounds_2 h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : ultraproduct_structure_probabilistic_independence_bounds (chosen_scalar_action_map W j) (mf_truncation G))
theorem map_preserves_dist_and_structure {g : transfer_structure_congruence p j} {u u' : W.M.F} (hu : u ∈ closure_approximable_set G g) (hu' : u' ∈ closure_approximable_set G g) :
    dist (T.subring_of_pairs.to_module_map u) (T.subring_of_pairs.to_module_map u') = dist u u' ∧ T.subring_of_pairs.to_module_map (u ⊞₂ u') = T.subring_of_pairs.to_module_map u ⊞₂ T.subring_of_pairs.to_module_map u' ∧
      inner_product_def (T.subring_of_pairs.to_module_map u) (T.subring_of_pairs.to_module_map u') = inner_product_def u u' := by
  have norm : ∀ x, hermitian_norm (T.subring_of_pairs.to_module_map x) = hermitian_norm x := fun x => (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ x x).2
  have realized_L_lipschitz : LipschitzWith 1 T.subring_of_pairs.to_module_map := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : inner_product_def x y ≤ inner_product_def (T.subring_of_pairs.to_module_map x) (T.subring_of_pairs.to_module_map y) := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ x y).1
      rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, norm, norm]
      linarith)
  have cont := realized_L_lipschitz.continuous
  have iso : dist (T.subring_of_pairs.to_module_map u) (T.subring_of_pairs.to_module_map u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.subring_of_pairs.to_module_map q.1) (T.subring_of_pairs.to_module_map q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.additive_norm_implies_isometry ?_).1
    filter_upwards [hx, hx', eventually_support_and_condition g β, eventually_support_and_condition g β'] with d a a' b b'
    exact (additive_compatibility h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, isometry_preserves_midpoint realized_L_lipschitz T.limit_map_preserves_smul iso, by rw [inner_product_def, inner_product_def, norm, norm, iso]⟩
theorem map_commutes_with_partial_sum_probabilistic_independence_bounds {g : transfer_structure_congruence p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ closure_approximable_set G g) (N : ℕ) :
    T.subring_of_pairs.to_module_map (d_minus u N) = d_minus (fun i => T.subring_of_pairs.to_module_map (u i)) N :=
  isometry_commutes_with_iterated_op ((range_is_closed_set h hG g).1.cone_is_star_convex isClosed_closure) (fun _ hx _ hy => (map_preserves_dist_and_structure h hG T hx hy).1) hu N
theorem lift_finset_card_scaling {g : transfer_structure_congruence p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) (s) :
    T.subring_of_pairs.to_module_map (map_fiber_function p C z s) = map_fiber_function p C (fun v => T.subring_of_pairs.to_module_map (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [eventually_approximation_probabilistic_independence_bounds.ef h hG C hz s, (eventually_all_finset C).2 hz, eventually_stabilizing_equiv.stabilized_up_to_eventually g] with d a b hg
  rw [a.2, norm_additive_over_finsupp_sum h hG hg, Finset.sum_congr rfl fun v ratio_le_sum_cross => (b v ratio_le_sum_cross).2]

end entropy_decomposition_determinant.probabilistic_independence_bounds
