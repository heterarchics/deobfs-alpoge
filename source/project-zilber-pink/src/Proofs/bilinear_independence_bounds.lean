module

public import Proofs.zmod_p_pow_embeddings

import Proofs.langlands_special_elements

import Proofs.sum_shift_nilpotent_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (ultrapower_structure weighted_average_properties reduce_mod_p_probabilistic_independence_bounds_3 exists_extension_mod_p_pow)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.ultrapower_structure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.ultrapower_structure (additive_inner_product_preserves_metric_and_group)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.ultrapower_structure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition (convex_closure)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space index_pairing_independence

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem independent_family_from_embedding_probabilistic_independence_bounds_3 (g : transfer_structure_congruence p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    proper_analytic_action_data fun ω α => lift_to_zmod_p_pow (apply_group_element_at_index g (i α)) ω :=
  independent_proj_composed_embedding even_embedding g i

theorem is_property_of_construction (g : transfer_structure_congruence p j) (l : ℕ) : (mk_pair_via_embedding even_embedding g l).Is (lift_to_zmod_p_pow (apply_group_element_at_index g l)) :=
  sigma_is_projection even_embedding g l

theorem nonzero_implies_independent {a : localization_at_prime_derivation_existence_localization p j} (h : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) : proper_analytic_action_data (lift_to_zmod_p_pow a) := by
  obtain ⟨g, hg⟩ := exists_extension_mod_p_pow (m := 1) (fun _ => a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩
  rw [← (hg 0 : apply_group_element_at_index g 0 = a)]
  exact independent_single_proj even_embedding g 0

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)

include h hG

private theorem bilinear_form_evaluation_probabilistic_independence_bounds {g : transfer_structure_congruence p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) (hβ : β.support ⊆ Finset.range d) :
    fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β) = (β.sum fun _ b => b) * (j * log_ratio_expr η) := by
  have hN := up_preserves_measure_bound h hG
  show fin_sum_inclusion (V even_embedding (divisibility_structure.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [v_set_trivial_generator_equals_general hN hg]
  exact pairing_finsupp_sum_eq_mul hN hβ

private theorem bilinear_form_evaluation_dup {d : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β) = (β.sum fun _ b => b) * (j * log_ratio_expr η) :=
  bilinear_form_evaluation_probabilistic_independence_bounds h hG hg hβ

private theorem bilinear_form_additive_probabilistic_independence_bounds {d : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g (β v)) := by
  have hn := up_preserves_measure_bound h hG
  have hk : mf_truncation G d ∈ common_eigenspace_of_embedding W even_embedding g := Set.mem_of_eq_of_mem (v_set_trivial_generator_equals_general hn hg) (v_set_belongs_to_collection hn.Z_is_equivalence.eqv)
  refine ((embedding_sum_coefficient_identity even_embedding g C β).invariant_2 _ hk).trans (Finset.sum_congr rfl ?_)
  intro v _
  exact ((additive_on_finsupp even_embedding g (β v)).invariant_2 _ hk).symm

theorem span_equality_implies_invariant_equality (g g' : transfer_structure_congruence p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g' '' s')) :
    lift_to_module_element G g s = lift_to_module_element G g' s' :=
  v_set_depends_only_on_span (ι := even_embedding) (up_preserves_measure_bound h hG) e

theorem eventually_coincides_with_range_span (g : transfer_structure_congruence p j) : ∀ᶠ d in atTop, (chosen_scalar_action_map W j).to_module_map g (mf_truncation G d) = mf_truncation G d ∧ mf_truncation G d = lift_to_module_element G g (Finset.range d) := by
  have hN := up_preserves_measure_bound h hG
  filter_upwards [eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g] with d hd
  have hr := v_set_trivial_generator_equals_general (ι := even_embedding) hN hd
  refine ⟨?_, hr⟩
  rw [scalar_action_homomorphism_evaluation]
  show t_pow_r_eq _ even_embedding g • V even_embedding (divisibility_structure.up (j + 1) G) 1 (Finset.range d) = V even_embedding (divisibility_structure.up (j + 1) G) 1 (Finset.range d)
  rw [V_group_action_property hN.Z_is_equivalence.eqv, mul_one, hr]

theorem eventually_energy_of_canonical_lift (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β) = (β.sum fun _ b => b) * (j * log_ratio_expr η) := by
  filter_upwards [eventual_coprime_and_support_condition g β] with d hd
  exact bilinear_form_evaluation_probabilistic_independence_bounds h hG hd.1 hd.2

theorem canonical_lift_maximizes_energy {d : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : invariant_module_element d g β u) : fin_sum_inclusion (mf_truncation G d) u ≤ fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β) := by
  rw [bilinear_form_evaluation_probabilistic_independence_bounds h hG hg hβ]
  exact norm_bound_by_beta_sum (up_preserves_measure_bound h hG) hg hβ hu

theorem additivity_of_energy_optimal_lifts {d : ℕ} {g : transfer_structure_congruence p j} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : invariant_module_element d g β u) (hu' : invariant_module_element d g β' u')
    (e : fin_sum_inclusion (mf_truncation G d) u = fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β)) (e' : fin_sum_inclusion (mf_truncation G d) u' = fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β')) :
    invariant_module_element d g (β + β') (u ⊞₂ u') ∧ fin_sum_inclusion (mf_truncation G d) (u ⊞₂ u') = fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g (β + β')) ∧
      fin_sum_inclusion (mf_truncation G d) (u ⊞₂ u') = fin_sum_inclusion (mf_truncation G d) u + fin_sum_inclusion (mf_truncation G d) u' := by
  have hs : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have P := index_pairing_independence.additivity_of_energy_optimal_lifts hu hu'
  have up := canonical_lift_maximizes_energy h hG hg hs P
  have low : fin_sum_inclusion (mf_truncation G d) u + fin_sum_inclusion (mf_truncation G d) u' ≤ fin_sum_inclusion (mf_truncation G d) (u ⊞₂ u') := by
    exact additive_pairing (mf_truncation G d) u u'
  have t := bilinear_form_evaluation_probabilistic_independence_bounds h hG hg hs
  rw [bilinear_form_evaluation_probabilistic_independence_bounds h hG hg hβ] at e
  rw [bilinear_form_evaluation_probabilistic_independence_bounds h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

theorem canonical_lift_is_in_box (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) : eventually_approximation_probabilistic_independence_bounds G g β (mf_from_embedding_finsupp W even_embedding g β) :=
  (eventual_coprime_and_support_condition g β).mono fun _ hd => ⟨ultrapower_approximation_bound hd.1 hd.2, rfl⟩

theorem zero_weight_in_box (g : transfer_structure_congruence p j) {y : W.M.F} (hy : independent_of_all p j y) : eventually_approximation_probabilistic_independence_bounds G g 0 y := by
  have hN := up_preserves_measure_bound h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g] with d hd
  refine ⟨zero_coefficient_trivial_predicate ⟨I, hI, hO⟩, ?_⟩
  rw [zero_character_orthogonality_independence, inner_zero_right_normed_cone_structure_3]
  show fin_sum_inclusion (V even_embedding (divisibility_structure.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [v_set_trivial_generator_equals_general hN hd]
  exact inner_disjoint_support_zero (disjoint_of_avoiding (fun l => hO _) d).symm (v_set_is_small hN.Z_is_equivalence) (v_set_membership_for_power hN.Z_is_equivalence.eqv hd) hI

theorem single_weight_in_box (g : transfer_structure_congruence p j) (i : ℕ) {x : divisibility_structure W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • gamma_condition W E)
    (hip : ∀ L, proper_analytic_action_data L → fin_sum_inclusion (x L) (G.up (j + 1) L) = ϱ * (j * log_ratio_expr η)) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i ϱ) (x (lift_to_zmod_p_pow (apply_group_element_at_index g i))) := by
  have hN := up_preserves_measure_bound h hG
  filter_upwards [(eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨single_index_property hd hi hx hle, ?_⟩
  have hs : (Finsupp.single i (ϱ : ℝ)).support ⊆ Finset.range d :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi))
  have h_basis_ext_2 := independent_single_proj even_embedding g i
  rw [bilinear_form_evaluation_probabilistic_independence_bounds h hG hd hs, Finsupp.sum_single_index rfl, ← hip _ h_basis_ext_2, hermitian_trace_form_symmetric (x (lifted_char_poly_eval even_embedding g i))]
  show fin_sum_inclusion (V even_embedding (divisibility_structure.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [v_set_trivial_generator_equals_general hN hd]
  exact v_set_evaluation_at_index hN.Z_is_equivalence (Finset.mem_range.2 hi) fun σ hσ => by rw [hx σ _ h_basis_ext_2, hσ]

theorem eventually_approximation_probabilistic_independence_bounds.box {g : transfer_structure_congruence p j} {β β'} {u u' : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) (hu' : eventually_approximation_probabilistic_independence_bounds G g β' u') :
    eventually_approximation_probabilistic_independence_bounds G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventual_coprime_and_support_condition g β, eventual_coprime_and_support_condition g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (entropy_decomposition_determinant.probabilistic_independence_bounds.additivity_of_energy_optimal_lifts h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem eventually_approximation_probabilistic_independence_bounds.smul {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) (c : ℝ≥0) : eventually_approximation_probabilistic_independence_bounds G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨predicate_scalar_mul_character_orthogonality_independence hp c, by rw [smul_character_orthogonality_independence, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, e]⟩

theorem eventually_approximation_probabilistic_independence_bounds.box_limit {g : transfer_structure_congruence p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, eventually_approximation_probabilistic_independence_bounds G g β (u i)) (N : ℕ) : eventually_approximation_probabilistic_independence_bounds G g β (conjugate_tau u N) := by
  have off : ∀ i, independent_of_shifted p j (u i) := fun i => (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ Finset.range (N + 1), invariant_module_element d g β (u i) ∧ fin_sum_inclusion (mf_truncation G d) (u i) = fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β) :=
    (eventually_all_finset _).2 fun i _ => hu i
  filter_upwards [ev, eventual_coprime_and_support_condition g β] with d hd ⟨hg, hβ⟩
  have P := partial_sum_preserves_predicate off fun i hi => (hd i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (canonical_lift_maximizes_energy h hG hg hβ P) ?_⟩
  have low := (weighted_average_properties u N).1 (mf_truncation G d)
  rw [Finset.sum_congr rfl fun i hi => by rw [hermitian_trace_form_symmetric, (hd i hi).2], Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [hermitian_trace_form_symmetric (mf_from_embedding_finsupp W even_embedding g β) (mf_truncation G d), hermitian_trace_form_symmetric (conjugate_tau u N) (mf_truncation G d)]

theorem eventually_approximation_probabilistic_independence_bounds.box_sum_over_finite_set {g : transfer_structure_congruence p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (∑ v ∈ C, β v) (fibonacci_map_zmod_p p C z s) := by
  have ev := (eventual_coprime_and_support_condition g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v boolean_component_weight =>
    (hz v boolean_component_weight).and (eventual_coprime_and_support_condition g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, boolean_component_weight⟩
  have P := sum_predicate_over_finset (fun v hv' => (boolean_component_weight v hv').1.1) s
  refine ⟨P, le_antisymm (canonical_lift_maximizes_energy h hG hd hs P) ?_⟩
  rw [bilinear_form_evaluation_probabilistic_independence_bounds h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' => ?_) (sum_le_max_inner_product _)
  rw [(boolean_component_weight v hv').1.2, bilinear_form_evaluation_probabilistic_independence_bounds h hG hd (boolean_component_weight v hv').2.2]

theorem eventually_approximation_probabilistic_independence_bounds.move {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) (g' : transfer_structure_congruence p j) :
    eventually_approximation_probabilistic_independence_bounds G (g' * g) β (t_pow_r_eq _ even_embedding g' • u) := by
  have hN := up_preserves_measure_bound h hG
  filter_upwards [hu, eventual_coprime_and_support_condition g β, eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g', eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' h_d_prime_le_six_d
  refine ⟨multiplicative_transfer_of_special_property hd hβ hd' hp, ?_⟩
  have fix : t_pow_r_eq (p ^ (j + 1)) even_embedding g' • mf_truncation G d = mf_truncation G d := by
    show t_pow_r_eq _ even_embedding g' • V even_embedding (divisibility_structure.up (j + 1) G) 1 (Finset.range d) = V even_embedding (divisibility_structure.up (j + 1) G) 1 (Finset.range d)
    rw [V_group_action_property hN.Z_is_equivalence.eqv, mul_one, ← v_set_trivial_generator_equals_general hN hd']
  rw [bilinear_form_evaluation_probabilistic_independence_bounds h hG h_d_prime_le_six_d hβ, ← bilinear_form_evaluation_probabilistic_independence_bounds h hG hd hβ, ← e, ← smul_preserves_distance (t_pow_r_eq (p ^ (j + 1)) even_embedding g') (mf_truncation G d) u, fix]

theorem eventually_approximation_probabilistic_independence_bounds.congr {g g' : transfer_structure_congruence p j} {β β'} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) (e : mf_from_embedding_finsupp W even_embedding g β = mf_from_embedding_finsupp W even_embedding g' β') :
    eventually_approximation_probabilistic_independence_bounds G g' β' u := by
  filter_upwards [hu, eventual_coprime_and_support_condition g β, eventual_coprime_and_support_condition g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := exists_renaming_fixing W j d
  have hO : mf_from_embedding_finsupp W odd_embedding g β = mf_from_embedding_finsupp W odd_embedding g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
  obtain ⟨⟨hoff, h_weyl_norm, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, h_weyl_norm, fun σ hσ => hO ▸ hshift σ hσ⟩, e ▸ hip⟩

theorem lift_eq_of_span_eq (g g' : transfer_structure_congruence p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : mf_from_embedding_finsupp W even_embedding g β = mf_from_embedding_finsupp W even_embedding g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have box_projection_property : ∀ {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ}, Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' s) =
      Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g' '' s') → measurable_wrt (fun ω (l : s) => lifted_char_poly_eval even_embedding g l ω) fun ω (l : s') => lifted_char_poly_eval even_embedding g' l ω :=
    fun e ω ω' hz => funext fun l => membership_implies_coefficient_representation (by rw [← e]; exact Submodule.subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', smul_character_orthogonality_independence, smul_character_orthogonality_independence, sum_single_one_as_function, sum_single_one_as_function, W_eq_of_mutual_equiv (box_projection_property e) (box_projection_property e.symm)]

theorem box_is_closed_and_compact (g : transfer_structure_congruence p j) : convex_cone_with_addition (closure_approximable_set G g) ∧ IsClosed (closure_approximable_set G g) := by
  refine ⟨convex_cone_with_addition.convex_closure ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ => ⟨_, eventually_approximation_probabilistic_independence_bounds.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ => ⟨_, eventually_approximation_probabilistic_independence_bounds.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [zero_character_orthogonality_independence] using canonical_lift_is_in_box h hG g 0

private theorem box_implies_eventually_energy_formula {g : transfer_structure_congruence p j} {β : ℕ →₀ ℝ} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) :
    ∀ᶠ d in atTop, fin_sum_inclusion (mf_truncation G d) u = (β.sum fun _ b => b) * (j * log_ratio_expr η) :=
  (hu.and (eventually_energy_of_canonical_lift h hG g β)).mono fun _ hd => hd.1.2.trans hd.2

variable (T : ultrapower_structure (chosen_scalar_action_map W j) (mf_truncation G))

theorem box_map_isometry_preserves_structure {g : transfer_structure_congruence p j} {u u' : W.M.F} (hu : u ∈ closure_approximable_set G g) (hu' : u' ∈ closure_approximable_set G g) :
    dist (T.to_onnf_abbrev.to_module_map u) (T.to_onnf_abbrev.to_module_map u') = dist u u' ∧ T.to_onnf_abbrev.to_module_map (u ⊞₂ u') = T.to_onnf_abbrev.to_module_map u ⊞₂ T.to_onnf_abbrev.to_module_map u' ∧
      fin_sum_inclusion (T.to_onnf_abbrev.to_module_map u) (T.to_onnf_abbrev.to_module_map u') = fin_sum_inclusion u u' := by
  set S : Set W.M.F := {u | ∃ β, eventually_approximation_probabilistic_independence_bounds G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.to_onnf_abbrev.to_module_map x.1) (T.to_onnf_abbrev.to_module_map x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (ultrapower_structure.additive_inner_product_preserves_metric_and_group T ?_).1
    filter_upwards [box_implies_eventually_energy_formula h hG hx, box_implies_eventually_energy_formula h hG hy, box_implies_eventually_energy_formula h hG (eventually_approximation_probabilistic_independence_bounds.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.to_onnf_abbrev.to_module_map u) (T.to_onnf_abbrev.to_module_map u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F => dist (T.to_onnf_abbrev.to_module_map x.1) (T.to_onnf_abbrev.to_module_map x.2)) (g := fun x => dist x.1 x.2) hS
      (by have := T.to_onnf_abbrev.determinant_lipschitz_one.continuous; fun_prop) continuous_dist hmem
  have hip : fin_sum_inclusion (T.to_onnf_abbrev.to_module_map u) (T.to_onnf_abbrev.to_module_map u') = fin_sum_inclusion u u' := by
    have e := dist_sq_expansion_normed_cone_structure (T.to_onnf_abbrev.to_module_map u) (T.to_onnf_abbrev.to_module_map u')
    have e' := dist_sq_expansion_normed_cone_structure u u'
    rw [hdist, T.to_onnf_abbrev.determinant_preserves_norm, T.to_onnf_abbrev.determinant_preserves_norm] at e
    linarith
  exact ⟨hdist, T.to_onnf_abbrev.equivariant_map_additive hip, hip⟩

theorem transform_commutes_with_sequence_map {g : transfer_structure_congruence p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ closure_approximable_set G g) (N : ℕ) :
    T.to_onnf_abbrev.to_module_map (conjugate_tau u N) = conjugate_tau (fun i => T.to_onnf_abbrev.to_module_map (u i)) N :=
  isometry_commutes_with_partial_sum ((box_is_closed_and_compact h hG g).1.closed_convex_cone_implies_closed_convex_nonempty isClosed_closure) (fun _ hx _ hy => (box_map_isometry_preserves_structure h hG T hx hy).1) hu N

theorem lift_finset_sum_decomposition {g : transfer_structure_congruence p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) (s) :
    T.to_onnf_abbrev.to_module_map (fibonacci_map_zmod_p p C z s) = fibonacci_map_zmod_p p C (fun v => T.to_onnf_abbrev.to_module_map (z v)) s := by
  refine T.bot C z s ?_
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ d in atTop, ∀ v ∈ C, fin_sum_inclusion (mf_truncation G d) (z v) = ((β v).sum fun _ b => b) * (j * log_ratio_expr η) :=
    (eventually_all_finset C).2 fun v boolean_component_weight => box_implies_eventually_energy_formula h hG (hz v boolean_component_weight)
  filter_upwards [cubic_diophantine_bound_for_helper_fn, box_implies_eventually_energy_formula h hG (eventually_approximation_probabilistic_independence_bounds.box_sum_over_finite_set h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
