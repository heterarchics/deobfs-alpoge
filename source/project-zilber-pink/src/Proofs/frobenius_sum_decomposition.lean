module
public import Proofs.lift_decomposition_bounds
public import Proofs.admissible_valuation_limit
public import Proofs.signed_support_pairing_inverse
import Proofs.langlands_special_elements
import all Proofs.bilinear_independence_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds index_pairing_independence
variable {p : ℕ} [Fact p.Prime]

section heights_valuations_kahler
variable {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {N : Finset (OnePoint (positive_valuation_set p))} {z z' : OnePoint (positive_valuation_set p) → M.F}

theorem pairing_vanishes_on_sum {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v)) (s) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (limit_of_frobenius_twists p N z s) :=
  (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence hn _).1 <|
    closeness_preserved_under_frobenius_sum p N z s hn fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence hn _).2 (hk v boolean_component_weight)

theorem scalar_shift_of_aggregated_point {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v))
    (a : OnePoint (positive_valuation_set p) → ℝ≥0) (s) :
    limit_of_frobenius_twists p N (fun v => z v ⊞₂ a v • n) s = limit_of_frobenius_twists p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  sum_add_smul_eq p N z s hn (fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence hn _).2 (hk v boolean_component_weight)) a

theorem sum_decomposition_property {P : Set M.F} (hP : convex_cone_with_addition P) {x : OnePoint (positive_valuation_set p) → M.F}
    {φ : OnePoint (positive_valuation_set p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, fiber_data_structure P (x v) (φ v))
    {y : M.F} (hy : fiber_data_structure P y fun u => ∑ v ∈ N, φ v u) (s) :
    limit_of_frobenius_twists p N (fun v => z v ⊞₂ x v) s = limit_of_frobenius_twists p N z s ⊞₂ y := by
  classical
  have step : ∀ D ⊆ N, ∃ y', fiber_data_structure P y' (fun u => ∑ v ∈ D, φ v u) ∧
      limit_of_frobenius_twists p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = limit_of_frobenius_twists p N z s ⊞₂ y' := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, fiber_data_structure.integrable_zero_2 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y', hy', e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', hn, par⟩ := (hx a).exists_complement_with_bounds
      have one := scalar_shift_of_aggregated_point (z := fun v => if v ∈ D then z v ⊞₂ x v else z v) hn
        (fun v boolean_component_weight => par _ (by split_ifs; exacts [hP.box _ (hz v boolean_component_weight) _ (hx v).mem, hz v boolean_component_weight]))
        (fun v => if v = a then 1 else 0) s
      simp only [Finset.sum_ite_eq', hD (Finset.mem_insert_self a D), ite_true, one_smul] at one
      refine ⟨y' ⊞₂ x a, (hy'.box hP (hx a)).congr fun u _ => by
        rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity hn (pairing_vanishes_on_sum hn (fun v boolean_component_weight => par _ (hz v boolean_component_weight)) s) (par y' hy'.mem),
        ← e, ← one]
      exact sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v _ => by by_cases boolean_component_weight : v = a <;> simp [boolean_component_weight, ha]
  obtain ⟨y', hy', e⟩ := step N subset_rfl
  rw [hy.lift_ae_eq_implies_eq hy' fun _ _ => rfl, ← e]
  exact sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => by simp only [boolean_component_weight, ite_true]

theorem sum_congruence_outside_support (h : ∀ s ∉ N, limit_of_frobenius_twists p N z s = limit_of_frobenius_twists p N z' s) : omega_comap p N z = omega_comap p N z' := by
  have : Infinite (OnePoint (positive_valuation_set p)) := Infinite.of_injective _ OnePoint.coe_injective
  have invariant_2 : ∀ {y y' : OnePoint (positive_valuation_set p) → M.F}, (∀ s ∉ N, limit_of_frobenius_twists p N y s = limit_of_frobenius_twists p N y' s) →
      fin_sum_inclusion (omega_comap p N y) (omega_comap p N y') = p_adic_norm_formula (omega_comap p N y) ^ 2 := fun {y y'} e => by
    refine tendsto_nhds_unique (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.projection_tendsto _ _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [N.finite_toSet.compl_mem_cofinite] with s hs
    rw [limit_component_identity, limit_component_identity, ← e s hs, norm_sq_eq_sq_norm, ← limit_component_identity, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  have e₁ := invariant_2 h
  have e₂ := invariant_2 fun s hs => (h s hs).symm
  rw [hermitian_trace_form_symmetric] at e₂
  refine dist_le_zero.1 (le_of_eq ((pow_eq_zero_iff two_ne_zero).1 ?_))
  rw [dist_sq_expansion_normed_cone_structure]
  linarith

theorem sum_index_reindexing (C : Finset (OnePoint (ZMod p))) (z : OnePoint (positive_valuation_set p) → M.F) (s) :
    limit_of_frobenius_twists p (C.map (proportional_entries_from p)) z (proportional_entries_from p s) = fibonacci_map_zmod_p p C (fun v => z (proportional_entries_from p v)) s := by
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  simp only [Function.leftInverse_invFun (proportional_entries_from p).injective u]

end heights_valuations_kahler

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem sum_commutes_with_scalar (σ : equiv_relabeling_as_monodromy_matrix) (N) (z : OnePoint (positive_valuation_set p) → W.M.F) (s) :
    σ • limit_of_frobenius_twists p N z s = limit_of_frobenius_twists p N (fun v => σ • z v) s :=
  (commorphism_preserves_weighted_sum p N z s (W.act.hom σ) (W.log_bound_invariant σ Unit)).symm

variable [W.IsDense] {g : transfer_structure_congruence p j} {β : OnePoint (positive_valuation_set p) → ℕ →₀ ℝ} {z : OnePoint (positive_valuation_set p) → W.M.F}

theorem sum_preserves_divisibility {d : ℕ} {N : Finset (OnePoint (positive_valuation_set p))} (hz : ∀ v ∈ N, invariant_module_element d g (β v) (z v))
    (s) : invariant_module_element d g (∑ v ∈ N, β v) (limit_of_frobenius_twists p N z s) := by
  obtain ⟨I, on, hI⟩ := existence_of_separating_index_set fun v boolean_component_weight => (hz v boolean_component_weight).1
  have hz' := fun v boolean_component_weight => characterization_of_special_element.1 (hz v boolean_component_weight)
  refine characterization_of_special_element.2 ⟨⟨I, fun σ I' hσ disjoint_complement_and_subgroup => ?_, hI⟩,
    pairing_vanishes_on_sum (pairing_holds _) (fun v boolean_component_weight => (hz' v boolean_component_weight).2.1) s, fun σ hσ => ?_⟩
  · rw [sum_commutes_with_scalar]
    exact sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => on v boolean_component_weight σ I' hσ disjoint_complement_and_subgroup
  ·
    have out := sum_decomposition_property (s := s) common_eigenspace_is_closed (fun v boolean_component_weight => disjoint_support_implies_common_eigenspace (on v boolean_component_weight) hI g)
      (fun v => additive_on_finsupp odd_embedding g (β v)) (embedding_sum_coefficient_identity odd_embedding g N β)
    rw [← out, sum_commutes_with_scalar]
    exact sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => (hz' v boolean_component_weight).2.2 σ hσ

variable {D : dense_data_structure W} {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG

theorem sum_preserves_group_condition {N : Finset (OnePoint (positive_valuation_set p))} (hz : ∀ v ∈ N, eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (∑ v ∈ N, β v) (limit_of_frobenius_twists p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, eventual_coprime_and_support_condition g (∑ v ∈ N, β v)] with d a b
  have prec := sum_preserves_divisibility (fun v boolean_component_weight => (a v boolean_component_weight).1) s
  refine ⟨prec, le_antisymm (canonical_lift_maximizes_energy h hG b.1 b.2 prec) ?_⟩
  rw [bilinear_form_additive_probabilistic_independence_bounds h hG b.1, ← Finset.sum_congr rfl fun v boolean_component_weight => (a v boolean_component_weight).2]
  simpa only [hermitian_trace_form_symmetric (mf_truncation G d)] using sum_seminorm_le_seminorm_sum p N z s (mf_truncation G d)

theorem operator_commutes_with_sum_on_points (O : valuation_lift_structure D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (proportional_entries_from p), eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.to_onnf_abbrev (limit_of_frobenius_twists p (C.map (proportional_entries_from p)) z (proportional_entries_from p s)) =
      limit_of_frobenius_twists p (C.map (proportional_entries_from p)) (fun v => O.to_onnf_abbrev (z v)) (proportional_entries_from p s) := by
  rw [sum_index_reindexing, sum_index_reindexing]
  exact lift_finset_sum_decomposition h hG O.T C (β := fun v => β (proportional_entries_from p v))
    (fun v boolean_component_weight => hz _ (Finset.mem_map_of_mem _ boolean_component_weight)) s

theorem operator_commutes_with_sum_off_support (O : valuation_lift_structure D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (proportional_entries_from p), eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) {s} (hs : s ∉ C.map (proportional_entries_from p)) :
    O.to_onnf_abbrev (limit_of_frobenius_twists p (C.map (proportional_entries_from p)) z s) = limit_of_frobenius_twists p (C.map (proportional_entries_from p)) (fun v => O.to_onnf_abbrev (z v)) s := by
  refine circumcenter_commutes_with_morphism p _ z O.T.to_onnf_abbrev (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  have cyclic_shift_option := operator_commutes_with_sum_on_points h hG O hz OnePoint.infty
  rw [norm_independent_of_basepoint_probabilistic_independence_bounds_3 p _ _ s (proportional_entries_from p OnePoint.infty), ← cyclic_shift_option, O.T.to_onnf_abbrev.determinant_preserves_norm,
    norm_independent_of_basepoint_probabilistic_independence_bounds_3 p _ _ (proportional_entries_from p OnePoint.infty) s]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
