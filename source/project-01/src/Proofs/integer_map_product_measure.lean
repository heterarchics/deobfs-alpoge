import Proofs.approximation_framework
import Proofs.pi_measure_box_reindex
import Proofs.coloring_equivariance_stability

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E

open Classical in
theorem integer_map_equals_pi_measure {τ : Type} [Fintype τ] {w : τ → ℝ} {E : product_finite_type → ∀ β, pi_measure_box.box (w β)}
    (hE : entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data E) :
    homogeneous_prime_annihilator.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => eventually_height_and_prime_bounds_3 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := loc_implies_measurable_measure_minkowski_constructions_2 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [pi_measure_box.uniform_on_box_singleton_pi_measure_box_2]
  by_cases hx : ∀ β, x β ∈ pi_measure_box.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : homogeneous_prime_annihilator.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem opaque_property_e_holds : existence_of_approximating_extension := by
  intro τ _ I w
  have : Nonempty (∀ β, pi_measure_box.box (w β)) := ⟨fun β => ⟨0, pi_measure_box.zero_mem_box_pi_measure_box_2 _⟩⟩
  obtain ⟨E, J, hd, hE, not_indep_x⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms.disjoint_complement_coloring (∀ β, pi_measure_box.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, integer_map_equals_pi_measure hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : pi_measure_box.box (w β)) : ℤ)) (not_indep_x h)

end bounded_height_framework_2.E.tree_node_tree_pullback_submodule
