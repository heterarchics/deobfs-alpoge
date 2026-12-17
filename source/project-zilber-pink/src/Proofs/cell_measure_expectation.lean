module

public import Proofs.adelic_measure_cells
public import Proofs.unitary_approximation_over

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open entropy_decomposition_determinant.probabilistic_independence_bounds

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ}

namespace main_structure_unitary_approximation_setup
variable (X : main_structure_unitary_approximation_setup p Ω j κ) {E : Set (OpSubgroupStructure B)}

theorem choose_projection_idempotent (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.measure_axioms_and_cell_properties.2.1 E E hE hE, Set.inter_self]

theorem cell_indicator_eq_indicator (hE : MeasurableSet E) : proj_first_component (X.e E) = X.C.cell E := X.measure_axioms_and_cell_properties.2.2.2.1 E hE

private theorem expectation_complement (hE : MeasurableSet E) : 1 - X.e E = X.e Eᶜ := by
  rw [sub_eq_iff_eq_add', ← X.measure_axioms_and_cell_properties.2.2.1 E Eᶜ hE hE.compl disjoint_compl_right,
    Set.union_compl_self, X.measure_axioms_and_cell_properties.1]

theorem expectation_complement_cell_identity (hE : MeasurableSet E) : proj_first_component (1 - X.e E) = X.C.cell Eᶜ := by
  rw [X.expectation_complement hE, X.cell_indicator_eq_indicator hE.compl]

theorem commute_expectation_cell_stab (hE : MeasurableSet E) {φ : weighted_family Ω} (h : Stab φ (X.C.cell E))
    (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  stab_commute_of_idempotent (X.choose_projection_idempotent hE) (by rwa [X.cell_indicator_eq_indicator hE]) (by rwa [X.expectation_complement_cell_identity hE])

theorem expectation_as_integral_of_indicator (hE : MeasurableSet E) : X.e E = simple_func_integral X.C (E.indicator 1) := by
  have im : ∀ F, MeasurableSet F → proj_first_component (simple_func_integral X.C (F.indicator 1)) = X.C.cell F :=
    fun F hF => (simple_func_integral_cell_decomposition (.pred_dom_indicator hF)).trans (congrArg _ (Set.ext fun ω => by
      simp [Set.indicator_apply]))
  refine matroid_structure_entropy_decomposition_determinant_4.idempotent_unique_by_complement_pair (X.choose_projection_idempotent hE) ?_ ((X.cell_indicator_eq_indicator hE).trans (im E hE).symm) ?_
  · rw [← integral_mul_module_map_teichmuller (.pred_dom_indicator hE) (.pred_dom_indicator hE), ← Set.inter_indicator_one, Set.inter_self]
  · have : simple_func_integral X.C (E.indicator 1) + simple_func_integral X.C (Eᶜ.indicator 1) = 1 := by
      rw [← integral_add_module_map_teichmuller (.pred_dom_indicator hE) (.pred_dom_indicator hE.compl), Set.indicator_self_add_compl, integral_one_module_map_teichmuller]
    rw [sub_eq_of_eq_add' this.symm]
    exact (X.expectation_complement_cell_identity hE).trans (im _ hE.compl).symm

theorem expectation_intersection_product {σ : Type} {F : σ → Set (OpSubgroupStructure B)} (hF : ∀ β, MeasurableSet (F β))
    (l : List σ) : X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.measure_axioms_and_cell_properties.1
  | cons β l ih =>
    have hm : MeasurableSet {ω | ∀ γ ∈ l, ω ∈ F γ} := by
      convert MeasurableSet.biInter l.finite_toSet.countable fun γ _ => hF γ using 1
      ext; simp
    simp only [List.forall_mem_cons, Set.setOf_and, Set.setOf_mem_eq, X.measure_axioms_and_cell_properties.2.1 _ _ (hF β) hm,
      ih, List.map_cons, List.prod_cons]

theorem coordinate_projection_sq_integrable (β : B) : measurable_sq_integrable X.C fun ω => (ω β).1 := by
  refine ⟨(measurable_pi_apply β).fst, ?_⟩
  rw [X.law]
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst)
    |>.comp_measurePreserving (measurePreserving_eval _ β)

theorem expectation_of_linear_combination_via_cells {N : B → filtration_pair Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (bounded_of_succ : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).bounded_of_succ.step a) (D : ℕ) (k : B → ℤ) :
    X.e (compatible_structure_canonical_family (p := p) D k) = finprod_unitary_approximation_setup fun β => (N β).probability_x p D (k β) := by
  have hf : Measurable (floor_scaled_power_filtration_pair_tov_chain p D) := (measurable_id.mul_const _).floor
  have hF : ∀ β, MeasurableSet {ω : OpSubgroupStructure B | floor_scaled_power_filtration_pair_tov_chain p D (ω β).1 = k β} :=
    fun β => (hf.comp (measurable_pi_apply β).fst) (measurableSet_singleton _)
  have pr : ∀ β, (N β).probability_x p D (k β) = X.e {ω | floor_scaled_power_filtration_pair_tov_chain p D (ω β).1 = k β} := fun β => by
    rw [← uniqueness_of_graded_object (X.coordinate_projection_sq_integrable β) (up β) (bounded_of_succ β), filtration_pair.probability_x,
      factors_through_composition _ (.pred_dom_indicator (measurableSet_eq_fun hf measurable_const)), X.expectation_as_integral_of_indicator (hF β)]
    rfl
  simp only [finprod_unitary_approximation_setup, pr, ← X.expectation_intersection_product hF]
  congr 1
  ext
  simp [compatible_structure_canonical_family, floor_scaled_power_filtration_pair_tov_chain]
end main_structure_unitary_approximation_setup

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
