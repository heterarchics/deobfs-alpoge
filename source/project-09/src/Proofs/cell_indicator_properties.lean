module

public import Proofs.cell_measure_stabilizer
public import Proofs.unitary_over_stabilizer

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open entropy_decomposition_determinant.probabilistic_independence_bounds

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ}

namespace main_structure_unitary_approximation_setup
variable (X : main_structure_unitary_approximation_setup p Ω j κ) {E : Set (Schanuel_constants B)}

theorem indicator_idempotent_cell_measure_stabilizer (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.measure_axioms.2.1 E E hE hE, Set.inter_self]

theorem cell_indicator_eq_indicator (hE : MeasurableSet E) : sub_of_unit (X.e E) = X.C.cell E := X.measure_axioms.2.2.2.1 E hE

theorem cell_complement_indicator_eq_complement_indicator (hE : MeasurableSet E) : sub_of_unit (1 - X.e E) = X.C.cell Eᶜ := by
  rw [← X.measure_axioms.1, ← Set.union_compl_self E, X.measure_axioms.2.2.1 E _ hE hE.compl disjoint_compl_right,
    add_sub_cancel_left, X.cell_indicator_eq_indicator hE.compl]

theorem stab_cell_commute_indicator (hE : MeasurableSet E) {φ : weighted_family Ω} (h : Stab φ (X.C.cell E)) (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  stab_idempotent_commute (X.indicator_idempotent_cell_measure_stabilizer hE) (X.cell_indicator_eq_indicator hE ▸ h) (X.cell_complement_indicator_eq_complement_indicator hE ▸ h')

theorem indicator_eq_integral_indicator (hE : MeasurableSet E) : X.e E = simple_func_integral X.C (E.indicator 1) := by
  have cell_indicator_eq : ∀ F : Set (Schanuel_constants B), MeasurableSet F → sub_of_unit (simple_func_integral X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [simple_func_integral_support (.admissible_indicator hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl : 1 - simple_func_integral X.C (E.indicator 1) = simple_func_integral X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← simple_func_integral_add (.admissible_indicator hE.compl) (.admissible_indicator hE), Set.indicator_compl_add_self, simple_func_integral_one]
  refine matroid_structure_entropy_decomposition_determinant_2.idempotent_unique_by_ranges (X.indicator_idempotent_cell_measure_stabilizer hE) ?_ ((X.cell_indicator_eq_indicator hE).trans (cell_indicator_eq E hE).symm) ?_
  · rw [← simple_func_integral_mul (.admissible_indicator hE) (.admissible_indicator hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.cell_complement_indicator_eq_complement_indicator hE).trans (cell_indicator_eq _ hE.compl).symm

theorem indicator_intersection_eq_prod {σ : Type} {F : σ → Set (Schanuel_constants B)} (hF : ∀ β, MeasurableSet (F β)) (l : List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.measure_axioms.1
  | cons β l ih =>
    have lp_element_measurable : MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.measure_axioms.2.1 _ _ (hF β) lp_element_measurable]
    exact congrArg _ (Set.ext fun ω => by simp)

theorem coordinate_projection_measure_property (β : B) : measurable_sq_integrable X.C fun ω => (ω β).1 where
  lp_element_measurable := by fun_prop
  mem := by
    rw [X.law, product_gaussian_measure]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))

theorem indicator_of_step_function_eq_product {N : B → filtration_pair Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (eval_composed_with_w_nonzero : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).eval_composed_with_w_nonzero.step a) (D : ℕ) (k : B → ℤ) :
    X.e (fin_prod_embedding (p := p) D k) = finprod_unitary_approximation_setup fun β => (N β).probability_x p D (k β) := by
  have line : ∀ i, MeasurableSet {a | floor_scaled_power_filtration_pair_tov_chain p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have lp_element_measurable : ∀ β, MeasurableSet {ω : Schanuel_constants B | floor_scaled_power_filtration_pair_tov_chain p D (ω β).1 = k β} := fun β => (X.coordinate_projection_measure_property β).lp_element_measurable (line _)
  have one : ∀ β, (N β).probability_x p D (k β) = X.e {ω | floor_scaled_power_filtration_pair_tov_chain p D (ω β).1 = k β} := fun β => by
    rw [← uniqueness_from_step_data (X.coordinate_projection_measure_property β) (up β) (eval_composed_with_w_nonzero β), filtration_pair.probability_x, evaluation_via_composition _ (.admissible_indicator (line _)), X.indicator_eq_integral_indicator (lp_element_measurable β)]
    rfl
  simp only [one]
  rw [finprod_unitary_approximation_setup, ← X.indicator_intersection_eq_prod lp_element_measurable]
  exact congrArg _ (Set.ext fun ω => by simp [fin_prod_embedding, floor_scaled_power_filtration_pair_tov_chain])
end main_structure_unitary_approximation_setup

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
