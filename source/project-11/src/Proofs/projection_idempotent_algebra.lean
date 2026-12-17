module

public import Proofs.orthogonal_idempotent_decomp_2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι)

theorem projection_idempotent_intersection (s s' : Set ι) (v : M.tomatroid_structure_entropy_decomposition_determinant_2.W) : (G.probability_x s).1 ((G.probability_x s').1 v) = (G.probability_x (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.indicator_mul_inter s s')) v

theorem mem_sub_eval {s : Set ι} {v : M.tomatroid_structure_entropy_decomposition_determinant_2.W} : (fun _ : Unit => v) ∈ (G.sub_2 s).1 ↔ (G.probability_x s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.probability_x s).1 (u ()) = v := congrFun e ()
  rw [← e, projection_idempotent_intersection, Set.inter_self]

theorem projected_constant_map_in_component (s : Set ι) (v : M.tomatroid_structure_entropy_decomposition_determinant_2.W) : (fun _ : Unit => (G.probability_x s).1 v) ∈ (G.sub_2 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem idempotent_empty_set_is_zero : G.probability_x ∅ = 0 := by simp [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x]

theorem vanishing_outside_support_implies_membership {s : Set ι} {v : M.tomatroid_structure_entropy_decomposition_determinant_2.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.sub_2 s).1 := by
  have split : G.probability_x s + G.probability_x sᶜ = 1 := by rw [← G.indicator_disjoint_union disjoint_compl_right, Set.union_compl_self, G.indicator_univ_2]
  have off : (G.probability_x sᶜ).1 v = 0 := by
    rw [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.probability_x s).1 v + (G.probability_x sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← mem_sub_eval] at sum

theorem endomorphism_preserves_component {s s' : Set ι} {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.tomatroid_structure_entropy_decomposition_determinant_2.W} (boolean_component_weight : (fun _ : Unit => v) ∈ (G.sub_2 s).1) : (fun _ : Unit => f.1 v) ∈ (G.sub_2 s').1 := by
  refine G.sub_map_sub_le (f := f) (fun i hi => ?_) ⟨_, boolean_component_weight, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine vanishing_outside_support_implies_membership G (v := f.1 ((G.probability_x {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.indicator_singleton_x]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem partition_of_projections_sums_to_one {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.probability_x {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem card_zero_of_unsatisfiable {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.probability_x s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
