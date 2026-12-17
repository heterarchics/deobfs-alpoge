module

public import Proofs.idempotent_decomposition

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} (G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι)

theorem graded_component_composition (s s' : Set ι) (v : M.tomatroid_structure_entropy_decomposition_determinant_4.W) : (G.probability_x s).1 ((G.probability_x s').1 v) = (G.probability_x (s ∩ s')).1 v := by
  rw [← G.applied_to_eigenvector]; rfl

theorem mem_iff_ev_mem {s : Set ι} {v : M.tomatroid_structure_entropy_decomposition_determinant_4.W} :
    (fun _ : Unit => v) ∈ (G.sub_2 s).1 ↔ (G.probability_x s).1 v = v := by
  refine ⟨fun ⟨x, _, hx⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  obtain rfl : (G.probability_x s).1 (x ()) = v := congrFun hx ()
  rw [graded_component_composition, Set.inter_self]

theorem projected_constant_map_in_component (s : Set ι) (v : M.tomatroid_structure_entropy_decomposition_determinant_4.W) : (fun _ : Unit => (G.probability_x s).1 v) ∈ (G.sub_2 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem indicator_empty_set_is_zero : G.probability_x ∅ = 0 := by
  simp [orthogonal_idempotent_decomposition_spectral_decomposition_core.probability_x]

theorem annihilated_outside_s_implies_fixed {s : Set ι} {v : M.tomatroid_structure_entropy_decomposition_determinant_4.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.sub_2 s).1 := by
  have h0 : (G.probability_x sᶜ).1 v = 0 := by
    simp only [orthogonal_idempotent_decomposition_spectral_decomposition_core.probability_x, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by split_ifs; exacts [h i ‹_›, rfl]
  refine (mem_iff_ev_mem G).2 ?_
  simpa [h0] using LinearMap.congr_fun (congrArg Subtype.val (by
    rw [← G.indicator_union_disjoint disjoint_compl_right, Set.union_compl_self, G.indicator_univ_2] :
      G.probability_x s + G.probability_x sᶜ = 1)) v

theorem cross_projection_vanishing_transfer {s s' : Set ι} {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0) {v : M.tomatroid_structure_entropy_decomposition_determinant_4.W}
    (boolean_component_weight : (fun _ : Unit => v) ∈ (G.sub_2 s).1) : (fun _ : Unit => f.1 v) ∈ (G.sub_2 s').1 := by
  refine G.seminorm_sub_le_add (fun i hi => ?_) ⟨fun _ => v, boolean_component_weight, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hw : (G.π i).1 (x ()) = x () := by
    rw [← G.singleton_indicator_eq_pi]; exact (mem_iff_ev_mem G (v := x ())).1 hx
  refine annihilated_outside_s_implies_fixed G (v := f.1 (x ())) fun i' hi' => ?_
  rw [← hw]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (x ())

theorem fibers_partition_sum_equals_one {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.probability_x {i | φ i = d} = 1 := by
  rw [← G.total]
  simp only [orthogonal_idempotent_decomposition_spectral_decomposition_core.probability_x, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (φ i) (hD i hi)]
  exacts [if_pos rfl, fun b _ hb => if_neg fun h => hb (Eq.symm h)]

theorem measure_zero_on_disjoint_set {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.probability_x s = 0 :=
  Finset.sum_eq_zero fun i hi => if_neg (h i hi)

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
