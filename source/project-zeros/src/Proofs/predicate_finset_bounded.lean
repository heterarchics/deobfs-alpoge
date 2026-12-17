module

public import Proofs.hit_set_cover_queries

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {B V : Type} {D : mesh_data B}

def q_d_to_value (D : mesh_data B) : Q D → euclidean_plane :=
  Sum.elim D.pos (Sum.elim (fun j => D.pos (D.a1_2 j)) D.single_element_monomial)

open Classical in
def finset_of_predicate_weighted_sum_evaluation (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) :=
  {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_not_mem_finset_of_predicate (v : V) : (Sum.inl v : V ⊕ Q D) ∉ finset_of_predicate_weighted_sum_evaluation V r := by
  simp [finset_of_predicate_weighted_sum_evaluation]
@[simp] theorem inr_mem_finset_iff {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ finset_of_predicate_weighted_sum_evaluation V r ↔ r q := by
  simp [finset_of_predicate_weighted_sum_evaluation]

theorem finset_of_predicate_monotone (h : ∀ q, r q → r' q) : finset_of_predicate_weighted_sum_evaluation V r ⊆ finset_of_predicate_weighted_sum_evaluation V r' := by
  rintro (v | q) hp
  · simp at hp
  · exact inr_mem_finset_iff.2 (h q (inr_mem_finset_iff.1 hp))

theorem image_composition_eq (y : V → euclidean_plane) : D.mesh_data_sum_elimination y '' (finset_of_predicate_weighted_sum_evaluation V r : Finset _) = q_d_to_value D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · simp at hp
    · exact ⟨q, inr_mem_finset_iff.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inr_mem_finset_iff.2 hq, rfl⟩

theorem image_of_predicate_is_bounded (r : Q D → Prop) : Bornology.IsBounded (q_d_to_value D '' {q | r q}) :=
  ((Set.toFinite _).image _).isBounded

theorem fiber_is_bounded (b : B) : Bornology.IsBounded (D.node_image b) :=
  ((Set.toFinite {a | D.node a = b}).image D.pos).isBounded

theorem left_fiber_eq (b : B) : q_d_to_value D '' {q | q.isLeft ∧ Q_to_B D q = b} = D.node_image b := by
  ext x
  constructor
  · rintro ⟨a | j, ⟨hl, hn⟩, rfl⟩
    · exact ⟨a, hn, rfl⟩
    · simp at hl
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem right_fiber_measure_eq (j : D.J) :
    mean_width (q_d_to_value D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.edge_length j := by
  change mean_width (q_d_to_value D '' {.inr (.inl j), .inr (.inr j)}) = _
  rw [Set.image_pair, ← Matrix.range_cons_cons_empty _ _ ![], ← eq_range, length_two_points]
  rfl

theorem singleton_image_measure_zero (q₀ : Q D) : mean_width (q_d_to_value D '' {q | q = q₀}) = 0 := by
  change mean_width (q_d_to_value D '' {q₀}) = 0
  rw [Set.image_singleton, singleton_zero_2]

theorem fiber_measure_bound_by_pos [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (i : D.C) :
    mean_width (q_d_to_value D '' {q | classify_query_to_cell D q = some i}) ≤ mean_width (D.pos '' {a | D.mesh_data_map a = some i}) := by
  refine mono_indexed_norm_entropy_fiber_3 ?_ ((Set.toFinite _).image _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.a1_2 j, (hD.mesh_consistency j).trans hq, rfl⟩
  · cases hq

theorem constant_fiber_measure_bound [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) {b : B}
    (h : ∀ q, r q → Q_to_B D q = b) :
    mean_width (q_d_to_value D '' {q | r q}) ≤ mean_width (D.node_image b) := by
  rw [← convex_hull_eq (fiber_is_bounded b)]
  refine mono_indexed_norm_entropy_fiber_3 ?_ (isBounded_convexHull.2 (fiber_is_bounded b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ (D.node_image b) ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ (D.node_image b) ⟨D.a1_2 j, h _ hq, rfl⟩
  · obtain rfl : D.edge_node j = b := h _ hq
    exact hD.weight_in_R j

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
