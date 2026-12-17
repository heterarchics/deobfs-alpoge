module

public import Proofs.hit_cover_set_lattice

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {B V : Type} {D : mesh_data B}

def eliminate_to_nat (D : mesh_data B) : Q D → euclidean_plane := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.a1_2 j)) D.single_element_monomial)

open Classical in
def finset_from_predicate (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_not_mem_finset (v : V) : (Sum.inl v : V ⊕ Q D) ∉ finset_from_predicate V r := by simp [finset_from_predicate]
@[simp] theorem mem_right_inr_of_predicate {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ finset_from_predicate V r ↔ r q := by simp [finset_from_predicate]

theorem subset_of_predicate_implication (h : ∀ q, r q → r' q) : finset_from_predicate V r ⊆ finset_from_predicate V r' := by
  rintro (v | q) hp
  · exact absurd hp (inl_not_mem_finset v)
  · exact mem_right_inr_of_predicate.2 (h q (mem_right_inr_of_predicate.1 hp))

theorem image_of_predicate_set_eq (y : V → euclidean_plane) : D.mesh_data_sum_elimination y '' (finset_from_predicate V r : Finset _) = eliminate_to_nat D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (inl_not_mem_finset v)
    · exact ⟨q, mem_right_inr_of_predicate.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, mem_right_inr_of_predicate.2 hq, rfl⟩

theorem image_of_predicate_set_bounded (r : Q D → Prop) : Bornology.IsBounded (eliminate_to_nat D '' {q | r q}) := (Set.toFinite _).isBounded

theorem fiber_bounded (b : B) : Bornology.IsBounded (D.node_image b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem fiber_eq_image_left (b : B) : eliminate_to_nat D '' {q | q.isLeft ∧ Q_to_B D q = b} = D.node_image b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem weight_of_inl_inr_pair (j : D.J) : mean_width (eliminate_to_nat D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.edge_length j := by
  rw [mesh_data.edge_length, ← length_two_points, schmidt_bound_equals_mean_width_of_range]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem weight_singleton_zero (q₀ : Q D) : mean_width (eliminate_to_nat D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, diameter_singleton_zero]

theorem weight_fiber_bound_by_positive [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (i : D.C) :
    mean_width (eliminate_to_nat D '' {q | Q_to_Option_C D q = some i}) ≤ mean_width (D.pos '' {a | D.mesh_data_map a = some i}) := by
  refine diameter_monotone ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.a1_2 j, (hD.mesh_consistency j).trans hq, rfl⟩
  · exact nomatch hq

theorem weight_predicate_set_bound_by_fiber [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) {b : B} (h : ∀ q, r q → Q_to_B D q = b) :
    mean_width (eliminate_to_nat D '' {q | r q}) ≤ mean_width (D.node_image b) := by
  rw [← diameter_convex_hull_eq (fiber_bounded b)]
  refine diameter_monotone ?_ (isBounded_convexHull.2 (fiber_bounded b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.a1_2 j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.indexed_values_in_set j

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
