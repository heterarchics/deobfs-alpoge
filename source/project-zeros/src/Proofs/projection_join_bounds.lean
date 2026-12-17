module

public import Proofs.extremal_quantity_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
variable {H : weighted_labeling_data} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def extend_by_finite_type (K : Type) [Fintype K] (P : cost_structure H K') : cost_structure H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def comp_2 (Y : cost_structure H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : cost_structure H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem projection_of_sum_leq_sum_of_projections (P P' : cost_structure H K') : ((P ⊞ P').extend_by_finite_type K).approximation_data_structure_inner_product_convergence (P.extend_by_finite_type K ⊞ P'.extend_by_finite_type K) := by
  refine .dominates_of_map id (fun ((b, k), k') => b.map (fun z => ((z, k), k')) fun z => ((z, k), k'))
    (fun a b => ?_) fun _ => le_rfl
  rcases a with a | a <;> rcases b with ⟨⟨b | b, _⟩, _⟩ <;> funext k x <;> simp [cost_structure.add]

variable (Y : cost_structure H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def partial_unit_update : cost_structure H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.extend_by_finite_type K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.comp_2 J).extend_by_finite_type K).T i b
  w := Sum.elim Y.w (Y.comp_2 J).w

theorem projection_containment : (partial_unit_update Y J).approximation_data_structure_inner_product_convergence (Y.extend_by_finite_type K ⊞ Y.comp_2 J) := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = .inl a then 1 else 0)
      fun i a' => (if a' = .inl (J i) then 1 else 0) - if a' = .inr i then 1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b ∧ c.1.2 = c.2 then 1 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0,
    fun a b k x => ?_, fun a a' h => ?_⟩
  · simp only [Fintype.sum_sum_type, mul_assoc, ← mul_sum]
    rcases a with a | i <;> rcases b with b | c <;> simp [partial_unit_update, cost_structure.add] <;>
      first
      | rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
      | rw [sum_eq_single ((b, k), k) (fun ⟨⟨_, _⟩, _⟩ _ _ => by grind) (by simp)]; simp
  · rcases a with a | i <;> rcases a' with a' | a' <;> simp_all [partial_unit_update, cost_structure.add]

variable {F : Flat} {h s G : ℝ}

theorem le_f_bound_combined_projection (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.comp_2 J).extend_by_finite_type K) (partial_unit_update Y J) := fun Z => by
  rw [one_mul]
  refine (ex_le_degree_filter F (partial_unit_update Y J ⊞ Z) (Sum.elim (Sum.elim 1 0) 1) (Sum.elim (Sum.elim 0 1) 0) 1
      (fun a b k x hx => ?_) hG).trans'
    (approximation_data_structure_inner_product_convergence.dominates_ex_le F (.dominates_of_map id id (fun a b => ?_) fun _ => le_rfl) hG) <;>
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try funext k x) <;>
    simp_all [partial_unit_update, cost_structure.add]

theorem up_one_order_equiv (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.comp_2 J).extend_by_finite_type K) (Y.extend_by_finite_type K ⊞ Y.comp_2 J) :=
  (le_f_bound_combined_projection Y J hG).le_right_embedding (projection_containment Y J) zero_le_one hG

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
