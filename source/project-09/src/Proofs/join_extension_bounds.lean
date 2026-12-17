module

public import Proofs.tensor_restriction_height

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

@[reducible] def sub_2 (Y : cost_structure H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : cost_structure H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem extend_preserves_join_inequality (P P' : cost_structure H K') : ((P ⊞ P').extend_by_finite_type K).approximation_data_structure_inner_product_convergence (P.extend_by_finite_type K ⊞ P'.extend_by_finite_type K) := by
  refine .approx_intro id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

variable (Y : cost_structure H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def triangular_map : cost_structure H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.extend_by_finite_type K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.sub_2 J).extend_by_finite_type K).T i b
  w := Sum.elim Y.w (Y.sub_2 J).w

theorem disjoint_union_bounded_by_join : (triangular_map Y J).approximation_data_structure_inner_product_convergence (Y.extend_by_finite_type K ⊞ Y.sub_2 J) := by
  classical
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.sub_2 J).w (ite_ne_right_iff.1 h).1).ge

variable {F : Flat} {h s G : ℝ}

theorem disjoint_union_leq_join (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.sub_2 J).extend_by_finite_type K) (triangular_map Y J) := by
  intro Z
  let α : (triangular_map Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (triangular_map Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (approximation_data_structure_inner_product_convergence.ex_upper_bound_probabilistic_independence_bounds_2 F ?_ hG) (restrict_tensor_exterior_bound F (triangular_map Y J ⊞ Z) α β 1 ?_ hG)
  · refine .approx_intro id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem iterated_frobenius (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.sub_2 J).extend_by_finite_type K) (Y.extend_by_finite_type K ⊞ Y.sub_2 J) :=
  (disjoint_union_leq_join Y J hG).Le_of_dominating_right (disjoint_union_bounded_by_join Y J) zero_le_one hG

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
