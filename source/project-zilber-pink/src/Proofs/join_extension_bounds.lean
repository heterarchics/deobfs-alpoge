module

public import Proofs.extremal_quantity_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.theta_function_properties_trace_identities_and_valuation_bounds
variable {H : weighted_labeling_data} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def bound_two_a (K : Type) [Fintype K] (P : theta_function_properties_trace_identities_and_valuation_bounds H K') : theta_function_properties_trace_identities_and_valuation_bounds H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def sub_2 (Y : theta_function_properties_trace_identities_and_valuation_bounds H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : theta_function_properties_trace_identities_and_valuation_bounds H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem extend_preserves_join_inequality (P P' : theta_function_properties_trace_identities_and_valuation_bounds H K') : ((P ⊞ P').bound_two_a K).approximation_data_structure_inner_product_convergence (P.bound_two_a K ⊞ P'.bound_two_a K) := by
  refine .dominates_of_map id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

variable (Y : theta_function_properties_trace_identities_and_valuation_bounds H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def three_way_shifted_sum : theta_function_properties_trace_identities_and_valuation_bounds H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.bound_two_a K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.sub_2 J).bound_two_a K).T i b
  w := Sum.elim Y.w (Y.sub_2 J).w

theorem disjoint_union_bounded_by_join : (three_way_shifted_sum Y J).approximation_data_structure_inner_product_convergence (Y.bound_two_a K ⊞ Y.sub_2 J) := by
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

theorem disjoint_union_leq_join (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.sub_2 J).bound_two_a K) (three_way_shifted_sum Y J) := by
  intro Z
  let α : (three_way_shifted_sum Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (three_way_shifted_sum Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (approximation_data_structure_inner_product_convergence.ex_plus_one_le_2n_plus_51 F ?_ hG) (ex_le_degree_filter F (three_way_shifted_sum Y J ⊞ Z) α β 1 ?_ hG)
  · refine .dominates_of_map id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem main_conclusion_under_induction (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.sub_2 J).bound_two_a K) (Y.bound_two_a K ⊞ Y.sub_2 J) :=
  (disjoint_union_leq_join Y J hG).le_right_embedding (disjoint_union_bounded_by_join Y J) zero_le_one hG

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.theta_function_properties_trace_identities_and_valuation_bounds
