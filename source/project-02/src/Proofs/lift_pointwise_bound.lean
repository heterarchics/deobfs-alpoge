module

public import Proofs.height_bound_conjecture_4
public import Proofs.bounded_degree_system

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
open elimination_height_bounds bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence

private theorem lift_succ_le {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have fiber_product_construction : id ≤ G := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2)).le.trans (hG.1.2 c) |>.trans' (by simp)
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le fiber_product_construction 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hG.2 b

theorem implication_chain_step_6_instance : bounded_height_lift := by
  intro step_bound_transfer G G' hG hN n σ ν B _ _ _ _ _ _ β ρ hcard h_j_bound_5 F _ _ x v h0 det_bound_divisibility h_matrix_identity_2 htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (h_j_bound_5 i).1 }
  have hS : S.height_bounded_by (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    step_bound_transfer S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hG.1.2 n))
      (fun _ => by positivity) fun lead hlead => hN S lead n hlead hcard h_j_bound_5
  exact hS.mono (C' := fun d => (G' (n + d) : ℝ)) (lift_succ_le hG n)
    (fun d => by exact_mod_cast lift_succ_le hG (n + d)) F x v ⟨h0, det_bound_divisibility, h_matrix_identity_2, htan⟩

end bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
