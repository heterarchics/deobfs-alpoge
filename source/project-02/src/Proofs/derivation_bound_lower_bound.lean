module
public import Proofs.pls_shifted_van_der_corput

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence bounded_height_framework.V.algebraic_independence_bounding

namespace g_lower_bound

private theorem g_is_at_least_one {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 1 ≤ G b :=
  (Nat.one_le_pow _ _ (by omega)).trans (hG.2 b)

end g_lower_bound

open g_lower_bound in
theorem pls_implies_shifted_van_der_corput_instance : pls_implies_shifted_van_der_corput := by
  intro h_intro_var_13 G d hG hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ hd x v h0 det_bound_divisibility frame_derivative_formula h_weight_cond
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : bounded_height_framework.V.pls_height_bound_system.height_bounded_by S d (1 / (n + 1)) (G (n + d)) (G (n + d)) :=
    h_intro_var_13 S d _ _ _ (by positivity) (g_is_at_least_one hG _) (Nat.cast_nonneg _)
      fun lead hlead => hN S lead n d hlead hn hρ
  exact hB F hd x v ⟨h0, det_bound_divisibility, frame_derivative_formula, h_weight_cond⟩

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
