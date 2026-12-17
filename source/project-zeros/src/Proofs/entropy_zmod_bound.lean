module
public import Proofs.mollifier_step_functions
public import Proofs.zmod_lift_independence

@[expose] public section

namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem entropy_bound_log_q {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) (d : ℕ) :
    H (fun ω => (X ω).val / d) ≤ Real.log q := by
  have hL : Loc X := hX.1
  have h1 : H (fun ω => (X ω).val / d) ≤ H X := entropy_deterministic_map hL (by intro ω ω' h; simp only [h])
  have h2 : H X ≤ Real.log (Fintype.card (ZMod q)) := entropy_upper_bound_log_card hL
  rw [ZMod.card] at h2
  exact h1.trans h2

end additive_combinatorics_sieve
