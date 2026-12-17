module
public import Proofs.germ_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem

namespace size_log_monotonicity

private theorem size_monotone_size_log_monotonicity {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' := by
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem log_nonneg_of_ge_two {X : ℕ} (hX : 2 ≤ X) : 0 ≤ Real.log X :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))

private theorem mul_le_of_le_of_nonneg_size_log_monotonicity {n N : ℕ} {t : ℝ} (h : n ≤ N) (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ (N : ℝ) * t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht

private theorem predicate_monotone_in_k {ι : Type} {k k' Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ} (hk : k ≤ k')
    (h : bounded_height_framework_2.height_bound_algebraic_independence k Q J H) : bounded_height_framework_2.height_bound_algebraic_independence k' Q J H :=
  ⟨h.1.trans hk, h.2⟩

end size_log_monotonicity

open size_log_monotonicity in
theorem bound_propagation_under_substitution_height_bound_roth_theorem_2 : size_log_monotonicity := by
  intro F _ 𝒢 a X L L' J hD
  obtain ⟨_, _, _, hX, m, hm, hH⟩ := hD
  have nonvanishing_log_representation := log_nonneg_of_ge_two hX
  refine ⟨?_, fun a₁ L₁ L₁' hs ha hL hL' ↦ ⟨hs, ha, hL, hX, m, ?_, ?_⟩⟩
  · exact (mul_le_of_le_of_nonneg_size_log_monotonicity (Nat.pow_le_pow_left (by omega) _) nonvanishing_log_representation).trans hm
  · exact (mul_le_of_le_of_nonneg_size_log_monotonicity (Nat.pow_le_pow_right (by omega) (size_monotone_size_log_monotonicity hL')) nonvanishing_log_representation).trans hm
  · exact fun H kernel_nonzero height_and_eval_zero ↦ hH H kernel_nonzero (predicate_monotone_in_k (size_monotone_size_log_monotonicity hL') height_and_eval_zero)

end bounded_height_framework_2.V.height_bound_roth_theorem
