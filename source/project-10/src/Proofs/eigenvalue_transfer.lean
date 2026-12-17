import Proofs.bounded_covering_transcendence
import Proofs.sz_bound_cardinality
import Proofs.schwarz_lemma_p_adic

namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter

theorem nat_property_transfer_eigenvalue_invariance (a : ℕ) (h : weighted_degree_support.auxiliary_vanishing_condition_B weighted_degree_support.bound_d_n_M) : @galois_ring_of_integers (sz_bound_construct a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (weighted_degree_support.bound_d_n_M d n M) (scaled_recursive_bound d n M) with hle | hle
  · simpa only [size_bound_class.clamped_quantized_step, min_eq_left hle] using h d n M
  · simpa only [size_bound_class.clamped_quantized_step, min_eq_right hle] using coeff_succ_of_x_sq_minus_x_times_q_identity d n M

theorem opaque_property_implication (h : cardinality_bounded_property) : eventually_rat_approximation_pow4.main_implication_final := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := sz_bound_construct a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine bounded_covering_property_transcendence_size_parameter (nat_property_transfer_eigenvalue_invariance a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (diagram_energy_bounds ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
