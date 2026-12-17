import Proofs.transcendence_bounded_freeness_7
import Proofs.vanishing_ideal_evaluation
set_option autoImplicit false

namespace transcendence_bounded_freeness.GoodValuationFamily
open MvPolynomial Filter reduction_valuation_roth E291425

theorem lifted_data (σ : ultrafilter_limit_structure_reduction_valuation_roth) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, homogeneous_polynomial_data dual_algebraic_closure_Q M δ e (n i)) :
    Nonempty (enriched_data σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, b, c⟩ := ultraproduct_structure_polynomial_tools.lifted_data (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.rep_coe_eq_ultraproduct_valuation_measure, fun _ _ => Germ.coe_eq⟩ two n hn A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, fun x h => a7 x fun P p => h p⟩, κ, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem subgroup_map : torus_shift_covering := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | f.exterior_clifford_module_structure x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    exact ⟨(Finset.range (d + 1)).sup B, fun K _ _ f l => (hB _ K _ inferInstance f rfl).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))))⟩
  obtain ⟨M, hM⟩ := schmidt_subspace_existence (k := dual_algebraic_closure_Q) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    lifted_data _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      exact hM δ n K f.F f.hom f.lie_module_property a b)⟩

end transcendence_bounded_freeness.GoodValuationFamily
