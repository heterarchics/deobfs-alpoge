import Proofs.homogeneous_transcendence_data
import Proofs.ultrafilter_limit_polynomials
import Proofs.height_bounds_log_height
set_option autoImplicit false

namespace homogeneous_limit_heights.GoodValuationFamily
open transcendence_bounded_freeness.GoodValuationFamily
open MvPolynomial Filter reduction_valuation_roth E291425

theorem lifted_data (σ : ultrafilter_limit_structure_reduction_valuation_roth) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, homogeneous_polynomial_data (M := M) weighted_sum_sieve_parameters_and_approximation δ e (n i)) :
    Nonempty (enriched_data σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, b, c⟩ := limit_polynomial_ideal_existence (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.rep_coe_eq_ultraproduct_valuation_measure, fun _ _ => Germ.coe_eq⟩ two n hn abs_log_height_nonneg A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, fun x h => a7 x fun P p => h p⟩, κ, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem subgroup_map : torus_shift_covering := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) |
        cost_structure Height.logHeight (term_app f.F) δ (1 * (n + 1)) x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    refine ⟨(Finset.range (d + 1)).sup B + 1 + 1, fun K _ _ f l => ?_⟩
    have q : B (Module.finrank ℚ K) ≤ _ := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))
    generalize (Finset.range (d + 1)).sup B = b at q
    refine (Set.encard_le_encard fun x hx => ?_).trans ((hB _ K _ inferInstance f rfl).trans (Nat.cast_le.2 (by omega)))
    replace hx : ((b + 1 + 1 : ℕ) : ℝ) * f.callahan_height x.rep ≤ 1 := hx
    obtain ⟨C, hC⟩ := implication_chain_3 two f x.rep
    refine cost_structure.mono Height.logHeight_nonneg (l := b + 1) (by omega) ⟨((b + 1 : ℕ) + 1) * C, fun n =>
      (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
    rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
    exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl
  obtain ⟨M, hM⟩ := schmidt_subspace_existence (k := dual_algebraic_closure_Q) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    lifted_data _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      refine hM δ n K f.F f.hom f.lie_module_property a _ _ Height.logHeight_nonneg (fun e L hL => ?_) b
      choose P poly_q lie_adjoint_and_bilinear_forms using hL
      refine (kigami_limit_function P poly_q).imp fun C hC x => ?_
      rw [show L (transcendence_bounded_freeness.GoodValuationFamily.to_function fun s j => e s (x j)) = _ from funext fun t => (lie_adjoint_and_bilinear_forms t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((valuation_prod_le_sum_coefficient_valuation_bounds _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => height_of_algebra_map_eq_logheight_div_rank (e s) x, Finset.sum_const, Finset.card_fin, ← a, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])⟩

end homogeneous_limit_heights.GoodValuationFamily
