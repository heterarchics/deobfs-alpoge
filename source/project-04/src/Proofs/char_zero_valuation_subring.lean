import Proofs.good_valuation_family
import Proofs.valuation_eval_hom
import Proofs.irreducible_mod_p_transfer
set_option autoImplicit false

noncomputable section
namespace transcendence_bounded_freeness.char_zero_reduction_valuation
open IsLocalRing Filter reduction_valuation_roth E291425 transcendence_bounded_freeness.char_zero_reduction_valuation.M
open transcendence_bounded_freeness.dual_pair_separation (reduction_mod_W)
open transcendence_bounded_freeness.dual_pair_separation.M (lift_nonzero_map residue_coeq mem_2 reduction_map_adjoin_preserved residue_linear_independence)
theorem M.irreducible_mod_p_conjecture_foundations {V : ℕ → ValuationSubring dual_algebraic_closure_Q} (hV : ∀ p : ℕ, p.Prime → (V p).valuation p < 1) : eventually_irreducible_mod_p_lift V := fun σ _ P i => by
  have := Fintype.ofFinite σ
  obtain ⟨n, n0, h⟩ := irreducible_preserved_under_specialization i
  refine (eventually_gt_atTop n).mono fun p l q t e => ?_
  obtain ⟨t', e1, e2⟩ := exists_lift_and_reduce_polynomial (V p) P fun m => by rw [← e, MvPolynomial.coeff_map]; exact (t.coeff m).2
  rw [MvPolynomial.map_injective _ Subtype.val_injective (e.trans e1.symm), e2]
  exact h p q (Nat.not_dvd_of_pos_of_lt n0 l) _ (hV p q)
theorem M.m_theorem (k K : Type) [Field k] [Field K] [Algebra k K] [r : good_ring k K] : finite_gen_and_algebraic_trivial k K := ⟨r.fg, r.reg⟩
theorem char_zero_algebraic_extension {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] : exists_reduction_family k := by
  obtain ⟨_, V, _, _, hV⟩ := main_extension_construction k
  refine ⟨fun K _ _ => epsilon_choice_compatible_valuation k V K, lift_nonzero_map (.of_forall fun p q => (epsilon_choice_satisfies_compatible finite_gen_and_algebraic_trivial_self q (hV p q)).1.lt),
    fun K _ _ _ a => lift_nonzero_map ((mem_2 (finite_and_transcendence_basis (m_theorem k K)).2 a).mono fun p h q => h _ (epsilon_choice_satisfies_compatible (m_theorem k K) q (hV p q)).1),
    fun K K' _ _ _ _ _ _ α => lift_nonzero_map ((epsilon_choice_comap_algebra_map (m_theorem k K) (irreducible_mod_p_conjecture_foundations hV) (m_theorem k K') α).mono fun p h q => h q (hV p q)),
    fun K K' ι _ _ _ _ _ _ _ _ _ g hg => lift_nonzero_map ?_, fun K ι _ _ _ _ z hz => lift_nonzero_map ?_⟩
  · obtain ⟨f, b⟩ := finite_and_transcendence_basis (m_theorem k K')
    have := Fintype.ofFinite ι
    filter_upwards [valuation_bound_linear_independent (m_theorem k K') (irreducible_mod_p_conjecture_foundations hV) b (m_theorem k K) hg, eventually_all.2 fun i => mem_2 b (g i)] with p h m q o
    have G := epsilon_choice_satisfies_compatible (m_theorem k K') q (hV p q)
    lift g to ι → epsilon_choice_compatible_valuation k V K' p using fun i => m i _ G.1
    exact Fintype.linearIndependent_iff.2 fun c e => residue_linear_independence o.monomial_X_mul_ball_containment.1 (β := o.β) (fun a k => ((congrArg o.β (residue_coeq _ a)).symm.trans
      (o.monomial_X_mul_ball_containment.2 a)).trans (residue_coeq _ ⟨_, k⟩)) (fun c _ l i => (h _ G c i).trans_lt l) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (residue_coeq _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := finite_and_transcendence_basis (m_theorem k K)
    filter_upwards [reduction_map_adjoin_preserved b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (epsilon_choice_satisfies_compatible (m_theorem k K) q (hV p q)).1
    lift z to ι → epsilon_choice_compatible_valuation k V K p using h.mem
    rw [show (reduction_mod_W (epsilon_choice_compatible_valuation k V K p) ∘ fun i => (z i : K)) = _ from funext fun i => residue_coeq _ (z i)]
    let _ : Algebra (ResidueField (epsilon_choice_compatible_valuation k V k p)) (ResidueField (epsilon_choice_compatible_valuation k V K p)) := o.β.toAlgebra
    exact residue_algebraic_independent h _
end transcendence_bounded_freeness.char_zero_reduction_valuation
