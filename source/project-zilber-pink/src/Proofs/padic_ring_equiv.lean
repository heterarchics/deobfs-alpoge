import Proofs.adjugate_det_spectral
import Proofs.invariant_complement

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.spectral_decomposition_core.bounded_integral_element_bounds
open Matrix

open Cardinal in
theorem lift_map_ring_equiv_compat (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (Cardinal.eq.1 (mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] _).injective)
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le ?_ aleph0_le_continuum)
    exact mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
theorem pair_shift : extension_rank_statement := fun ℓ _ => (lift_map_ring_equiv_compat ℓ).elim fun e => ⟨e.symm.toRingHom.comp (algebraMap _ _), fun z =>
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[ℓ]) (e z)).imp fun p h => ⟨h.1, by
    rw [← e.symm_apply_apply z]
    exact (p.hom_eval₂ _ e.symm.toRingHom _).symm.trans ((congrArg e.symm h.2).trans (map_zero _))⟩⟩

theorem torus_integral : cardinality_bound_surjective := fun ℓ _ j n H h k W st => by
  obtain ⟨W', c, s⟩ := k (Submodule.span ℂ ((j ∘ ·) '' W)) (by rintro _ ⟨g, m, rfl⟩; exact matrix_preserves_spanned_submodule j (st g m.1))
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := hensel_lemma_style j c
  have z : ∀ (g : H) a b, ‖g.1 a b‖ ≤ 1 := fun g a b => ((h _ g.2).1 a b).trans_eq (by simp)
  refine step_mean (fun g m => (h g m).2) st q_bracket_bound pm_identity (fun g a b => PadicInt.toZModPow 2 (⟨_, z g a b⟩ : ℤ_[ℓ])) fun g g' e => ?_
  obtain ⟨w, m, i⟩ := (h _ g'.2).2
  rw [inv_eq_left_inv i]
  have t := H.mul_mem g.2 m
  refine ev_negation_identity _ (st _ t) (s _ ⟨_, ⟨t, ?_⟩, rfl⟩)
  rw [← mul_eq_one_comm.1 i, ← sub_mul]
  refine p_adic_valuation_bound_spectral_decomposition_core.mul (a := 2) (fun a b => ?_) (h w m).1
  exact (PadicInt.norm_le_pow_iff_mem_span_pow (⟨_, z g a b⟩ - ⟨_, z g' a b⟩) 2).2
    ((PadicInt.ker_toZModPow 2).le ((RingHom.sub_mem_ker_iff _).2 (congrFun₂ e a b)))

end almost_complex_lattice_automorphic.spectral_decomposition_core.bounded_integral_element_bounds
