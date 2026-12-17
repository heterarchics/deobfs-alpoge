module
public import Proofs.witt_vector_divisibility_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

namespace witt_eval_coeff_zero_commute

theorem witt_vector_eval2_coeff_zero_witt_eval_coeff_zero_commute {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem ev_coeff_zero_commutes_with_eval (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => teichm_ller_lift p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, witt_vector_eval2_coeff_zero_witt_eval_coeff_zero_commute, ← AlgHom.coe_toRingHom, hom_eval₂, MvPolynomial.eval,
    coe_eval₂Hom, witt_vector_eval2_coeff_zero_witt_eval_coeff_zero_commute]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [teichm_ller_lift, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply, AlgHom.coe_toRingHom]
    exact aeval_X _ _

end witt_eval_coeff_zero_commute

open witt_eval_coeff_zero_commute in
theorem witt_vector_nonvanishing_denominator : witt_eval_coeff_zero_commute := by
  intro p _ K _ n α β den x hn hx scaled_eval_bound
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) scaled_eval_bound
  rw [witt_denominator_power, map_pow, ev_coeff_zero_commutes_with_eval p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
