import Proofs.prime_pullback_transcendence
import Proofs.squarefree_pull_divisibility
import Proofs.valuation_subring_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425 Matrix
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal Over valuation_ideal_condition)
noncomputable section

theorem main_conjecture_instance : main_conjecture_approximation_germ_main := by
  refine ⟨fun κ _ _ N f => ⟨fun p hp => ?_, fun a b h => relprime_preserved_under_injective_integral_map f.pull.toRingHom f.pull_map_injective f.pull_is_integral h⟩,
    fun κ Ω _ _ _ _ _ _ f _ x hx alg => ?_⟩
  · haveI := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    obtain ⟨q, hq, hq'⟩ := (Ideal.comap_isPrime f.pull.toRingHom (Ideal.span {p})).exists_mem_prime_of_ne_bot (by
      obtain ⟨χ, hm, h⟩ := f.pull_is_integral p
      obtain ⟨i, h1, h2⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hp.ne_zero (Ideal.mem_span_singleton_self p)
        hm.ne_zero h
      exact fun e => h1 (e.le h2))
    have h1 : p ∣ f.pull q := Ideal.mem_span_singleton.1 hq
    have h2 : ∀ a, p ∣ f.pull a ↔ q ∣ a := fun a => ⟨fun h => by_contra fun hn => hp.not_unit
      (relprime_preserved_under_injective_integral_map f.pull.toRingHom f.pull_map_injective f.pull_is_integral (hq'.irreducible.isRelPrime_iff_not_dvd.2 hn) h1 h),
      fun h => h1.trans (map_dvd _ h)⟩
    refine ⟨q, hq', fun h => ?_, h2⟩
    obtain ⟨U, hU, hU'⟩ := f.exists_U_dividing_pull h
    exact hU.val_aeval_dvd ((h2 U).1 hU')
  · obtain ⟨τ, hτ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (k := κ) (y := x) (y' := f.primrec_fst_of_tuple x) (by
      rw [witt_ideal, witt_ideal, (RingHom.injective_iff_ker_eq_bot _).1 hx, eq_comm, eq_bot_iff]
      exact fun A hA => (map_eq_zero_iff _ f.pull_map_injective).1 (hx.eq_zero_of_aeval_eq_zero _ ((f.pull_aeval_commute x A).trans hA)))
    refine ⟨τ, τ.bijective, fun l => ⟨hx, alg, ?_⟩⟩
    induction l with
    | zero => exact fun i => (aeval_X x i).symm
    | succ l ih =>
      intro i
      rw [pow_succ, AlgHom.mul_apply, show (τ : Ω →ₐ[κ] Ω) (x i) = aeval x (f.F i) from congrFun hτ i, comp_aeval_apply,
        funext ih]
      exact ((f.pow l).pull_aeval_commute x (f.F i)).symm

end
end height_chain_conjectures.approximation_germ_main
