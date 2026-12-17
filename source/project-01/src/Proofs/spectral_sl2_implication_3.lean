import Proofs.local_analytic_factorization
import Proofs.quotient_eval_analytic
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem implication_chain_spectral_sl2_analytic_4 : full_hypothesis_bundle_spectral_sl2_analytic → cramer_determinant_formula → invertible_matrix_section_property := by
  intro o t1 σ J J' G G' P Z ε hP pj g g_at_base
  have cl := o.trace_product_vanishing_contraction σ.N' J' G'
  have h_in_closure_4 := o.trace_product_vanishing_contraction σ.N J G
  have k := fun x (m : x ∈ span_set G') => hP.matrix_factorization_consequence ℂ (RingHom.id ℂ) x ((cl _).1.2 m)
  refine ⟨?_, fun e he => ?_⟩
  · choose x m hx using fun z : Z.M => pj.lines.2.le ⟨z, rfl⟩
    choose B hB using fun z => (k _ (m z)).1
    refine ⟨fun i z => proj_comp_distrib (g *ᵥ P.scaled_y0 (RingHom.id ℂ) (B z) (x z) i), fun x' m' β z i h0 e => ?_⟩
    obtain ⟨a, a0, e1⟩ := (((cl _).2.2.2.1 m'.1).2.2 _ (m z).1).1 (e.symm.trans (hx z).symm)
    have h1 := (bounded_height_and_index.hom hP h0 a0).1
    have e2 : P.scaled_y0 (RingHom.id ℂ) β (a • x') i = P.scaled_y0 (RingHom.id ℂ) β x' i :=
      funext fun j => bounded_height_and_index.successor_via (((hP.hom β).2.2 i).2 j) (hP.hom β).1 a0 x'
    rw [← e1] at h1 e2
    obtain ⟨t, ht⟩ := (((k _ (m z)).2 β h1).2 _ (hB z)).1 i
    have t0 : t ≠ 0 := fun t0 => (((k _ (m z)).2 _ (hB z)).1 i).1 (by rw [ht, t0, zero_smul])
    dsimp only
    rw [ht, mulVec_smul, (h_in_closure_4 _).2.2.1 t t0, e2]
  have key : ∀ (c : refined_local_solution_data (σ.r * σ.n) Z.M) p x β i, complex_differentiable_chart c → sieve_parameter_conditions G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      local_analytic_factorization_spectral_sl2_analytic (e i) c (fun y => g *ᵥ P.scaled_y0 (RingHom.id ℂ) β (p y) i) x := fun c p x β i hc hp h0 => by
    refine ⟨hc, hp.1, ?_⟩
    filter_upwards [hp.2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (bounded_height_and_index.eval_analytic_at _ _)
      hp.2.self_of_nhds.1.1).continuousAt.eventually_ne h0] with y u n1
    refine ⟨((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp
      (((t1 σ J J' G G' P Z ε hP pj).2.2 p y β u.1.1 n1).1 i), fun z => (((k _ u.2.1).2 β n1).1 i).1 ?_,
      (he _ u.2.1 β _ i n1 u.2.2.1.symm).symm⟩
    exact Matrix.eq_zero_of_mulVec_eq_zero g_at_base z
  refine ⟨fun i x => ?_, key⟩
  obtain ⟨p, hp⟩ := (pj.c_prime_is_valid _).1 (Z.c_prime_is_valid x) x (mem_chart_source _ x)
  obtain ⟨β, h0⟩ := (k _ hp.2.self_of_nhds.2.1).1
  exact ⟨_, _, key _ p x β i (Z.c_prime_is_valid x) hp h0⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
