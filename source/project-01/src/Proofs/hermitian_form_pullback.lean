import Proofs.valuation_trace_bounds
import Proofs.valuation_transcendence_3

set_option autoImplicit false
namespace derivation_approximation_framework.valuation_approximation_main
open MvPolynomial

theorem fin (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (adjugate_times_eval : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (tag_of : derivation_approximation_framework.uniform_bounded_property) : derivation_approximation_framework.exists_torsion_bound := by
  intro Ω R _ _ _ _ _ κ _ _ y D f
  refine integral_closure_span_bound (fun O i t o q z p => ?_) main_result_6_2 adjugate_times_eval eta tag_of f
  have p' : O.valuation (Function.update y i t i) < 1 := by rwa [Function.update_self]
  have q' : ∀ P : MvPolynomial κ Ω, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update y i t) P) = 1 := fun P n v => by
    refine Eq.trans (congrArg _ ?_) (q P n v)
    rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun j m _ => Function.update_of_ne (fun e : j = i => v (e ▸ m)) _ _) rfl
  refine ⟨(is_unit_of_is_unit_submodule (O := O) (i := i) (fun c => ?_) (fun j => ?_) (by rwa [Function.update_self]) p' fun P n => ?_).isTranscendenceBasis_of_trdeg_le_of_finite
    f.tb.cardinalMk_eq_trdeg.ge, p', q'⟩
  · have h := o (C c)
    rwa [aeval_C, O.valuation_le_one_iff] at h
  · by_cases n : j = i
    · rw [n]
      exact (O.valuation_le_one_iff _).1 p'.le
    · have h := o (X j)
      rw [Function.update_of_ne n]
      rwa [aeval_X, O.valuation_le_one_iff] at h
  · have h := q' (rename Subtype.val P) (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, e⟩ := mem_vars_rename _ _ m
      exact j.2 e
    rwa [aeval_rename] at h

end derivation_approximation_framework.valuation_approximation_main
