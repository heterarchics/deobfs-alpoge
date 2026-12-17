module
public import Proofs.fast_growing_dependence_bounds
public import Mathlib.Computability.Partrec

@[expose] public section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
open bounded_height_framework_2.V.primcodable_structure

theorem iterated_computable_is_computable {G : ℕ → ℕ} (hG : Computable G) : Computable fun x : ℕ × ℕ => G^[x.1] x.2 := by
  have h : Computable fun x : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) x.2 (fun _ IH => G IH) x.1 :=
    Computable.nat_rec Computable.fst Computable.snd (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun ⟨n, b⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem computability_preservation_under_iteration_ring_localization_derivation : computability_preservation_algebraic_independence_bounding := by
  intro G hG
  have h := iterated_computable_is_computable hG
  exact (h.comp ((h.comp ((Computable.const 99).pair Computable.id)).pair Computable.id)).of_eq
    fun _ => rfl

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
