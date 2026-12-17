module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding

private theorem computable_iterated_apply_algebraic_independence_bounding {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  have h : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.2 (fun _ y => G y) p.1 :=
    Computable.nat_rec Computable.fst Computable.snd
      (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨n, b⟩ := p
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem computability_preservation_under_iteration_algebraic_independence_bounding : computability_preservation_algebraic_independence_bounding := fun G hG => by
  have hI := computable_iterated_apply_algebraic_independence_bounding hG
  have h_iterate_bound_15 : Computable fun b : ℕ => G^[99] b :=
    hI.comp ((Computable.const 99).pair Computable.id)
  exact (hI.comp (h_iterate_bound_15.pair Computable.id)).of_eq fun b => rfl

end bounded_height_framework.V.algebraic_independence_bounding
