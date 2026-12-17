module
public import Proofs.algebraic_height_bounds_4
public import Mathlib.Computability.Partrec

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

private theorem computable_iterated_apply_algebraic_height_bounds_2 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  refine (Computable.nat_rec (g := Prod.snd) (h := fun _ q => G q.2) Computable.fst
    Computable.snd (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun ⟨n, b⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G n b).symm

theorem computability_of_height_derived_functions : computability_of_height_functions := by
  intro G hG
  have hI := computable_iterated_apply_algebraic_height_bounds_2 hG
  exact ⟨fun k => hI.comp ((Computable.const _).pair Computable.id),
    hI.comp ((hI.comp ((Computable.const 99).pair Computable.id)).pair Computable.id)⟩

end valuation_height_bounds_4.algebraic_height_bounds
