import Mathlib

set_option autoImplicit false
namespace transcendence_main_conjectures.computable_field_resolution
open Filter Nat.Partrec.Code
theorem computable_function_approximation (E : ℕ → ℕ) (h : Computable E) : ∃ R : ℕ → ℕ → ℕ, Primrec₂ R ∧ ∀ b, (∀ n, R n b = 0 ∨ R n b = E b + 1) ∧ ∀ᶠ n in atTop, R n b = E b + 1 := by
  obtain ⟨c, e⟩ := exists_code.1 (Partrec.nat_iff.1 h.partrec)
  have m : ∀ x b, x ∈ eval c b ↔ x = E b := fun x b => by rw [e]; exact Part.mem_some_iff
  refine ⟨fun n b => Encodable.encode (evaln n c b), Primrec.encode.comp (primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd)), fun b => ⟨fun n => ?_, ?_⟩⟩
  · rcases (evaln n c b).eq_none_or_eq_some with q | ⟨x, q⟩
    exacts [.inl (congrArg Encodable.encode q), .inr ((congrArg Encodable.encode q).trans (congrArg (· + 1) ((m x b).1 (evaln_sound q))))]
  · obtain ⟨k, q⟩ := evaln_complete.1 ((m _ b).2 rfl)
    exact (eventually_ge_atTop k).mono fun n l => congrArg Encodable.encode (evaln_mono l q : evaln n c b = some (E b))
end transcendence_main_conjectures.computable_field_resolution
