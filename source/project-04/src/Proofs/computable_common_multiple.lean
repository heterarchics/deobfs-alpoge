import Mathlib
set_option autoImplicit false

namespace transcendence_main_conjectures.computable_transcendence_bounds
theorem iterate_lift_bounded {H : ℕ → ℕ → Prop} (mul : ∀ d m j, 0 < j → H d m → H d (j * m)) {f : ℕ → ℕ → ℕ} (cf : Computable₂ f)
    (hf : ∀ n, ∀ m > 0, (∀ d < n, H d m) → 0 < f n m ∧ H n (f n m)) : ∃ c : ℕ → ℕ, Computable c ∧ ∀ n, 0 < c n ∧ ∀ d ≤ n, H d (c n) := by
  obtain ⟨M, integer_matrix_to_complex, M0, bounded_integral_matrix⟩ : ∃ M : ℕ → ℕ, Computable M ∧ M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨_, Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => f p.1 p.2 * p.2) Computable.id (Computable.const 1) (Computable₂.comp Primrec.nat_mul.to_comp
      (cf.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)) (Computable.snd.comp Computable.snd)).to₂, rfl, fun _ => rfl⟩
  have a : ∀ n, 0 < M n ∧ ∀ d < n, H d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨pair_zero_eq_encode_decode_state, h⟩ := hf n _ ih.1 ih.2
      rw [bounded_integral_matrix]
      refine ⟨Nat.mul_pos pair_zero_eq_encode_decode_state ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact mul d _ _ pair_zero_eq_encode_decode_state (ih.2 d o)
      · rw [mul_comm]
        exact mul d _ _ ih.1 h
  exact ⟨fun n => M (n + 1), integer_matrix_to_complex.comp Computable.succ, fun n => ⟨(a _).1, fun d o => (a _).2 d (Nat.lt_succ_of_le o)⟩⟩
end transcendence_main_conjectures.computable_transcendence_bounds
