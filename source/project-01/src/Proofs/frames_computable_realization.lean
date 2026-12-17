import Proofs.modular_form_existence

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

theorem frames_implies {β : ℕ → ℕ} (frames : motive_exists_character_and_torsion_finiteness) (h : computable_characteristic_bound β) : is_quasi_polarizable_by β := by
  refine h.imp fun H h => ⟨h.1, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨χ, hχ⟩ := (frames K).1
  obtain ⟨E, hE, inv⟩ := h.2 n K A e g F a b c d χ hχ
  exact F.finite_ball_covering hχ hE (Nat.factorial_ne_zero _) inv

end matrix_quadratic_forms_2
