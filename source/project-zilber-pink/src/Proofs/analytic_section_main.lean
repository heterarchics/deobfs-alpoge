import Proofs.transfer_structure_congruence
import Proofs.adjoint_trace_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Module almost_complex_lattice_automorphic.L

theorem l_fixes_vector_c : uniform_scaling_bound := fun A _ B ρ s p i h => by
  have nn : ∀ x, 0 ≤ B x x := fun x => by
    by_cases e : x = 0
    · simp [e]
    · exact (p x e).le
  have k : ∀ (n : ℕ) x, B x x < n → ρ x = x := fun n => by
    induction n with
    | zero => exact fun x a => absurd (nn x) (by simpa using a)
    | succ n ih =>
      intro x a
      obtain ⟨y, e⟩ := h x
      by_cases z : y = 0
      · rwa [z, smul_zero, sub_eq_zero] at e
      have e1 := congrArg (fun t => B t t) e
      have e2 := nn (ρ x + x)
      have g_inverse_lipschitz := congrArg (fun t => B t y) e
      have eventually_property_c_at_top := i x x
      have bounded_height_and_index_main_implication := p y z
      have nonzero_weight_existence_main_implication_chains_2 := s x (ρ x)
      simp only [map_sub, map_add, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_succ] at e1 e2 g_inverse_lipschitz a
      have h_weight_2 := i x y
      rw [ih y (by omega)] at h_weight_2
      omega
  exact fun x => k ((B x x).toNat + 1) x (by have := nn x; omega)

end almost_complex_lattice_automorphic.transfer_structure_congruence
