import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.lattice_isogeny_structure

namespace divisibility_constraints_full.H

open NumberField galois_stabilizer_arithmetic axiom_bundle Matrix Complex
open ring_automorphism_lifting.K (V extended_index_type_sieve_bilinear_intersection_axioms symmetric_positive_definite_imaginary relation_data_fast_growing_bounds_algebraic sqrt_eight_lambda_eta scaled_y0 lattice_span sym affine_transform to_int_finsupp ex structure_differentiable_at_zero)

theorem computable_function_dominated_by_monotone {Φ : ℕ → ℕ} (h : Computable Φ) : ∃ Ψ, computable_monotone_unbounded_modular_forms_cones_isogenies Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end divisibility_constraints_full.H
