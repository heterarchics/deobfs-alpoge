import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.nat_arith_computable
import Proofs.lattice_isogeny_structure

namespace divisibility_constraints_full.H

open NumberField galois_stabilizer_arithmetic axiom_bundle Matrix Complex

def computable_and_monotone (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem computable_monotone_unbounded_modular_forms_cones_isogenies.lift_mv_poly (h : computable_monotone_unbounded_modular_forms_cones_isogenies f) : computable_and_monotone f := ⟨h.1, h.2.1⟩

theorem constant_is_computable_monotone (k : ℕ) : computable_and_monotone fun _ => k := ⟨.const _, monotone_const⟩

theorem identity_is_computable_monotone : computable_and_monotone fun n => n := ⟨.id, monotone_id⟩

theorem computable_and_monotone.add (h : computable_and_monotone f) (k : computable_and_monotone g) : computable_and_monotone fun n => f n + g n := ⟨nat_computable_arithmetic.completion_additive h.1 k.1, h.2.add k.2⟩

theorem computable_and_monotone.mul (h : computable_and_monotone f) (k : computable_and_monotone g) : computable_and_monotone fun n => f n * g n :=
  ⟨nat_computable_arithmetic.mu_smul h.1 k.1, fun _ _ e => Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem computable_and_monotone.pow (h : computable_and_monotone f) (k : computable_and_monotone g) : computable_and_monotone fun n => (f n + 1) ^ g n :=
  ⟨nat_computable_arithmetic.computable_pow_bounded_height_framework (nat_computable_arithmetic.completion_additive h.1 (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (k.2 e))⟩

theorem computable_and_monotone.comp (h : computable_and_monotone f) (k : computable_and_monotone g) : computable_and_monotone fun n => f (g n) := ⟨h.1.comp k.1, h.2.comp k.2⟩

theorem computable_monotone_unbounded_modular_forms_cones_isogenies.at (h : computable_monotone_unbounded_modular_forms_cones_isogenies f) (k : computable_and_monotone g) : computable_and_monotone fun n => f (g n) := h.lift_mv_poly.comp k

theorem computable_and_monotone.tuple_x (h : computable_and_monotone f) (k : ∀ n, n < f n) : computable_monotone_unbounded_modular_forms_cones_isogenies f := ⟨h.1, h.2, k⟩

theorem computable_and_monotone.shifted_computable_monotone_is (h : computable_and_monotone f) : computable_monotone_unbounded_modular_forms_cones_isogenies fun n => f n + n + 1 :=
  ((h.add identity_is_computable_monotone).add (constant_is_computable_monotone 1)).tuple_x fun n => by omega

variable {L : field_structure_def} [NumberField L] {m n : ℕ}
end divisibility_constraints_full.H
