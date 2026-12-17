import Mathlib

namespace galois_stabilizer_arithmetic

open Height
section Jacobian
variable {Ω : Type} [Field Ω]

def stabilizer_of_fixed_point (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure ℚ

abbrev intermediate_field_Q_galois_stabilizer_arithmetic := IntermediateField ℚ algebraic_closure_Q_galois_stabilizer_arithmetic

noncomputable abbrev stabilizer_of_intermediate_field (k : intermediate_field_Q_galois_stabilizer_arithmetic) := stabilizer_of_fixed_point (k : Set algebraic_closure_Q_galois_stabilizer_arithmetic)

def p_adic_power_condition {p : ℕ} [Fact p.Prime] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (q : ℕ) (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def exists_large_prime_power_condition (m : ℕ) (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), m < p ∧ p_adic_power_condition e 1 g

def finitely_generated_stabilizer {k : intermediate_field_Q_galois_stabilizer_arithmetic} (N : Subgroup (stabilizer_of_intermediate_field k)) : Prop :=
  ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end galois_stabilizer_arithmetic
