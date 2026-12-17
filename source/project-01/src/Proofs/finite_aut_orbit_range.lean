import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.complex_exp_nat_power
import Proofs.galois_stabilizer_p_adic
import Proofs.algebraically_closed_field_iso
import Proofs.symplectic_complex_fundamentals

namespace ring_automorphism_lifting.K

open Complex ComplexConjugate
open galois_stabilizer_arithmetic MvPolynomial
variable {κ N : ℕ} {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem finite_ring_aut_orbit_implies_in_range {x : ℂ}
    (h : {y | ∃ ψ : RingAut ℂ, (∀ a, ψ (ι a) = ι a) ∧ y = ψ x}.Finite) : x ∈ ι.range := by
  let := ι.toAlgebra
  by_contra hx
  obtain ⟨ψ, h1, h2⟩ := transcendental_shift_automorphism_complex_exponential_fundamentals (k := algebraic_closure_Q_galois_stabilizer_arithmetic) (a := x) fun ha =>
    hx (minpoly.mem_range_of_degree_eq_one algebraic_closure_Q_galois_stabilizer_arithmetic x
      (IsAlgClosed.degree_eq_one_of_irreducible algebraic_closure_Q_galois_stabilizer_arithmetic (minpoly.irreducible ha.isIntegral)))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + n)
    (fun a b e => by simpa using e) (fun n => ?_) h
  induction n with
  | zero => exact ⟨1, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨χ, c1, c2⟩ := ih
    refine ⟨χ.trans ψ, fun a => (congrArg ψ (c1 a)).trans (h1 a), ?_⟩
    rw [RingEquiv.trans_apply, ← c2, map_add, h2, map_natCast]
    push_cast
    ring

end ring_automorphism_lifting.K
