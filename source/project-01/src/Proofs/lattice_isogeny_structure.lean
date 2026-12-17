import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.computable_function_closure
import Proofs.additive_spec_hom
import Proofs.symplectic_complex_fundamentals

namespace divisibility_constraints_full.H

open NumberField galois_stabilizer_arithmetic axiom_bundle Matrix Complex
open ring_automorphism_lifting.K (V extended_index_type_sieve_bilinear_intersection_axioms symmetric_positive_definite_imaginary relation_data_fast_growing_bounds_algebraic sqrt_eight_lambda_eta scaled_y0 lattice_span sym affine_transform)

def computable_monotone_unbounded_modular_forms_cones_isogenies (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

def minimal_prime_property {E ι : Type} [AddCommGroup E] [Module ℂ E] (U : Set E) (g : E → ι → ℂ) (C : ℕ) : Prop :=
  ∀ (k r : ℕ) (P : Fin r → MvPolynomial ι ℂ), (∀ a, (P a).IsHomogeneous k) →
    LinearIndependent ℂ (fun a (u : U) => MvPolynomial.eval (g u) (P a)) →
      r ≤ (C * (k + 1)) ^ Module.finrank ℂ E

def ext {E ι : Type} (F : E → ℂ) (g : E → ι → ℂ) (u : E) (o : Option ι) : ℂ := o.elim (F u) (g u)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure lattice_structure (N : ℕ) (T : V ν →ₗ[ℝ] V ν) (Ω Ω' u : Matrix ν ν ℂ) : Prop where
  ne : N ≠ 0
  sym : ∀ a b, sym (T a) (T b) = sym a b
  affine_transform : ∀ a, affine_transform Ω' (T a) = u *ᵥ affine_transform Ω a
  int : ∀ l, ∃ l', (N : ℝ) • T (lattice_span l) = lattice_span l'

def One (m : ℕ) (T : V ν →ₗ[ℝ] V ν) : Prop := ∀ l, ∃ l', T (lattice_span l) = lattice_span l + (m : ℝ) • lattice_span l'

def conjugate_ring_condition (m : ℕ) (a : V ν) : Prop := m ≠ 0 ∧ ∃ l, (m : ℝ) • a = lattice_span l

end

variable {L : field_structure_def} [NumberField L]
variable {r : ℕ} (ω ω' : Fin r → L)
end divisibility_constraints_full.H
