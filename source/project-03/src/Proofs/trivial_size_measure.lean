module
public import Proofs.bounded_data_structures

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R] {n : ℕ}

variable (R) in
def trivial_size_measure : subadditive_monotone_functional R where
  size _ := 0
  size_zero := rfl
  size_one := rfl
  degree_bound_neg_number_field_approximation_and_witt_vectors _ := rfl
  degree_bound_mul_number_field_approximation_and_witt_vectors _ _ := le_rfl
  sum_relation_from_log_condition _ _ := Nat.zero_le _

@[simp] theorem trivial_size_eq_zero (x : R) : (trivial_size_measure R).size x = 0 := rfl

theorem trivial_size_le_n (x : R) : (trivial_size_measure R).size x ≤ n := Nat.zero_le n

theorem trivial_poly_size_eq_natDegree (p : R[X]) : (trivial_size_measure R).poly_height_instance.size p = p.natDegree :=
  le_antisymm ((trivial_size_measure R).height_le_degree_plus_coeff_bound le_rfl fun _ => le_rfl) ((trivial_size_measure R).natDegree_le_height p)

section Map
variable {S : Type} [CommRing S] (ν : subadditive_monotone_functional R) (f : R →+* S)

theorem poly_size_map_le (p : R[X]) : (trivial_size_measure S).poly_height_instance.size (p.map f) ≤ ν.poly_height_instance.size p :=
  ν.height_map_le _ f (fun _ => Nat.zero_le _) p

theorem bivariate_poly_map_le (u : R[X][Y]) : (trivial_size_measure S).half_module.size (u.map (mapRingHom f)) ≤ ν.half_module.size u :=
  ν.height_map_bivariate_le _ f (fun _ => Nat.zero_le _) u

theorem poly_size_trivial_le_nu (p : R[X]) : (trivial_size_measure R).poly_height_instance.size p ≤ ν.poly_height_instance.size p := by
  simpa using poly_size_map_le ν (RingHom.id R) p

theorem bivariate_poly_size_trivial_le_nu (u : R[X][Y]) : (trivial_size_measure R).half_module.size u ≤ ν.half_module.size u := by
  simpa using bivariate_poly_map_le ν (RingHom.id R) u

variable {ν}

theorem hilbert_iancu_auxiliary_data.model_bounded.intermediate_bound {κ : Type} {N : ℕ} {t : hilbert_iancu_auxiliary_data κ N R} (h : t.model_bounded ν n) :
    t.model_bounded (trivial_size_measure R) n :=
  ⟨fun c => (bivariate_poly_size_trivial_le_nu ν _).trans (h.eqn c), fun γ => (poly_size_trivial_le_nu ν _).trans (h.trace γ)⟩

end Map

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
