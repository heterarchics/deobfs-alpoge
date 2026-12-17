import Proofs.prime_data_universal_property
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over has_good_index)
open frobenius_lift_framework (map_int_to_rat)
abbrev sieve_level_predicate (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.Y.bound_predicate) (P : prime_property_type) : Prop := tower_positive_condition (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) fun e _ => P e
theorem sieve_level_predicate.up {pad_dim term_lkhxgh shift_le_out_inst : ℕ} {Sₜ s_t_2 : fast_growing_bounds_algebraic.Y.bound_predicate} {P} (shift_le_inst : sieve_level_predicate (term_lkhxgh := pad_dim) (Sₜ := s_t_2) P) [h_eq_10 : fast_growing_bounds_algebraic.Y.shift_le_out Sₜ s_t_2 shift_le_out_inst]
    [fast_growing_bounds_algebraic.Y.Le (Nat.add pad_dim shift_le_out_inst) term_lkhxgh] : sieve_level_predicate (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) P := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up shift_le_inst
theorem sieve_level_predicate.tower_le_prod {n_dim_2 term_jgvlvl : ℕ} {s_t_type s_t : fast_growing_bounds_algebraic.Y.bound_predicate} {P Q : prime_property_type} (a : sieve_level_predicate (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) P) (b : sieve_level_predicate (term_lkhxgh := term_jgvlvl) (Sₜ := s_t) Q) : sieve_level_predicate (term_lkhxgh := (Nat.mul 30 (Nat.add (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2) term_jgvlvl))) (Sₜ := (s_t_type).tower_le_prod (s_t)) fun e => P e ∧ Q e := fun D C g s =>
  let (.intro (b := _) c ⟨h, u⟩) := a D C g s; let (.intro (b := _) c' ⟨_, v⟩) := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem sieve_level_predicate.mono {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {P Q : prime_property_type} (a : sieve_level_predicate (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) P) (h : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p), P e → Q e) : sieve_level_predicate (term_lkhxgh := (Nat.mul 30 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2))) (Sₜ := s_t_type) Q :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem sieve_primes_gt_three : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ}
variable {L L' M d d' : ℕ} {α β : sq_matrix D.n ℚ} {y y' : vec_2 D.n ℝ} {γ : gl_int D.n}
variable [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {a : refined_local_solution_data e.w 𝒞 e.s L} {b : refined_local_solution_data e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : symplectic_change_of_basis e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : triplet_structure e}
variable (h3 : 3 < p)
include h3
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
