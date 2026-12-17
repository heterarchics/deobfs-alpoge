import Proofs.vanishing_bound_witnesses

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open gl_scaling_invariance
theorem polynomial_growth_bound_galois_descent_iterated_bounds {f : ℕ → ℕ} (a : almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth f) {b : ℕ} (l : f 2 ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c :=
  a.elim fun p a => ⟨_, l, fun W h => by
    have := (aeval_plus_one_bound p (x := W) (by exact_mod_cast h)).1
    rw [a, a]
    exact_mod_cast (eigenvalue_bound_integer_matrix p (le_refl (W : ℝ))).trans ((le_add_of_nonneg_right zero_le_one).trans this)⟩
theorem sum_abs_le_n_times_x {n x : ℕ} {f : Fin n → ℤ} (p : ∀ i, |f i| ≤ x) : ∑ i, |f i| ≤ (n * x : ℕ) :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp)
theorem det_minor_abs_bound {D : almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (h : gl_scaling_invariance.spectral_gap_data D R) (i k) : |almost_complex_lattice_automorphic.transpose_relation D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_le_n_times_x fun a => (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_le_n_times_x fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))
def single_polynomial_approximation_property (D : almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic) (P : almost_complex_lattice_automorphic.gl_int D.n) (c : ℝ) := extract_witness_from_existential_bounded_field_degree_framework fun h : almost_complex_lattice_automorphic.def_integral_approximation_bound ∧ 0 < c => h.1 D P c h.2
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
