import Proofs.lattice_matrix_transfer
import Proofs.curry_matrix_integral_conjugation
import Proofs.galois_equivariance_bounds
import Proofs.tau_matrix_decomposition
import Proofs.symplectic_mobius_action

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.matrix_congruence_and_divisibility
open Matrix almost_complex_lattice_automorphic.T_structure
variable {a b c : Type}
theorem prime_pull_divisibility {N : ℕ+} {A B : Matrix a b ℤ} (k : integer_matrix_cocycle (ZMod N) A = integer_matrix_cocycle (ZMod N) B) (i : a) (j : b) : ((N : ℕ) : ℤ) ∣ (A - B) i j :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun k i) j).symm
def probability_x (N : ℕ+) : modular_family_torsion →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp modular_family_torsion.subtype
theorem mod_reduction_mul [Fintype b] (N : ℕ+) (A : Matrix a b modular_family_torsion) (B : Matrix b c modular_family_torsion) : decode_index N (A * B) = decode_index N A * decode_index N B := Matrix.map_mul (f := probability_x N)
theorem mod_reduction_int_matrix (N : ℕ+) (A : Matrix a b ℤ) : decode_index N (integer_matrix_cocycle modular_family_torsion A) = integer_matrix_cocycle (ZMod N) A := by ext i j; exact map_intCast (probability_x N) _
theorem zmod_matrix_is_integer_lift (N : ℕ+) (A : Matrix a b modular_family_torsion) : ∃ r, integer_matrix_cocycle (ZMod N) r = decode_index N A := ⟨(decode_index N A).map ZMod.cast, by ext i j; exact ZMod.intCast_zmod_cast _⟩
theorem real_matrix_reduction_eq_cast (A : Matrix a b ℤ) : frobenius_power_apply (int_matrix_to_rat_integer_matrix_properties A) = integer_matrix_cocycle ℝ A := by ext i j; exact Rat.cast_intCast _
end complex_torus_lattice.P.matrix_congruence_and_divisibility

open Matrix almost_complex_lattice_automorphic.T_structure complex_torus_lattice.P.matrix_congruence_and_divisibility in
theorem complex_torus_lattice.P.main_theorem_duality (_ : complex_torus_lattice.restricted_product_properties) (a1 : matrix_quadratic_form_bounds.field_automorphism_compatibility) : complex_torus_lattice.extended_data_nonempty := by
  rintro k ι _ _ L ⟨h, τ, E, φ, rfl, hτ, hE, left_kernel_of_one_minus_eps, hj, hm⟩
  obtain ⟨α, sp, ⟨a, b, b_prime_anticommutes_with_a, f⟩, N₀, o, g⟩ := index_type_constructor rfl hE left_kernel_of_one_minus_eps
  obtain ⟨s1, s2⟩ := matrix_quadratic_form_bounds.torus_fourier_theta_series.equivariance_of_embedding matrix_quadratic_form_bounds.helper_lemma sp hτ
  simp only [real_matrix_reduction_eq_cast] at f
  refine ⟨_, ⟨s1, fun σ fx => ?_⟩, a, b, b_prime_anticommutes_with_a, f _ _ _ hj (by rw [mul_neg, neg_mul]; exact congrArg Neg.neg s2)⟩
  obtain ⟨s, rfl⟩ : ∃ s : lie_algebra_slice_axioms_bundle k, s.1 = σ := ⟨⟨σ, (mem_fixingSubgroup_iff _).2 fx⟩, rfl⟩
  obtain ⟨u, ⟨u', mk, hu⟩, hφ⟩ := hm s
  refine almost_complex_lattice_automorphic.T_structure.main_assembly matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds matrix_quadratic_form_bounds.helper_lemma a1 mk sp o fun N theta_nonvanishing_bound adjugate_times_eval => ?_
  obtain ⟨N, rfl⟩ : ∃ N' : ℕ+, N' = N := ⟨⟨N, theta_nonvanishing_bound⟩, rfl⟩
  obtain ⟨r, hr⟩ := zmod_matrix_is_integer_lift N (L.ρ s)
  obtain ⟨r', hr'⟩ := zmod_matrix_is_integer_lift N (L.ρ s⁻¹)
  obtain ⟨c, -, hc⟩ := mk.mul N theta_nonvanishing_bound
  refine g N adjugate_times_eval (u' N) r r' c (fun i => prime_pull_divisibility ?_) hc (prime_pull_divisibility ?_)
  · rw [int_matrix_cast_mul, int_matrix_cast_mul, hr, ← hu, ← mod_reduction_int_matrix, ← mod_reduction_mul, ← mod_reduction_mul, hφ]
  · rw [int_matrix_cast_mul, hr, hr', ← mod_reduction_mul, ← map_mul, mul_inv_cancel, map_one, ← mod_reduction_int_matrix]
    exact congrArg (decode_index N) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
