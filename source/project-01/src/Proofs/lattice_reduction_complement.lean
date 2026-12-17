import Proofs.equiv_polynomial_axioms
import Proofs.minkowski_lattice_bounds
import Proofs.bounded_submodule_scaling
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure

theorem e_lattice_reduction_complement_from_data : auxiliary_data_spectral_sl2_analytic → environment_bundle → ideal_divisor_existence → e_lattice_reduction_complement := by
  rintro o e ⟨c, h⟩
  refine ⟨fun σ => σ + (c + 3), ((e.closure_under_arithmetic_2 id fun _ => c + 3).2 .id (.const _)).1, fun σ N hN K _ _ M D g norm_quotient_bound hg => ?_⟩
  have d := minkowski_lattice_bounds_2.discr_abs_ge_one K
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast norm_quotient_bound
  obtain ⟨h1, h2⟩ := h K (D ^ 2) (Nat.pow_pos norm_quotient_bound)
  generalize |(discr K : ℝ)| = x at d h1 h2 ⊢
  generalize finrank ℚ K = r at r1 h1 h2 ⊢
  have p : 0 ≤ mollified_bound c r x := (zero_le_one.trans d).trans (e.computable_height_bound_3 c 0 r 0 0 x 0 r1 d).1
  have exponent_phase := one_le_mul_of_one_le_of_one_le D1 d
  obtain ⟨γ, t, t0, t1, a, b⟩ := bounded_generator_gl_scaling.from_avg o.valuation_facts g norm_quotient_bound (bounded_growth_embeddings ((D ^ 2 : ℕ) * mollified_bound c r x))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ((e.computable_height_bound_3 c 0 r 0 N x 0 r1 d).2.2.2.2.1.trans ((e.computable_height_bound_3 (c + N) (σ + (c + 3)) r r 0 x x r1 d).2.2.1 (by omega) le_rfl le_rfl)),
    fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  have k := e.computable_height_bound_3 0 0 r 0 2 (D * x) 0 r1 exponent_phase
  have nat_index_eq : (D : ℝ) ^ 2 ≤ mollified_bound (0 + 2) r (D * x) := (pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_right (by positivity) d).trans k.1) 2).trans k.2.2.2.2.1
  have pair_two_eq_add := (e.computable_height_bound_3 c c r r 0 x (D * x) r1 d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) D1)
  rw [Nat.cast_pow]
  exact (mul_le_mul nat_index_eq pair_two_eq_add p ((sq_nonneg _).trans nat_index_eq)).trans ((e.computable_height_bound_3 (0 + 2) c r 0 0 (D * x) 0 r1 exponent_phase).2.2.2.1.trans
    ((e.computable_height_bound_3 (0 + 2 + c + 1) (σ + (c + 3)) r r 0 (D * x) (D * x) r1 exponent_phase).2.2.1 (by omega) le_rfl le_rfl))

end ideal_saturation_main_theorems.E
