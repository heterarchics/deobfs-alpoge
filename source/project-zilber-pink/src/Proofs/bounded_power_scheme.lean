import Proofs.cyclotomic_height_bounds
import Proofs.companion_matrix_galois
import Proofs.sc_iterate_growth
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.zero_block_matrix
open fast_growing_bounds_algebraic.K almost_complex_lattice_automorphic.N.bounded_integrality IntermediateField
variable {s : Sc} {i j k : ℕ} {f g : ℕ → ℕ}
def bounded_by_power_of_scheme (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ s.tower_10_pow_100 j
def prime_property_type (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, sc_reaches_class s c j ∧ ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem bounded_by_power_of_scheme.ex (h : bounded_by_power_of_scheme s j f) : prime_property_type s j f := ⟨_, sc_reaches_class.tower_10_pow_100, h⟩
theorem bounded_by_power_of_scheme.le (h : ∀ W, 2 ≤ W → f W ≤ W ^ k) (l : k ≤ s.tower_10_pow_100 j) : bounded_by_power_of_scheme s j f :=
  fun W w => (h W w).trans (Nat.pow_le_pow_right (by omega) l)
theorem bounded_by_power_of_scheme.up (h : bounded_by_power_of_scheme s i f) (l : i ≤ j) : bounded_by_power_of_scheme s j f := .le h (s.up l)
theorem bounded_by_power_of_scheme.const (h : k ≤ s.tower_10_pow_100 j) : bounded_by_power_of_scheme s j fun _ => k := .le (fun _ w => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w k)) h
theorem bounded_by_power_of_scheme.identity_is_polynomial_growth : bounded_by_power_of_scheme s j fun W => W := .le (fun _ _ => (pow_one _).ge) (count_in_set s 1 _)
theorem bounded_by_power_of_scheme.mul (a : bounded_by_power_of_scheme s j f) (b : bounded_by_power_of_scheme s j g) : bounded_by_power_of_scheme s (j + 1) fun W => f W * g W :=
  .le (fun W w => (Nat.mul_le_mul (a W w) (b W w)).trans_eq (pow_add _ _ _).symm) (count_in_set s _ _)
theorem bounded_by_power_of_scheme.add (a : bounded_by_power_of_scheme s j f) (b : bounded_by_power_of_scheme s j g) : bounded_by_power_of_scheme s (j + 1) fun W => f W + g W :=
  .le (k := s.tower_10_pow_100 j + 1) (fun W w => ((Nat.add_le_add (a W w) (b W w)).trans_eq (mul_two _).symm).trans (Nat.mul_le_mul_left _ w)) (count_in_set s _ _)
theorem bounded_by_power_of_scheme.pow (a : bounded_by_power_of_scheme s j f) (h : k ≤ s.tower_10_pow_100 j) : bounded_by_power_of_scheme s (j + 1) fun W => f W ^ k :=
  .le (fun W w => (Nat.pow_le_pow_left (a W w) k).trans_eq (pow_mul _ _ _).symm) ((Nat.mul_le_mul_left _ h).trans (count_in_set s _ _))

theorem fixed_subfield_def : cyclotomic_field_properties := fun R b => by
  obtain ⟨-, -, θ, t1, t2, e, -, fr⟩ := holds_free_lattice_evaluation.pair_action_identity R {z | vanishing_ideal_cone_geometry R z} b fun _ h => h
  have sc_inv_lam_pow_c : IsIntegral ℚ θ := t2.tower_top
  have fd : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry R z}) := e ▸ adjoin.finiteDimensional sc_inv_lam_pow_c
  have : NumberField (adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry R z}) := ⟨⟩
  have sd : ∀ {R D : ℕ} {z : ℂ}, vanishing_ideal_cone_geometry R z → R + 1 ≤ D → ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ D := fun h l τ =>
    (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ h).2.2.2.1 τ)).1.trans (by exact_mod_cast l)
  have sum_bounded_by_next_growth : almost_complex_lattice_automorphic.N.bounded_integrality.bounded_integral_element_bounded_integrality (cyclotomic_field_class R) (A 1 R + 1) θ := ⟨e.le (mem_adjoin_simple_self ℚ θ), (nat_is_integral_bounded_integrality _).mul t2, sd t1 le_rfl⟩
  refine ⟨⟨fd, fr.1.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)), (A 1 R + 1) ^ A 1 R, count_in_set (sc_from_ack_two b) (((sc_from_ack_two b).tower_10_pow_100 1 + 1) ^ (sc_from_ack_two b).tower_10_pow_100 1) 9, by positivity,
    fun z m => scaled_sum_in_span sc_inv_lam_pow_c (fun i l => (sum_bounded_by_next_growth.pow i).le (Nat.succ_pos _) (l.trans (e ▸ fr.1))) z (e.ge m)⟩, p_adic_main_theorem fun z ⟨P, p0, p1, p2, two_pow_le_ack_three⟩ => ?_,
    fun z h => ⟨subset_adjoin ℚ _ h, ?_, sd h (Nat.self_le_factorial _)⟩, θ, t1, t2, e⟩
  · refine ⟨((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, p0, two_pow_le_ack_three⟩).isIntegral, fun w o => ⟨P, p0, p1, p2, ?_⟩⟩
    rw [← Polynomial.aeval_map_algebraMap ℚ] at two_pow_le_ack_three ⊢
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z two_pow_le_ack_three) o
  · rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact (nat_is_integral_bounded_integrality _).mul (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ h).2.2.2.2.1
end fast_growing_bounds_algebraic.transcendence_flatness_framework.zero_block_matrix
