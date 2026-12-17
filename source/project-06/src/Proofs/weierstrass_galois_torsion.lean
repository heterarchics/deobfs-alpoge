module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice
public import Proofs.hasse_invariant_eisenstein
public import Proofs.valuation_height_bounds_4
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma local_height_multiplicativity_under_base_change {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : lies_over_height_one w v) (x : F) :
    valuation_log_at w (algebraMap F L x) = ramification_index_of_height_one (F := F) w * valuation_log_at v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold valuation_log_at ramification_index_of_height_one
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

omit [NumberField F] [NumberField L] in
private lemma affine_point_map_x_coordinate_valuation_height_bounds_5 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) Q).xRep 0 = σ (Q.xRep 0) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

omit [NumberField F] [NumberField L] in
private lemma galois_fixed_torsion_point {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {σ : L ≃ₐ[F] L}
    (hσ : galois_action_on_torsion_valuation_height_bounds_5 e σ 1) (a : Fin 2 → ZMod p) :
    σ (hasse_invariant_component e 0 a) = hasse_invariant_component e 0 a := by
  have hx : σ ((e a).xRep 0) = (e a).xRep 0 := by
    rw [← affine_point_map_x_coordinate_valuation_height_bounds_5 σ, hσ a, Matrix.one_mulVec]
  simp only [hasse_invariant_component, map_div₀, map_mul, map_add, AlgEquiv.commutes, map_ofNat, hx]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem weierstrass_curve_galois_element
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : eisenstein_relations)
    (h_tau_2 : distinct_j_invariants_and_beta_pair) (h_intro_var_13 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (beta_divisibility : beta_difference_divisibility_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5)
    (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (boolean_component_weight : 0 < -valuation_log_at v (j_invariant_variant W) ∧ -valuation_log_at v (j_invariant_variant W) < p) :
    ∃ y : L, y ≠ 0 ∧ (∀ σ : L ≃ₐ[F] L, galois_action_on_torsion_valuation_height_bounds_5 P.e σ 1 → σ y = y) ∧
      ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (p : ℤ) * valuation_log_at w y = ramification_index_of_height_one (F := F) w * m := by
  have hpp : (p : ℕ).Prime := Fact.out
  have hN : 0 < ramification_index_of_height_one (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h_nilpotent : valuation_log_at w (algebraMap F L (j_invariant_variant W)) = ramification_index_of_height_one (F := F) w * valuation_log_at v (j_invariant_variant W) :=
    local_height_multiplicativity_under_base_change hwv _
  have deficiency_neg : valuation_log_at w (algebraMap F L (j_invariant_variant W)) < 0 := by
    rw [h_nilpotent]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hN) (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := opaque_weierstrass_height_result det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership
    h_all_in_o left_kernel_of_one_minus_eps beta_divisibility h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 hΔ hp hζ P hwv le_self_pow_six boolean_component_weight
  refine ⟨hasse_invariant_component P.e 0 a - hasse_invariant_component P.e 0 b, ?_, ?_,
    (p - 1) * valuation_log_at v (j_invariant_variant W), ?_, ?_⟩
  ·
    intro h0
    rw [h0] at hab
    have k_nonneg : valuation_log_at w (0 : L) = 0 := by simp [valuation_log_at]
    rw [k_nonneg, mul_zero] at hab
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
      omega
    nlinarith
  · intro σ hσ
    rw [map_sub, galois_fixed_torsion_point P.e hσ, galois_fixed_torsion_point P.e hσ]
  ·
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
    rintro hd
    rcases hpz.dvd_or_dvd hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : 0 < t := by nlinarith
      have h3 : t < 1 := by nlinarith
      omega
    · have h1 : t < 0 := by nlinarith
      have h3 : -1 < t := by nlinarith
      omega
  · rw [hab, h_nilpotent]
    ring

end valuation_height_bounds_3
