import Proofs.gauss_sum_transcendence_2

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds.number_theoretic_transfer
variable {g : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {ζ : ℤ → F} {u : lie_algebra_basis_structure g → F}

lemma character_action_scalar_multiplication_gauss_sum_identities {R : Type} [CommRing R] {l : ℤ} {ζ : ℤ → R} {u : lie_algebra_basis_structure g → R} (S : zeta_measure_structure (2 * l) ζ u) (C : matrix_over g ℤ) (a : lie_algebra_basis_structure g) :
    u ((1 + (32 * l) • C) *ᵥ a) = ζ (32 * l * closure_transfer_across_spans (C *ᵥ a) a) * u a := by
  have : (1 + (32 * l) • C) *ᵥ a = a + (4 * (2 * l)) • ((4 : ℤ) • C *ᵥ a) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]; module
  rw [this, u_shift_by_smul S, symplectic_form_smul_left_valuation_gauss_sum_transcendence]; congr 2; ring

lemma root_of_unity_fixes_u (L : ℕ) (hL : Odd L) (S : zeta_measure_structure (2 * L) ζ u) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : unit_coefficient_in_valuation_ring L ζ) (G : good_function_structure_probabilistic_independence_bounds v L u) {A : matrix_over g ℤ} (hA : matrix_entrywise_polynomial_growth_bound 32 A) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) : v (κ - 1) < 1 ∧ ∀ a, u (A *ᵥ a) = u a := by
  have h_zero_smul : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  wlog h1 : approx_mod_integer 32 A 1 generalizing A
  · have c := relation_negation_symmetry_valuation_gauss_sum_transcendence (hA.resolve_left h1)
    simpa only [neg_mulVec, S.even] using this (.inl c) (by simpa only [neg_mulVec, S.even] using e) c
  have one : approx_mod_integer 32 (1 : matrix_over g ℤ) 1 := fun i j => by simp
  have c := coprime_lift_to_multiple hL one h1 (uniform_valuation_injectivity v L hL S H h2 hl hP G one h1 hκ fun a => by
    rw [one_mulVec, Valuation.map_sub_swap]; exact e a)
  obtain ⟨C, hC⟩ := equiv_mod_iff_map_eq.1 c
  have eA : A = 1 + (32 * L : ℤ) • (-C) := by rw [smul_neg, hC]; push_cast; simp
  have k : ∀ a, v (κ * ζ (32 * L * closure_transfer_across_spans (-C *ᵥ a) a) - 1) < 1 := fun a => by
    obtain ⟨m, hm⟩ := (ratio_bound_implies_condition v S H h_zero_smul h2 G a).2
    have := e (a + (2 * L : ℤ) • m)
    rw [eA, character_action_scalar_multiplication_gauss_sum_identities S, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one,
      zeta_periodic_mod S (b := 32 * L * closure_transfer_across_spans (-C *ᵥ a) a)
        (2 * (closure_transfer_across_spans (-C *ᵥ a) m + closure_transfer_across_spans (-C *ᵥ m) a + 2 * L * closure_transfer_across_spans (-C *ᵥ m) m)) (by
          simp only [mulVec_add, mulVec_smul, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence]; ring)] at this
    exact this
  have kappa_injective : v (κ - 1) < 1 := by simpa [S.z0] using k 0
  refine ⟨kappa_injective, fun a => ?_⟩
  rw [eA, character_action_scalar_multiplication_gauss_sum_identities S, root_of_unity_close_to_one_is_one v (ω := ζ _) hl ?_ ?_, one_mul]
  · rw [← zeta_mul_pow S, ← zeta_eight_h_sq_eq_one S (closure_transfer_across_spans (-C *ᵥ a) a)]; congr 1; ring
  · have : ∀ ω : F, ω - 1 = κ * ω - 1 - (κ - 1) * ω := fun ω => by ring
    rw [this]
    exact v.map_sub_lt (k a) (by rwa [map_mul, valuation_of_zeta_is_one v S (by omega), mul_one])

end matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
