import Mathlib
import Proofs.weierstrass_period_bounds_2
import Proofs.diophantine_placeholder
import Proofs.lattice_degree_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

noncomputable section

def lattice_bound_prop_with_degree : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.lattice_relation_polynomial_family 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (coefficient_vector_from_roots l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ height_log_bound_weierstrass_period_bounds l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * height_log_bound_weierstrass_period_bounds l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * power_fourteen ℓ) ^ 6 ∧ Λ.N ≤ ℓ ^ 90

def lattice_bound_prop_general : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.lattice_relation_polynomial_family 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (coefficient_vector_from_roots l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ height_log_bound_weierstrass_period_bounds l1 Λ.N →
    46000 ≤ height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K1) (abs_log_height l1) Λ.N →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * power_fourteen (height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K1) (abs_log_height l1) Λ.N)) ^ 6 ∧
        Λ.N ≤ height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K1) (abs_log_height l1) Λ.N ^ 90

namespace mv_poly_degree_preservation

theorem mvpoly_map_preserves_nonzero_and_degree (F : MvPolynomial (Fin 4) ℤ) (D : ℕ) (hF : F ≠ 0)
    (hD : ∀ i, F.degreeOf i < D) :
    MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 ∧
      ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < D := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨?_, fun i => ?_⟩
  · intro k_nonneg
    apply hF
    apply MvPolynomial.map_injective _ hinj
    rw [k_nonneg, map_zero]
  · classical
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj,
      ← MvPolynomial.degreeOf_def]
    exact hD i

end mv_poly_degree_preservation

theorem lattice_bound_prop_with_degree_proved : lattice_bound_prop_with_degree := by
  intro l Λ ℓ K1 _ _ ι l1 r hι hg hh h_one_le_l height_bound_6 hβ
  obtain ⟨F, hF0, h_exists_f, h_diophantine_result⟩ := diophantine_approximation_placeholder l Λ ℓ K1 ι l1 r hι hg hh h_one_le_l height_bound_6
  obtain ⟨h_min_spec, h_log_height_bound_10⟩ := mv_poly_degree_preservation.mvpoly_map_preserves_nonzero_and_degree F (power_fourteen ℓ) hF0 h_exists_f
  have h1 : Λ.N ≤ (144 * power_fourteen ℓ) ^ 6 :=
    lattice_multiplication_degree_bound l Λ (power_fourteen ℓ) (scaled_degree_bound_weierstrass_period_bounds ℓ) (degree_bound_inequality_weierstrass_period_bounds ℓ (by omega)) _ h_min_spec h_log_height_bound_10 h_diophantine_result hβ
  exact ⟨h1, h1.trans (power_six_bound ℓ (by omega))⟩

theorem lattice_bound_prop_general_proved : lattice_bound_prop_general := by
  intro l Λ K1 _ _ ι l1 r hι hg hh height_bound_6 hβ
  refine lattice_bound_prop_with_degree_proved l Λ _ K1 ι l1 r hι hg hh ?_ height_bound_6 hβ
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := Nat.cast_nonneg _
  have hc : 36000 * (Module.finrank ℚ K1 : ℝ) * height_log_bound_weierstrass_period_bounds l1 Λ.N ≤
      (height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K1) (abs_log_height l1) Λ.N : ℝ) := Nat.le_ceil _
  rcases le_total 0 (height_log_bound_weierstrass_period_bounds l1 Λ.N) with hp | hn
  · nlinarith [mul_nonneg hd hp]
  · have : (Module.finrank ℚ K1 : ℝ) * height_log_bound_weierstrass_period_bounds l1 Λ.N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hn
    have hz : (0 : ℝ) ≤ (height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K1) (abs_log_height l1) Λ.N : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end elliptic_torsion_conjecture.weierstrass_period_bounds
