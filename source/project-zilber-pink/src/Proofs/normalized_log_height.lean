import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev weighted_sum_sieve_parameters_and_approximation {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def norm_product_height (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def normalized_log_height_elliptic_torsion_conjecture (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (norm_product_height F t) / (Module.finrank ℚ F : ℝ)

def normalized_log_discriminant_elliptic_torsion_conjecture (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def height_bound_property_elliptic_torsion_conjecture (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    weighted_sum_sieve_parameters_and_approximation t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + normalized_log_height_elliptic_torsion_conjecture F t + normalized_log_discriminant_elliptic_torsion_conjecture F)

noncomputable instance algebraic_closure_decidable_eq (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

abbrev triplet_structure {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine⁄(AlgebraicClosure K)).Point

abbrev p_adic_main_theorem {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : triplet_structure W →+ triplet_structure W :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

def has_galois_stable_order {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ T : triplet_structure W, addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, p_adic_main_theorem W σ T ∈ AddSubgroup.zmultiples T

def has_rational_isogeny {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ φ : triplet_structure W →+ triplet_structure W, (∀ n : ℤ, ∃ P : triplet_structure W, φ P ≠ n • P) ∧
    ∃ a b : (AlgebraicClosure K)[X], b ≠ 0 ∧
      ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
        b.eval x ≠ 0 → ∃ (y' : AlgebraicClosure K)
          (h' : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular (a.eval x / b.eval x) y'),
          φ (Point.some x y h) = Point.some (a.eval x / b.eval x) y' h'

def torsion_bound_conjecture (c κ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
    ¬ has_rational_isogeny W → has_galois_stable_order W N →
      (N : ℝ) ≤ c * ((Module.finrank ℚ K : ℝ) * (1 + weighted_sum_sieve_parameters_and_approximation W.j)) ^ κ

def power_bound_property (A : ℝ) (B : ℕ) (d : ℕ) : ℕ := ⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊

def matrix_right_inverse : ℕ := 10 ^ 53

def torsion_bound_dichotomy_elliptic_torsion_conjecture : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      has_galois_stable_order W N →
        N ≤ power_bound_property A B (Module.finrank ℚ K) ^ matrix_right_inverse ∨
          weighted_sum_sieve_parameters_and_approximation W.j ≤ (power_bound_property A B (Module.finrank ℚ K) : ℝ) ^ matrix_right_inverse * Real.log (6 * N)

def refined_torsion_bound_elliptic_torsion_conjecture : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → height_bound_property_elliptic_torsion_conjecture A B → 1 ≤ c → 1 ≤ κ → torsion_bound_conjecture c κ →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ has_rational_isogeny W → has_galois_stable_order W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (power_bound_property A B (Module.finrank ℚ K) : ℝ) ^ (matrix_right_inverse + 2)) ^ (2 * κ)

theorem order_one_is_galois_stable {K : Type} [Field K] (W : WeierstrassCurve K) : has_galois_stable_order W 1 :=
  ⟨0, addOrderOf_zero, fun σ => by simp⟩

theorem explicit_bound_at_least_1024 {A : ℝ} (hA : 1 ≤ A) (B : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1024 ≤ power_bound_property A B d := by
  unfold power_bound_property
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := one_le_pow₀ reduction_coordinate_height_dichotomy
  have h2 : (1024 : ℝ) ≤ 1024 * A * (6 * (d : ℝ)) ^ (B + 4) := by nlinarith
  have h3 : ((1024 : ℕ) : ℝ) ≤ (⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊ : ℝ) :=
    le_trans (by norm_num) (le_trans h2 (Nat.le_ceil _))
  exact_mod_cast h3

end

end elliptic_torsion_conjecture
