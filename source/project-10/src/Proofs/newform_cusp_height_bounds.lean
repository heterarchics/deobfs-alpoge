module
public import Proofs.modular_independence
public import Proofs.lseries_height_regulator

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def has_modular_coefficients (a : ℕ → ℤ) (M : ℕ) : Prop := ∃ f : CuspForm (Gamma0 M) 2, coeffs_match_qexpansion f a

def is_newform_level (a : ℕ → ℤ) (M : ℕ) : Prop :=
  1 ≤ M ∧ has_modular_coefficients a M ∧ ∀ p : ℕ, p.Prime → p ∣ M → ¬ has_modular_coefficients a (M / p)

def conductor_divides_discriminant_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M : ℕ), W.Δ ≠ 0 → hecke_recurrence W a → is_newform_level a M →
    M ∣ 2 ^ 12 * 3 ^ 3 * curve_radical_bound W

def exists_cusp_form_matching_Lfunction : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧
    coeffs_match_qexpansion f W.LFunction ∧ is_period_function f

def algebraicity_bound_with_period_pair : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), elliptic_cusp_form_setup W L f ∧
      curve_radical_bound W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * curve_radical_bound W ∧ 1 ≤ c ∧
      period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C * (curve_radical_bound W : ℝ) ^ (2 + δ)

open scoped Classical in
def derivative_bound_at_special_point : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 →
    minimal_discriminant W → analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (curve_radical_bound W : ℝ) ^ (1 / 2 + θ + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
          height_pairing_determinant (W.baseChange ℚ) P

def main_conjecture_implication_valuation_height_bounds_5 : Prop := abc_conjecture → exists_cusp_form_matching_Lfunction → algebraicity_bound_with_period_pair ∧ derivative_bound_at_special_point

def eigenform_implies_newform_level : Prop :=
  ∀ (M N : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → 1 ≤ N → coeffs_match_qexpansion f a →
    (∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) → has_modular_coefficients a N

def nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_2 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → coeffs_match_qexpansion f a → a 1 ≠ 0 →
    is_period_function f → is_newform_level a M

def gamma0_normal_subgroup_property : Prop :=
  ∀ N p : ℕ, p.Prime → Gamma0 (p * N) ⊔ Subgroup.zpowers (lower_unipotent_matrix_valuation_height_bounds_5_3 N) = Gamma0 N

def Hecke_eigenvalue_not_divides_level : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → is_newform_level a M →
    (∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) → ¬ p ∣ M

def hecke_property_implication : Prop := eigenform_implies_newform_level → gamma0_normal_subgroup_property → gamma0_conjugation_mod_pk → Hecke_eigenvalue_not_divides_level

def supersingular_eigenvalue_level_bound : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → is_newform_level a M → e ≠ 0 → (∀ n, a (p * n) = e * a n) →
    ¬ p ^ 2 ∣ M

def multiplicative_eigenvalue_implication : Prop := eigenform_implies_newform_level → gamma0_normal_subgroup_property → supersingular_eigenvalue_level_bound

noncomputable def residue_class_q_series (a : ℕ → ℤ) (h : ℕ) (x : ZMod h) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, if (n : ZMod h) = x then (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n else 0

def residue_class_series_is_cusp_form : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) (x : ZMod h), 1 ≤ M → h ^ 2 ∣ M → has_modular_coefficients a M →
    ∃ g : CuspForm (Gamma1 M) 2, (g : ℍ → ℂ) = residue_class_q_series a h x

noncomputable def twisted_residue_class_cusp_form (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (t : ZMod h) : ℍ → ℂ :=
  ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) •
    residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k.val)

def q_expansion_vanishing_and_cusp_form_existence : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) [NeZero h], 1 ≤ M → h ^ 3 ∣ M → has_modular_coefficients a M →
    (∀ (x : ZMod h) (k n : ℕ), (n : ZMod h) ≠ x →
      (qExpansion 1 (residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k))).coeff n = 0) ∧
    ∀ t : ZMod h, ∃ g : CuspForm (Gamma0 M) 2, (g : ℍ → ℂ) = twisted_residue_class_cusp_form a M h t

def implies_q_expansion_vanishing_valuation_height_bounds_5_2 : Prop := residue_class_series_is_cusp_form → q_expansion_vanishing_and_cusp_form_existence

def hecke_relation_q_expansion_transfer : Prop :=
  ∀ (a : ℕ → ℤ) (M h l : ℕ) [NeZero h] (e : ℤ) (t : ZMod h), 1 ≤ M → h ^ 3 ∣ M → has_modular_coefficients a M →
    l.Prime → ¬ l ∣ h → (∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) →
      ∀ n, (qExpansion 1 (twisted_residue_class_cusp_form a M h t)).coeff (l * n) =
        e * (qExpansion 1 (twisted_residue_class_cusp_form a M h t)).coeff n -
          if l ∣ n ∧ ¬ l ∣ M then l * (qExpansion 1 (twisted_residue_class_cusp_form a M h t)).coeff (n / l) else 0

def implies_hecke_transfer : Prop := q_expansion_vanishing_and_cusp_form_existence → hecke_relation_q_expansion_transfer

def weierstrass_std_add_char_scalar : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)], W.Δ ≠ 0 → hecke_recurrence W a →
    is_newform_level a M → p.Prime → 1 ≤ α → (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ,
      residue_class_q_series a (p ^ α) 1 ∣[(2 : ℤ)] lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p ^ α) =
        ZMod.stdAddChar (t : ZMod (p ^ α)) • residue_class_q_series a (p ^ α) 1

def main_chain_to_weierstrass_scalar : Prop :=
  q_expansion_vanishing_and_cusp_form_existence → hecke_relation_q_expansion_transfer → Hecke_eigenvalue_not_divides_level → supersingular_eigenvalue_level_bound → fourier_coefficient_divisibility → eigenform_implies_newform_level →
    gamma0_normal_subgroup_property → weierstrass_std_add_char_scalar

def weight4_modular_form_polynomial_relation : Prop :=
  ∀ (M : ℕ) (g : ModularForm (Gamma1 M) 4), 5 ≤ M → ∃ (A B : MvPolynomial (Fin 3) ℂ) (k : ℕ),
    A.IsWeightedHomogeneous ![4, 6, 4] k ∧ B.IsWeightedHomogeneous ![4, 6, 4] (k + 4) ∧
    (∃ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, weight4_eisenstein_series M τ] A ≠ 0) ∧
    ∀ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, weight4_eisenstein_series M τ] A * g τ =
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, weight4_eisenstein_series M τ] B

def implies_polynomial_relation : Prop := eisenstein_series_bounds → weight4_modular_form_polynomial_relation

def q_series_expansion_existence_valuation_height_bounds_5_2 : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (M h : ℕ) [NeZero h], h ∣ M → 2 < M / h → ∃ (b : ℕ → ℤ) (r : ℕ → ZMod h → ℚ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (κ * weight4_eisenstein_series M τ)) ∧
    ∀ i : ℕ, i.Coprime h → ∀ τ : ℍ, HasSum (fun n : ℕ => (∑ d : ZMod h, (r n (i * d) : ℂ) *
      ZMod.stdAddChar d) * Function.Periodic.qParam h τ ^ n)
        (κ * (weight4_eisenstein_series M ∣[(4 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ i)) τ)

def cusp_form_divisor_constraint : Prop :=
  ∀ (M h : ℕ) [NeZero h] (g : CuspForm (Gamma1 M) 2) (b : ℕ → ℤ) (t : ZMod h), h ∣ M → 4 < M / h →
    g ≠ 0 → (∀ n, (qExpansion 1 g).coeff n = b n) →
    (g : ℍ → ℂ) ∣[(2 : ℤ)] lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) = ZMod.stdAddChar t • (g : ℍ → ℂ) →
      ∀ u : (ZMod h)ˣ, 2 * t * ((u : ZMod h) ^ 2 - 1) = 0

def implies_cusp_form_divisor_constraint_valuation_height_bounds_5_2 : Prop := weight4_modular_form_polynomial_relation → q_series_expansion_existence_valuation_height_bounds_5_2 → cusp_form_divisor_constraint

def implication_chain_to_conductor_discriminant_bound : Prop :=
  hasse_bound_local → Hecke_eigenvalue_not_divides_level → supersingular_eigenvalue_level_bound → residue_class_series_is_cusp_form → weierstrass_std_add_char_scalar → cusp_form_divisor_constraint →
    conductor_divides_discriminant_bound_valuation_height_bounds_5_2

def unique_cusp_form_concentration : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)] (f : CuspForm (Gamma0 M) 2),
    W.Δ ≠ 0 → hecke_recurrence W a → is_newform_level a M → coeffs_match_qexpansion f a → p.Prime → 1 ≤ α →
    (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ, twisted_residue_class_cusp_form a M (p ^ α) t = f ∧
      ∀ t' : ZMod (p ^ α), t' ≠ t → twisted_residue_class_cusp_form a M (p ^ α) t' = 0

def main_chain_to_unique_concentration : Prop :=
  q_expansion_vanishing_and_cusp_form_existence → hecke_relation_q_expansion_transfer → Hecke_eigenvalue_not_divides_level → supersingular_eigenvalue_level_bound → fourier_coefficient_divisibility → eigenform_implies_newform_level →
    gamma0_normal_subgroup_property → unique_cusp_form_concentration

def nonvanishing_under_unit_square : Prop :=
  ∀ (a : ℕ → ℤ) (M h c : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (L : PeriodPair) (t : ZMod h),
    1 ≤ M → h ^ 3 ∣ M → 1 ≤ c → coeffs_match_qexpansion f a → a 1 ≠ 0 → period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L →
    twisted_residue_class_cusp_form a M h t = f → ∀ u : (ZMod h)ˣ, twisted_residue_class_cusp_form a M h ((u : ZMod h) ^ 2 * t) ≠ 0

def implies_nonvanishing_valuation_height_bounds_5_3 : Prop := cusp_form_analyticity → nonvanishing_under_unit_square

def alternative_implication_chain_to_conductor_discriminant_bound : Prop :=
  hasse_bound_local → Hecke_eigenvalue_not_divides_level → supersingular_eigenvalue_level_bound → existence_of_period_pair_valuation_height_bounds_5_2 → logarithmic_coefficient_bound_valuation_height_bounds_5_3 → unique_cusp_form_concentration → nonvanishing_under_unit_square →
    conductor_divides_discriminant_bound_valuation_height_bounds_5_2

def long_implication_chain_to_height_bounds : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → lfunction_is_hasse → nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_2 → conductor_divides_level_valuation_height_bounds_5_3 → conductor_divides_discriminant_bound_valuation_height_bounds_5_2 →
    height_lower_bound_c4_c6 → height_lower_bound_valuation_height_bounds_5_3 → subconvexity_bound → iterated_deriv_regulator_bound → exists_cusp_form_matching_Lfunction →
      algebraicity_bound_with_period_pair ∧ derivative_bound_at_special_point

end valuation_height_bounds_4
