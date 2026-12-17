module
public import Proofs.height_bound_degree_split

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField MvPolynomial

namespace bounded_complexity_condition_derivation_height_main
variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data ρ} (h : bounded_complexity_condition_derivation_height_main g θ ρ ω)
include h

theorem adjoin_theta_is_top : IntermediateField.adjoin ℚ {θ} = ⊤ := h.1

theorem exists_nonzero_poly_vanishing_at_theta :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g μ ∧ aeval (fun _ => θ) μ = 0 :=
  h.2.1

theorem r_plus_one_le_g : r + 1 ≤ g := h.2.2.2.1

theorem omega_g_le_g : ω.g ≤ g := h.2.2.2.2.2.1

theorem every_rho_i_is_represented : ∀ i, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧ main_theorem_41 θ q = ρ i :=
  h.2.2.2.2.2.2.1

theorem every_omega_c_is_represented : ∀ a b l, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧ main_theorem_41 θ q = ω.c a b l :=
  h.2.2.2.2.2.2.2

end bounded_complexity_condition_derivation_height_main

theorem discriminant_form_nonneg {r : ℕ} {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    (t : F) (e : ℕ) : 0 ≤ aux_h_list_length_sum z t e :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem discriminant_log_nonneg_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end valuation_height_bounds_4.derivations_and_power_series_independence
