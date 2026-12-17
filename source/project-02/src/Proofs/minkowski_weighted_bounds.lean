module
public import Proofs.transcendence_setup
public import Proofs.finite_place_log_bound_2
public import Proofs.polynomial_log_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.valuation_height_and_degree_bounds
open NumberField

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem existence_of_bounded_finite_place_set (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_cross_block : z o ≠ 0) :
    ∃ V : Finset (FinitePlace F), ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) ≤ ω.restricted_log_height_good_points_derivations z ∧
      ∀ u ∉ V, dominant_coordinate_at_place ω.Λ u fun l => z l / z o := by
  obtain ⟨T, hT, hs⟩ := schur_vanishing_and_height_bounds.existence_bounded_place_set ω z ho h_cross_block 1 one_pos
  refine ⟨T, ?_, fun u hu => (hT u hu).2⟩
  simpa using hs

theorem height_nonneg_derivation_height_main (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.restricted_log_height_good_points_derivations z := by
  exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem discr_log_bound_field_extension_transfer (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end valuation_height_bounds_3.derivation_height_main.valuation_height_and_degree_bounds
