import Proofs.equiv_polynomial_axioms

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial derivation_frame_existence.primcodable_structure
open Filter hiding map

theorem analytic_prop_bundle.power_product_in (lower_half_digit : polynomial_action_properties) {s N : ℕ} {F : approximate_eigen_valuation s N ℂ} (g : GL (Fin N) ℂ) (t : ∀ Y, matrix_differential_operator_ideal_saturation_main_theorems Y F = 0 → Y = 0) (D : Derivation ℚ ℂ ℂ)
    (a1 : ∀ α, D (F.coeff α) = 0) (a2 : ∀ α, D ((matrix_substitution_polynomial g.val F).coeff α) = 0) : g.val.map D = 0 := by
  have eval_composed_with_w_is_zero : ∀ {F : approximate_eigen_valuation s N ℂ}, (∀ α, D (F.coeff α) = 0) → derivation_coefficient_map_ideal_saturation_main_theorems D F = 0 := fun {F} a =>
    MvPolynomial.ext _ _ fun α => (((lower_half_digit s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans (a α)
  have h2 := eval_composed_with_w_is_zero a2
  have z : ∀ w : Matrix (Fin N) (Fin N) ℂ, matrix_substitution_polynomial w (0 : approximate_eigen_valuation s N ℂ) = 0 := fun w => map_zero _
  rw [((lower_half_digit s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, eval_composed_with_w_is_zero a1, z, zero_add, (lower_half_digit s N ℂ F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (matrix_substitution_polynomial (g⁻¹).val) h2
  rw [(lower_half_digit s N ℂ _).2.1, Units.mul_inv, (lower_half_digit s N ℂ _).1, z] at h3
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, t _ h3, Matrix.zero_mul]

theorem theta_environment_implication_chain : auxiliary_data_spectral_sl2_analytic → environment_bundle → distance_completeness nonsingular_solution_bound := fun o e D => by
  suffices h : ∀ᶠ k in atTop, nonsingular_solution_bound D k 0 from h.exists.imp fun _ a _ => a
  simp only [nonsingular_solution_bound, eventually_imp_distrib_left, eventually_all]
  refine fun d t a b i j => ((e.sized _ ℂ D.y _).2 (((o.derivation_axioms_2 ℚ ℂ).1 _ _).2 fun δ z => ?_)).1
  have w : ∀ x ∈ zero_adjoined_range D.y, δ x = 0 := fun x m => m.elim (fun q => q ▸ map_zero δ) (z x)
  exact congrFun (congrFun (analytic_prop_bundle.power_product_in o.matrix_substitution_polynomial (Matrix.GeneralLinearGroup.mkOfDetNeZero D.g d) t δ (fun α => w _ (a α)) fun α => w _ (b α)) i) j
end ideal_saturation_main_theorems.E
