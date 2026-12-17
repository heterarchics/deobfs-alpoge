module
public import Proofs.trivial_index_gluing
public import Proofs.iterate_growth_bounds_4

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField IsDedekindDomain derivations_and_power_series_independence

theorem iterate_bound_by_G_prime {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    degree_bound_formula_derivation_height_main G ((algebraic_independence_bounding.bound_via_function (algebraic_independence_bounding.sum_of_iterated_terms G))^[j] (algebraic_independence_bounding.square_plus_two g)) ≤ G' g := by
  have h := (dominance_pair_under_four_step_domination left_kernel_of_one_minus_eps g 0 j hj).1
  simp only [bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding, add_zero] at h
  refine le_trans ?_ h
  unfold degree_bound_formula_derivation_height_main algebraic_independence_bounding.combined_bound_extension_existence_and_growth_bounds
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem gluing_data_structure_derivation_height_main.height_nonneg_derivation_height_main {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) : 0 ≤ ω.restricted_log_height_good_points_derivations z :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le

end valuation_height_bounds_4.derivation_height_main
