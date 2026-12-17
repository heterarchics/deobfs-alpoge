import Proofs.effective_degree_bound
import Proofs.shear_polynomial_evaluation
import Proofs.house_bezout_bounds
import Proofs.geometric_sum_valuation_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open MvPolynomial

theorem witt_poly_map_commutes_with_ring_homomorphism : map_commutes_with_construction_witt_vector_height_bounds_3 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [constraint_system_algebraic_number_theory_minkowski, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open NumberField bounded_height_framework.height_bound_monomial_system

variable {F : Type} [Field F] [NumberField F]

private theorem house_geometric_mean_positive (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem max_one_mul_le {u v : ℝ} (boolean_component_weight : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) boolean_component_weight (zero_le_one.trans (le_max_left _ _)))

private theorem integral_height_mul_le_add (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := by
  unfold log_house
  rw [← Real.log_mul (house_geometric_mean_positive _).ne' (house_geometric_mean_positive _).ne']
  refine Real.log_le_log (house_geometric_mean_positive _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (max_one_mul_le (house_nonneg _))

private theorem norm_le_house_pow_finrank_witt_vector_height_bounds_3 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem norm_le_sup_norm (x : 𝓞 F) : normalized_norm x ≤ log_house x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normalized_norm negation_vector log_house
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((norm_le_house_pow_finrank_witt_vector_height_bounds_3 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem height_submultiplicative_main : height_log_max_one_inequalities := fun _ _ _ x y => ⟨integral_height_mul_le_add x y, norm_le_sup_norm x⟩

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_unit_coeff

theorem ev_X_coeff_zero_pow {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : tree_lift_data p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (map_stab p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (teichm_ller_lift p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [teichm_ller_lift, WittVector.coeff_mk]
  rw [map_stab, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_coeff_at_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem unit_witt_vector_coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end witt_vector_unit_coeff

theorem unit_witt_vector_zero_coeff_nonzero_direct : witt_vector_unit_coeff := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, witt_vector_unit_coeff.ev_X_coeff_zero_pow]
  exact pow_ne_zero _ (pow_ne_zero _ (witt_vector_unit_coeff.unit_witt_vector_coeff_zero_ne_zero ha))

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

theorem bivariate_bdz_dixon_bound_witt_vector_height_bounds_3_3 : bivariate_bdz_dixon_bound_witt_vector_height_bounds_3_2 := by
  intro F _ _ q j G B hq hG hsq height_zero_one_bound hB h_deg
  have h_upper_unipotent_eq : substitute_polynomial j G = shear_map (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, is_unit_preserved_under_ring_map, -⟩ := shear_is_ring_homomorphism (𝓞 F) (j : 𝓞 F) G
  have hsq_sum : Squarefree (map (algebraMap (𝓞 F) F) (substitute_polynomial j G)) := by
    rw [h_upper_unipotent_eq, is_unit_preserved_under_ring_map, map_natCast]
    exact main_result_26 shear_is_ring_homomorphism F _ _ hsq
  exact main_result_16 reversal_coefficient_formula_holds dehomogenized_squarefree_is_separable bezout_identity_bound_holds F q (substitute_polynomial j G) B hq
      (hhom q hG) hsq_sum height_zero_one_bound hB h_deg

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open MvPolynomial bounded_height_framework.height_bound_framework

namespace eval_map_commute

theorem eval_map_commute_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end eval_map_commute

open eval_map_commute in
theorem mod_p_factorization_via_witt_vector : eval_map_commute := by
  intro F _ _ p _ σ q G h_delta_2 u w hq hG hrel hg hΔ
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval_two_var_poly (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_map_commute_2 σ G
  have is_unit_preserved_under_ring_map : u.map σ * bivariate_to_univariate (map σ G) + w.map σ * Polynomial.derivative
      (bivariate_to_univariate (map σ G)) =
      Polynomial.C (σ h_delta_2) := by
    rw [dehomogenize_mvpoly_fundamental.commutes_with_map_dehomogenize_mvpoly_fundamental, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := witt_vector_main_theorem_height_bound_framework_4 p q (map σ G) hq (hG.map σ) (homogeneous_form_eval_diophantine_approximation_main_2 ▸ hg) (σ h_delta_2) (u.map σ)
      (w.map σ) hΔ is_unit_preserved_under_ring_map
  exact ⟨θ, hinj, by rw [hfac, homogeneous_form_eval_diophantine_approximation_main_2]; rfl⟩

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds

end
