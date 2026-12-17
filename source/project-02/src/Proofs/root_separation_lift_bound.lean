import Proofs.radical_mahler_measure
import Proofs.pairwise_root_product_bound
import Proofs.shifted_polynomial_homogenization
import Proofs.galois_roots_discriminant_height
import Proofs.vandermonde_divisibility
import Proofs.root_separation_bound
import Proofs.nonarchimedean_absval_divisibility
import Proofs.main_result_2
import Proofs.polynomial_root_approximation
import Proofs.roots_degree_combined
import Proofs.discriminant_height_conj
import Proofs.homogenization_discriminant
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.split_poly_discriminant
import Proofs.finite_place_valuation_lemma
import Proofs.place_multiplicity_product_formula
import Proofs.different_ideal_norm_bound
import Proofs.valuation_integral_element_2
import Proofs.unramified_valuation_criterion
import Proofs.dixon_vojta_bound
import Proofs.bivariate_poly_bounds
import Proofs.discriminant_ramified_bound
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding
open adelic_structure

namespace root_separation_lift

lemma sum_elim_reindex {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G g * g ≤ G' g ∧ 1 ≤ G' g := by
  obtain ⟨⟨-, size_bound_3⟩, is_match_at⟩ := hL
  have house_pow_le_pow_house : ∀ x : ℕ, x + 2 ≤ (x + 2) ^ (x + 2) := fun x => by
    simpa using Nat.pow_le_pow_right (show 0 < x + 2 by omega) (show 1 ≤ x + 2 by omega)
  have fiber_product_construction : ∀ x, x ≤ G x := fun x => le_trans (by omega) (le_trans (house_pow_le_pow_house x) (size_bound_3 x))
  have h2 : G^[2] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun x => fiber_product_construction x) (by norm_num : 2 ≤ 99) g
  have h_iso : G^[2] g = G (G g) := rfl
  have hsq : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hg := fiber_product_construction g
  have hB := size_bound_3 (G g)
  have hmul : G g * g ≤ G g * G g := Nat.mul_le_mul_left _ hg
  have key : G g * g ≤ G (G g) := by nlinarith
  have one : 1 ≤ G (G g) := le_trans (Nat.one_le_two_pow.trans (by
    calc 2 ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left (by omega) _)) hB
  exact ⟨le_trans key (h_iso ▸ h2.trans (is_match_at g)), le_trans one (h_iso ▸ h2.trans (is_match_at g))⟩

lemma mono (hS : encoding_axioms) {f : ℤ[X]} {α β : ℂ} {ε B B' : ℝ} (h_lin_form_bound : B ≤ B')
    (h : ‖α - β‖ ≤ B * discr_bound f * max_distance (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * max_distance f.leadingCoeff *
        min |(f.discr : ℝ)| (max_distance f.discr * √|(f.discr : ℝ)|) *
          max_distance (f.leadingCoeff * f.discr) ^ ε) :
    ‖α - β‖ ≤ B' * discr_bound f * max_distance (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B' * max_distance f.leadingCoeff *
        min |(f.discr : ℝ)| (max_distance f.discr * √|(f.discr : ℝ)|) *
          max_distance (f.leadingCoeff * f.discr) ^ ε := by
  have hR : 0 ≤ max_distance (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_nonneg (le_trans zero_le_one (hS.1 _).1) _
  have r_le_a_prime : 0 ≤ max_distance f.leadingCoeff := le_trans zero_le_one (hS.1 _).1
  have ball_in_set : 0 ≤ max_distance f.discr := le_trans zero_le_one (hS.1 _).1
  have hdb : 0 ≤ discr_bound f :=
    le_min (abs_nonneg _) (mul_nonneg ball_in_set (Real.rpow_nonneg (abs_nonneg _) _))
  have hm : 0 ≤ min |(f.discr : ℝ)| (max_distance f.discr * √|(f.discr : ℝ)|) :=
    le_min (abs_nonneg _) (mul_nonneg ball_in_set (Real.sqrt_nonneg _))
  constructor
  · calc ‖α - β‖ ≤ B * discr_bound f * max_distance (f.leadingCoeff * f.discr) ^ ε := h.1
      _ ≤ B' * discr_bound f * max_distance (f.leadingCoeff * f.discr) ^ ε := by gcongr
  · calc _ ≤ _ := h.2
      _ ≤ _ := by gcongr

lemma sigma_tendsto_at_top (hS : encoding_axioms) (hL : discriminant_valuation_upper_bound) {d : ℕ} (hd : 3 ≤ d)
    {ε centralizer_extension : ℝ} (hε : 0 < ε) (h_weight_nonneg_2 : 0 ≤ centralizer_extension) (hBc : root_separation_bound_lift_preservation_main_theorems d ε centralizer_extension) {f : ℤ[X]}
    (hfd : f.natDegree = d) (hD : f.discr ≠ 0) {α β : ℂ} (hα : α ∈ f.rootSet ℂ)
    (hβ : β ∈ f.rootSet ℂ) :
    ‖α - β‖ ≤ centralizer_extension * d * discr_bound f * max_distance (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ centralizer_extension * d * max_distance f.leadingCoeff *
        min |(f.discr : ℝ)| (max_distance f.discr * √|(f.discr : ℝ)|) *
          max_distance (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
  have h_poly_coeff_nonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have hP1 : (0 : ℝ) < (adelic_structure.main_theorem_31.index_var f.discr f.leadingCoeff : ℝ) := by
    exact_mod_cast adelic_structure.main_theorem_31.factor_positive _ _
  have h_theta : (0 : ℝ) < (adelic_structure.main_theorem_31.index_var f.leadingCoeff f.discr : ℝ) := by
    exact_mod_cast adelic_structure.main_theorem_31.factor_positive _ _
  have leading_coeff_abs_pos : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast h_poly_coeff_nonneg)
  have r1 := hBc f (d * (d - 1))
    ((f.discr : ℚ) / (adelic_structure.main_theorem_31.index_var f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)))
    hfd hD hN
    (div_ne_zero (by exact_mod_cast hD)
      (pow_ne_zero _ (by exact_mod_cast (adelic_structure.main_theorem_31.factor_positive _ _).ne')))
    (fun K _ _ γ w hγ =>
      adelic_structure.main_theorem_31.nonarchimedean_discr_bound_general w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
    (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast h_poly_coeff_nonneg)))
    (fun K _ _ γ w hγ =>
      adelic_structure.main_theorem_31.nonarchimedean_discr_bound_quadratic w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
  have real_inequality_convexity := hBc f 1 ((d : ℚ) * f.discr /
      ((f.leadingCoeff : ℚ) * (adelic_structure.main_theorem_31.index_var f.leadingCoeff f.discr : ℚ))) hfd hD
    one_pos
    (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
      (mul_ne_zero (by exact_mod_cast h_poly_coeff_nonneg)
        (by exact_mod_cast (adelic_structure.main_theorem_31.factor_positive _ _).ne')))
    (fun K _ _ γ w hγ =>
      adelic_structure.main_theorem_31.nonarchimedean_discr_root_bound w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have hS1 := hS.1
  have hR1 : 1 ≤ max_distance (f.leadingCoeff * f.discr) := (hS1 _).1
  have r_expression : max_distance (f.leadingCoeff * f.discr) ^ (1 + ε) =
      max_distance (f.leadingCoeff * f.discr) * max_distance (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_one_add' (by linarith) (by linarith)
  have radius_bound : 0 ≤ max_distance (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
  have hRA := adelic_structure.main_theorem_31.mul_norm_eq_max h_poly_coeff_nonneg hD
  have h_nm : max_distance (f.leadingCoeff * f.discr) =
      max_distance f.discr * adelic_structure.main_theorem_31.index_var f.discr f.leadingCoeff := by
    rw [mul_comm]
    exact adelic_structure.main_theorem_31.mul_norm_eq_max hD h_poly_coeff_nonneg
  have h_eventually_bound_2 : max_distance (f.leadingCoeff * f.discr) ≤ max_distance f.leadingCoeff * max_distance f.discr :=
    (hS1 _).2.2 _
  have h_max_dist_bound : 1 ≤ max_distance f.discr := (hS1 _).1
  have max_dist_le_abs : max_distance f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 h_poly_coeff_nonneg
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [r_expression] at r1 r2 real_inequality_convexity
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 real_inequality_convexity
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
  rw [Nat.cast_one, inv_one, Real.rpow_one] at real_inequality_convexity
  have exp_nilpotent_intertiner : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
  rw [exp_nilpotent_intertiner] at r1
  have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hsq] at r2
  have exponential_size_bound := adelic_structure.main_theorem_31.real_param_inequality_rewrite h_weight_nonneg_2 radius_bound (by linarith) (by positivity) hP1 moller_column_decomposition h_nm r1
  have product_le_exponential := adelic_structure.main_theorem_31.real_scaled_inequality_bound h_weight_nonneg_2 radius_bound (Real.sqrt_nonneg _) leading_coeff_abs_pos moller_column_decomposition h_eventually_bound_2
    (by linarith) r2
  obtain ⟨card_le_two_pow_threshold, complex_expression_le_bound⟩ := adelic_structure.main_theorem_31.real_double_inequality_bound h_weight_nonneg_2 radius_bound (abs_nonneg _) leading_coeff_abs_pos h_theta
    (by linarith) max_dist_le_abs hRA real_inequality_convexity
  unfold discr_bound
  rw [hfd]
  exact ⟨adelic_structure.main_theorem_31.min_bound_real complex_expression_le_bound exponential_size_bound, adelic_structure.main_theorem_31.min_bound_real card_le_two_pow_threshold product_le_exponential⟩

end root_separation_lift

theorem root_separation_lift : lift_implication_root_sep_to := by
  intro G G' h_inj_result hW g d main_theorem_assembly_3
  show root_separation_bound_general d (1 / ((g : ℝ) + 1)) (G' g)
  have h_divisor_2 := resultant_vandermonde_product
  have hS := discriminant_implies_height_properties h_divisor_2
  have three_div_sqrt_t := discriminant_bound_implication_discriminant_height_main h_divisor_2
  obtain ⟨h_extra_22, wronskian_valuation_bounds⟩ := root_separation_lift.sum_elim_reindex h_inj_result g
  have hε : (0 : ℝ) < 1 / ((g : ℝ) + 1) := by positivity
  have hBc : root_separation_bound_lift_preservation_main_theorems d (1 / ((g : ℝ) + 1)) (G g) := hW g d main_theorem_assembly_3
  intro f hfd hD α hα β hβ
  rcases lt_or_ge d 3 with hd | hd
  · by_cases modular_difference_expression_derivative : d = 2
    · subst modular_difference_expression_derivative
      exact root_separation_lift.mono hS (by exact_mod_cast wronskian_valuation_bounds)
        (adelic_structure.main_theorem_31.pair_satisfies h_divisor_2 hS hfd hD hα hβ _ hε)
    · refine root_separation_lift.mono hS (B := 0) (Nat.cast_nonneg _) ?_
      rw [adelic_structure.main_theorem_31.linear_poly_unique_root (by omega) hα hβ]
      simp
  · have hle : (G g : ℝ) * d ≤ G' g := by
      have h1 : ((G g * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_extra_22
      have h2 : (d : ℝ) ≤ g := by exact_mod_cast main_theorem_assembly_3
      push_cast at h1
      nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
    exact root_separation_lift.mono hS hle
      (root_separation_lift.sigma_tendsto_at_top hS three_div_sqrt_t hd hε (Nat.cast_nonneg _) hBc hfd hD hα hβ)

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
