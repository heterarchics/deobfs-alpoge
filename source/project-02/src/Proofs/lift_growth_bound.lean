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

namespace lift_factorial_bound

theorem lift_growth_bound_lift_factorial_bound (G G' : ℕ → ℕ) (hL : Lift G G') {g d : ℕ} (main_theorem_assembly_3 : d ≤ g)
    (hd : 3 ≤ d) :
    box_set d * box_set d ^ (d - 2) * (G g : ℝ) ≤ G' g := by
  obtain ⟨⟨hmono, size_bound_3⟩, hlift⟩ := hL
  have hinf : ∀ b, b ≤ G b := fun b =>
    le_trans (le_trans (by omega : b ≤ b + 2) (Nat.le_self_pow (by omega) (b + 2))) (size_bound_3 b)
  have h2 : G (G g) ≤ G' g := by
    have hm := hmono.monotone_iterate_of_le_map (hinf g)
    have h_iterate_le_4 : G^[2] g ≤ G^[99] g := hm (by norm_num)
    exact le_trans h_iterate_le_4 (hlift g)
  set a := G g with ha_def
  have ha : (g + 2) ^ (g + 2) ≤ a := size_bound_3 g
  have exp_nilpotent_intertiner : (d + 2) ^ 3 * (d - 1) ≤ a + 1 :=
    calc (d + 2) ^ 3 * (d - 1) ≤ (d + 2) ^ 3 * (d + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a + 1 := le_trans ha (Nat.le_succ a)
  have logHeight_nat_bound : 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ G' g :=
    calc 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ 2 ^ (a + 1) * (a + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner) (by omega)
      _ ≤ (a + 2) ^ (a + 1) * (a + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 2) ^ (a + 2) := by ring
      _ ≤ G a := size_bound_3 a
      _ ≤ G' g := h2
  have finrank_eq_3 : box_set d * box_set d ^ (d - 2) = (2 : ℝ) ^ ((d + 2) ^ 3 * (d - 1)) := by
    unfold box_set
    rw [← pow_succ', ← pow_mul, show d - 2 + 1 = d - 1 by omega]
  rw [finrank_eq_3]
  exact_mod_cast logHeight_nat_bound

end lift_factorial_bound

open lift_factorial_bound in
theorem lift_factorial_bound : lift_implication_conditional_on_root_pair_lift_preservation_main_theorems_3 := by
  intro hsize h_main_intro G G' hL hw g d main_theorem_assembly_3 hd f hf hD x y V hxy hV hV0
  have hw' := hw g d main_theorem_assembly_3
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := bounded_height_framework.height_bound_conjectures_2.adelic_structure.exists_roots_of_degree.monic_splits_has_roots f d hf
  obtain ⟨h_finset_bound, p, β, hg, hgl, h_g_d_bound, hβ, h_r_prime⟩ :=
    bounded_height_framework.height_bound_conjectures_2.adelic_structure.homogenization_pair_product bounded_height_framework.height_bound_conjectures_2.adelic_structure.resultant_vandermonde_product
      f d x y V α hf hα hxy hV hV0
  have kernel_nonzero : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [h_finset_bound, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := h_main_intro d (by omega) α x y kernel_nonzero
  obtain ⟨-, hdisc⟩ := bounded_height_framework.height_bound_conjectures_2.adelic_structure.resultant_vandermonde_product ℤ ℂ f d α rational_in_zmultiples_implies_zero hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with h_p_def_4
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, h_p_def_4]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨-, -, hM, -⟩ := hsize d f rational_in_zmultiples_implies_zero hf
  have hM' := hM α hα
  have h_discr_ne_zero : p.discr ≠ 0 := h_g_d_bound ▸ hD
  have hdiam := (hw' p hg h_discr_ne_zero (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, h_g_d_bound] at hdiam
  rw [← h_r_prime a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm h_finset_bound
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with h_sigma_over_sqrt_m
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have exists_orthogonal_nilpotent_element : min |(f.discr : ℝ)| (max_distance f.discr * s) = s * min (max_distance f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← h_sigma_over_sqrt_m, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (max_distance _) s]
  rw [exists_orthogonal_nilpotent_element] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set matrix_analyticity_and_symmetric_bounds := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set nested_bool_fin_sum_type := ‖β a - β b‖
  set ε : ℝ := 1 / ((g : ℝ) + 1) with set_eps
  set e_base_sequence : ℝ := box_set d * box_set d ^ (d - 2) * (G g : ℝ) with hB0
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ matrix_analyticity_and_symmetric_bounds := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have h_poly_ineq : 0 ≤ box_set d := by unfold box_set; positivity
  have moller_column_decomposition : d - 1 = (d - 2) + 1 := by omega
  have lattice_bound : 0 ≤ height_bound_conjectures_2.size f := Nat.cast_nonneg _
  have key : s * H ^ (d - 2) ≤ s * (e_base_sequence * max_distance V * min (max_distance f.discr) s *
      height_bound_conjectures_2.size f ^ (d - 2) * max_distance (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (box_set d * matrix_analyticity_and_symmetric_bounds ^ (d - 2) * Lp * nested_bool_fin_sum_type) := by gcongr
      _ = box_set d * (A * matrix_analyticity_and_symmetric_bounds) ^ (d - 2) * ((A * Lp) * nested_bool_fin_sum_type) := by rw [moller_column_decomposition]; ring
      _ ≤ box_set d * (box_set d * height_bound_conjectures_2.size f) ^ (d - 2) * (|(V : ℝ)| * nested_bool_fin_sum_type) := by
          rw [← hVn]; gcongr
      _ ≤ box_set d * (box_set d * height_bound_conjectures_2.size f) ^ (d - 2) *
          ((G g : ℝ) * max_distance V * (s * min (max_distance f.discr) s) * max_distance (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by rw [hB0]; ring
  have hfin := le_of_mul_le_mul_left key hs0
  have delta_bound_hypothesis : ∀ m : ℤ, 0 ≤ max_distance m := fun m => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  have hR : 0 ≤ max_distance V * min (max_distance f.discr) s * height_bound_conjectures_2.size f ^ (d - 2) *
      max_distance (V * f.discr) ^ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (delta_bound_hypothesis V) (le_min (delta_bound_hypothesis _) hs0.le))
      (pow_nonneg lattice_bound _)) (Real.rpow_nonneg (delta_bound_hypothesis _) _)
  calc H ^ (d - 2) ≤ e_base_sequence * (max_distance V * min (max_distance f.discr) s * height_bound_conjectures_2.size f ^ (d - 2) *
        max_distance (V * f.discr) ^ ε) := hfin.trans_eq (by ring)
    _ ≤ (G' g : ℝ) * (max_distance V * min (max_distance f.discr) s * height_bound_conjectures_2.size f ^ (d - 2) *
        max_distance (V * f.discr) ^ ε) := mul_le_mul_of_nonneg_right (lift_growth_bound_lift_factorial_bound G G' hL main_theorem_assembly_3 hd) hR
    _ = _ := by ring

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
