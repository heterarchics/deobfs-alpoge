import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.height_bound_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding adelic_structure
open NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding adelic_structure

namespace monotone_exponent_sieve

theorem eval_vanishes_monotone {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e') :
    bounded_algebraic_dependence e t → bounded_algebraic_dependence e' t := fun ⟨H, h0, ⟨hd, hc⟩, hz⟩ =>
  ⟨H, h0, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem loc_scale {g s : ℕ} (hs : 2 * g + 3 ≤ s) {h A : ℝ} (hA : 0 ≤ A)
    (hh : (1 - 2 / ((s : ℝ) + 1)) * h ≤ A) : h ≤ (1 + 1 / ((g : ℝ) + 1)) * A := by
  have hs' : (2 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hpos : (0 : ℝ) < s - 1 := by linarith
  have e : ((s : ℝ) + 1) * ((1 - 2 / ((s : ℝ) + 1)) * h) = (s - 1) * h := by
    field_simp; ring
  have key : ((s : ℝ) - 1) * h ≤ (s + 1) * A := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hh hs1.le
  have eg : (1 + 1 / ((g : ℝ) + 1)) = (g + 2) / (g + 1) := by field_simp; ring
  rw [eg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ g + 1)
  have degree_formula_local_embedding_approximation := mul_nonneg hA (by linarith : (0 : ℝ) ≤ s - 2 * g - 3)
  by_contra hc
  push Not at hc
  have unit_shift_lemma := mul_lt_mul_of_pos_left hc hpos
  nlinarith

end monotone_exponent_sieve

theorem monotone_exponent_sieve : consequence_variant_one := by
  intro hP hN G G₁ G' hG hL hD hS g d main_theorem_assembly_3 F _ _ hr y hy
  have hP0 : ∀ S : Set (FinitePlace F), 0 ≤ sum_log_abs_norm_places S := fun S => (hP.1 F S S).1
  have l_pos : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases hN F d y hy with h0 | ⟨d', y', rfl, hy', k_nonneg, h_coeff_eq_15, hc, hle⟩
  · rw [h0]
    exact add_nonneg (mul_nonneg (by linarith) (add_nonneg (hP0 _) l_pos)) (Nat.cast_nonneg _)
  obtain ⟨s, X, hs, hsG, weighted_monomial_function, hspec, h_weighted_result⟩ := hD (2 * g + 3) d' F y' (by omega) hy' k_nonneg h_coeff_eq_15
  set r := finrank ℚ F with h_def_4
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hC : G (s + r) ≤ G^[9] s := by
    have h1 : s + r ≤ G^[0 + 1] s := hG.c_plus_8_le_C (x := s) (y := r) le_rfl (by simp; omega)
    exact hG.up (hG.iterate_bound_apply_g h1) (by norm_num)
  unfold height_bound_variant_one_lift_preservation_main_theorems height_bound_property_lift_preservation_main_theorems at hS
  rcases hS s d' X weighted_monomial_function F y' hy' hspec with hex | opaque_X_property_from_group_data
  · exact absurd (monotone_exponent_sieve.eval_vanishes_monotone hC hex) h_weighted_result
  rw [hc] at opaque_X_property_from_group_data
  beta_reduce at opaque_X_property_from_group_data
  rw [← h_def_4] at opaque_X_property_from_group_data
  set P := sum_log_abs_norm_places (minimal_difference_places y)
  set L := Real.log |(NumberField.discr F : ℝ)|
  set C : ℝ := ((G (s + r) : ℕ) : ℝ) with h_c_def_3
  have c_pos : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have key : (1 - 2 / ((s : ℝ) + 1)) * logHeight y' ≤ P + L + r * C := by
    have := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data hr0.le
    have e1 : (r : ℝ) * ((1 - 2 / ((s : ℝ) + 1)) * (logHeight y' / r)) =
        (1 - 2 / ((s : ℝ) + 1)) * logHeight y' := by field_simp
    have e2 : (r : ℝ) * (P / r + (L / r + C)) = P + L + r * C := by field_simp; ring
    rw [e1, e2] at this
    exact this
  have hh := monotone_exponent_sieve.loc_scale hs
    (add_nonneg (add_nonneg (hP0 _) l_pos) (mul_nonneg hr0.le c_pos)) key
  have logHeight_nat_bound : 2 * r * G (s + r) + r ≤ G' g := by
    have a : 2 * g + 3 ≤ G₁^[1] g := by
      have := hL.1.2 g
      have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Function.iterate_one]; nlinarith
    have b : G (s + r) ≤ G₁^[2] g := by
      have : G₁ (2 * g + 3) ≤ G₁^[2] g := by
        simpa using hL.1.1 (by simpa using a)
      exact (hC.trans hsG).trans this
    have m_theorem : r ≤ G₁^[2] g :=
      hL.1.up (hL.1.le_iterate_self 0 g |>.trans' (by simpa using hr)) (by norm_num)
    have two : 2 ≤ G₁^[2] g := by
      have := hL.1.grows_at_least_b_plus_two (G₁^[1] g)
      have : G₁ (G₁^[1] g) = G₁^[2] g := by simp [Function.iterate_succ_apply']
      omega
    have m1 : 2 * r ≤ G₁^[3] g := hL.1.entropy_subadditive two m_theorem
    have double_poly_map : 2 * r * G (s + r) ≤ G₁^[4] g := hL.1.entropy_subadditive m1 (hL.1.up b (by norm_num))
    have implication_chain_7 : 2 * r * G (s + r) + r ≤ G₁^[5] g := hL.1.c_plus_8_le_C double_poly_map (hL.1.up m_theorem (by norm_num))
    exact hL.le implication_chain_7 (by norm_num)
  have g_cubed_bound : 2 * (r : ℝ) * C + r ≤ (G' g : ℝ) := by
    rw [h_c_def_3]; exact_mod_cast logHeight_nat_bound
  have epsilon_minus_one_mem : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_r_ne_zero := mul_le_mul_of_nonneg_right epsilon_minus_one_mem (mul_nonneg hr0.le c_pos)
  have hPL : 0 ≤ P + L := add_nonneg (hP0 _) l_pos
  calc pairwise_difference_log_height y ≤ logHeight y' + r := hle
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L + r * C) + r := by linarith
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L) + (G' g : ℝ) := by nlinarith

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
