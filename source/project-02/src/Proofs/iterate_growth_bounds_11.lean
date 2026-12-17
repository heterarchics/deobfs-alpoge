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

namespace iterate_growth_coprime_bounds

theorem mono {d m : ℕ} {ε B B' : ℝ} (h : homogeneous_power_coprime_bound d m ε B) (h_lin_form_bound : B ≤ B') :
    homogeneous_power_coprime_bound d m ε B' := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  refine (h G L hG hsq hL x z y H hxz hy hV hH).trans ?_
  have l_pos : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h_alg_indep_apply : 0 ≤ H := by rw [hH]; exact le_max_of_le_left (abs_nonneg _)
  have ha : 0 ≤ L ^ (2 * d - 3 + 1 / m : ℝ) := Real.rpow_nonneg l_pos _
  have hb : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg h_alg_indep_apply l_pos) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_lin_form_bound ha) hb

theorem bound_explicit_estimate {d m : ℕ} {ε B : ℝ} (hd : 3 ≤ d) (hm : 0 < m) (hB : homogeneous_squarefree_coprime_bound d ε B) :
    homogeneous_power_coprime_bound d m ε (max B 0 * ((d : ℝ) + 1) ^ (1 / m : ℝ)) := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨s0, hs0⟩ := MvPolynomial.ne_zero_iff.mp h_min_spec
  have complexification_tensor_lift : 1 ≤ L := by
    have h := hL s0
    have h' : (1 : ℝ) ≤ |(G.coeff s0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hs0
    linarith
  have l_pos : 0 ≤ L := by linarith
  have h_pow_pos_4 : 0 < L := by linarith
  have one_le_h : 1 ≤ H := by
    rw [hH]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := by
        rintro rfl
        subst hx
        exact not_isUnit_zero (isCoprime_zero_left.mp hxz)
      exact le_max_of_le_right (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz)
    · exact le_max_of_le_left (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hx)
  have h_alg_indep_apply : 0 ≤ H := by linarith
  have h_h_pos : 0 < H := by linarith
  have hV0 : MvPolynomial.eval ![x, z] G ≠ 0 := by rw [← hV]; exact pow_ne_zero m hy
  have hb_applied_2 := hB G L hG hsq hL x z H hxz hV0 hH
  have delta_bound_hypothesis : max_distance (MvPolynomial.eval ![x, z] G) ≤ |(y : ℝ)| := by
    rw [← hV]; exact composite_algebraic_properties_structure.bivariate_poly_eval_bounds.log_absolute_value_bound hy hm
  have log_height_nonneg_3 : 0 ≤ max_distance (MvPolynomial.eval ![x, z] G) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have integrality_result : |(y : ℝ)| ^ m ≤ (d + 1) * L * H ^ d := by
    have h := composite_algebraic_properties_structure.bivariate_poly_eval_bounds.homogeneous_bivariate_eval_bound hG hL x z
    rw [← hH, ← hV, Int.cast_pow, abs_pow] at h
    exact h
  have y_hyp : |(y : ℝ)| ≤ (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) := by
    have hm0 : m ≠ 0 := hm.ne'
    calc |(y : ℝ)| = (|(y : ℝ)| ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) hm0).symm
      _ ≤ (((d : ℝ) + 1) * L * H ^ d) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) integrality_result (by positivity)
      _ = _ := by rw [one_div]
  have hK : (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) =
      ((d : ℝ) + 1) ^ (1 / m : ℝ) * L ^ (1 / m : ℝ) * H ^ ((d : ℝ) / m) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) l_pos) (pow_nonneg h_alg_indep_apply _),
      Real.mul_rpow (by positivity) l_pos, ← Real.rpow_natCast H d, ← Real.rpow_mul h_alg_indep_apply,
      mul_one_div]
  have hP : 0 ≤ L ^ (2 * d - 3) * (H * L) ^ ε :=
    mul_nonneg (pow_nonneg l_pos _) (Real.rpow_nonneg (mul_nonneg h_alg_indep_apply l_pos) _)
  have h1 : B * max_distance (MvPolynomial.eval ![x, z] G) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) :=
    mul_le_mul (le_max_left _ _) (delta_bound_hypothesis.trans y_hyp) log_height_nonneg_3 (le_max_right _ _)
  have log_bound_2 : H ^ (d - 2) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by
    calc H ^ (d - 2) ≤ B * max_distance (MvPolynomial.eval ![x, z] G) * L ^ (2 * d - 3) * (H * L) ^ ε :=
          hb_applied_2
      _ = B * max_distance (MvPolynomial.eval ![x, z] G) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP
  have h_analytic_on_nhd_2 : H ^ (d - 2) = H ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  have h_analytic_on_ball : L ^ (2 * d - 3) = L ^ (2 * (d : ℝ) - 3) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ 2 * d)]
    push_cast
    ring_nf
  rw [h_analytic_on_nhd_2, h_analytic_on_ball, hK] at log_bound_2
  rw [Real.rpow_sub h_h_pos, Real.rpow_add h_pow_pos_4, div_le_iff₀ (Real.rpow_pos_of_pos h_h_pos _)]
  refine log_bound_2.trans (le_of_eq ?_)
  ring

theorem le_iterate_self {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) : ∀ n b, b ≤ G^[n] b := by
  have hlt : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  intro n
  induction n with
  | zero => intro b; exact le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply]
    exact (hlt b).trans (ih (G b))

theorem mul_le_iterate_G_succ {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    G g * (g + 1) ≤ G^[99] g := by
  have hg : g + 1 ≤ G g := (Nat.succ_le_succ (Nat.le_succ g)).trans
    ((Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g))
  have h2 : G g * G g ≤ G (G g) := by
    calc G g * G g = G g ^ 2 := (sq _).symm
      _ ≤ (G g + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have h_iterate_bound_42 : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  calc G g * (g + 1) ≤ G g * G g := Nat.mul_le_mul_left _ hg
    _ ≤ G (G g) := h2
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := le_iterate_self hG 97 _
    _ = G^[99] g := h_iterate_bound_42.symm

end iterate_growth_coprime_bounds

theorem iterate_growth_coprime_bounds : conjecture_statement_d3 := by
  intro G G' h_inj_result hW g d main_theorem_assembly_3 hd m hm
  have key := iterate_growth_coprime_bounds.bound_explicit_estimate hd hm (hW g d main_theorem_assembly_3 hd)
  refine iterate_growth_coprime_bounds.mono key ?_
  have h_min_spec : (0 : ℝ) ≤ (G g : ℝ) := Nat.cast_nonneg _
  have moller_column_decomposition : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have exp_nilpotent_intertiner : (1 / m : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_one (by linarith)]
    exact this
  have house_pow_le_pow_house : ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ (d : ℝ) + 1 := by
    calc ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ ((d : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le moller_column_decomposition exp_nilpotent_intertiner
      _ = (d : ℝ) + 1 := Real.rpow_one _
  have logHeight_nat_bound : G g * (d + 1) ≤ G' g :=
    (Nat.mul_le_mul_left _ (by omega)).trans
      ((iterate_growth_coprime_bounds.mul_le_iterate_G_succ h_inj_result.1 g).trans (h_inj_result.2 g))
  have finrank_eq_3 : (G g : ℝ) * ((d : ℝ) + 1) ≤ (G' g : ℝ) := by exact_mod_cast logHeight_nat_bound
  rw [max_eq_left h_min_spec]
  exact (mul_le_mul_of_nonneg_left house_pow_le_pow_house h_min_spec).trans finrank_eq_3

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
