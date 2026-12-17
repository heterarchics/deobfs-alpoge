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

namespace exp_iterate_growth_bound

theorem exp_bound_by_iterate {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    Real.exp (G g) ≤ (G^[99] g : ℕ) := by
  have fiber_product_construction : id ≤ G := fun b => by
    have h : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    exact (show b ≤ b + 2 by omega).trans (h.le.trans (hG.2 b))
  have h1 : 1 ≤ G g := le_trans (Nat.succ_le_of_lt (by positivity)) (hG.2 g)
  have h3 : 3 ^ G g ≤ G (G g) := by
    calc 3 ^ G g ≤ (G g + 2) ^ G g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have h_iterate_bound_42 : G (G g) ≤ G^[99] g := by
    have := Function.iterate_add_apply G 97 2 g
    rw [show 97 + 2 = 99 from rfl] at this
    rw [this]
    exact Function.id_le_iterate_of_id_le fiber_product_construction 97 (G^[2] g)
  have he : Real.exp (G g) ≤ (3 : ℝ) ^ G g := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc Real.exp (G g) ≤ (3 : ℝ) ^ G g := he
    _ ≤ (G^[99] g : ℕ) := by exact_mod_cast h3.trans h_iterate_bound_42

end exp_iterate_growth_bound

theorem exp_iterate_growth_bound : lift_implication_to_lift_preservation_main_theorems_2 := by
  intro G G' hL hP g d main_theorem_assembly_3 y hy hg a b
  have tensor_add_subgroup_closure := main_result_140
  have moller_character_formula : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hg
    · exact h
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, moller_character_formula⟩, ⟨0, moller_character_formula⟩)⟩
  have hg1 : finrank ℚ ℚ ≤ g := by rw [Module.finrank_self]; omega
  set ε : ℝ := 1 / (g + 1) with set_eps
  have hε : 0 < ε := by positivity
  set B : ℝ := (G g : ℝ)
  have hB := hP g d main_theorem_assembly_3
  set P : ℤ := ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) with h_p_def_4
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (hy.ne (Finset.mem_Ioi.1 hj).ne)
  have delta_bound_hypothesis : 0 < max_distance P :=
    Finset.prod_pos fun p hp => by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have key := hB ℚ hg1 (fun i => (y i : ℚ)) (Int.cast_injective.comp hy)
  have hH : pairwise_difference_log_height (fun i => (y i : ℚ)) =
      Real.log ((⨆ p : Fin d × Fin d, |y p.1 - y p.2| : ℤ) : ℝ) := by
    have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
    refine Eq.trans ?_ this
    unfold pairwise_difference_log_height
    congr 1
    ext p
    simp
  have hS : sum_log_abs_norm_places (minimal_difference_places fun i => (y i : ℚ)) ≤ Real.log (max_distance P) := by
    obtain ⟨hfin, hsum⟩ := tensor_add_subgroup_closure.2.2.2 P hP0
    rw [← hsum]
    refine (tensor_add_subgroup_closure.1 ℚ _ _).2 hfin ?_
    intro w hw
    obtain ⟨i, j, a', b', hij, hlt⟩ := hw
    obtain ⟨c, hc⟩ := adelic_structure.finite_place_vandermonde_divisibility.difference_divides_vandermonde_product y hij
    show w (P : ℚ) < 1
    have h1 : w ((y a' : ℚ) - y b') ≤ 1 := by
      have := adelic_structure.finite_place_vandermonde_divisibility.finite_place_integer_bound_valuation_bounds_and_contradictions w (y a' - y b')
      push_cast at this
      exact this
    rw [h_p_def_4, hc]
    push_cast
    rw [map_mul]
    calc w ((y i : ℚ) - y j) * w (c : ℚ) ≤ w ((y i : ℚ) - y j) * 1 :=
          mul_le_mul_of_nonneg_left (adelic_structure.finite_place_vandermonde_divisibility.finite_place_integer_bound_valuation_bounds_and_contradictions w c) (apply_nonneg w _)
      _ < 1 := by rw [mul_one]; exact hlt.trans_le h1
  rw [hH, NumberField.discr_rat] at key
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at key
  set M : ℤ := ⨆ p : Fin d × Fin d, |y p.1 - y p.2| with hM
  have hab : |y a - y b| ≤ M :=
    le_ciSup (f := fun p : Fin d × Fin d => |y p.1 - y p.2|) (Set.finite_range _).bddAbove (a, b)
  have hab' : |((y a : ℝ) - y b)| ≤ (M : ℝ) := by exact_mod_cast hab
  have hR : 0 ≤ Real.exp B * max_distance P ^ (1 + ε) := by positivity
  have exp_nilpotent_intertiner : Real.exp B ≤ (G' g : ℝ) :=
    (exp_iterate_growth_bound.exp_bound_by_iterate hL.1 g).trans (by exact_mod_cast hL.2 g)
  calc |((y a : ℝ) - y b)| ≤ (M : ℝ) := hab'
    _ ≤ Real.exp B * max_distance P ^ (1 + ε) := by
      rcases le_or_gt (M : ℝ) 0 with h | h
      · exact h.trans hR
      · rw [← Real.exp_log h, Real.rpow_def_of_pos delta_bound_hypothesis, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ 1 + ε)
        nlinarith
    _ ≤ (G' g : ℝ) * max_distance P ^ (1 + ε) := by gcongr

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
