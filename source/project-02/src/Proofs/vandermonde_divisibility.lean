import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

namespace finite_place_vandermonde_divisibility

theorem finite_place_integer_bound_valuation_bounds_and_contradictions (w : FinitePlace ℚ) (n : ℤ) : w (n : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := fun x : ℚ => w x) (by simp) (by simp)
    (fun x => by simp) (fun x y => FinitePlace.add_le w x y)

theorem difference_divides_vandermonde_product {d : ℕ} (y : Fin d → ℤ) {i j : Fin d} (h : i ≠ j) :
    y i - y j ∣ ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (Finset.dvd_prod_of_mem (fun j => y i - y j) (Finset.mem_Ioi.2 h)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j ∈ Finset.Ioi i, (y i - y j)) (Finset.mem_univ i))
  · rw [← neg_sub, neg_dvd]
    exact (Finset.dvd_prod_of_mem (fun i => y j - y i) (Finset.mem_Ioi.2 h)).trans
      (Finset.dvd_prod_of_mem (fun j => ∏ i ∈ Finset.Ioi j, (y j - y i)) (Finset.mem_univ j))

end finite_place_vandermonde_divisibility

theorem finite_place_vandermonde_divisibility : implication_chain_4_discriminant_height_main := by
  intro tensor_add_subgroup_closure points d ε hε
  obtain ⟨B, hB⟩ := points d 1 ε hε
  refine ⟨Real.exp B, fun y hy hg a b => ?_⟩
  have hd : Nonempty (Fin d × Fin d) := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hg
    · exact ⟨(⟨0, h⟩, ⟨0, h⟩)⟩
  set P : ℤ := ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) with h_p_def_4
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (hy.ne (Finset.mem_Ioi.1 hj).ne)
  have delta_bound_hypothesis : 0 < max_distance P :=
    Finset.prod_pos fun p hp => by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have key := hB ℚ (by simp) (fun i => (y i : ℚ)) (Int.cast_injective.comp hy)
  have hH : pairwise_difference_log_height (fun i => (y i : ℚ)) =
      Real.log ((⨆ p : Fin d × Fin d, |y p.1 - y p.2| : ℤ) : ℝ) := by
    have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
    refine Eq.trans ?_ this
    unfold pairwise_difference_log_height
    congr 1
    ext p
    simp
  have hS : sum_log_abs_norm_places (minimal_difference_places fun i => (y i : ℚ)) ≤ Real.log (max_distance P) := by
    obtain ⟨hfin, hsum⟩ := tensor_add_subgroup_closure.2.2.2 P hP
    rw [← hsum]
    refine (tensor_add_subgroup_closure.1 ℚ _ _).2 hfin ?_
    intro w hw
    obtain ⟨i, j, a', b', hij, hlt⟩ := hw
    obtain ⟨c, hc⟩ := finite_place_vandermonde_divisibility.difference_divides_vandermonde_product y hij
    show w (P : ℚ) < 1
    have h1 : w ((y a' : ℚ) - y b') ≤ 1 := by
      have := finite_place_vandermonde_divisibility.finite_place_integer_bound_valuation_bounds_and_contradictions w (y a' - y b')
      push_cast at this
      exact this
    rw [h_p_def_4, hc]
    push_cast
    rw [map_mul]
    calc w ((y i : ℚ) - y j) * w (c : ℚ) ≤ w ((y i : ℚ) - y j) * 1 :=
          mul_le_mul_of_nonneg_left (finite_place_vandermonde_divisibility.finite_place_integer_bound_valuation_bounds_and_contradictions w c) (apply_nonneg w _)
      _ < 1 := by rw [mul_one]; exact hlt.trans_le h1
  rw [hH, NumberField.discr_rat] at key
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at key
  set M : ℤ := ⨆ p : Fin d × Fin d, |y p.1 - y p.2| with hM
  have hab : |y a - y b| ≤ M :=
    le_ciSup (f := fun p : Fin d × Fin d => |y p.1 - y p.2|) (Set.finite_range _).bddAbove (a, b)
  have hab' : |((y a : ℝ) - y b)| ≤ (M : ℝ) := by exact_mod_cast hab
  have hR : 0 ≤ Real.exp B * max_distance P ^ (1 + ε) := by positivity
  calc |((y a : ℝ) - y b)| ≤ (M : ℝ) := hab'
    _ ≤ Real.exp B * max_distance P ^ (1 + ε) := by
      rcases le_or_gt (M : ℝ) 0 with h | h
      · exact h.trans hR
      · rw [← Real.exp_log h, Real.rpow_def_of_pos delta_bound_hypothesis, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ 1 + ε)
        nlinarith

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
