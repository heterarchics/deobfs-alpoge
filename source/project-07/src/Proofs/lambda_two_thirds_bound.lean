module
public import Proofs.counting_points_on_curve

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
open scoped Polynomial

theorem chain_to_lambda_two_thirds_holds : chain_to_lambda_two_thirds := by
  intro h_intro_52 h_d_eq_eval hSub rank_bound_inequality bounding_constant_existence_2 intro_hypothesis_6 f a htop ha hm
  obtain ⟨H, C0, hH, valuation_compat_3, h_module_ext⟩ := h_intro_52 f (1 / 60) (by norm_num)
  obtain ⟨κ, c1, e1, hκ, h_param_6, hc1, he1, term_lfsxig⟩ := rank_bound_inequality f (2 / 3) 4 a htop (by norm_num) ha
  obtain ⟨cs, r, g, hcs, hr, hg, hfv⟩ := bounding_constant_existence_2 f a htop ha hm
  obtain ⟨galois_ring_of_integers, implication_chain⟩ := hSub 2 (by norm_num)
  rw [hm] at term_lfsxig
  have h_finrank_sum_eq : ((2 / 3 : ℚ) : ℝ) = 2 / 3 := by norm_num
  have finrank_dual_sum : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = 8 / 3 := by norm_num
  have final_cond : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) = 2 := by norm_num
  simp only [h_finrank_sum_eq] at term_lfsxig
  simp only [finrank_dual_sum, final_cond] at term_lfsxig
  have analytic_approx : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)| := fun u v h boolean_component_weight => (term_lfsxig u v h boolean_component_weight).1
  have iterated_tower_bounds_2 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)| := fun u v h boolean_component_weight => (term_lfsxig u v h boolean_component_weight).2
  simp only [Nat.cast_ofNat] at implication_chain
  have h_galois_ring_nonneg : 0 ≤ galois_ring_of_integers := by
    have h := implication_chain 0 1 0 1 0 ∅ one_pos le_rfl (fun t ht => absurd (ht.1.trans ht.2) (by norm_num))
      (by simp)
    rw [zero_div, Real.zero_rpow (by norm_num), add_zero, mul_one] at h
    simpa using h
  have hmem : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region (2 / 3) a κ c1 ↔
      (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) := by
    intro z
    simp only [approximate_power_region, Set.mem_ofPred_eq, Rat.cast_intCast, h_finrank_sum_eq]
  set embed_torsion : ℝ := min (min (a / 2) (1 / (2 * (a + κ)))) (1 / 2)
  have h_embed_torsion_pos : 0 < embed_torsion := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  obtain ⟨option_indexed_sequence, covering_property_fast_growing_bounds_algebraic, h_aeval_eq_submodule, hW⟩ := intro_hypothesis_6 g r embed_torsion hr h_embed_torsion_pos hg
  obtain ⟨Cb, range_bdd_above⟩ : ∃ Cb : ℝ, ∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ),
      (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region (2 / 3) a κ c1 ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
        B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ Cb * N ^ (10 / 11 : ℝ) :=
    ⟨_, fun N B hN hB T hT => fiber_counting_bounds.transport_object valuation_compat_3 hκ h_param_6 hc1 he1 h_galois_ring_nonneg hcs h_aeval_eq_submodule
      (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) h_module_ext analytic_approx iterated_tower_bounds_2 implication_chain hfv hW hN hB T
      (fun z hz => ⟨(hmem z).1 (hT z hz).1, (hT z hz).2⟩)⟩
  obtain ⟨algebraic_height_bounds_3, hCs⟩ : ∃ algebraic_height_bounds_3 : ℝ, ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region (2 / 3) a κ c1 →
      val H z ≠ 0 → (z.2 : ℝ) ≤ algebraic_height_bounds_3 * (1 + |(val f z : ℝ)|) ^ (2 : ℝ) := by
    refine ⟨(4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ), fun z hz h_coeff_degree_2 => ?_⟩
    rw [hmem] at hz
    have hlb := fiber_counting_bounds.second_derivative_lower_bound hκ h_param_6 hc1 h_module_ext analytic_approx z hz.1 hz.2 h_coeff_degree_2
    have cons_le_sum_pairs : (0 : ℝ) < z.2 := by linarith [hz.2]
    have hf1 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    have null_cond_nonneg : 0 ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) := by positivity
    have hb : (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤
        4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he1]
      linarith only [hlb, null_cond_nonneg]
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ (19 / 30 : ℝ)) ^ (30 / 19 : ℝ) := by
          rw [← Real.rpow_mul cons_le_sum_pairs.le]; norm_num
      _ ≤ (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|)) ^ (30 / 19 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ) *
          (1 + |(val f z : ℝ)|) ^ (30 / 19 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  refine ⟨κ, c1, hκ, by linarith, ?_⟩
  apply h_d_eq_eval f H _ (1 / 11) (max algebraic_height_bounds_3 Cb) 2 hH (by norm_num)
  · intro z hz
    have h2 : c1 < ((z.2 : ℚ) : ℝ) := hz.2
    have h3 : (1 : ℝ) < ((z.2 : ℚ) : ℝ) := by linarith
    exact_mod_cast h3.le
  · intro z hz h_coeff_degree_2
    exact (hCs z hz h_coeff_degree_2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro N B hN hB T hT
    rw [show (1 : ℝ) - 1 / 11 = 10 / 11 by norm_num]
    exact (range_bdd_above N B hN hB T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
