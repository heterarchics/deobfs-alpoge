import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.compatible_valuation_family_structure
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem hypotheses_implication_chain : place_wise_height_bound → zeta_theta_valuation_subring → dense_pair_existence → ring_hom_row_transfer := by
  intro n0_cubed_le_n delta_le_v0_times_2T dense_pair_existence_in_finite_set K _ _ U n T hU hn ⟨g, hg, m_theorem⟩
  by_contra hT
  have independent_set_extension_defect_element : (1 : ℝ) ≤ U := le_trans (by exact_mod_cast finrank_pos) hU
  have shift_two : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have zmod4_eval_ring_hom : 4 ≤ n ^ 2 := Nat.pow_le_pow_left shift_two 2
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  have inj := v.embedding.injective
  obtain ⟨b, hb, b', hb', kernel_nonzero, h₁, h₂⟩ := dense_pair_existence_in_finite_set (n ^ 2) (T.image v.embedding) (by omega)
    (by rw [card_image_of_injective _ inj]; omega)
  obtain ⟨a, -, rfl⟩ := mem_image.1 hb
  obtain ⟨a', -, rfl⟩ := mem_image.1 hb'
  rw [filter_image, card_image_of_injective _ inj] at h₁ h₂
  simp only [← map_sub, v.norm_embedding_eq] at h₁ h₂
  have ne : a' - a ≠ 0 := sub_ne_zero.2 fun h => kernel_nonzero (by rw [h])
  have product_triple_homomorphism : 0 < v (a' - a) := InfinitePlace.pos_iff.2 ne
  let approx_eq_base_case : K[X] →ₗ[K] (K → K) := LinearMap.pi fun x => leval x
  have eval2_vanishing_specialized : ∀ f x, approx_eq_base_case f x = f.eval x := fun f x => by simp [approx_eq_base_case]
  have zero : ∀ (i : ℕ) (Z : Finset K), i ≤ Z.card → ∀ f ∈ degreeLT K i, (∀ x ∈ Z, f.eval x = 0) → f = 0 :=
    fun i Z hi f hf h => eq_zero_of_degree_lt_of_eval_finset_eq_zero Z
      ((mem_degreeLT.1 hf).trans_le (by exact_mod_cast hi)) h
  have rank : ∀ (i : ℕ) (Z : Finset K), i ≤ Z.card → rank_in_subset ((degreeLT K i).map approx_eq_base_case) Z = i := by
    intro i Z hi
    rw [rank_in_subset, ← Submodule.map_comp, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj,
      (degreeLTEquiv K i).finrank_eq, Module.finrank_fin_fun]
    refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (zero i Z hi f.1 f.2 fun x hx => ?_)
    rw [← eval2_vanishing_specialized]
    exact congrFun hf ⟨x, hx⟩
  set j := n ^ 2 / 2 with hj
  obtain ⟨z, z', c, hz, hz', d, d', ex⟩ := delta_le_v0_times_2T K K (Fin (n ^ 2)) ((degreeLT K (n ^ 2)).map approx_eq_base_case)
    ((degreeLT K (n ^ 2 - j)).map approx_eq_base_case) (fun a => approx_eq_base_case (g a)) (T.filter fun x => 2 * v (a' - a) ≤ v (x - a))
    (T.filter fun x => v (x - a) ≤ v (a' - a)) (Submodule.map_mono (degreeLT_mono (Nat.sub_le _ _)))
    (by rw [← hg, Submodule.map_span, ← Set.range_comp]; rfl) (by
      rintro φ ⟨f, hf, rfl⟩
      simp only [eval2_vanishing_specialized]
      exact ⟨fun h x _ => by rw [zero _ _ h₂ f hf h, eval_zero], fun h x _ => by rw [zero _ _ h₁ f hf h, eval_zero]⟩)
  have e₁ := rank _ _ h₂
  rw [rank (n ^ 2 - j) _ ((Nat.sub_le _ _).trans h₂)] at ex
  generalize rank_in_subset ((degreeLT K (n ^ 2)).map approx_eq_base_case) (T.filter fun x => 2 * v (a' - a) ≤ v (x - a)) = r at *
  have mul : ∀ p : K[X], p.natDegree ≤ j → ∀ φ ∈ (degreeLT K (n ^ 2 - j)).map approx_eq_base_case,
      (fun x => p.eval x) * φ ∈ (degreeLT K (n ^ 2)).map approx_eq_base_case := by
    rintro p hp φ ⟨f, hf, rfl⟩
    refine ⟨p * f, mem_degreeLT.2 ?_, funext fun x => by simp [eval2_vanishing_specialized]⟩
    by_cases h0 : f = 0
    · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    · have := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 hf)
      have := natDegree_mul_le (p := p) (q := f)
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (p * f).natDegree < n ^ 2))
  have val : ∀ x, v.1 (((X - C a) ^ j).eval x / (C ((a' - a) ^ j)).eval x) = (v (x - a) / v (a' - a)) ^ j := fun x => by
    rw [eval_pow, eval_sub, eval_X, eval_C, eval_C, ← div_pow, map_pow, map_div₀]; rfl
  have key := ex v.1 (fun x => ((X - C a) ^ j).eval x) (fun x => (C ((a' - a) ^ j)).eval x) ((2 ^ j) ^ (n ^ 2 - j)) 1
    (fun φ h => ⟨mul _ (by simp [natDegree_pow]) φ h, mul _ (by rw [natDegree_C]; omega) φ h⟩)
    (fun i => by simp [ne]) (by positivity)
    (fun I hI => by
      rw [← hI, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      rw [val]
      exact pow_le_pow_left₀ zero_le_two ((le_div_iff₀ product_triple_homomorphism).2 (mem_filter.1 (hz i)).2) _)
    (fun I _ => prod_le_one₀ (fun _ _ => apply_nonneg _ _) fun i _ => by
      rw [val]
      exact pow_le_one₀ (div_nonneg (apply_nonneg _ _) product_triple_homomorphism.le) ((div_le_one product_triple_homomorphism).2 (mem_filter.1 (hz' i)).2))
  have noetherian_subalgebra_unit_coefficient_existence : 0 ≤ r * Real.log r := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have val_le_sup : ev_join_meet_defect v.1 r ≤ 2 * (r * Real.log r) := by unfold ev_join_meet_defect; split_ifs <;> linarith
  have row : ∀ x ∈ T, logHeight (fun l => approx_eq_base_case (g (c l)) x) ≤ 2 * n * U := fun x hx => by
    simp only [eval2_vanishing_specialized]
    exact (logHeight_comp_le c fun a => (g a).eval x).trans (m_theorem x hx)
  have g₁ := ((n0_cubed_le_n K r _ d).2 v).trans (add_le_add_left (sum_le_sum fun i _ => row _ (mem_filter.1 (hz i)).1) _)
  have g₂ := ((n0_cubed_le_n K r _ d').2 v).trans (add_le_add_left (sum_le_sum fun i _ => row _ (mem_filter.1 (hz' i)).1) _)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at g₁ g₂
  rw [Real.log_one, ← pow_mul, Real.log_pow] at key
  have fin_n_vector : (r : ℝ) = n ^ 2 := by exact_mod_cast e₁
  have n0 : (0 : ℝ) < n := by linarith
  have left_right_mul : r * Real.log r ≤ r * (2 * n) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [fin_n_vector, Real.log_pow]
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_self n0.le) zero_le_two
  have q : (r : ℝ) * r ≤ 5 * (j * (n ^ 2 - j) : ℕ) := by
    have : r * r ≤ 5 * (j * (n ^ 2 - j)) := by
      obtain ⟨i, hi⟩ : ∃ i, n ^ 2 - j = i := ⟨_, rfl⟩
      have : r = j + i := by omega
      have : i = j ∨ i = j + 1 := by omega
      have : 2 ≤ j := by omega
      rw [hi]
      rcases ‹i = j ∨ i = j + 1› with h | h <;> subst_vars <;> nlinarith
    exact_mod_cast this
  have q_times_H1_times_exp_le_H1_pi := Real.log_two_gt_d9
  have k₁ : (finrank ℚ K : ℝ) * (r * Real.log r) ≤ U * (r * (2 * n)) := mul_le_mul hU left_right_mul noetherian_subalgebra_unit_coefficient_existence (by linarith)
  have poly_f : (0 : ℝ) < r := by rw [fin_n_vector]; positivity
  have k₂ : (r : ℝ) * (2 * n) ≤ U * (r * (2 * n)) := le_mul_of_one_le_left (by positivity) independent_set_extension_defect_element
  have k₃ : 120 * U * (r * n) ≤ r * r := by
    calc 120 * U * (r * n) ≤ n * (r * n) := by gcongr
      _ = _ := by rw [fin_n_vector]; ring
  have k₄ : (0 : ℝ) ≤ (j * (n ^ 2 - j) : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_pos poly_f poly_f, mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi.le k₄]

end height_comparison_framework.compatible_valuation_family_structure
