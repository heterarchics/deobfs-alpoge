import Mathlib
import Proofs.bounded_solution_polynomials
import Proofs.mobius_beta_bounds
import Proofs.mobius_transform_beta_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.polynomial_vanishing_cardinality_bound

open Metric Finset

noncomputable section

variable {n : ℕ}

def pair_two_matrices_to_vec8 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Fin 8 → ℤ :=
  ![g 0 0, g 0 1, g 1 0, g 1 1, g' 0 0, g' 0 1, g' 1 0, g' 1 1]

theorem decode_first_matrix (g g' : Matrix (Fin 2) (Fin 2) ℤ) : extract_2x2_block 0 (pair_two_matrices_to_vec8 g g') = g := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem decode_second_matrix (g g' : Matrix (Fin 2) (Fin 2) ℤ) : extract_2x2_block 1 (pair_two_matrices_to_vec8 g g') = g' := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem as_weighted_count (x : Fin 8 → ℤ) (j : Fin 8) : ∃ s a b : Fin 2, extract_2x2_block s x a b = x j := by
  have hj := j.isLt
  refine ⟨⟨j.val / 4, by omega⟩, ⟨j.val % 4 / 2, by omega⟩, ⟨j.val % 2, by omega⟩, ?_⟩
  simp only [extract_2x2_block, Matrix.of_apply]
  exact congrArg x (Fin.ext (show 4 * (j.val / 4) + 2 * (j.val % 4 / 2) + j.val % 2 = j.val by omega))

theorem counting_lattice_points_bound {P : analytic_data_structure n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : mirror_pair_structure P S i k i' k' v1 v2) :
    (∀ s ∈ root_set_union S i k i' k', P.e s = 0) ∨ ∃ complex_valued_function : ℝ, ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ restricted_determinant_set P i k i' k' X ∧ complex_valued_function * X < u.im}.Finite ∧
      ({u | u ∈ restricted_determinant_set P i k i' k' X ∧ complex_valued_function * X < u.im}.ncard : ℝ) ≤ complex_valued_function := by
  by_cases h0 : ∀ s ∈ root_set_union S i k i' k', P.e s = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨s, hs0, transcendence_linear_dependence_from_unique_derivation⟩ := h0
  have hz : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∈ root_set_union S i k i' k' ∨ P.e a = 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inl (Finset.mem_inter.2 ⟨haS, ha⟩)
    · exact Or.inr (e_zero_is_one P a (hs.1 a haS))
  have hpos : 0 < P.e s := Nat.pos_of_ne_zero transcendence_linear_dependence_from_unique_derivation
  have h_matroid_closure : s = i ∨ s = k ∨ s = i' ∨ s = k' := by
    have := (Finset.mem_inter.1 hs0).2
    simpa using this
  have h_lift_preserves_pair : (0 < P.e i ∨ 0 < P.e k) ∨ (0 < P.e i' ∨ 0 < P.e k') := by
    rcases h_matroid_closure with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hpos))
    · exact Or.inl (Or.inr (h ▸ hpos))
    · exact Or.inr (Or.inl (h ▸ hpos))
    · exact Or.inr (Or.inr (h ▸ hpos))
  rcases h_lift_preserves_pair with hp | hp
  · obtain ⟨C, hC⟩ := abc_analytic_foundation.H.finite_counting_with_im_bound_monomial_span_quadratic_relation_2 n P (root_set_union S i k i' k') i k hs.2.1 (hz i (by simp))
      (hz k (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ restricted_determinant_set P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          mobius_fixed_point g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → is_nonscalar_matrix g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g, hm, hd, hn⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩
  · obtain ⟨C, hC⟩ := abc_analytic_foundation.H.finite_counting_with_im_bound_monomial_span_quadratic_relation_2 n P (root_set_union S i k i' k') i' k' hs.2.1 (hz i' (by simp))
      (hz k' (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ restricted_determinant_set P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          mobius_fixed_point g (P.β u i') (P.β u k') ∧ (g.det : ℝ) ≤ X ∧ (i' = k' → is_nonscalar_matrix g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g', hm', hd', hn'⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩

theorem subpolynomial_counting_bound {P : analytic_data_structure n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : mirror_pair_structure P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (restricted_determinant_set P i k i' k' X).Finite ∧ ((restricted_determinant_set P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε := by
  classical
  obtain ⟨mv_poly_subst_adjoin, T1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := derivative_support_uniqueness hs (ε / 42) (by positivity) 6 le_rfl 1 le_rfl
  obtain ⟨monomial_decomposition, h_monomial_decomp⟩ := abc_analytic_foundation.H.matrix_entry_bound_holds n P
  obtain ⟨complex_valued_function, hCF⟩ : ∃ complex_valued_function : ℝ, (∀ s ∈ root_set_union S i k i' k', P.e s = 0) ∨ ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ restricted_determinant_set P i k i' k' X ∧ complex_valued_function * X < u.im}.Finite ∧
      ({u | u ∈ restricted_determinant_set P i k i' k' X ∧ complex_valued_function * X < u.im}.ncard : ℝ) ≤ complex_valued_function := by
    rcases counting_lattice_points_bound hs with h | ⟨complex_valued_function, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨complex_valued_function, Or.inr h⟩
  have hK0 : 0 ≤ |monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6 := by positivity
  refine ⟨|complex_valued_function| + |mv_poly_subst_adjoin| * (|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)), fun X hX => ?_⟩
  have h_pos_x : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have det_block_bound : ∀ u ∈ restricted_determinant_set P i k i' k' X, ∃ x : Fin 8 → ℤ, ((extract_2x2_block 0 x).det : ℝ) ≤ X ∧
      ((extract_2x2_block 1 x).det : ℝ) ≤ X ∧ mobius_fixed_point (extract_2x2_block 0 x) (P.β u i) (P.β u k) ∧
      mobius_fixed_point (extract_2x2_block 1 x) (P.β u i') (P.β u k') ∧ (i = k → is_nonscalar_matrix (extract_2x2_block 0 x)) ∧
      (i' = k' → is_nonscalar_matrix (extract_2x2_block 1 x)) := by
    rintro u ⟨-, g, g', hd, hd', hm, hm', hn, hn'⟩
    refine ⟨pair_two_matrices_to_vec8 g g', ?_⟩
    rw [decode_first_matrix, decode_second_matrix]
    exact ⟨hd, hd', hm, hm', hn, hn'⟩
  choose! normalized_sequence hxf using det_block_bound
  have t1_le_max_bound : T1 ≤ max (max ⌈(|monomial_decomposition| + 1) * X ^ 2⌉₊ ⌈(|complex_valued_function| + 1) * X⌉₊) (max T1 2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have mono_decomp_bound : (|monomial_decomposition| + 1) * X ^ 2 ≤
      ((max (max ⌈(|monomial_decomposition| + 1) * X ^ 2⌉₊ ⌈(|complex_valued_function| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
  have h_complex_bound : (|complex_valued_function| + 1) * X ≤
      ((max (max ⌈(|monomial_decomposition| + 1) * X ^ 2⌉₊ ⌈(|complex_valued_function| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have max_bound_le : ((max (max ⌈(|monomial_decomposition| + 1) * X ^ 2⌉₊ ⌈(|complex_valued_function| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) ≤
      (|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) * X ^ 2 := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ (|monomial_decomposition| + 1) * X ^ 2 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ (|complex_valued_function| + 1) * X by positivity)
    have bound_iterated := abs_nonneg monomial_decomposition
    have k_leq_R_bound := abs_nonneg complex_valued_function
    have card_le_two_pow_T : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    push_cast
    apply max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  set topologically_nilpotent_approx : ℕ := max (max ⌈(|monomial_decomposition| + 1) * X ^ 2⌉₊ ⌈(|complex_valued_function| + 1) * X⌉₊) (max T1 2) with nilpotent_approx_bound
  have house_pow_le_pow_house : (topologically_nilpotent_approx : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1)) ≤
      (|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
    have e1 : 3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1) = 21 * (ε / 42) := by push_cast; ring
    rw [e1]
    calc (topologically_nilpotent_approx : ℝ) ^ (21 * (ε / 42)) ≤ ((|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) * X ^ 2) ^ (21 * (ε / 42)) :=
          Real.rpow_le_rpow (by positivity) max_bound_le (by positivity)
      _ = (|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * (X ^ 2) ^ (21 * (ε / 42)) :=
          Real.mul_rpow hK0 (by positivity)
      _ = (|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
          congr 1
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul h_pos_x.le]
          congr 1
          push_cast
          ring
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have mv_poly_bound_2 : ∀ (Sub : Finset ℂ), (mv_poly_subst_adjoin * (topologically_nilpotent_approx : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1))) ≤
      |mv_poly_subst_adjoin| * ((|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by
    intro _
    exact (mul_le_mul_of_nonneg_right (le_abs_self mv_poly_subst_adjoin) (by positivity)).trans
      (mul_le_mul_of_nonneg_left house_pow_le_pow_house (abs_nonneg _))
  have hsplit : (|complex_valued_function| + |mv_poly_subst_adjoin| * (|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) ^ (21 * (ε / 42))) * X ^ ε =
      |complex_valued_function| * X ^ ε + |mv_poly_subst_adjoin| * ((|monomial_decomposition| + |complex_valued_function| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by ring
  have h_abs_bound : |complex_valued_function| ≤ |complex_valued_function| * X ^ ε := le_mul_of_one_le_right (abs_nonneg _) hXe
  apply finite_set_ncard_bound_polynomial_vanishing_cardinality_bound
  intro pure_shimura_bounds_composite_structure pure_shimura_hypothesis
  have hbound : ∀ u ∈ pure_shimura_bounds_composite_structure, ∀ j, |(normalized_sequence u j : ℝ)| ≤ (topologically_nilpotent_approx : ℝ) := by
    intro u hu j
    have hu' := pure_shimura_hypothesis hu
    obtain ⟨hd, hd', hm, hm', -, -⟩ := hxf u hu'
    obtain ⟨s, a, b, hab⟩ := as_weighted_count (normalized_sequence u) j
    rw [← hab]
    have log_height_upper_bound_height_bounds_and_monotonicity : |(extract_2x2_block s (normalized_sequence u) a b : ℝ)| ≤ monomial_decomposition * X ^ 2 := by
      fin_cases s
      · exact h_monomial_decomp X u (extract_2x2_block 0 (normalized_sequence u)) i k hX hu'.1 hm hd a b
      · exact h_monomial_decomp X u (extract_2x2_block 1 (normalized_sequence u)) i' k' hX hu'.1 hm' hd' a b
    have : monomial_decomposition * X ^ 2 ≤ (|monomial_decomposition| + 1) * X ^ 2 := by nlinarith [le_abs_self monomial_decomposition]
    linarith
  have mk : ∀ Sub : Finset ℂ, Sub ⊆ pure_shimura_bounds_composite_structure → ((∀ s ∈ root_set_union S i k i' k', P.e s = 0) ∨
      ∀ u ∈ Sub, u.im ≤ (topologically_nilpotent_approx : ℝ)) → lie_submodule_congruence_data P S i k i' k' Sub normalized_sequence topologically_nilpotent_approx := by
    intro Sub hsub hlast
    exact ⟨fun u hu => (pure_shimura_hypothesis (hsub hu)).1, fun u hu => (hxf u (pure_shimura_hypothesis (hsub hu))).2.2.1,
      fun u hu => (hxf u (pure_shimura_hypothesis (hsub hu))).2.2.2.1,
      fun e u hu => (hxf u (pure_shimura_hypothesis (hsub hu))).2.2.2.2.1 e,
      fun e u hu => (hxf u (pure_shimura_hypothesis (hsub hu))).2.2.2.2.2 e,
      fun u hu => hbound u (hsub hu), hlast⟩
  by_cases hz : ∀ s ∈ root_set_union S i k i' k', P.e s = 0
  · have hc := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation topologically_nilpotent_approx pure_shimura_bounds_composite_structure normalized_sequence t1_le_max_bound (mk pure_shimura_bounds_composite_structure (subset_refl _) (Or.inl hz)) (large_z _ _ (by norm_num) _ _)
    have := mv_poly_bound_2 pure_shimura_bounds_composite_structure
    have : 0 ≤ |complex_valued_function| * X ^ ε := by positivity
    linarith
  · have hF := hCF.resolve_left hz
    obtain ⟨h_fund_domain_finite, h_card_le_g⟩ := hF X hX
    have hl := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation topologically_nilpotent_approx (pure_shimura_bounds_composite_structure.filter (fun u => u.im ≤ (topologically_nilpotent_approx : ℝ))) normalized_sequence t1_le_max_bound
      (mk _ (Finset.filter_subset _ _) (Or.inr fun u hu => (Finset.mem_filter.1 hu).2))
      (large_z _ _ (by norm_num) _ _)
    have h_filter_subset : ((pure_shimura_bounds_composite_structure.filter (fun u => ¬ u.im ≤ (topologically_nilpotent_approx : ℝ)) : Finset ℂ) : Set ℂ) ⊆
        {u | u ∈ restricted_determinant_set P i k i' k' X ∧ complex_valued_function * X < u.im} := by
      intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      refine ⟨pure_shimura_hypothesis hu'.1, ?_⟩
      have h1 : complex_valued_function * X ≤ (|complex_valued_function| + 1) * X := by nlinarith [le_abs_self complex_valued_function]
      push Not at hu'
      linarith [hu'.2]
    have hh : ((pure_shimura_bounds_composite_structure.filter (fun u => ¬ u.im ≤ (topologically_nilpotent_approx : ℝ))).card : ℝ) ≤ complex_valued_function := by
      have := Set.ncard_le_ncard h_filter_subset h_fund_domain_finite
      rw [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast this) h_card_le_g
    have hu : pure_shimura_bounds_composite_structure ⊆ pure_shimura_bounds_composite_structure.filter (fun u => u.im ≤ (topologically_nilpotent_approx : ℝ)) ∪ pure_shimura_bounds_composite_structure.filter (fun u => ¬ u.im ≤ (topologically_nilpotent_approx : ℝ)) := by
      intro u hu
      by_cases h : u.im ≤ (topologically_nilpotent_approx : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have hcu := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have card_im_le : (pure_shimura_bounds_composite_structure.card : ℝ) ≤ ((pure_shimura_bounds_composite_structure.filter (fun u => u.im ≤ (topologically_nilpotent_approx : ℝ))).card : ℝ) +
        ((pure_shimura_bounds_composite_structure.filter (fun u => ¬ u.im ≤ (topologically_nilpotent_approx : ℝ))).card : ℝ) := by exact_mod_cast hcu
    have := mv_poly_bound_2 pure_shimura_bounds_composite_structure
    have := le_abs_self complex_valued_function
    linarith

end

end abc_analytic_foundation.H.polynomial_vanishing_cardinality_bound

namespace abc_analytic_foundation.H

theorem subvariety_counting_finiteness : galois_module_rank_bound := by
  intro n P S i k i' k' v1 v2 hc hI h_val_condition hv1 h_global_pres h_bound_3_2 h_bound_55 global_presentation_existence_conjecture_trivial ε hε
  exact polynomial_vanishing_cardinality_bound.subpolynomial_counting_bound ⟨hc, hI, h_val_condition, hv1, h_global_pres, h_bound_3_2, h_bound_55, global_presentation_existence_conjecture_trivial⟩ ε hε

end abc_analytic_foundation.H
