module
public import Proofs.tree_structure_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial IntermediateField

private def partial_sum_function (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), f k

private theorem partial_sum_monotone_algebraic_height_bounds_5 (f : ℕ → ℕ) : Monotone (partial_sum_function f) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private theorem partial_sum_dominates_term (f : ℕ → ℕ) (n : ℕ) : f n ≤ partial_sum_function f n :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

def threshold_bound_algebraic_height_bounds_5 (G : ℕ → ℕ) (b : ℕ) : ℕ := 2 * b + 1 + G b

def composed_threshold (valuation_height_framework bounded_degree_evaluation_submodule : ℕ → ℕ) (b : ℕ) : ℕ := valuation_height_framework (threshold_bound_algebraic_height_bounds_5 bounded_degree_evaluation_submodule b)

theorem monotone_degree_bound_algebraic_height_bounds_5 {σ : Type} {X n m : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : choice_admissibility 2 n P)
    (hnm : n ≤ m) : choice_admissibility X m P :=
  ⟨h.1.trans hnm, h.2.trans ((Nat.pow_le_pow_left hX n).trans (Nat.pow_le_pow_right (by omega) hnm))⟩

theorem character_bound_implies_bounded_growth {X b s : ℕ} (hX : 2 ≤ X) {y : integral_closure_of_poly_in_alg_closure s} (h : ∀ χ : integral_closure_of_poly_in_alg_closure s →+* ℂ, ‖χ y‖ ≤ 1) :
    bounded_growth_embeddings X b y := by
  intro χ r hr _
  refine (h χ).trans (one_le_pow₀ ?_)
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem isHeighty_mono (hH : height_axiom_system_algebraic_height_and_house_bound) {X a b s : ℕ} (hX : 2 ≤ X) {K : intermediate_field_algebraic_height_bounds_5 s} {f : K} (h : has_bounded_ratio_representation X a f)
    (hab : a ≤ b) : has_bounded_ratio_representation X b f := by
  obtain ⟨y, z, hy, hz, h_witness_14, h_mem_12, norm_nonneg_z, hf⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 h_witness_14 hab, (hH s X a b z z hX).1 h_mem_12 hab, norm_nonneg_z, hf⟩

private theorem isHeighty_one {X b s : ℕ} (hX : 2 ≤ X) (K : intermediate_field_algebraic_height_bounds_5 s) : has_bounded_ratio_representation X b (1 : K) :=
  ⟨1, 1, by simp, by simp, character_bound_implies_bounded_growth hX fun χ => by simp,
    character_bound_implies_bounded_growth hX fun χ => by simp, one_ne_zero, by simp⟩

theorem pred_preserved_under_map {X b s : ℕ} (hX : 2 ≤ X) {K : intermediate_field_algebraic_height_bounds_5 s} {f : K} (h : has_bounded_ratio_representation X b f) : has_bounded_ratio_representation X b (nonzero_or_one_algebraic_height_bounds_5 f) := by
  unfold nonzero_or_one_algebraic_height_bounds_5
  split_ifs
  · exact isHeighty_one hX K
  · exact h

theorem theta_is_integral {s : ℕ} (Θ : integral_closure_of_poly_in_alg_closure s) : IsIntegral (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) :=
  ((mem_integralClosure_iff (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).1 Θ.2).tower_top

theorem finrank_le_minpoly_degree {s : ℕ} (Θ : integral_closure_of_poly_in_alg_closure s) :
    Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (generated_subring_abbrev Θ) ≤ (minpoly (mv_poly_over_int s) Θ).natDegree := by
  have hi : IsIntegral (mv_poly_over_int s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := (mem_integralClosure_iff (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).1 Θ.2
  rw [generated_subring_abbrev, adjoin.finrank (theta_is_integral Θ)]
  have hm := minpoly.monic hi
  have hp : ((minpoly (mv_poly_over_int s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).map (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))) ≠ 0 :=
    (hm.map _).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) hp
    (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have := Polynomial.natDegree_le_natDegree hd
  rw [hm.natDegree_map] at this
  have heq : minpoly (mv_poly_over_int s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = minpoly (mv_poly_over_int s) Θ :=
    minpoly.algebraMap_eq Subtype.val_injective Θ
  rwa [heq] at this

theorem field_element_satisfies_predicate {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : generator_data_structure X b₀ s d t c) :
    has_bounded_ratio_representation X b 𝔽.field_data_zeta := by
  have hζ : bounded_growth_embeddings X b 𝔽.ζ := character_bound_implies_bounded_growth hX fun χ => by
    have h1 : ‖χ 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).1 h1).le
  exact ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simp, hζ, character_bound_implies_bounded_growth hX fun χ => by simp, one_ne_zero,
    by simp [generator_data_structure.field_data_zeta]⟩

theorem conjugate_satisfies_predicate_algebraic_height_bounds_5 {X b₀ s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : generator_data_structure X b₀ s d t c)
    (i : Fin d) : has_bounded_ratio_representation X b₀ (𝔽.conj i) := by
  have hcast : ((𝔽.g₀ : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = (𝔽.g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by simp
  have norm_nonneg_z : (𝔽.g₀ : integral_closure_of_poly_in_alg_closure s) ≠ 0 := by
    intro h
    have := congrArg 𝔽.χ h
    rw [map_intCast, map_zero, Int.cast_eq_zero] at this
    exact 𝔽.hg.1 this
  have hg0 : (𝔽.g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := by
    rw [← hcast]
    exact fun h => norm_nonneg_z (Subtype.ext h)
  have g_le_poly_bound : bounded_growth_embeddings X b₀ (𝔽.g₀ : integral_closure_of_poly_in_alg_closure s) := by
    intro χ r hr _
    rw [map_intCast, Complex.norm_intCast]
    have h1 : |(𝔽.g₀ : ℝ)| ≤ (X : ℝ) ^ b₀ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast 𝔽.hg.2
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  refine ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hcast]; exact intCast_mem _ _, (𝔽.hy i).2.1, g_le_poly_bound, norm_nonneg_z, ?_⟩
  rw [hcast]
  simp only [generator_data_structure.conj, IntermediateField.coe_div, SubringClass.coe_intCast]
  exact div_mul_cancel₀ _ hg0

theorem combined_bound_via_sequences (hH : height_axiom_system_algebraic_height_and_house_bound) (hG : number_field_derivation_existence) {valuation_height_framework bounded_degree_evaluation_submodule : ℕ → ℕ} (hF : height_bound_arithmetic valuation_height_framework)
    (hS : polynomial_conjugate_expression_property bounded_degree_evaluation_submodule) (h_log_height_7 : Monotone bounded_degree_evaluation_submodule) {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ}
    (𝔽 : generator_data_structure X b₀ s d t c) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hs : s ≤ b) (hd : d ≤ b) (a : branch_data d) :
    has_bounded_ratio_representation X (composed_threshold valuation_height_framework bounded_degree_evaluation_submodule b) (a.pair_def 𝔽.field_data_zeta 𝔽.conj) ∧
      has_bounded_ratio_representation X (composed_threshold valuation_height_framework bounded_degree_evaluation_submodule b) (a.val 𝔽.field_data_zeta 𝔽.conj) := by
  haveI : FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (generated_subring_abbrev 𝔽.Θ) := adjoin.finiteDimensional (theta_is_integral 𝔽.Θ)
  obtain ⟨𝒟⟩ := hG s (generated_subring_abbrev 𝔽.Θ)
  have h_bounded_height_3n : b ≤ threshold_bound_algebraic_height_bounds_5 bounded_degree_evaluation_submodule b := by unfold threshold_bound_algebraic_height_bounds_5; omega
  have h_witness_68 := hF X (threshold_bound_algebraic_height_bounds_5 bounded_degree_evaluation_submodule b) s (generated_subring_abbrev 𝔽.Θ) 𝒟 hX (hs.trans h_bounded_height_3n)
    ((finrank_le_minpoly_degree 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans h_bounded_height_3n)))
  obtain ⟨P, P', hP, hP', homogeneous_form_eval_diophantine_approximation_main_2⟩ := hS d a
  have eval_diophantine_fn := homogeneous_form_eval_diophantine_approximation_main_2 (generated_subring_abbrev 𝔽.Θ) 𝔽.field_data_zeta 𝔽.conj
  have hconj : ∀ i, has_bounded_ratio_representation X (threshold_bound_algebraic_height_bounds_5 bounded_degree_evaluation_submodule b) (𝔽.conj i) := fun i =>
    isHeighty_mono hH hX (conjugate_satisfies_predicate_algebraic_height_bounds_5 hX 𝔽 i) (hb₀.trans h_bounded_height_3n)
  have hargs : ∀ o : Option (Fin d × Bool), has_bounded_ratio_representation X (threshold_bound_algebraic_height_bounds_5 bounded_degree_evaluation_submodule b)
      (o.elim 𝔽.field_data_zeta fun p => if p.2 then (𝔽.conj p.1)⁻¹ else 𝔽.conj p.1) := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact field_element_satisfies_predicate hX 𝔽
    · exact hconj i
    · exact (h_witness_68.1 _ (hconj i)).1
  have hcard : Fintype.card (Option (Fin d × Bool)) ≤ threshold_bound_algebraic_height_bounds_5 bounded_degree_evaluation_submodule b := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, threshold_bound_algebraic_height_bounds_5]
    omega
  have h_submodule_le_bound : bounded_degree_evaluation_submodule d ≤ threshold_bound_algebraic_height_bounds_5 bounded_degree_evaluation_submodule b := (h_log_height_7 hd).trans (by unfold threshold_bound_algebraic_height_bounds_5; omega)
  refine ⟨?_, ?_⟩
  · rw [← eval_diophantine_fn.1]
    exact h_witness_68.2.2 _ _ P hcard hargs (monotone_degree_bound_algebraic_height_bounds_5 hX hP h_submodule_le_bound)
  · rw [← eval_diophantine_fn.2]
    exact h_witness_68.2.2 _ _ P' hcard hargs (monotone_degree_bound_algebraic_height_bounds_5 hX hP' h_submodule_le_bound)

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 in
theorem bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.main_result_43 : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.prop_a_implies_b_implies_c_algebraic_height_bounds_5 := by
  rintro hH hG ⟨valuation_height_framework, h_option_equiv_eq⟩ ⟨bounded_degree_evaluation_submodule, h_log_height_7⟩
  refine ⟨composed_threshold (partial_sum_function valuation_height_framework) (partial_sum_function bounded_degree_evaluation_submodule), fun G _ h_dim_bound_8 => ?_⟩
  have hF := h_option_equiv_eq _ (partial_sum_monotone_algebraic_height_bounds_5 valuation_height_framework) (partial_sum_dominates_term valuation_height_framework)
  have hS := h_log_height_7 _ (partial_sum_monotone_algebraic_height_bounds_5 bounded_degree_evaluation_submodule) (partial_sum_dominates_term bounded_degree_evaluation_submodule)
  intro X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  obtain ⟨h1, h2⟩ := combined_bound_via_sequences hH hG hF hS (partial_sum_monotone_algebraic_height_bounds_5 bounded_degree_evaluation_submodule) 𝔽 hX hb₀ hs hd a
  exact ⟨isHeighty_mono hH hX (pred_preserved_under_map hX h2) (h_dim_bound_8 b), isHeighty_mono hH hX (pred_preserved_under_map hX h1) (h_dim_bound_8 b)⟩
