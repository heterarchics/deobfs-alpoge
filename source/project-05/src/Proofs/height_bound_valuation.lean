module
public import Proofs.valuation_height_framework
public import Proofs.dual_basis_jacobian_determinant
public import Proofs.bad_place_height_formula
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift
open bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates (pair_with_basis pair_determinant_scaling transfer_predicate_across_bases_height_bound_growth_estimates_2 eval_vanishes_monotone evaluation_divisibility_monotone
  pair_bound_monotone valuation_agrees_with_phi valuation_preserves_multiplication_algebraic_independence_derivations_2 val_respects_aeval log_height_minimality discriminant_log_nonneg_valuation_height_bounds_5)

private theorem weight_preservation_under_change_of_basis {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (det_ratio_eq : ∀ u : Fin P.n → P.K, P.determinant_ratio u = (pair_with_basis P b).determinant_ratio u * δ)
    (h : valuation_ring_condition_height_bound_valuation_framework P m k f) : valuation_ring_condition_height_bound_valuation_framework (pair_with_basis P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have left_kernel_of_one_minus_eps := det_ratio_eq u
  refine ⟨u, fun h0 => hu (by rw [left_kernel_of_one_minus_eps]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (pair_with_basis P b).determinant_ratio u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (pair_with_basis P b).determinant_ratio u ^ m) = f / (P.x c ^ k * P.determinant_ratio u ^ m) := by
    rw [left_kernel_of_one_minus_eps]
    ring
  rw [e]
  exact hmem

private theorem admissible_D_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (intro_hypothesis_2 : size_bound_class.entropy_admissibility G) (h_weighted_homog_sum : height_sum_bound_height_bound_valuation_framework G)
    (hGE : approximation_or_embedding G) (hHG : main_height_inequality_height_bound_valuation_framework G) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ)
    (formally_smooth_4 : schmidt_subspace_theorem_scheme e err) (he : ∀ g d, G g ≤ e g d) (h_sum_bound_3 : ∀ g d L, 0 ≤ L → 0 ≤ err g d L)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hB : good_index_and_degree_bound g P T m k f)
    (hF : ∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : structure_equivalence_under_substitution P.x y) :
    bounded_algebraic_dependence (G (e (G g) (finrank ℚ F) + G g)) (y ∘ T) ∨ bounded_algebraic_dependence (e (G g) (finrank ℚ F)) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + G g) := by
  classical
  have theta_in_nonunits := hB.1
  have hg : g ≤ G g := (hG.lower_tail_sup g).le
  by_cases hf : f = 0
  · right; right
    have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 := funext fun i =>
      hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero, zero_div]
    have h1 := (chart_data_matrix_quadratic_forms.bad_place_height_formula_main_result P F y).2.1
    have h2 := logHeight_nonneg y
    have h3 := h_sum_bound_3 (G g) (finrank ℚ F) _ (discriminant_log_nonneg_valuation_height_bounds_5 F)
    have h4 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ 1 / (g + 1) := by positivity
    have reduction_coordinate_height_dichotomy : (0 : ℝ) ≤ k + 1 / (g + 1) := by positivity
    have h7 : (0 : ℝ) ≤ m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) h4
    have z_sub_x_ne_zero : (0 : ℝ) ≤ m * P.defect_sum y := mul_nonneg (Nat.cast_nonneg _) h1
    have h_sub_ne_zero : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := mul_nonneg reduction_coordinate_height_dichotomy (div_nonneg h2 h4)
    have eval_sum_result : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    linarith
  obtain ⟨b, δ, hδ, hD, det_ratio_eq⟩ := pair_determinant_scaling P T theta_in_nonunits
  have hB' : good_index_and_degree_bound g (pair_with_basis P b) T m k fun i => f i / δ ^ m := transfer_predicate_across_bases_height_bound_growth_estimates_2 det_ratio_eq hB
  have hF' : ∀ i, valuation_ring_condition_height_bound_valuation_framework (pair_with_basis P b) m k (f i / δ ^ m) := fun i => weight_preservation_under_change_of_basis det_ratio_eq (hF i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  set d := finrank ℚ F
  have hle : G g ≤ e (G g) d + G g := Nat.le_add_left _ _
  rcases hGE (e (G g) d + G g) P T (pair_bound_monotone (hg.trans hle) theta_in_nonunits) F y hy with hE | ⟨z, hz, hzy⟩
  · exact Or.inl hE
  rcases hHG e err formally_smooth_4 g (pair_with_basis P b) T m k N _ hB' hD hF' hf' F z hz with hE | hH
  · refine Or.inr (Or.inl ?_)
    have hc : z.val ∘ P.x ∘ T = y ∘ T := by rw [← hzy]; rfl
    exact hc ▸ hE
  right; right
  change logHeight (z.val ∘ fun i => f i / δ ^ m) / d ≤ m * P.defect_sum (z.val ∘ P.x) +
    (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / d) + _ at hH
  rw [hzy] at hH
  refine le_trans ?_ hH
  have hA := (h_weighted_homog_sum g (pair_with_basis P b) T m k N _ hB' hD).1
  have hmem : ∀ i, f i / δ ^ m ∈ z.A := fun i => hz _ (evaluation_divisibility_monotone hle (hA i))
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  have hinv : (f i₀ / δ ^ m)⁻¹ ∈ z.A :=
    hz _ (evaluation_divisibility_monotone ((he (G g) d).trans (Nat.le_add_right _ _)) ((intro_hypothesis_2.1 E (G g) _ _ (hA i₀) (hA i₀)).2.2.2.1))
  have h_det_bound_3 : z.val 1 = 1 := by rw [valuation_agrees_with_phi z z.A.one_mem]; exact map_one z.φ
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := valuation_preserves_multiplication_algebraic_independence_derivations_2 z (hmem i₀) hinv
    rw [mul_inv_cancel₀ hf₀, h_det_bound_3] at h1
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact one_ne_zero h1
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz _ (evaluation_divisibility_monotone (hg.trans hle) (theta_in_nonunits.2.2.1 c))
  have complex_sign_to_zmod2 : (fun c => z.val (P.x c)) = y := hzy
  have hp : logHeight (fun i => aeval y (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine log_height_minimality hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := val_respects_aeval z P.x hxA (p i)
    have hj := val_respects_aeval z P.x hxA (p j)
    rw [complex_sign_to_zmod2] at hi hj
    simp only [Function.comp_apply]
    rw [← hi.2, ← hj.2, ← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hi.1 (hmem j), ← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hj.1 (hmem i), hK]
  exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)

private theorem iterate_bound_two_conclusions {G G' : ℕ → ℕ} (hL : Lift G G') (g d : ℕ) :
    g * G (G g + d) + G g ≤ G' (g + d) ∧ G (G (G g + d) + G g) ≤ G' (g + d) ∧ G (G g + d) ≤ G' (g + d) ∧
      G (G (G g) + G g) ≤ G' g ∧ G (G g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[0] (g + d) := Nat.le_add_right g d
  have hd : d ≤ G^[0] (g + d) := Nat.le_add_left d g
  have h1 : G g ≤ G^[0 + 1] (g + d) := hG.iterate_bound_apply_g h0
  have h2 : G g + d ≤ G^[0 + 1 + 1] (g + d) := hG.c_plus_8_le_C h1 (hG.up hd (by norm_num))
  have h3 : G (G g + d) ≤ G^[0 + 1 + 1 + 1] (g + d) := hG.iterate_bound_apply_g h2
  have h4 : g * G (G g + d) ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.entropy_subadditive (hG.up h0 (by norm_num)) h3
  have h5 : G (G g + d) + G g ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.c_plus_8_le_C h3 (hG.up h1 (by norm_num))
  have drop_first_var_aeval : g ≤ G^[0] g := le_rfl
  have ceiling_quotient_formula : G g ≤ G^[0 + 1] g := hG.iterate_bound_apply_g drop_first_var_aeval
  have degree_formula_local_embedding_approximation : G (G g) ≤ G^[0 + 1 + 1] g := hG.iterate_bound_apply_g ceiling_quotient_formula
  have unit_shift_lemma : G (G g) + G g ≤ G^[0 + 1 + 1 + 1] g := hG.c_plus_8_le_C degree_formula_local_embedding_approximation (hG.up ceiling_quotient_formula (by norm_num))
  exact ⟨hL.le (hG.c_plus_8_le_C h4 (hG.up h1 (by norm_num))) (by norm_num), hL.le (hG.iterate_bound_apply_g h5) (by norm_num),
    hL.le h3 (by norm_num), hL.le (hG.iterate_bound_apply_g unit_shift_lemma) (by norm_num), hL.le degree_formula_local_embedding_approximation (by norm_num)⟩

theorem main_result_height_bound_valuation_framework_3 : bounded_height_framework.height_bound_valuation_framework.height_bound_growth_estimates := by
  intro G G' hL intro_hypothesis_2 h_weighted_homog_sum hGE hHG
  have hG := hL.1
  refine ⟨fun formally_smooth_4 => ?_, fun formally_smooth_4 => ?_⟩
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have filter_eval_clear_denominator : m ≤ g := by have := hB.2.1; omega
    have v_le_bound_expr := iterate_bound_two_conclusions hL g (finrank ℚ F)
    rcases admissible_D_bound hG intro_hypothesis_2 h_weighted_homog_sum hGE hHG _ _ formally_smooth_4 (fun _ _ => le_rfl)
        (fun _ _ _ h => mul_nonneg (Nat.cast_nonneg _) (by linarith)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (eval_vanishes_monotone v_le_bound_expr.2.2.2.1 hE)
    · exact Or.inl (eval_vanishes_monotone v_le_bound_expr.2.2.2.2 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have l_pos := discriminant_log_nonneg_valuation_height_bounds_5 F
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast filter_eval_clear_denominator
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast v_le_bound_expr.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set A : ℝ := 1 + Real.log |(discr F : ℝ)|
      have hA : 1 ≤ A := by simp only [A]; linarith
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have s1 : m * (X * A) / finrank ℚ F ≤ m * (X * A) := div_le_self (by positivity) hd
      have s2 : m * (X * A) ≤ g * (X * A) := mul_le_mul_of_nonneg_right hm (by positivity)
      have main_theorem_chain_2_main_implication_chains : (G g : ℝ) ≤ G g * A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA
      have main_theorem_chain_3_main_implication_chains : ((g : ℝ) * X + G g) * A ≤ G' (g + finrank ℚ F) * A := mul_le_mul_of_nonneg_right hk (by linarith)
      nlinarith
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have filter_eval_clear_denominator : m ≤ g := by have := hB.2.1; omega
    have v_le_bound_expr := iterate_bound_two_conclusions hL g (finrank ℚ F)
    rcases admissible_D_bound hG intro_hypothesis_2 h_weighted_homog_sum hGE hHG _ _ formally_smooth_4 (fun g' d => hG.1 (Nat.le_add_right g' d))
        (fun _ _ _ h => add_nonneg h (Nat.cast_nonneg _)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (eval_vanishes_monotone v_le_bound_expr.2.1 hE)
    · exact Or.inl (eval_vanishes_monotone v_le_bound_expr.2.2.1 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast filter_eval_clear_denominator
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast v_le_bound_expr.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set L : ℝ := Real.log |(discr F : ℝ)|
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have e1 : m * (L + X) / finrank ℚ F = m * (L / finrank ℚ F) + m * X / finrank ℚ F := by ring
      have s1 : m * X / finrank ℚ F ≤ m * X := div_le_self (by positivity) hd
      have s2 : m * X ≤ g * X := mul_le_mul_of_nonneg_right hm hX
      linarith

end bounded_height_framework.height_bound_valuation_framework
