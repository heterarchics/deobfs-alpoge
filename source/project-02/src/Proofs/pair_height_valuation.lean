module
public import Proofs.valuation_height_framework
public import Proofs.degree_bound_growth_iterate
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift Real
open bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (evaluation_divisibility_monotone approx_monotone_in_bound_v2 val_agrees_with_phi_height_bound_roth_theorem_2 valuation_val_mul val_respects_aeval grows_at_least_b_plus_two
  iterate_monotone_teichmuller_lift_construction_3 iterate_bound_sum_product)

namespace pair_height_bounds

theorem eq_D {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : constructible_set_conclusion_bundle.pair_orthogonality_condition P T) :
    P.determinant_ratio (P.x ∘ T) = (∏ l, P.x (T l))⁻¹ := by
  have h : (Matrix.of fun i j => P.shift_deriv j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, hD i j, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Pair.determinant_ratio, h, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem n_le_g {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) : P.n ≤ P.M + 1 := by
  have hinj : Function.Injective T := hP.2.1.injective.of_comp
  simpa using Fintype.card_le_of_injective T hinj

theorem size_le_iff {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ g + 1) : g + m * (n * 1) ≤ G g := by
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 g
  have h3 : m * (n * 1) ≤ g * (g + 1) := by rw [mul_one]; exact Nat.mul_le_mul hm hn
  nlinarith

theorem pair_element_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} (hf : good_index_and_degree_bound g P T m k f) (hD : constructible_set_conclusion_bundle.pair_orthogonality_condition P T) (i : Fin N) :
    bounded_rational_expression (G g) P.x (f i) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hf.2.2 i
  have H_product_rule : bounded_height_number_field_structure (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => degree_of_variable (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := valuation_mul_ball_containment_transcendence hb (height_pow_number_field_approximation_and_witt_vectors H_product_rule m)
  have hs : g + m * (P.n * 1) ≤ G g := size_le_iff hG (by have := hf.2.1; omega)
    (by have := n_le_g hf.1; have := hf.1.1; omega)
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨a, b * (∏ l, X (T l)) ^ m, poly_degree_monotone_algebraic_independence_bounding (hs.trans' (by omega)) ha, poly_degree_monotone_algebraic_independence_bounding hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero corollary_Q (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hab, eq_D hD, inv_pow, div_inv_eq_mul]
    ring

theorem log_height_finite_support (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (a : F) :
    (Function.support fun w : valuation_subring_data_reduced_basis_valuation F => log⁺ (w.norm a)).Finite ∧
      ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, log⁺ (w.norm a) = logHeight₁ a := by
  obtain ⟨hn, -, H_product_rule, -, h_approx_bound_16⟩ := hPL F
  have h1 : ∀ w : valuation_subring_data_reduced_basis_valuation F, w.norm 1 = 1 := by
    intro w; cases w <;> simp [valuation_subring_data_reduced_basis_valuation.norm]
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · subst ha
      convert Set.finite_empty
      ext w
      simp [((hn w 0 0).2.2.2.1).mpr rfl]
    · refine (H_product_rule a ha).1.subset fun w hw => ?_
      intro h
      exact hw (by simp [show w.norm a = 1 from h])
  · have kernel_nonzero : (![a, 1] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    rw [logHeight₁_eq_logHeight, h_approx_bound_16 (Fin 2) ![a, 1] kernel_nonzero]
    refine finsum_congr fun w => ?_
    have hsup : (⨆ i : Fin 2, w.norm (![a, 1] i)) = max 1 (w.norm a) := by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp [h1]
      · exact max_le (Finite.le_ciSup_of_le 1 (by simp [h1])) (Finite.le_ciSup_of_le 0 (by simp))
    rw [hsup, posLog_eq_log_max_one ((hn w a a).2.2.1)]

theorem log_height_solution_bound {F : Type} [Field F] [NumberField F] {M : ℕ} (y : Fin (M + 1) → F) (hy : y 0 = 1)
    (l : Fin (M + 1)) : logHeight₁ (y l) ≤ logHeight y := by
  have h : (![y l, 1] : Fin 2 → F) = y ∘ ![l, 0] := by
    ext i; fin_cases i <;> simp [hy]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end pair_height_bounds

open pair_height_bounds in
theorem main_result_247 : pair_height_bounds := by
  intro hPL G G' hL hS hQ g P T m k N f hf hD
  have hG := hL.1
  have hP := hf.1
  have is_match_at : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => (iterate_monotone_teichmuller_lift_construction_3 hG hj g).trans (hL.2 g)
  have hg' : g ≤ G' g := by simpa using is_match_at 0 (by norm_num)
  have h_iso : G (G g) ≤ G' g := by simpa using is_match_at 2 (by norm_num)
  have h_g_dominates : g ≤ G g := (Nat.le_add_right g 2).trans (grows_at_least_b_plus_two hG g)
  let E : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hxE : ∀ b, bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x b) := fun b => evaluation_divisibility_monotone h_g_dominates (hP.2.2.1 b)
  have log_height_rational_bound : ∀ x, bounded_rational_expression (G g) P.x x → bounded_dependence_with_constant (G (G g)) (P.x ∘ T) x :=
    fun x hx => (hS.2.1 E (G g) (Fin (P.M + 1))).1 P.x x hxE hx
  have halg : ∀ i, bounded_dependence_with_constant (G' g) (P.x ∘ T) (f i) :=
    fun i => evaluation_divisibility_monotone h_iso (log_height_rational_bound _ (pair_element_bound hG hf hD i))
  refine ⟨halg, ?_⟩
  intro F _ _ z hz c
  have hc : ∀ w, c w = ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    fun w => rfl
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hxz : ∀ b, P.x b ∈ z.A := fun b => hz _ (evaluation_divisibility_monotone hg' (hP.2.2.1 b))
  have h_det_bound_4 : z.val 1 = 1 := by rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem]; exact map_one z.φ
  have hy0 : z.val (P.x 0) = 1 := by rw [P.x_zero, h_det_bound_4]
  have house_one_le_one_house_function_and_theta_polynomials : bounded_height_number_field_structure (G g) (1 : MvPolynomial (Fin (P.M + 1)) ℤ) := by
    have := height_constant_number_field_approximation_and_witt_vectors (σ := Fin (P.M + 1)) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow)
    simpa using this
  have hquot : ∀ i, bounded_rational_expression (G g) (fun l => z.val (P.x l)) (z.val (f i)) := by
    intro i
    obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := pair_element_bound hG hf hD i
    obtain ⟨bound_le_t, hbv⟩ := val_respects_aeval z P.x hxz b
    obtain ⟨-, hav⟩ := val_respects_aeval z P.x hxz a
    have hinv : bounded_rational_expression (G g) P.x (aeval P.x b)⁻¹ :=
      ⟨1, b, house_one_le_one_house_function_and_theta_polynomials, hb, corollary_Q, by rw [map_one, mul_inv_cancel₀ corollary_Q]⟩
    have h_inv_f_in_a : (aeval P.x b)⁻¹ ∈ z.A := hz _ (evaluation_divisibility_monotone h_iso (log_height_rational_bound _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have kernel_nonzero : z.val (aeval P.x b) ≠ 0 := by
      intro h0
      have := valuation_val_mul z bound_le_t h_inv_f_in_a
      rw [mul_inv_cancel₀ corollary_Q, h_det_bound_4, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨a, b, ha, hb, by rwa [← hbv], ?_⟩
    rw [← hbv, ← hav, ← valuation_val_mul z bound_le_t hfA, hab]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => log_height_solution_bound (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_diff_def
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with ha_def_2
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hQ (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
    simp only [show ∀ y : F, ht y = logHeight₁ y / finrank ℚ F from fun _ => rfl] at h
    rw [← h_diff_def, ← ha_def_2] at h
    have hsum : (∑ l, logHeight₁ (z.val (P.x l)) / d) * d ≤ (P.M + 1) * H := by
      rw [← Finset.sum_div, div_mul_cancel₀ _ hd.ne']
      calc ∑ l, logHeight₁ (z.val (P.x l)) ≤ ∑ _l : Fin (P.M + 1), H := Finset.sum_le_sum fun l _ => hx1 l
        _ = (P.M + 1) * H := by simp
    have h2 := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left hsum hA
    have hM : (1 : ℝ) ≤ P.M + 1 := by linarith [(Nat.cast_nonneg P.M : (0 : ℝ) ≤ P.M)]
    have h4 := mul_le_mul_of_nonneg_left hM (mul_nonneg hA hd.le)
    nlinarith
  have spectral_diophantine_witness := fun i => log_height_finite_support hPL (z.val (f i))
  have l_x_prime_eq := fun l => log_height_finite_support hPL (z.val (P.x (T l)))
  let S : Set (valuation_subring_data_reduced_basis_valuation F) := (⋃ i, Function.support fun w : valuation_subring_data_reduced_basis_valuation F => log⁺ (w.norm (z.val (f i)))) ∪
    ⋃ l, Function.support fun w : valuation_subring_data_reduced_basis_valuation F => log⁺ (w.norm (z.val (P.x (T l))))
  have h_finite_9 : S.Finite := (Set.finite_iUnion fun i => (spectral_diophantine_witness i).1).union (Set.finite_iUnion fun l => (l_x_prime_eq l).1)
  have imag_lower_bound : Function.support c ⊆ S := by
    intro w hw
    by_contra w_in_s
    apply hw
    simp only [S, Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at w_in_s
    rw [hc w]
    simp [w_in_s.1, w_in_s.2]
  refine ⟨h_finite_9.subset imag_lower_bound, ?_⟩
  have h_finite_6 : ∀ i, (Function.support fun w : valuation_subring_data_reduced_basis_valuation F => log⁺ (w.norm (z.val (f i)))) ⊆ ↑h_finite_9.toFinset := by
    intro i; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hw⟩)
  have filtered_set_2 : ∀ l, (Function.support fun w : valuation_subring_data_reduced_basis_valuation F => log⁺ (w.norm (z.val (P.x (T l))))) ⊆ ↑h_finite_9.toFinset := by
    intro l; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inr (Set.mem_iUnion.mpr ⟨l, hw⟩)
  have h_inv_in_s : Function.support c ⊆ ↑h_finite_9.toFinset := by rw [Set.Finite.coe_toFinset]; exact imag_lower_bound
  have s1 : ∑ w ∈ h_finite_9.toFinset, ∑ i, log⁺ (w.norm (z.val (f i))) = ∑ i, logHeight₁ (z.val (f i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← (spectral_diophantine_witness i).2, finsum_eq_sum_of_support_subset _ (h_finite_6 i)]
  have s2 : ∑ w ∈ h_finite_9.toFinset, ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) =
      ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← (l_x_prime_eq l).2, finsum_eq_sum_of_support_subset _ (filtered_set_2 l)]
  have hsplit : ∑ᶠ w, c w = ∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [finsum_eq_sum_of_support_subset c h_inv_in_s, ← s1, ← s2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ N * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin N, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = N * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hn := n_le_g hP
  have hM : P.M ≤ g := by have := hP.1; omega
  have hN : m + k + N ≤ g := hf.2.1
  have h2 : ∀ x, x ≤ g + 2 → x ≤ G^[2] g := fun x hx =>
    hx.trans ((grows_at_least_b_plus_two hG g).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 1 ≤ 2) g))
  have hA2 : G (G g) ≤ G^[2] g := le_of_eq rfl
  have a1 := (iterate_bound_sum_product hG (h2 N (by omega)) hA2).2
  have a2 := (iterate_bound_sum_product hG a1 ((h2 (P.M + 1) (by omega)).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g))).2
  have exponential_size_bound := (iterate_bound_sum_product hG (h2 2 (by omega)) (h2 m (by omega))).2
  have product_le_exponential := (iterate_bound_sum_product hG exponential_size_bound ((h2 P.n (by omega)).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g))).2
  have c1 := (iterate_bound_sum_product hG a2 product_le_exponential).1
  have hc_le_n : N * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := c1.trans (is_match_at 5 (by norm_num))
  have hC : (N : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [ha_def_2]; exact_mod_cast hc_le_n
  have d_le_h : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ N * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((N : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg quadratic_form_real_part_nonnegativity hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC d_le_h

end bounded_height_framework.height_bound_valuation_framework
