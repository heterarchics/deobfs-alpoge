module
public import Proofs.growth_function_iterates
public import Proofs.pair_height_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift Real
open bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (evaluation_divisibility_monotone val_agrees_with_phi_height_bound_roth_theorem_2 valuation_val_mul val_respects_aeval)
open bounded_height_framework.height_bound_valuation_framework.pair_height_bounds (eq_D log_height_finite_support log_height_solution_bound)

namespace pair_height_bounds

theorem size_le_iff {a : ℕ} {G : ℕ → ℕ} (hG : admissible_growth a G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ a) :
    g + m * (n * 1) ≤ G g := by
  have h₁ : g + m * (n * 1) ≤ (a + g + 2) * (a + g + 2) := by
    have h₀ := Nat.mul_le_mul hm hn
    have h₃ : (g + 1) * (a + 1) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [show (g + 1) * (a + 1) = g * a + g + a + 1 by ring] at h₃
    rw [mul_one]
    omega
  have h₂ : (a + g + 2) * (a + g + 2) ≤ (a + g + 2) ^ 4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  exact h₁.trans (h₂.trans (hG.sum_elim_reindex g))

theorem pair_element_bound {a : ℕ} {G : ℕ → ℕ} (hG : admissible_growth a G) {g m k r : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K} (hT : pair_transcendence_condition a P T) (hf : good_index_and_degree_bound g P T m k f)
    (hD : constructible_set_conclusion_bundle.pair_orthogonality_condition P T) (i : Fin r) : bounded_rational_expression (G g) P.x (f i) := by
  obtain ⟨p, q, hp, hq, zero_character_bounded_denominator, hpq⟩ := hf.2.2 i
  have H_product_rule : bounded_height_number_field_structure (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => degree_of_variable (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := valuation_mul_ball_containment_transcendence hq (height_pow_number_field_approximation_and_witt_vectors H_product_rule m)
  have hs : g + m * (P.n * 1) ≤ G g := size_le_iff hG (by have := hf.2.1; omega) hT.2.1
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨p, q * (∏ l, X (T l)) ^ m, poly_degree_monotone_algebraic_independence_bounding (hs.trans' (by omega)) hp, poly_degree_monotone_algebraic_independence_bounding hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero zero_character_bounded_denominator (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hpq, eq_D hD, inv_pow, div_inv_eq_mul]
    ring

theorem factorial_growth_inequality {a : ℕ} {G G' : ℕ → ℕ} (hS : matrix_reduction_step a G G') {g m k r M n : ℕ} (hr : m + k + r ≤ g)
    (hn : n ≤ a) (hM : M + 1 ≤ a) : r * G (G g) * (M + 1) + 2 * m * n ≤ G' g := by
  have hG := hS.1
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ a + G^[j] g := fun hx hij =>
    (hx.trans (hG.iterate_monotone_teichmuller_lift_construction_3 hij le_rfl)).trans (Nat.le_add_left _ _)
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_self i g
  have h1 : 2 ≤ G^[1] g := by have := hG.c_plus_8_le_C g; simp only [Function.iterate_one]; omega
  have a1 : 4 * (r * G^[2] g + r + G^[2] g + 1) ≤ G^[3] g :=
    hG.iterate_bound_sum_product (up ((by omega : r ≤ g).trans (hg 2)) le_rfl) (Nat.le_add_left _ _)
  have h_digit_weighted : r * G^[2] g ≤ G^[3] g := by omega
  have a2 : 4 * (r * G^[2] g * (M + 1) + r * G^[2] g + (M + 1) + 1) ≤ G^[4] g :=
    hG.iterate_bound_sum_product (up h_digit_weighted le_rfl) (by omega)
  have a2' : r * G^[2] g * (M + 1) ≤ G^[4] g := by omega
  have exponential_size_bound : 4 * (2 * m + 2 + m + 1) ≤ G^[2] g :=
    hG.iterate_bound_sum_product (up h1 le_rfl) (up ((by omega : m ≤ g).trans (hg 1)) le_rfl)
  have b_ge_one : 2 * m ≤ G^[2] g := by omega
  have product_le_exponential : 4 * (2 * m * n + 2 * m + n + 1) ≤ G^[4] g := hG.iterate_bound_sum_product (up b_ge_one (by norm_num)) (by omega)
  have padic_valuation_prop : 2 * m * n ≤ G^[4] g := by omega
  have c1 : 4 * (r * G^[2] g * (M + 1) * (2 * m * n) + r * G^[2] g * (M + 1) + 2 * m * n + 1) ≤ G^[5] g :=
    hG.iterate_bound_sum_product (up a2' le_rfl) (up padic_valuation_prop le_rfl)
  have h_card_bound_20 : r * G^[2] g * (M + 1) + 2 * m * n ≤ G^[5] g := by omega
  exact h_card_bound_20.trans (hS.le (by norm_num) le_rfl)

end pair_height_bounds

open pair_height_bounds in
theorem main_result_247 : transcendence_degree_height_bounds.pair_height_bounds := by
  intro hPL a G G' hS g P T m k r f hT hf hD
  have hG := hS.1
  have hP := hf.1
  have is_match_at : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => hS.le hj le_rfl
  have hg' : g ≤ G' g := by simpa using is_match_at 0 (by norm_num)
  have h_iso : G (G g) ≤ G' g := is_match_at 2 (by norm_num)
  have h_g_dominates : g ≤ G g := by simpa using hG.le_iterate_self 1 g
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have hxE : ∀ b, bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x b) := fun b => evaluation_divisibility_monotone h_g_dominates (hP.2.2.1 b)
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    exact (by omega : P.M + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have log_height_rational_bound : ∀ x, bounded_rational_expression (G g) P.x x → bounded_dependence_with_constant (G (G g)) (P.x ∘ T) x :=
    fun x hx => law.quot (G g) (Fin (P.M + 1)) P.x x hcard hxE hx
  have halg : ∀ i, bounded_dependence_with_constant (G' g) (P.x ∘ T) (f i) :=
    fun i => evaluation_divisibility_monotone h_iso (log_height_rational_bound _ (pair_element_bound hG hT hf hD i))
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
    obtain ⟨p, q, hp, hq, zero_character_bounded_denominator, hpq⟩ := pair_element_bound hG hT hf hD i
    obtain ⟨h_coeff_bounded, hqv⟩ := val_respects_aeval z P.x hxz q
    obtain ⟨-, h_selector_def⟩ := val_respects_aeval z P.x hxz p
    have hinv : bounded_rational_expression (G g) P.x (aeval P.x q)⁻¹ :=
      ⟨1, q, house_one_le_one_house_function_and_theta_polynomials, hq, zero_character_bounded_denominator, by rw [map_one, mul_inv_cancel₀ zero_character_bounded_denominator]⟩
    have h_inv_f_in_a : (aeval P.x q)⁻¹ ∈ z.A := hz _ (evaluation_divisibility_monotone h_iso (log_height_rational_bound _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have kernel_nonzero : z.val (aeval P.x q) ≠ 0 := by
      intro h0
      have := valuation_val_mul z h_coeff_bounded h_inv_f_in_a
      rw [mul_inv_cancel₀ zero_character_bounded_denominator, h_det_bound_4, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨p, q, hp, hq, by rwa [← hqv], ?_⟩
    rw [← hqv, ← h_selector_def, ← valuation_val_mul z h_coeff_bounded hfA, hpq]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => log_height_solution_bound (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_diff_def
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with ha_def_2
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hG.height (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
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
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ r * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin r, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = r * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hc_le_n : r * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := factorial_growth_inequality hS hf.2.1 hT.2.1 hT.2.2
  have hC : (r : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [ha_def_2]; exact_mod_cast hc_le_n
  have d_le_h : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ r * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((r : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg quadratic_form_real_part_nonnegativity hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC d_le_h

end bounded_height_framework.transcendence_degree_height_bounds
