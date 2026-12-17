module
public import Proofs.transcendental_height_valuations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg_iteration_height_bounds (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_zero_heights_valuations_kahler_3 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma height_mul_le_add_heights_valuations_kahler_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma ht_add_le_heights_valuations_kahler (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have level_weight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [level_weight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma height_sum_bound_height_and_iterate_bounds {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ)
    (hf : ∀ x ∈ s, ht (f x) ≤ c) : ht (∑ x ∈ s, f x) ≤ s.card * (c + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ht_zero_heights_valuations_kahler_3]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := ht_add_le_heights_valuations_kahler (f a) (∑ x ∈ s, f x)
    push_cast
    linarith

private lemma polynomial_product_coeff_height_bound {n : ℕ} {h h' : ℝ} (p q : F[X]) (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hph : ∀ j, ht (p.coeff j) ≤ h) (h_choose_q : ∀ j, ht (q.coeff j) ≤ h')
    (j : ℕ) : ht ((p * q).coeff j) ≤ (2 * n + 1) * (h + h' + 1) := by
  have h0 : 0 ≤ h := (ht_nonneg_iteration_height_bounds _).trans (hph 0)
  have k_nonneg : 0 ≤ h' := (ht_nonneg_iteration_height_bounds _).trans (h_choose_q 0)
  by_cases hj : j ≤ 2 * n
  · rw [coeff_mul]
    have hs := height_sum_bound_height_and_iterate_bounds (Finset.HasAntidiagonal.antidiagonal j)
      (fun x => p.coeff x.1 * q.coeff x.2) (h + h')
      fun x _ => (height_mul_le_add_heights_valuations_kahler_2 _ _).trans (add_le_add (hph _) (h_choose_q _))
    rw [Finset.Nat.card_antidiagonal] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast Nat.succ_le_succ hj
  · have total_coeff_degree : (p * q).natDegree < j :=
      (natDegree_mul_le.trans (by omega)).trans_lt (by omega : 2 * n < j)
    rw [coeff_eq_zero_of_natDegree_lt total_coeff_degree, ht_zero_heights_valuations_kahler_3]
    positivity

end measure_minkowski_constructions

private lemma two_le_growth_function (g : ℕ) : 2 * g ≤ gen_bound_four_g_plus_one_pow_four g := by
  unfold gen_bound_four_g_plus_one_pow_four
  have h1 : 1 ≤ 4 * (g + 1) := by omega
  calc 2 * g ≤ 4 * (g + 1) := by omega
    _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)

private lemma nested_growth_bound (g : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    2 * ((2 * g + 1 : ℝ) * ((2 * g + 1) * (H + H + 1) + 1)) ≤ gen_bound_four_g_plus_one_pow_four g * (1 + H) := by
  unfold gen_bound_four_g_plus_one_pow_four
  push_cast
  have hk : (1 : ℝ) ≤ g + 1 := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  set k : ℝ := g + 1 with k_def
  have e : (2 * g + 1 : ℝ) = 2 * k - 1 := by rw [k_def]; ring
  rw [e, show (4 * ((g : ℝ) + 1)) = 4 * k by rw [k_def]]
  have transfer_prop_a : k ≤ k ^ 2 := by nlinarith
  have tk_plus_one_le : k ^ 2 ≤ k ^ 4 := by nlinarith
  have one_le_h : 0 ≤ 1 + H := by linarith
  have step : 2 * ((2 * k - 1) * ((2 * k - 1) * (H + H + 1) + 1)) ≤ 20 * k ^ 2 * (1 + H) := by
    nlinarith
  calc 2 * ((2 * k - 1) * ((2 * k - 1) * (H + H + 1) + 1)) ≤ 20 * k ^ 2 * (1 + H) := step
    _ ≤ 256 * k ^ 4 * (1 + H) := by nlinarith
    _ = (4 * k) ^ 4 * (1 + H) := by ring

private lemma natDegree_le_of_le {F : Type} [Field F] {A : F[X][X]} {m n : ℕ} (h : bounded_bivariate_polynomial A m)
    (hmn : m ≤ n) :
    bounded_bivariate_polynomial A n :=
  ⟨h.1.trans hmn, fun i => (h.2 i).trans hmn⟩

theorem height_pred_closed_under_add_mul_heights_valuations_kahler_2 : height_pred_closed_under_add_mul_heights_valuations_kahler_3 := by
  intro F K _ _ _ _ t y g H a b ha hb
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, hab⟩ := ha
  obtain ⟨A', B', hB', hA', h_map_nat_degree, h_partition, h_extra_bound_5, h_place_height_2⟩ := hb
  simp only [AlgHom.toRingHom_eq_coe] at hab h_place_height_2 ⊢
  have hH : 0 ≤ H := (ht_nonneg_iteration_height_bounds _).trans (h_m_bound 0)
  have h2g := two_le_growth_function g
  have hbound := nested_growth_bound g hH
  set E : ℝ := (2 * g + 1 : ℝ) * (H + H + 1) with h_e_def_2
  have h_e_eq_zero : 0 ≤ E := by positivity
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hg1 : (1 : ℝ) ≤ 2 * g + 1 := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  have h_j_bound_2 : E + 1 ≤ (2 * g + 1 : ℝ) * (E + 1) := by nlinarith
  have hcoeff : ∀ (p q : F[X]), p.natDegree ≤ g → q.natDegree ≤ g → (∀ j, ht (p.coeff j) ≤ H) →
      (∀ j, ht (q.coeff j) ≤ H) → ∀ j, ht ((p * q).coeff j) ≤ E :=
    fun p q hp hq hph h_choose_q j => polynomial_product_coeff_height_bound p q hp hq hph h_choose_q j
  have hden : ∀ j, ht ((B * B').coeff j) ≤ gen_bound_four_g_plus_one_pow_four g * (1 + H) := fun j =>
    (hcoeff B B' h_l1_norm_height h_map_nat_degree h_m_bound h_extra_bound_5 j).trans (by linarith)
  have pairing_eq_n : (B * B').natDegree ≤ gen_bound_four_g_plus_one_pow_four g := natDegree_mul_le.trans (by omega)
  constructor
  · refine ⟨A * C B' + A' * C B, B * B', mul_ne_zero hB hB', ?_, pairing_eq_n, ?_, hden, ?_⟩
    · refine natDegree_le_of_le ⟨?_, fun i => ?_⟩ h2g
      · exact natDegree_add_le_of_degree_le
          ((natDegree_mul_C_le _ _).trans (by have := hA.1; omega))
          ((natDegree_mul_C_le _ _).trans (by have := hA'.1; omega))
      · rw [coeff_add, coeff_mul_C, coeff_mul_C]
        exact natDegree_add_le_of_degree_le
          (natDegree_mul_le.trans (by have := hA.2 i; omega))
          (natDegree_mul_le.trans (by have := hA'.2 i; omega))
    · intro i j
      rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
      have h1 := hcoeff _ _ (hA.2 i) h_map_nat_degree (h_remaining_5 i) h_extra_bound_5 j
      have h2 := hcoeff _ _ (hA'.2 i) h_l1_norm_height (h_partition i) h_m_bound j
      have := ht_add_le_heights_valuations_kahler ((A.coeff i * B').coeff j) ((A'.coeff i * B).coeff j)
      nlinarith
    · rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, map_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      linear_combination (aeval t B') * hab + (aeval t B) * h_place_height_2
  · refine ⟨A * A', B * B', mul_ne_zero hB hB', ?_, pairing_eq_n, ?_, hden, ?_⟩
    · refine natDegree_le_of_le ⟨natDegree_mul_le.trans (by have := hA.1; have := hA'.1; omega),
        fun i => ?_⟩ h2g
      rw [coeff_mul]
      exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
        natDegree_mul_le.trans (by have := hA.2 x.1; have := hA'.2 x.2; omega)
    · intro i j
      by_cases hi : i ≤ 2 * g
      · rw [coeff_mul, finsetSum_coeff]
        have hs := height_sum_bound_height_and_iterate_bounds (Finset.HasAntidiagonal.antidiagonal i)
          (fun x => (A.coeff x.1 * A'.coeff x.2).coeff j) E
          fun x _ => hcoeff _ _ (hA.2 x.1) (hA'.2 x.2) (h_remaining_5 x.1) (h_partition x.2) j
        rw [Finset.Nat.card_antidiagonal] at hs
        have hi' : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast Nat.succ_le_succ hi
        refine hs.trans ((mul_le_mul_of_nonneg_right hi' (by linarith)).trans ?_)
        linarith
      · have total_coeff_degree : (A * A').natDegree < i :=
          (natDegree_mul_le.trans (by have := hA.1; have := hA'.1; omega)).trans_lt
            (by omega : 2 * g < i)
        rw [coeff_eq_zero_of_natDegree_lt total_coeff_degree, coeff_zero, ht_zero_heights_valuations_kahler_3]
        positivity
    · rw [eval₂_mul, map_mul]
      simp only [AlgHom.toRingHom_eq_coe]
      linear_combination (aeval t B' * b) * hab +
        (A.eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y) * h_place_height_2

end valuation_height_bounds_4.heights_valuations_kahler
