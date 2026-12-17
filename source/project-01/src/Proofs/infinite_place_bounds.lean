module
public import Proofs.ideal_norm_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open bounded_height_framework_2.V.number_field_p_adic_transfer NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework_2.number_field_data (log_house discr_log_bound_height_bound_monomial_system)

namespace height_valuation_estimates

theorem log_bound_implies_height_bound (f_is_additive : house_bound_and_subadditive_height) {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ L) : log_house x ≤ L := by
  obtain ⟨-, -, -, -, -, -, -, -, hiff, -⟩ := (f_is_additive F).2 x x
  refine (hiff L hL).mpr fun v => ?_
  rcases (v.1.nonneg (x : F)).eq_or_lt with h0 | hpos
  · rw [show v (x : F) = 0 from h0.symm]
    exact (Real.exp_pos L).le
  · exact (Real.log_le_iff_le_exp hpos).mp (h v)

theorem local_log_bound_by_degree (filtration_shift_parameters : log_height_bounds_3) {F : Type} [Field F] [NumberField F] {d : ℕ} (hd : finrank ℚ F = d)
    {x : F} {H : ℝ} (hH : 0 ≤ H) (hx : ht x ≤ H) (v : InfinitePlace F) : max 0 (Real.log (v x)) ≤ d * H := by
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine max_le (mul_nonneg moller_character_formula hH) ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using mul_nonneg moller_character_formula hH
  · have := (filtration_shift_parameters F).2 x hx0 v
    rw [hd] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left hx moller_character_formula))

theorem dominant_term_valuation_bound {F φ : Type} [Field F] [NumberField F] [Fintype φ] (v : InfinitePlace F) (x : φ → F)
    (f₀ : φ) (h : ∀ f, f ≠ f₀ → 2 * Fintype.card φ * v (x f) ≤ v (x f₀)) : v (x f₀) ≤ 2 * v (∑ f, x f) := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ f₀)
  have heq : x f₀ = ∑ f, x f + -∑ f ∈ Finset.univ.erase f₀, x f := by rw [← hsplit]; ring
  have h1 : v (x f₀) ≤ v (∑ f, x f) + ∑ f ∈ Finset.univ.erase f₀, v (x f) :=
    calc v (x f₀) = v (∑ f, x f + -∑ f ∈ Finset.univ.erase f₀, x f) := congrArg v heq
      _ ≤ v (∑ f, x f) + v (-∑ f ∈ Finset.univ.erase f₀, x f) := v.1.add_le _ _
      _ = v (∑ f, x f) + v (∑ f ∈ Finset.univ.erase f₀, x f) := congrArg (v (∑ f, x f) + ·) (v.1.map_neg _)
      _ ≤ v (∑ f, x f) + ∑ f ∈ Finset.univ.erase f₀, v (x f) := add_le_add le_rfl (v.1.sum_le _ _)
  have h2 : (Fintype.card φ : ℝ) * (2 * ∑ f ∈ Finset.univ.erase f₀, v (x f)) ≤ Fintype.card φ * v (x f₀) :=
    calc (Fintype.card φ : ℝ) * (2 * ∑ f ∈ Finset.univ.erase f₀, v (x f))
        = ∑ f ∈ Finset.univ.erase f₀, 2 * (Fintype.card φ : ℝ) * v (x f) := by rw [Finset.mul_sum, Finset.mul_sum]; ring_nf
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v (x f₀) := Finset.sum_le_sum fun f hf => h f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ _f : φ, v (x f₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => v.1.nonneg _
      _ = Fintype.card φ * v (x f₀) := by simp
  have hm : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨f₀⟩
  have h3 := le_of_mul_le_mul_left h2 hm
  linarith

theorem log_valuation_quotient_rule {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y n β : F} (A : ℕ) (hy : y ≠ 0)
    (hn : n ≠ 0) (hβ : β ≠ 0) :
    Real.log (v (y * n ^ A / β)) = Real.log (v y) + A * Real.log (v n) - Real.log (v β) := by
  have hy' := (show 0 < v y from InfinitePlace.pos_iff.mpr hy).ne'
  have hn' := (show 0 < v n from InfinitePlace.pos_iff.mpr hn).ne'
  have hβ' := (show 0 < v β from InfinitePlace.pos_iff.mpr hβ).ne'
  rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero hy' (pow_ne_zero _ hn')) hβ',
    Real.log_mul hy' (pow_ne_zero _ hn'), Real.log_pow]

theorem log_sum_le_implies_product_le {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : Real.log c + Real.log x ≤ Real.log y) : c * x ≤ y := by
  rw [← Real.log_mul hc.ne' hx.ne'] at h
  exact (Real.log_le_log_iff (mul_pos hc hx) hy).mp h

theorem idempotent_lattice_scaling (f_is_additive : house_bound_and_subadditive_height) (filtration_shift_parameters : log_height_bounds_3) {F ζ : Type} [Field F] [NumberField F]
    [Fintype ζ] {d : ℕ} (hd : finrank ℚ F = d) {K : ℝ}
    (hK : ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
      K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
        ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * discr_log_bound_height_bound_monomial_system F)
    (z : ζ → F) {H T₁ : ℝ} (hH : 0 ≤ H) (hz : ∀ i, ht (z i) ≤ H) (hT₁ : 0 ≤ T₁)
    (hK₁ : max K 0 * H + d * (Fintype.card ζ * (d * H)) ≤ d * T₁) :
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * discr_log_bound_height_bound_monomial_system F) ∧
      log_house n ≤ T₁ + 2 * d * discr_log_bound_height_bound_monomial_system F ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i ∧ log_house y ≤ T₁ + 2 * d * discr_log_bound_height_bound_monomial_system F) ∧
      ∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → T₁ - 2 * d * discr_log_bound_height_bound_monomial_system F ≤ Real.log (v (n : F)) := by
  obtain ⟨S, hS⟩ : ∃ S : InfinitePlace F → ℝ, S = fun v => ∑ i, max 0 (Real.log (v (z i))) := ⟨_, rfl⟩
  have hS0 : ∀ v, 0 ≤ S v := fun v => by rw [hS]; exact Finset.sum_nonneg fun i _ => le_max_left _ _
  have h_s_le_bound : ∀ v, S v ≤ Fintype.card ζ * (d * H) := fun v => by
    rw [hS]
    calc ∑ i, max 0 (Real.log (v (z i))) ≤ ∑ _i : ζ, (d : ℝ) * H :=
          Finset.sum_le_sum fun i _ => local_log_bound_by_degree filtration_shift_parameters hd hH (hz i) v
      _ = _ := by simp
  have h_witness_7 : ∀ v i, max 0 (Real.log (v (z i))) ≤ S v := fun v i => by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => max 0 (Real.log (v (z i)))) (fun j _ => le_max_left _ _)
      (Finset.mem_univ i)
  have h_nonzero_conductor : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have h_sum_bound_12 : K * H ≤ ∑ v : InfinitePlace F, v.mult * (T₁ - S v) :=
    calc K * H ≤ max K 0 * H := mul_le_mul_of_nonneg_right (le_max_left _ _) hH
      _ ≤ d * (T₁ - Fintype.card ζ * (d * H)) := by linarith
      _ = ∑ v : InfinitePlace F, v.mult * (T₁ - Fintype.card ζ * (d * H)) := by rw [← Finset.sum_mul, h_nonzero_conductor]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by linarith [h_s_le_bound v]) (Nat.cast_nonneg _)
  obtain ⟨n, quadratic_form_real_part_nonnegativity, hy, hn⟩ := hK z H hH hz (fun v => T₁ - S v) h_sum_bound_12
  have h_log_d_le_e : 0 ≤ 2 * (d : ℝ) * discr_log_bound_height_bound_monomial_system F := by have := (f_is_additive F).1; positivity
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ - S v + 2 * d * discr_log_bound_height_bound_monomial_system F := fun v => by
    linarith [(abs_le.mp (hn v)).2]
  have h_nonneg_cast : (n : F) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have h_upper_bound_11 : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * discr_log_bound_height_bound_monomial_system F := fun v => by
    linarith [homogeneous_poly_norm_bound_variety_ideal_tools v, hS0 v]
  refine ⟨n, quadratic_form_real_part_nonnegativity, h_upper_bound_11, log_bound_implies_height_bound f_is_additive (by linarith) h_upper_bound_11, fun i => ?_, fun v ratio_le_sum_cross => ?_⟩
  · obtain ⟨y, hyz⟩ := hy i
    refine ⟨y, hyz, log_bound_implies_height_bound f_is_additive (by linarith) fun v => ?_⟩
    rw [hyz, map_mul]
    rcases eq_or_ne (z i) 0 with h0 | h0
    · simp only [h0, map_zero, mul_zero, Real.log_zero]
      linarith
    · have norm_sq_le_bound := (show 0 < v (n : F) from InfinitePlace.pos_iff.mpr h_nonneg_cast).ne'
      have evaluation_degree_bound_weighted_homogeneity_evaluation_integral := (show 0 < v (z i) from InfinitePlace.pos_iff.mpr h0).ne'
      rw [Real.log_mul norm_sq_le_bound evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
      linarith [homogeneous_poly_norm_bound_variety_ideal_tools v, h_witness_7 v i, le_max_right 0 (Real.log (v (z i)))]
  · have h_span_eq_germ_submodule : S v = 0 := by
      rw [hS]
      exact Finset.sum_eq_zero fun i _ => max_eq_left (Real.log_nonpos (v.1.nonneg _) (ratio_le_sum_cross i))
    linarith [(abs_le.mp (hn v)).1]

theorem finsupp_agree_on_finset (f_is_additive : house_bound_and_subadditive_height) (theorem_b_approximate_element_in_ideal : approximate_element_in_ideal) {F φ : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (a : InfinitePlace F → φ) (f : φ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ y : 𝓞 F, y ≠ 0 ∧ log_house y ≤ Y + 2 * d * discr_log_bound_height_bound_monomial_system F ∧
      (∀ v, a v = f → Y - 2 * d * discr_log_bound_height_bound_monomial_system F ≤ Real.log (v (y : F))) ∧
      ∀ v, a v ≠ f → Real.log (v (y : F)) ≤ 2 * d * discr_log_bound_height_bound_monomial_system F := by
  classical
  have h_log_d_le_e : 0 ≤ 2 * (d : ℝ) * discr_log_bound_height_bound_monomial_system F := by have := (f_is_additive F).1; positivity
  obtain ⟨y, -, hy0, hy⟩ := theorem_b_approximate_element_in_ideal F ⊤ top_ne_bot (fun v => if a v = f then Y else 0) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  rw [hd] at hy
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ v : InfinitePlace F, Real.log (v (y : F)) ≤ Y + 2 * d * discr_log_bound_height_bound_monomial_system F := fun v => by
    have := (abs_le.mp (hy v)).2
    split_ifs at this <;> linarith
  refine ⟨y, hy0, log_bound_implies_height_bound f_is_additive (by linarith) homogeneous_poly_norm_bound_variety_ideal_tools, fun v ratio_le_sum_cross => ?_, fun v ratio_le_sum_cross => ?_⟩
  · have := (abs_le.mp (hy v)).1
    simp only [ratio_le_sum_cross, ↓reduceIte] at this
    linarith
  · have := (abs_le.mp (hy v)).2
    simp only [ratio_le_sum_cross, ↓reduceIte] at this
    linarith

end height_valuation_estimates

open height_valuation_estimates in
theorem main_theorem_40 : height_valuation_estimates := by
  intro f_is_additive theorem_b_approximate_element_in_ideal filtration_shift_parameters sized ζ φ _ _ d A C
  obtain ⟨K, hK⟩ := sized d ζ
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ x : ℝ, x = C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ x : ℝ, x = 4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1 :=
    ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ x : ℝ, x = d * (4 * d + 4 * A * d + 1) := ⟨_, rfl⟩
  refine ⟨⌈a₁ + (b₁ + 2 * d) + e₁⌉₊, ?_⟩
  intro F _ _ hd J T z β a left_kernel_of_one_minus_eps hz hβ ha valuation_subring_integral h_analyticity_3
  have h_discr_bound : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have hJ1 : 1 ≤ J := h_discr_bound.trans left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have moller_column_decomposition : (1 : ℝ) ≤ d := by rw [← hd]; exact Nat.one_le_cast.mpr Module.finrank_pos
  have h_c0_nonneg : 0 ≤ C₀ := hC₀ ▸ le_max_right _ _
  have hK₀ : 0 ≤ max K 0 := le_max_right _ _
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hm1 : (1 : ℝ) ≤ Fintype.card φ := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨a v₀⟩)
  have h_log_decomposition : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by linarith)
  have h_nonneg_prod_3 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right (hC₀ ▸ le_max_left _ _) j_squared_eq_neg_one
  have h_nonzero_conductor : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have hN : a₁ + (b₁ + 2 * d) + e₁ ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) := Nat.le_ceil _
  have h_eval_ne_zero_2 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have h_b1_nonneg : 0 ≤ b₁ := by
    have : 0 ≤ 4 * (d : ℝ) + 4 * A * d + 2 * d * C₀ + 1 := by positivity
    linarith
  have h_e1_nonneg : 0 ≤ e₁ := by rw [he₁]; positivity
  have monomial_system_bound : (d : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ d * J := mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (by linarith)
  obtain ⟨T₁, hT₁⟩ : ∃ x : ℝ, x = T + (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := ⟨_, rfl⟩
  have h_t_le_t1 : T ≤ T₁ := by
    have : 0 ≤ (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := by positivity
    linarith
  have hH : 0 ≤ C₀ * J := mul_nonneg h_c0_nonneg j_squared_eq_neg_one
  have hK₁ : max K 0 * (C₀ * J) + d * (Fintype.card ζ * (d * (C₀ * J))) ≤ d * T₁ := by
    have h1 : max K 0 * (C₀ * J) ≤ d * (max K 0 * (C₀ * J)) := le_mul_of_one_le_left (by positivity) moller_column_decomposition
    have h2 : 0 ≤ d * T := mul_nonneg (by linarith) valuation_subring_integral
    rw [hT₁]
    linarith
  choose n quadratic_form_real_part_nonnegativity h_place_bound_2 quadratic_form_nonneg hw h_exp_bound_9 using fun f =>
    idempotent_lattice_scaling f_is_additive filtration_shift_parameters hd (hK F hd) (z f) hH (fun i => (hz f i).trans h_nonneg_prod_3) (by linarith) hK₁
  choose w hwz h_log_eq_2 using hw
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = b₁ * J := ⟨_, rfl⟩
  choose y hy0 h_log_house_bound_5 h_witness_prop_3 approximate_element using fun f => finsupp_agree_on_finset f_is_additive theorem_b_approximate_element_in_ideal hd a f (hY ▸ mul_nonneg h_b1_nonneg j_squared_eq_neg_one)
  have beta_ne_zero : ∀ f, β f ≠ 0 := fun f => (hβ f).1
  have h_nonneg_cast : ∀ f, (n f : F) ≠ 0 := fun f => by exact_mod_cast quadratic_form_real_part_nonnegativity f
  have h_valued_nonzero : ∀ f, (y f : F) ≠ 0 := fun f => by exact_mod_cast hy0 f
  have h_bounded_height_5 : ∀ (v : InfinitePlace F) f, |Real.log (v (β f))| ≤ d * (C₀ * J) := fun v f => by
    have := (filtration_shift_parameters F).2 (β f) (beta_ne_zero f) v
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((hβ f).2.trans h_nonneg_prod_3) (Nat.cast_nonneg _))
  have hpos : ∀ (v : InfinitePlace F) f, 0 < v ((y f : F) * n f ^ A / β f) := fun v f =>
    InfinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero (h_valued_nonzero f) (pow_ne_zero _ (h_nonneg_cast f))) (beta_ne_zero f))
  have nonvanishing_log_representation : ∀ (v : InfinitePlace F) f, Real.log (v ((y f : F) * n f ^ A / β f)) =
      Real.log (v (y f : F)) + A * Real.log (v (n f : F)) - Real.log (v (β f)) := fun v f =>
    log_valuation_quotient_rule v A (h_valued_nonzero f) (h_nonneg_cast f) (beta_ne_zero f)
  have ideal_restriction_norm_bound : ∀ v : InfinitePlace F, Y - 2 * d * discr_log_bound_height_bound_monomial_system F + A * (T₁ - 2 * d * discr_log_bound_height_bound_monomial_system F) - Real.log (v (β (a v))) ≤
      Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) := fun v => by
    rw [nonvanishing_log_representation]
    have := mul_le_mul_of_nonneg_left (h_exp_bound_9 (a v) v (ha v)) h_poly_coeff_nonneg
    linarith [h_witness_prop_3 (a v) v rfl]
  have hdom : ∀ (v : InfinitePlace F) f, f ≠ a v →
      2 * Fintype.card φ * v ((y f : F) * n f ^ A / β f) ≤ v ((y (a v) : F) * n (a v) ^ A / β (a v)) :=
    fun v f hf => by
    refine log_sum_le_implies_product_le (by linarith) (hpos v f) (hpos v (a v)) ?_
    have h1 := ideal_restriction_norm_bound v
    rw [nonvanishing_log_representation]
    have h2 := mul_le_mul_of_nonneg_left (h_place_bound_2 f v) h_poly_coeff_nonneg
    have h3 := approximate_element f v (Ne.symm hf)
    have h4 := abs_le.mp (h_bounded_height_5 v f)
    have h5 := abs_le.mp (h_bounded_height_5 v (a v))
    have h7 : (A : ℝ) * d * discr_log_bound_height_bound_monomial_system F ≤ A * d * J := mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (by positivity)
    have z_sub_x_ne_zero : Real.log (2 * Fintype.card φ) ≤ Real.log (2 * Fintype.card φ) * J := le_mul_of_one_le_right h_log_decomposition hJ1
    have tau_im_bound : Y = (4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1) * J := by rw [hY, hb₁]
    linarith
  have hΘ : ∀ v : InfinitePlace F,
      v ((y (a v) : F) * n (a v) ^ A / β (a v)) ≤ 2 * v (∑ f, (y f : F) * n f ^ A / β f) := fun v =>
    dominant_term_valuation_bound v (fun f => (y f : F) * n f ^ A / β f) (a v) (hdom v)
  have hX : ∀ v : InfinitePlace F, Y + 2 * d * discr_log_bound_height_bound_monomial_system F + A * (T₁ + 2 * d * discr_log_bound_height_bound_monomial_system F) - (4 * d + 4 * A * d + 1) * discr_log_bound_height_bound_monomial_system F ≤
      Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v))) := fun v => by
    have h1 : Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) - Real.log 2 ≤
        Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) := by
      rw [← Real.log_div (hpos v (a v)).ne' two_ne_zero]
      exact Real.log_le_log (div_pos (hpos v (a v)) two_pos) (by linarith [hΘ v])
    have h2 := ideal_restriction_norm_bound v
    have h3 : Real.log 2 ≤ discr_log_bound_height_bound_monomial_system F := (Real.log_two_lt_d9.le.trans (by norm_num)).trans h_discr_bound
    linarith
  refine ⟨n, w, y, T₁ + 2 * d * discr_log_bound_height_bound_monomial_system F, Y + 2 * d * discr_log_bound_height_bound_monomial_system F, fun f => ⟨quadratic_form_real_part_nonnegativity f, quadratic_form_nonneg f, fun i => ⟨hwz f i, h_log_eq_2 f i⟩⟩,
    h_log_house_bound_5, ?_, ?_, ?_, InfinitePlace.pos_iff.mp (by linarith [hΘ v₀, hpos v₀ (a v₀)]), ?_⟩
  · have : 0 ≤ 2 * (d : ℝ) * discr_log_bound_height_bound_monomial_system F := by positivity
    linarith
  · have : a₁ * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) j_squared_eq_neg_one
    have e : a₁ * J = (C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d) * J := by rw [ha₁]
    rw [hT₁]
    linarith
  · have : (b₁ + 2 * d) * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) j_squared_eq_neg_one
    rw [hY]
    linarith
  · have hs : ∑ v : InfinitePlace F, v.mult * (Y + 2 * d * discr_log_bound_height_bound_monomial_system F + A * (T₁ + 2 * d * discr_log_bound_height_bound_monomial_system F) -
        (4 * d + 4 * A * d + 1) * discr_log_bound_height_bound_monomial_system F) ≤ ∑ v : InfinitePlace F, v.mult *
        (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hX v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_nonzero_conductor] at hs
    have : e₁ * discr_log_bound_height_bound_monomial_system F ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : e₁ * discr_log_bound_height_bound_monomial_system F = d * (4 * d + 4 * A * d + 1) * discr_log_bound_height_bound_monomial_system F := by rw [he₁]
    linarith

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
