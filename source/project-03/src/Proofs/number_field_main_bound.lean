module
public import Proofs.witt_vector_teichmuller_transfer
public import Proofs.infinite_place_multiplicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open NumberField Module diophantine_approximation_height_bounds Height bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)
open bounded_height_framework.V.number_field_p_adic_transfer.place_valuation_height_bounds bounded_height_framework.V.number_field_p_adic_transfer.algebraic_integer_height_norm_bounds bounded_height_framework.V.number_field_p_adic_transfer.valuation_height_log_inequalities
  bounded_height_framework.V.number_field_p_adic_transfer.infinite_place_multiplicity_element_existence

private theorem parameter_bound_by_N {d k p c A param_bound_thm H N h_card_bound_20 h_bound_58 h_param_5 param_bound_2 cg h_homogeneous_dynamics integer_matrix_to_complex cF : ℝ}
    (moller_character_formula : 0 ≤ d) (transition_matrix_existence : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (h_poly_coeff_nonneg : 0 ≤ A) (one_le_h : 1 ≤ H)
    (d_le_h : d ≤ H) (scaled_k_pow8_eq : k ≤ H) (p_le_h : p ≤ H) (h_card_mul_le : c ≤ H) (h_subgroup_le : A ≤ H) (h_abs_bound : |param_bound_thm| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (eq_4_x : h_card_bound_20 = d * c + d * k * c + 2 * d)
    (h_decomp_eq_2 : h_bound_58 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (h_sum_eq_8 : h_param_5 = d * p * c + p + h_bound_58 + A * h_card_bound_20 + d * c) (hcU : param_bound_2 = h_param_5 + 2 * d)
    (hcg : cg = d * h_param_5 + |param_bound_thm|) (h_mul_nonneg_3 : h_homogeneous_dynamics = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : integer_matrix_to_complex = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    h_card_bound_20 ≤ N ∧ h_bound_58 ≤ N ∧ param_bound_2 ≤ N ∧ cg ≤ N ∧ h_homogeneous_dynamics ≤ N ∧ integer_matrix_to_complex ≤ N ∧ cF ≤ N := by
  have H0 : 0 ≤ H := by linarith
  have hdc := mul_le_mul d_le_h h_card_mul_le hc0 H0
  have hdk := mul_le_mul d_le_h scaled_k_pow8_eq transition_matrix_existence H0
  have mul_le_mul_result_2 := mul_le_mul hdk h_card_mul_le hc0 (mul_nonneg H0 H0)
  have factorial_smul_divided_power := mul_le_mul d_le_h p_le_h hp0 H0
  have h_mul_le_mul_2 := mul_le_mul factorial_smul_divided_power h_card_mul_le hc0 (mul_nonneg H0 H0)
  have normalized_cross_term := mul_le_mul h_subgroup_le d_le_h moller_character_formula H0
  have lt_max_right := mul_le_mul h_subgroup_le p_le_h hp0 H0
  have iterated_deriv_eq := mul_le_mul d_le_h d_le_h moller_character_formula H0
  have mul_nonneg_result_2 := mul_nonneg moller_character_formula hc0
  have h_nonneg_product_8 := mul_nonneg (mul_nonneg moller_character_formula transition_matrix_existence) hc0
  have moller_char_nonneg := mul_nonneg (mul_nonneg moller_character_formula hp0) hc0
  have mul_nonneg_result := mul_nonneg h_poly_coeff_nonneg moller_character_formula
  have bound_le_poly_h : h_card_bound_20 ≤ H * H + H * H * H + 2 * H := by rw [eq_4_x]; linarith
  have nonneg_3 : 0 ≤ h_card_bound_20 := by rw [eq_4_x]; linarith
  have nonneg_4 : 0 ≤ h_bound_58 := by rw [h_decomp_eq_2]; linarith
  have h_mul_le_8 := mul_le_mul h_subgroup_le bound_le_poly_h nonneg_3 H0
  have h_cubic_bound_4 : h_param_5 ≤ H * H * H + H + (8 * H + 6 * (H * H)) + H * (H * H + H * H * H + 2 * H) +
      H * H := by rw [h_sum_eq_8, h_decomp_eq_2] at *; linarith
  have h_nonneg_22 : 0 ≤ h_param_5 := by rw [h_sum_eq_8]; nlinarith
  have h_mul_le_mul_18 := mul_le_mul d_le_h h_cubic_bound_4 h_nonneg_22 H0
  have hF : 3 + 2 * A + A * p ≤ 3 + 2 * H + H * H := by linarith
  have hdd' : d ^ 2 ≤ H * H := by rw [sq]; exact iterated_deriv_eq
  have h_g_bound_2 := mul_le_mul hdd' hF (by positivity) (mul_nonneg H0 H0)
  have h1 : 1 ≤ H ^ 5 := one_le_pow₀ one_le_h
  have h2 : H ≤ H ^ 5 := by simpa using pow_le_pow_right₀ one_le_h (show 1 ≤ 5 by norm_num)
  have h3 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ one_le_h (by norm_num)
  have h4 : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ one_le_h (by norm_num)
  have h5 : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ one_le_h (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcU]; linarith
  · rw [hcg]; linarith
  · rw [h_mul_nonneg_3, hcg, sq]; linarith
  · rw [hcM, sq]; linarith
  · rw [hcF]; linarith

set_option maxHeartbeats 400000 in
theorem number_field_main_result (hH : height_function_axioms_number_field_p_adic_transfer_2) (hP : approximate_element_in_ideal) (hCD : denominator_clearing_for_generating_tuple)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C param_bound_thm H : ℝ)
    (h_rank_property : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ log_house y ≤ negation_vector m + param_bound_thm * discr_log_bound_height_bound_monomial_system F)
    (one_le_h : 1 ≤ H) (d_le_h : (d : ℝ) ≤ H) (card_zeta_le_h : (card ζ : ℝ) ≤ H) (h_card_phi_le_h : (card φ : ℝ) ≤ H)
    (h_subgroup_le : (A : ℝ) ≤ H) (h_charpoly_eval : C ≤ H) (h_abs_bound : |param_bound_thm| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    discr_log_bound_height_bound_monomial_system F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) → (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ log_house (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ log_house (w f s i) ≤ ν) ∧
      (∀ f, log_house (y f) ≤ ν' ∧ log_house (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      log_house U ≤ N * J ∧ M ≠ 0 ∧ log_house M ≤ N * discr_log_bound_height_bound_monomial_system F ∧ log_house μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + logarithmic_height_sum_diophantine_approximation_framework_2 β a b ≤ negation_vector (Algebra.norm ℤ U) + N * discr_log_bound_height_bound_monomial_system F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨h_card_bound_20, eq_4_x⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨h_bound_58, h_decomp_eq_2⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨h_param_5, h_sum_eq_8⟩ : ∃ x : ℝ, x = d * p * c + p + h_bound_58 + A * h_card_bound_20 + d * c := ⟨_, rfl⟩
  obtain ⟨param_bound_2, hcU⟩ : ∃ x : ℝ, x = h_param_5 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * h_param_5 + |param_bound_thm| := ⟨_, rfl⟩
  obtain ⟨h_homogeneous_dynamics, h_mul_nonneg_3⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨integer_matrix_to_complex, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have h_alg_indep_apply : 0 ≤ H := by linarith
  obtain ⟨param_bound, h_param_bound, h_param_bound_3, h_param_bound_4, h_param_bound_2, hNM, hNF⟩ := parameter_bound_by_N (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) one_le_h d_le_h (hk ▸ card_zeta_le_h) (hp ▸ h_card_phi_le_h) (by rw [hc]; exact max_le h_charpoly_eval h_alg_indep_apply) h_subgroup_le h_abs_bound
    hN eq_4_x h_decomp_eq_2 h_sum_eq_8 hcU hcg h_mul_nonneg_3 hcM hcF
  clear one_le_h card_zeta_le_h h_card_phi_le_h h_subgroup_le h_charpoly_eval h_abs_bound hN h_alg_indep_apply
  intro F _ _ hd J z β a b left_kernel_of_one_minus_eps hz hβ hzb hza
  subst hd
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have finrank_pos_6 : (0 : ℝ) < finrank ℚ F := by linarith
  have l_ne_one : 1 ≤ discr_log_bound_height_bound_monomial_system F := (hH F).1
  have hJ1 : 1 ≤ J := l_ne_one.trans left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have h_divisibility_3 : C ≤ c := by rw [hc]; exact le_max_left _ _
  have transition_matrix_existence : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have h_delta_nonneg_2 : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have delta_bound_degree : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) j_squared_eq_neg_one
  have h_equivariant_perm : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have log_nonneg_4 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have h_log_card_bound_2 : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have log_height_nonneg_2 : 0 ≤ Y := by rw [hY]; positivity
  have h_approx_bound_11 : ∀ x : F, ht x ≤ c * J → ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(val_at_infinite_place_exp_bound v x).trans (Real.exp_le_exp.mpr h1),
        (val_inverse_at_infinite_place_exp_bound v x).trans (Real.exp_le_exp.mpr h1)⟩
  have h_beta_bound_2 : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right h_divisibility_3 j_squared_eq_neg_one)
  have coeff_complex_height_bound : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right h_divisibility_3 j_squared_eq_neg_one)
  have h_beta_bound : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (h_approx_bound_11 _ (h_beta_bound_2 f) v).1
  have h_inv_beta_bound : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (h_approx_bound_11 _ (h_beta_bound_2 f) v).2
  have h_val_bound_5 : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (h_approx_bound_11 _ (coeff_complex_height_bound f i) v).1
  have ht_sum_bound : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => coeff_complex_height_bound f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, h_e_exists_2, h_e_eq_zero, h_cd_result, hy_applied⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast h_e_eq_zero.ne'
  have ht_inv_eq_ht : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have log_e_eq_bx : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine h_cd_result.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [ht_inv_eq_ht]; exact h_beta_bound_2 f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have log_e_nonneg : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast h_e_eq_zero)
  choose I hI0 h_ideal_prop_2 hIm using fun f => exists_small_ideal_with_multiplication hH hCD (z f)
  have abs_norm_ge_one : ∀ f, (1 : ℝ) ≤ Ideal.absNorm (I f) := fun f => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f)
  have h_abs_norm_log_bound : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := h_ideal_prop_2 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (ht_sum_bound f) (by positivity)
        _ = _ := by ring
  have h_subset_2 : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ finrank_pos_6, hT]; linarith [h_abs_norm_log_bound f]
  choose n' h_bounded_element h_infinite_place_5 h_infinite_place_4 using fun f => exists_element_bounded_at_infinite_places_infinite_place_multiplicity_element_existence_2 hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [sum_infinite_places_mult_eq_finrank]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (h_bounded_element f)
  choose n hnI quadratic_form_real_part_nonnegativity hnb using fun f => exists_element_bounded_at_infinite_places_infinite_place_multiplicity_element_existence_2 hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := h_abs_norm_log_bound f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [sum_infinite_places_mult_eq_finrank, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt h_degree_bound_4 hmt h_mt_property using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => exists_element_bounded_at_infinite_places_infinite_place_multiplicity_element_existence_2 hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have h_exp_bound_3 : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have h_place_bound_3 : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have h_place_bound_5 : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have h_exp_le_val : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have y_exp_bound : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have h_valuation_bound_4 : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have place_value_bound : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (h_infinite_place_4 f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [h_subset_2 f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have all_places_positive : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact sum_y_n_pow_div_beta_nonzero_lower_bound A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (h_exp_le_val v) (h_exp_bound_3 v) (fun f hf => h_valuation_bound_4 v f hf) (h_place_bound_3 v) (fun f => h_beta_bound v f)
      (fun f => h_inv_beta_bound v f) hY
  have h_cast_nonneg_5 : Θ ≠ 0 := fun h => by
    have h1 := (all_places_positive v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have h_place : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (y_exp_bound v f) (pow_le_pow_left₀ (apply_nonneg _ _) (h_place_bound_3 v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (h_inv_beta_bound v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have h_infinite_place_2 : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (all_places_positive v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact h_beta_bound v (a v)
    rw [← Real.exp_log (all_places_positive v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_coeff_eq_10 : ∀ f, (h_e_exists_2 f : F) = E * (β f)⁻¹ := fun f => (hy_applied f).1
  obtain ⟨L₀, l_nonneg⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * h_e_exists_2 f := ⟨_, rfl⟩
  have h_l0_eq : (L₀ : F) = E * Θ := by
    rw [l_nonneg, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * h_coeff_eq_10 f
  obtain ⟨liftability_property_galois_lattice_torsion, spectral_diophantine_witness⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * h_e_exists_2 f := ⟨_, rfl⟩
  have morphism_field_expr : ∀ f, (liftability_property_galois_lattice_torsion f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [spectral_diophantine_witness]; push_cast
    linear_combination (n' f : F) ^ A * h_coeff_eq_10 f
  have l0_ne_zero : (L₀ : F) ≠ 0 := by rw [h_l0_eq]; exact mul_ne_zero hEF h_cast_nonneg_5
  have l0_ne_zero_2 : L₀ ≠ 0 := fun h => l0_ne_zero (by rw [h]; simp)
  obtain ⟨psi_alpha, h_psi_alpha, h_span_product, h_factor_2⟩ := ideal_factorization_with_span_product L₀ liftability_property_galois_lattice_torsion l0_ne_zero_2
  have h_abs_norm_ge_one_2 : (1 : ℝ) ≤ Ideal.absNorm psi_alpha := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact h_psi_alpha)
  obtain ⟨trans_basis_subset, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm psi_alpha) / finrank ℚ F := ⟨_, rfl⟩
  have h_log_abs_norm_3 : (finrank ℚ F : ℝ) * trans_basis_subset = Real.log (Ideal.absNorm psi_alpha) := by rw [htU]; field_simp
  have h_log_nonneg : 0 ≤ trans_basis_subset := by rw [htU]; exact div_nonneg (Real.log_nonneg h_abs_norm_ge_one_2) finrank_pos_6.le
  obtain ⟨U, h_9, h_bound_42, b_in_k0⟩ := exists_element_bounded_at_infinite_places_infinite_place_multiplicity_element_existence_2 hP psi_alpha h_psi_alpha (fun _ => trans_basis_subset)
    (le_of_eq (by rw [sum_infinite_places_mult_eq_finrank, h_log_abs_norm_3]))
  obtain ⟨M, g, μ, omega1_relation, hMN, hrel⟩ := h_factor_2 U h_9 h_bound_42
  have place_exp_bound_2 : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (trans_basis_subset + δ) := fun v => by
    have h := (b_in_k0 v).2; rw [← hδ] at h; exact h
  have exp_bound_at_place_2 : ∀ v : InfinitePlace F, Real.exp (trans_basis_subset - δ) ≤ v (U : F) := fun v => by
    have h := (b_in_k0 v).1; rw [← hδ] at h; exact h
  have u_ne_zero_2 : (U : F) ≠ 0 := by exact_mod_cast h_bound_42
  have u_pos_at_places : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr u_ne_zero_2
  have log_norm_sum := log_norm_as_sum_of_places hH h_bound_42
  have h_log_norm_le : Real.log (Ideal.absNorm psi_alpha) - finrank ℚ F * δ ≤ negation_vector (Algebra.norm ℤ U) := by
    rw [log_norm_sum]
    calc Real.log (Ideal.absNorm psi_alpha) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (trans_basis_subset - δ) := by
          rw [sum_infinite_places_mult_eq_finrank, mul_sub, h_log_abs_norm_3]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (u_pos_at_places v)).mpr (exp_bound_at_place_2 v)) (Nat.cast_nonneg _)
  have h_neg_vec_bound : negation_vector (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm psi_alpha) + finrank ℚ F * δ := by
    rw [log_norm_sum]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (trans_basis_subset + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (u_pos_at_places v)).mpr (place_exp_bound_2 v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [sum_infinite_places_mult_eq_finrank, mul_add, h_log_abs_norm_3]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast omega1_relation
  have h_neg_vec_log : ∀ q : ℕ, 0 < q → negation_vector (q : ℤ) = Real.log q := fun q hq => by
    unfold negation_vector
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have h_log_nonneg_3 : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm psi_alpha) = negation_vector (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← log_ideal_norm_equals_log_algebraic_norm h_bound_42]
      congr 1; exact_mod_cast hMN
    linarith
  have h_log_house_eq_2 : log_house (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, height_int_eq_abs hH, h_neg_vec_log M omega1_relation]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have abs_norm_ne_zero_3 : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact l0_ne_zero_2
  have h_m_ne_zero : m' ≠ 0 := by rw [hm']; exact_mod_cast abs_norm_ne_zero_3
  choose g' h_choice h_g_exists_3 using fun f => h_rank_property F rfl (g f) m' h_m_ne_zero
  choose ceil_t_pow degree_le_2 using h_choice
  obtain ⟨supported_by_K_only, supported_by_k⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + supported_by_K_only * ∑ f, ceil_t_pow f * liftability_property_galois_lattice_torsion f := ⟨_, rfl⟩
  have h_alg_extension_eq : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * liftability_property_galois_lattice_torsion f + μ' * L₀) := by
    have hsum : ∑ f, g f * liftability_property_galois_lattice_torsion f = ∑ f, g' f * liftability_property_galois_lattice_torsion f + (m' : 𝓞 F) * ∑ f, ceil_t_pow f * liftability_property_galois_lattice_torsion f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination liftability_property_galois_lattice_torsion f * degree_le_2 f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, ceil_t_pow f * liftability_property_galois_lattice_torsion f) * supported_by_k
  have h_sum_eval_zero_2 : (M : F) * L₀ = U * (∑ f, (g' f : F) * liftability_property_galois_lattice_torsion f + μ' * L₀) := by exact_mod_cast h_alg_extension_eq
  have h_log_le_pj : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have h_nonneg_8 : 0 ≤ T + δ := by linarith
  have h_sum_nonneg_4 : 0 ≤ Y + δ := by linarith
  have a_delta_bound : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left delta_bound_degree h_poly_coeff_nonneg
  have h_bound_t : T + δ ≤ h_card_bound_20 * J := by rw [eq_4_x, hT, hB]; linarith [delta_bound_degree]
  have h_y_bound : Y + δ ≤ h_bound_58 * J := by rw [h_decomp_eq_2, hY, hB]; linarith [delta_bound_degree, a_delta_bound, h_log_card_bound_2]
  obtain ⟨existence_algebraic_additive_map, h_lam_nonneg⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have alg_add_map_bound : existence_algebraic_additive_map ≤ h_param_5 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (h_card_bound_20 * J) := mul_le_mul_of_nonneg_left h_bound_t h_poly_coeff_nonneg
    rw [h_lam_nonneg, h_sum_eq_8]; linarith [log_e_eq_bx, h_log_le_pj, h_y_bound, h1, hB]
  have h_nonneg_existence : 0 ≤ existence_algebraic_additive_map := by
    have := mul_nonneg h_poly_coeff_nonneg h_nonneg_8; rw [h_lam_nonneg]; linarith [Real.log_nonneg hp1]
  have h_eval_eq_13 : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := place_bounded_by_exp_height hH v ((E : ℤ) : 𝓞 F)
    rw [height_int_eq_abs hH, h_neg_vec_log E h_e_eq_zero] at h
    simpa using h
  have h_log_house_bound_17 : log_house L₀ ≤ existence_algebraic_additive_map := height_upper_bound_algebraic_integer_height_norm_bounds hH L₀ h_nonneg_existence fun v => by
    rw [h_l0_eq, map_mul, h_lam_nonneg, Real.exp_add]
    exact mul_le_mul (h_eval_eq_13 v) (h_place v) (apply_nonneg _ _) (Real.exp_pos _).le
  have abs_norm_log_bound : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * existence_algebraic_additive_map := by
    rw [log_ideal_norm_equals_log_algebraic_norm l0_ne_zero_2]
    exact (norm_bounded_by_height_number_field_approximation_and_witt_vectors hH L₀).trans (mul_le_mul_of_nonneg_left h_log_house_bound_17 finrank_pos_6.le)
  have h_le_additive_map : trans_basis_subset ≤ existence_algebraic_additive_map := by
    have h1 : Ideal.absNorm psi_alpha ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero abs_norm_ne_zero_3)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ liftability_property_galois_lattice_torsion)),
          by rw [← h_span_product, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm psi_alpha) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ finrank_pos_6]; linarith
  have log_house_bound_17 : log_house U ≤ param_bound_2 * J := by
    have h := height_upper_bound_algebraic_integer_height_norm_bounds hH U (by linarith : 0 ≤ existence_algebraic_additive_map + δ) fun v =>
      (place_exp_bound_2 v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [alg_add_map_bound, delta_bound_degree]
  have h_negation_vector_eq : negation_vector m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact h_neg_vec_log _ (Nat.pos_of_ne_zero abs_norm_ne_zero_3)
  have h_log_bound_35 : ∀ f, log_house (g' f) ≤ cg * J := fun f => by
    have h1 := h_g_exists_3 f
    have h2 : param_bound_thm * discr_log_bound_height_bound_monomial_system F ≤ |param_bound_thm| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self param_bound_thm) (by linarith)).trans
      (mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * existence_algebraic_additive_map ≤ finrank ℚ F * (h_param_5 * J) :=
      mul_le_mul_of_nonneg_left alg_add_map_bound finrank_pos_6.le
    rw [h_negation_vector_eq] at h1; rw [hcg]; linarith [abs_norm_log_bound]
  have h_cg_j_nonneg : 0 ≤ cg * J := (height_nonneg_algebraic_integer_height_norm_bounds_2 hH (g' (a v₀))).trans (h_log_bound_35 (a v₀))
  have h_ratio_in_oval : ∀ (v : InfinitePlace F) f, v ((liftability_property_galois_lattice_torsion f : F) / L₀) ≤ 1 := fun v f => by
    have h_beta_first := (hβ f).1
    rw [morphism_field_expr, h_l0_eq]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (place_value_bound v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact h_inv_beta_bound v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (h_infinite_place_2 v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have linear_le_tower : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg h_poly_coeff_nonneg hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have h_mu_expr : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀) = (∑ f, (g' f : F) * liftability_property_galois_lattice_torsion f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -h_sum_eval_zero_2
  have norm_bound_3 : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := place_bounded_by_exp_height hH v (M : 𝓞 F)
    rw [h_log_house_eq_2] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr h_log_nonneg_3)
  have h_coefficient_eq : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      h_homogeneous_dynamics * J := by
    rw [h_mul_nonneg_3]; ring
  have h_place_bound_6 : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (h_homogeneous_dynamics * J) := fun v => by
    rw [h_mu_expr]
    have hsub : v ((M : F) / U - ∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) ≤
        v ((M : F) / U) + v (∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) := by
      calc v ((M : F) / U - ∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) =
            v.1 ((M : F) / U + -∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) := by
            rw [InfinitePlace.coe_apply, sub_eq_add_neg]
        _ ≤ v.1 ((M : F) / U) + v.1 (-∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) := v.1.add_le _ _
        _ = _ := by rw [AbsoluteValue.map_neg]; rfl
    have hMU : v ((M : F) / U) ≤ Real.exp (finrank ℚ F * δ + δ) := by
      rw [map_div₀, div_eq_mul_inv, Real.exp_add]
      have h1 : (v (U : F))⁻¹ ≤ Real.exp δ := by
        calc (v (U : F))⁻¹ ≤ (Real.exp (trans_basis_subset - δ))⁻¹ := inv_anti₀ (Real.exp_pos _) (exp_bound_at_place_2 v)
          _ = Real.exp (δ - trans_basis_subset) := by rw [← Real.exp_neg]; congr 1; ring
          _ ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (norm_bound_3 v) h1 (inv_nonneg.mpr (apply_nonneg _ _)) (Real.exp_pos _).le
    have hS : v (∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) ≤ p * Real.exp (cg * J) := by
      calc v (∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) ≤ ∑ f, v ((g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) :=
            v.1.sum_le _ _
        _ ≤ ∑ _f : φ, Real.exp (cg * J) := Finset.sum_le_sum fun f _ => by
            rw [map_mul]
            calc v (g' f : F) * v ((liftability_property_galois_lattice_torsion f : F) / L₀) ≤ Real.exp (cg * J) * 1 :=
                  mul_le_mul ((place_bounded_by_exp_height hH v (g' f)).trans (Real.exp_le_exp.mpr (h_log_bound_35 f)))
                    (h_ratio_in_oval v f) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = _ := mul_one _
        _ = p * Real.exp (cg * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
    have zero_character_bounded_denominator : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have ha : (finrank ℚ F : ℝ) * δ + δ ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by
      have := mul_le_mul_of_nonneg_left delta_bound_degree finrank_pos_6.le; linarith
    have e1 : Real.exp (finrank ℚ F * δ + δ) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (cg * J) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left e2 hp0.le
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    calc _ ≤ v ((M : F) / U) + v (∑ f, (g' f : F) * ((liftability_property_galois_lattice_torsion f : F) / L₀)) := hsub
      _ ≤ Real.exp (finrank ℚ F * δ + δ) + p * Real.exp (cg * J) := add_le_add hMU hS
      _ ≤ (1 + p) * Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) := by
          linarith
      _ ≤ Real.exp ((1 + p) * J) *
            Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (h_homogeneous_dynamics * J) := by rw [← Real.exp_add, ← h_coefficient_eq]; congr 1; ring
  have nonneg_product_5 : 0 ≤ h_homogeneous_dynamics * J := by
    rw [← h_coefficient_eq]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) j_squared_eq_neg_one
    linarith
  have h_log_norm_bound_2 : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have h_f_nonzero : (n' f : F) ≠ 0 := by exact_mod_cast h_infinite_place_5 f
    have h_family_bound_2 : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact h_infinite_place_5 f
    have mem_adjoin_inverse_eval : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      h_family_bound_2 (by rw [← hmN f, h, zero_mul])
    have h_jacobian_bound : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        negation_vector (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast mem_adjoin_inverse_eval) (by exact_mod_cast h_jacobian_bound),
        ← log_ideal_norm_equals_log_algebraic_norm (h_infinite_place_5 f)]
      congr 1; exact_mod_cast hmN f
    have h2 : negation_vector (Algebra.norm ℤ (n' f)) ≤ Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [log_norm_as_sum_of_places hH (h_infinite_place_5 f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr h_f_nonzero)).mpr
                (by have h := (h_infinite_place_4 f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [sum_infinite_places_mult_eq_finrank, mul_add]; congr 1; field_simp
    linarith
  have hfin := height_inequality_with_log_terms A z β a b hzb (fun f => (hβ f).1) Θ E h_cast_nonneg_5 hEF n' h_infinite_place_5 m hm0 hm
    L₀ liftability_property_galois_lattice_torsion h_l0_eq morphism_field_expr psi_alpha h_span_product
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← sum_infinite_places_mult_eq_finrank]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (all_places_positive v).2 (Nat.cast_nonneg _)
  have h_log_sum_bound_4 : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ h_poly_coeff_nonneg
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => h_log_norm_bound_2 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have v_le_bound_expr : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * discr_log_bound_height_bound_monomial_system F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        finrank_pos_6.le
    have h2 : cF * discr_log_bound_height_bound_monomial_system F ≤ N * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, h_bound_t.trans (mul_le_mul_of_nonneg_right param_bound j_squared_eq_neg_one),
    h_y_bound.trans (mul_le_mul_of_nonneg_right h_param_bound j_squared_eq_neg_one), h_bound_42,
    log_house_bound_17.trans (mul_le_mul_of_nonneg_right h_param_bound_3 j_squared_eq_neg_one),
    ?_, ?_, (height_upper_bound_algebraic_integer_height_norm_bounds hH μ' nonneg_product_5 h_place_bound_6).trans (mul_le_mul_of_nonneg_right h_param_bound_2 j_squared_eq_neg_one),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨h_infinite_place_5 f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact height_upper_bound_algebraic_integer_height_norm_bounds hH _ h_nonneg_8 fun v =>
          (place_value_bound v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact height_upper_bound_algebraic_integer_height_norm_bounds hH _ h_nonneg_8 fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (place_value_bound v f) (h_val_bound_5 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨quadratic_form_real_part_nonnegativity f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact height_upper_bound_algebraic_integer_height_norm_bounds hH _ h_nonneg_8 fun v => h_place_bound_3 v f
      · exact height_upper_bound_algebraic_integer_height_norm_bounds hH _ h_nonneg_8 fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (h_place_bound_3 v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (h_place_bound_5 v f hav) (h_val_bound_5 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨height_upper_bound_algebraic_integer_height_norm_bounds hH _ h_sum_nonneg_4 fun v => y_exp_bound v f,
      (h_log_bound_35 f).trans (mul_le_mul_of_nonneg_right h_param_bound_4 j_squared_eq_neg_one)⟩
  · intro h
    have h' : ((M : 𝓞 F) : F) = 0 := by rw [h]; simp
    have : (M : F) = 0 := by simpa using h'
    exact absurd this (by exact_mod_cast omega1_relation.ne')
  · rw [h_log_house_eq_2]
    calc Real.log M ≤ finrank ℚ F * δ := h_log_nonneg_3
      _ = integer_matrix_to_complex * discr_log_bound_height_bound_monomial_system F := by rw [hcM, hδ]; ring
      _ ≤ N * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact h_cast_nonneg_5
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := h_sum_eval_zero_2
    rw [h_l0_eq] at h
    simp only [morphism_field_expr] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, h_log_sum_bound_4, h_log_norm_le, v_le_bound_expr]


end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
