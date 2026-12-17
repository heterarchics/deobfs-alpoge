module
public import Proofs.gaussian_theta_degree_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module height_bound_roth_theorem table_data

private def max_of_F_and_M (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

private lemma max_of_F_ge_M (F : ℕ → ℕ) (M : ℕ) : M ≤ max_of_F_and_M F M := le_max_left _ _

private lemma max_of_F_ge_F_M (F : ℕ → ℕ) (M : ℕ) : F M ≤ max_of_F_and_M F M := le_max_right _ _

private def complex_height_computation_bound (h_finite_cover F₁ F₂ F₃ c₀ F₄ bound_fn_2 iterated_max_bound_fn : ℕ → ℕ) (w_binary_func iterated_max_fn : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := max_of_F_and_M F₁ (max_of_F_and_M h_finite_cover N)
  let M₃ := max_of_F_and_M F₃ (max_of_F_and_M F₂ M₁)
  let M₄ := max_of_F_and_M F₄ M₃
  let M₅ := max M₄ (w_binary_func M₄ (c₀ M₃))
  2 * F₂ M₁ + w_binary_func M₄ (c₀ M₃) + bound_fn_2 M₅ + (2 * iterated_max_bound_fn M₅ * (a + a' + 1) + 1) +
    iterated_max_fn M₅ (c₀ M₃) * (a + a' + 1)

private lemma computable_composition_of_functions {h_finite_cover F₁ F₂ F₃ c₀ F₄ bound_fn_2 iterated_max_bound_fn : ℕ → ℕ}
    {w_binary_func iterated_max_fn : ℕ → ℕ → ℕ} (h_computable_5 : Computable h_finite_cover) (h_comp_f1 : Computable F₁) (h_compact_f2 : Computable F₂)
    (h_computable_13 : Computable F₃) (term_bsvlhr : Computable c₀) (h_computable_f4 : Computable F₄) (h_computable_9 : Computable bound_fn_2)
    (h_computable_18 : Computable iterated_max_bound_fn) (computable_binary : Computable₂ w_binary_func) (h_computable_8 : Computable₂ iterated_max_fn) :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ =>
      complex_height_computation_bound h_finite_cover F₁ F₂ F₃ c₀ F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn x.1 x.2.2.1 x.2.2.2) := by
  have computable_add_bounded_height_framework : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x + h x := fun hf hh => Primrec.nat_add.to_comp.comp hf hh
  have computable_mul_bounded_height_framework : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x * h x := fun hf hh => Primrec.nat_mul.to_comp.comp hf hh
  have h_computable_3 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => max (f x) (h x) := fun hf hh => Primrec.nat_max.to_comp.comp hf hh
  have cS : ∀ {F : ℕ → ℕ} {f : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable F → Computable f →
      Computable fun x => max_of_F_and_M F (f x) := fun hF hf => h_computable_3 hf (hF.comp hf)
  have computable_const_bound_expression_positivity : ∀ k : ℕ, Computable fun _ : ℕ × ℕ × ℕ × ℕ => k := fun k => Computable.const k
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hA : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 + x.2.2.2 + 1 :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_const_bound_expression_positivity 1)
  have hM₁ := cS h_comp_f1 (cS h_computable_5 hN)
  have h_m3_exists := cS h_computable_13 (cS h_compact_f2 hM₁)
  have hc := term_bsvlhr.comp h_m3_exists
  have m4_exists := cS h_computable_f4 h_m3_exists
  have h₅ := computable_binary.comp m4_exists hc
  have h_apply_8 := h_computable_3 m4_exists h₅
  exact computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (h_compact_f2.comp hM₁)) h₅) (h_computable_9.comp h_apply_8))
    (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (h_computable_18.comp h_apply_8)) hA) (computable_const_bound_expression_positivity 1))) (computable_mul_bounded_height_framework (h_computable_8.comp h_apply_8 hc) hA)

private lemma bounded_by_monotone {𝒞 : Cone} {N M : ℕ} (h : 𝒞.bounded_size_condition N) (hNM : N ≤ M) :
    𝒞.bounded_size_condition M := by
  obtain ⟨coeff_invert_map, q, h_deformation, hcard, hG, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, heq⟩ := h
  have morphism_evaluation_at_points : (N : ℤ) ≤ M := by exact_mod_cast hNM
  refine ⟨coeff_invert_map, q, h_deformation, hcard.trans hNM,
    fun G hG' => ⟨(hG G hG').1.trans hNM, fun a => ((hG G hG').2 a).trans morphism_evaluation_at_points⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hNM,
      fun k => ⟨((hq y).2.2.2 k).1.trans hNM, fun a => (((hq y).2.2.2 k).2 a).trans morphism_evaluation_at_points⟩⟩,
    hθ.trans hNM, hη.trans hNM, hΦ.trans hNM, hA.trans hNM, fun y => (hwt y).trans hNM,
    hk.trans hNM, fun f => ⟨(hW f).1.trans hNM, fun a => ((hW f).2 a).trans morphism_evaluation_at_points⟩,
    fun α => ⟨(hΔ α).1.trans hNM, fun a => ((hΔ α).2 a).trans morphism_evaluation_at_points⟩,
    fun α i => ⟨(heq α i).1.trans hNM, fun a => ((heq α i).2 a).trans morphism_evaluation_at_points⟩⟩

private lemma cone_k_one_le_property_index {𝒞 : Cone} {N : ℕ} (h : 𝒞.bounded_size_condition N) : 𝒞.k₁ ≤ N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h
  exact hk

private lemma monotone_in_C {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : table_data 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.height_bound_condition_cone_data_arithmetic_conditions C t y) :
    D.height_bound_condition_cone_data_arithmetic_conditions C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_b3_prop, b₆, h_b6⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_b6 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, cubic_diophantine_bound_for_helper_fn⟩ := h_b3_prop φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (cubic_diophantine_bound_for_helper_fn v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, cubic_diophantine_bound_for_helper_fn⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (cubic_diophantine_bound_for_helper_fn f).trans h₁⟩

private lemma ineq_scale_up_coefficient {x j : ℝ} {c c' : ℕ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj)

private lemma eq_log_for_pos_int_gaussian_theta_transformations {n : ℤ} (hn : 0 < n) : bounded_height_framework.negation_vector n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bounded_height_framework.negation_vector
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma log_bound_gaussian_theta_transformations {x n : ℤ} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hx : |(x : ℝ)| ≤ n * Real.exp c) : bounded_height_framework.negation_vector x ≤ Real.log n + c := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he₁ : 1 ≤ Real.exp c := Real.one_le_exp hc
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_exp c, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx

private lemma positive_gaussian_theta_transformations {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < smooth_part_product S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma zero_index_gives_num {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ} (h : bezout_conditions d₀ d' X S ζ) : ζ (inject_fin_six 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def case_split_gaussian_theta_transformations {𝒞 : Cone} {d₀ d' : ℕ} (w_theta_transform h_theta_bound_8 height_bound_fn : height_bound_roth_theorem 𝒞 d₀ d' → ℤ)
    (h_height_fn_2 : Fin 6 → ℤ) : height_bound_roth_theorem 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => w_theta_transform (Sum.inl (true, l))
  | Sum.inl (false, l) => h_theta_bound_8 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => height_bound_fn (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => h_height_fn_2 i

theorem conjecture_d_holds : conjecture_d_gaussian_theta_transformations := by
  rintro ⟨h_finite_cover, h_computable_5, h_intro_10⟩ ⟨F₁, h_comp_f1, h_bound_101⟩ ⟨F₂, h_compact_f2, h_transpose_eq⟩ ⟨F₃, h_computable_13, h_weighted_homog_sum⟩ ⟨h_pattern, F₄, term_bsvlhr, h_computable_f4, h_bound_23⟩
    ⟨w_binary_func, computable_binary, wronskian_vanishing_membership⟩ ⟨bound_fn_2, h_computable_9, twisted_period_cond⟩ h_intro_60 ⟨iterated_max_bound_fn, h_computable_18, h_intro_var_57⟩ ⟨iterated_max_fn, h_computable_8, galois_equivariance⟩ w_intro
  refine ⟨fun n => 2 * (n + 1), fun N _ a a' => complex_height_computation_bound h_finite_cover F₁ F₂ F₃ h_pattern F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn
    N a a', (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ)).to_comp,
    computable_composition_of_functions h_computable_5 h_comp_f1 h_compact_f2 h_computable_13 term_bsvlhr h_computable_f4 h_computable_9 h_computable_18 computable_binary h_computable_8, ?_⟩
  intro 𝒞 N g e d n h𝒞 hg h_g_le_n heN term_vaptzo a ha d₀ d' a' a₀ α L L' _ _ _ _ _ hL hL' hd t y hadj hrel
    hΔ ht h_zero_condition
  subst hL hL'
  obtain ⟨M₀, h_continuous_bound⟩ : ∃ M, M = max_of_F_and_M h_finite_cover N := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = max_of_F_and_M F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = max_of_F_and_M F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨M₃, h_m3_exists⟩ : ∃ M, M = max_of_F_and_M F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = h_pattern M₃ := ⟨_, rfl⟩
  obtain ⟨M₄, m4_exists⟩ : ∃ M, M = max_of_F_and_M F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨M₅, h_apply_8⟩ : ∃ M, M = max M₄ (w_binary_func M₄ c₀) := ⟨_, rfl⟩
  have h_c_def_3 : complex_height_computation_bound h_finite_cover F₁ F₂ F₃ h_pattern F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn N a a' =
      2 * F₂ M₁ + w_binary_func M₄ c₀ + bound_fn_2 M₅ + (2 * iterated_max_bound_fn M₅ * (a + a' + 1) + 1) +
        iterated_max_fn M₅ c₀ * (a + a' + 1) := by
    subst h_continuous_bound hM₁ hM₂ h_m3_exists hc₀ m4_exists h_apply_8; rfl
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨C₃, nd_coeff_result⟩ : ∃ C, C = F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨C₄, h_transfer_bound⟩ : ∃ C, C = F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨C₅, obtain_cover⟩ : ∃ C, C = w_binary_func M₄ c₀ := ⟨_, rfl⟩
  obtain ⟨C₆, h_coord_height_3⟩ : ∃ C, C = bound_fn_2 M₅ := ⟨_, rfl⟩
  obtain ⟨C₇, h_constant⟩ : ∃ C, C = iterated_max_bound_fn M₅ := ⟨_, rfl⟩
  obtain ⟨C₈, h_cover_bound⟩ : ∃ C, C = iterated_max_fn M₅ c₀ := ⟨_, rfl⟩
  have n₀ : N ≤ M₀ := h_continuous_bound ▸ max_of_F_ge_M _ _
  have h₀ : h_finite_cover N ≤ M₀ := h_continuous_bound ▸ max_of_F_ge_F_M _ _
  have n₁ : M₀ ≤ M₁ := hM₁ ▸ max_of_F_ge_M _ _
  have k₁ : C₁ ≤ M₁ := hC₁ ▸ hM₁ ▸ max_of_F_ge_F_M _ _
  have n₂ : M₁ ≤ M₂ := hM₂ ▸ max_of_F_ge_M _ _
  have k₂ : C₂ ≤ M₂ := hC₂ ▸ hM₂ ▸ max_of_F_ge_F_M _ _
  have n₃ : M₂ ≤ M₃ := h_m3_exists ▸ max_of_F_ge_M _ _
  have k₃ : C₃ ≤ M₃ := nd_coeff_result ▸ h_m3_exists ▸ max_of_F_ge_F_M _ _
  have n₄ : M₃ ≤ M₄ := m4_exists ▸ max_of_F_ge_M _ _
  have k₄ : C₄ ≤ M₄ := h_transfer_bound ▸ m4_exists ▸ max_of_F_ge_F_M _ _
  have h_iterate_g : M₄ ≤ M₅ := h_apply_8 ▸ le_max_left _ _
  have h5_witness : C₅ ≤ M₅ := obtain_cover ▸ h_apply_8 ▸ le_max_right _ _
  set K : ℕ := max 𝒞.k₁ (h_finite_cover N) with hK
  have h_k_le_m0 : K ≤ M₀ := max_le ((cone_k_one_le_property_index h𝒞).trans n₀) h₀
  have hN : normalized_log_height_gaussian_theta_transformations_2 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at h_zero_condition
  set ε : ℝ := 1 / ((n : ℝ) + 1) with set_eps
  have hε : 0 < ε := by positivity
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hC₀ : (0 : ℝ) ≤ (complex_height_computation_bound h_finite_cover F₁ F₂ F₃ h_pattern F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn N a a' : ℕ) :=
    Nat.cast_nonneg _
  have h_nonneg_product_16 : 0 ≤ ((e : ℝ) + ε) * normalized_log_height_gaussian_theta_transformations_2 t := mul_nonneg (by positivity) left_kernel_of_one_minus_eps
  have h_g_delta_bound : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.cone_combined_map t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at h_zero_condition
    linarith
  have h_delta_lower_bound : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ (K : ℝ) * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
    have h_bound_91 := h_intro_10 𝒞 N h𝒞 L L' t y hrel
    rw [mul_div_assoc, ← hN] at h_bound_91
    have h₁ := mul_le_mul_of_nonneg_left h_bound_91 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * normalized_log_height_gaussian_theta_transformations_2 t + h_finite_cover N) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
    have hch : (h_finite_cover N : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hk left_kernel_of_one_minus_eps]
  have cone_satisfaction_2 : 𝒞.cone_satisfaction d (K : ℝ) a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, h_delta_lower_bound⟩
  have s₀ := bounded_by_monotone h𝒞 n₀
  have s₁ := bounded_by_monotone h𝒞 (n₀.trans n₁)
  have s₂ := bounded_by_monotone h𝒞 (n₀.trans (n₁.trans n₂))
  have s₃ := bounded_by_monotone h𝒞 (n₀.trans (n₁.trans (n₂.trans n₃)))
  have s₄ := bounded_by_monotone h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans n₄))))
  have s₅ := bounded_by_monotone h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans (n₄.trans h_iterate_g)))))
  obtain ⟨D, h_etale_chart, h_param_power_bound, obtain_extra, d_bound, h_cardinality_bound, closure_bound_2, h_last_4⟩ :=
    h_bound_101 𝒞 M₀ g d K a₀ α s₀ (by omega) (by omega) h_k_le_m0 L L' t y cone_satisfaction_2
  rw [← hC₁] at h_param_power_bound obtain_extra d_bound h_cardinality_bound closure_bound_2 h_last_4
  obtain ⟨w_theta_transform, diophantine_homogeneity, h_decomp_result, h_c_result⟩ := h_transpose_eq 𝒞 M₁ g d K C₁ a₀ α s₁ (by omega) (by omega) (by omega) k₁
    L L' t y D cone_satisfaction_2 h_etale_chart h_param_power_bound obtain_extra d_bound h_cardinality_bound closure_bound_2 h_last_4
  rw [← hC₂] at h_decomp_result h_c_result
  have hn : 0 < w_theta_transform (den true) := diophantine_homogeneity.1
  have b₁₂ : (C₁ : ℝ) ≤ M₂ := by exact_mod_cast k₁.trans n₂
  obtain ⟨S, hSp, pure_shimura_hypothesis, h_s_exists_2⟩ := h_weighted_homog_sum 𝒞 M₂ g d K M₂ a₀ α s₂ (by omega) (by omega) (by omega) le_rfl
    L L' t y D (w_theta_transform (den true)) cone_satisfaction_2 h_etale_chart (monotone_in_C b₁₂ h_param_power_bound)
    (ineq_scale_up_coefficient hJ₁ (k₁.trans n₂) obtain_extra) (ineq_scale_up_coefficient hJ₁ (k₁.trans n₂) d_bound)
    (fun v => ineq_scale_up_coefficient hJ₁ (k₁.trans n₂) (h_cardinality_bound v)) (ineq_scale_up_coefficient hJ₁ (k₁.trans n₂) closure_bound_2)
    hn (ineq_scale_up_coefficient hJ₁ k₂ h_decomp_result)
  rw [← nd_coeff_result] at h_s_exists_2
  have b₁₃ : (C₁ : ℝ) ≤ M₃ := by exact_mod_cast k₁.trans (n₂.trans n₃)
  obtain ⟨-, bound_result_2⟩ := h_bound_23 𝒞 M₃ g d K M₃ a₀ α s₃ (by omega) (by omega) (by omega) le_rfl
  obtain ⟨nonvanishing_product_condition_index_type, h_span_eq_germ_submodule, nonvanishing_product_cond, hS₁, hS₂, h_product_condition, h_product_nonvanish, h_extra_result, h_last_component_21⟩ := bound_result_2 L L' t y D (w_theta_transform (den true)) S
    cone_satisfaction_2 h_etale_chart (monotone_in_C b₁₃ h_param_power_bound)
    (fun v => ineq_scale_up_coefficient hJ₁ (k₁.trans (n₂.trans n₃)) (h_cardinality_bound v)) hSp pure_shimura_hypothesis
    (ineq_scale_up_coefficient hJ₁ k₃ h_s_exists_2)
  rw [← hc₀] at nonvanishing_product_cond
  rw [← h_transfer_bound] at hS₁ hS₂ h_product_condition h_product_nonvanish h_extra_result h_last_component_21
  obtain ⟨h_theta_bound_8, term_ligjwb, h_remaining_7, h_obtained_fourth, h_last_component_17⟩ := wronskian_vanishing_membership 𝒞 M₄ g d K M₄ c₀ a₀ α s₄ (by omega) (by omega)
    (by omega) le_rfl L L' t y nonvanishing_product_condition_index_type S hSp cone_satisfaction_2 h_span_eq_germ_submodule nonvanishing_product_cond (ineq_scale_up_coefficient hJ₁ k₄ hS₁)
    (ineq_scale_up_coefficient hJ₁ k₄ hS₂) (fun v => ineq_scale_up_coefficient hJ₁ k₄ (h_product_nonvanish v))
    (ineq_scale_up_coefficient hJ₁ k₄ h_extra_result) (fun f => ineq_scale_up_coefficient hJ₁ k₄ (h_last_component_21 f))
  rw [← obtain_cover] at h_obtained_fourth h_last_component_17
  have hnS : 0 < h_theta_bound_8 (den false) := term_ligjwb.1
  have h_c1_le_m5 : C₁ ≤ M₅ := by omega
  have c2_le_m5 : C₂ ≤ M₅ := by omega
  have h_c4_le_m5 : C₄ ≤ M₅ := by omega
  obtain ⟨height_bound_fn, h_nonvanishing_2, nonvanishing_prod⟩ := twisted_period_cond 𝒞 M₅ g d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) le_rfl
    L L' t y D nonvanishing_product_condition_index_type cone_satisfaction_2 h_etale_chart h_span_eq_germ_submodule (ineq_scale_up_coefficient hJ₁ h_c1_le_m5 obtain_extra) (ineq_scale_up_coefficient hJ₁ h_c4_le_m5 hS₁)
    (ineq_scale_up_coefficient hJ₁ h_c1_le_m5 d_bound) (ineq_scale_up_coefficient hJ₁ h_c4_le_m5 h_product_condition)
  rw [← h_coord_height_3] at nonvanishing_prod
  obtain ⟨h_x_nonneg, h_nonvanishing_result⟩ := h_intro_var_57 𝒞 M₅ g e d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) (by omega)
    le_rfl a a' L L' t y D nonvanishing_product_condition_index_type (w_theta_transform (den true)) (h_theta_bound_8 (den false)) cone_satisfaction_2 h_etale_chart h_span_eq_germ_submodule
    (ineq_scale_up_coefficient hJ₁ h_c1_le_m5 d_bound) (ineq_scale_up_coefficient hJ₁ h_c4_le_m5 hS₂)
    (ineq_scale_up_coefficient hJ₁ h_c1_le_m5 closure_bound_2) (ineq_scale_up_coefficient hJ₁ h_c4_le_m5 h_extra_result)
    (ineq_scale_up_coefficient hJ₁ h_c4_le_m5 h_product_condition) hn hnS (ineq_scale_up_coefficient hJ₁ c2_le_m5 h_decomp_result)
    (ineq_scale_up_coefficient hJ₁ h5_witness h_obtained_fourth)
  rw [← h_constant] at h_nonvanishing_result
  obtain ⟨h_height_fn_2, h_rank_bound_5⟩ := h_intro_60 𝒞 (finrank ℚ L) (finrank ℚ L')
    (ratio_quantity D nonvanishing_product_condition_index_type (w_theta_transform (den true)) (h_theta_bound_8 (den false)) g e a a') S h_x_nonneg hSp
  let ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := case_split_gaussian_theta_transformations w_theta_transform h_theta_bound_8 height_bound_fn h_height_fn_2
  obtain ⟨h_product_bound_7, h_second_component_10⟩ := h_rank_bound_5 ζ fun _ => rfl
  have h_zeta_d_ne_zero : D.divisor_data_condition _ _ true t y ζ := diophantine_homogeneity
  have h_divisor_condition : nonvanishing_product_condition_index_type.divisor_data_condition _ _ false t y ζ := term_ligjwb
  have pair_height_cond : pair_height_conditions _ _ D nonvanishing_product_condition_index_type ζ := h_nonvanishing_2
  have h_bezout_condition : bezout_conditions _ _ (ratio_quantity D nonvanishing_product_condition_index_type (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    h_product_bound_7
  obtain ⟨h_aeval_eq_zero, hunit⟩ := w_intro 𝒞 g e d a a' K a₀ α L L' t y D nonvanishing_product_condition_index_type S ζ cone_satisfaction_2 h_etale_chart h_span_eq_germ_submodule h_zeta_d_ne_zero h_divisor_condition pair_height_cond
    h_bezout_condition
  have hu : ζ (inject_fin_six 2) = (smooth_part_product S (ratio_quantity D nonvanishing_product_condition_index_type (w_theta_transform (den true)) (h_theta_bound_8 (den false))
      g e a a').num : ℤ) := by
    rw [h_product_bound_7.2.2.2.1, zero_index_gives_num h_product_bound_7]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have ha' : 2 * (n + 1) ≤ a := ha
    have h₂ : ((2 * (n + 1) : ℕ) : ℝ) ≤ a := by exact_mod_cast ha'
    push_cast at h₂
    rw [set_eps, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have ha₀ : 0 < a := by
    have ha' : 2 * (n + 1) ≤ a := ha
    omega
  have cl_plus_aj_bound := galois_equivariance 𝒞 M₅ g e d K M₅ c₀ a₀ α s₅ (by omega) (by omega) (by omega) (by omega) le_rfl
    a a' ha₀ L L' t y D nonvanishing_product_condition_index_type (w_theta_transform (den true)) (h_theta_bound_8 (den false)) S cone_satisfaction_2 h_etale_chart
    (monotone_in_C (by exact_mod_cast h_c1_le_m5) h_param_power_bound) hSp pure_shimura_hypothesis hn h_span_eq_germ_submodule nonvanishing_product_cond hnS h_remaining_7
  rw [← h_cover_bound] at cl_plus_aj_bound
  have h_valuation_nonneg : bounded_height_framework.negation_vector (w_theta_transform (den true)) = Real.log (w_theta_transform (den true)) := eq_log_for_pos_int_gaussian_theta_transformations hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have h_proportionality : ((complex_height_computation_bound h_finite_cover F₁ F₂ F₃ h_pattern F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn N a a' : ℕ) : ℝ) =
      2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) + C₈ * ((a : ℝ) + a' + 1) := by
    rw [h_c_def_3, ← hC₂, ← obtain_cover, ← h_coord_height_3, ← h_constant, ← h_cover_bound]
    push_cast
    ring
  have c₂ : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  have h_witness_28 : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have c₆ : (0 : ℝ) ≤ C₆ := Nat.cast_nonneg _
  have c7_nonneg : (0 : ℝ) ≤ C₇ := Nat.cast_nonneg _
  have h_c_2 : (0 : ℝ) ≤ C₈ := Nat.cast_nonneg _
  have nonneg_product_6 : (0 : ℝ) ≤ C₇ * ((a : ℝ) + a' + 1) := mul_nonneg c7_nonneg hsum
  have h_nonneg_sum : (0 : ℝ) ≤ C₈ * ((a : ℝ) + a' + 1) := mul_nonneg h_c_2 hsum
  refine ⟨ζ, h_aeval_eq_zero, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast positive_gaussian_theta_transformations hSp _
  · intro l
    change bounded_height_framework.negation_vector (ζ l) ≤ ((complex_height_computation_bound h_finite_cover F₁ F₂ F₃ h_pattern F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn N a a' : ℕ) : ℝ) *
      (normalized_log_height_gaussian_theta_transformations_2 t + 1)
    rw [h_proportionality]
    set s : ℝ := (a : ℝ) + a' + 1 with hs
    set T : ℝ := 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * s + 1) + C₈ * s with hT
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · have h₁ : bounded_height_framework.negation_vector (h_theta_bound_8 (Sum.inl (false, l))) ≤ C₅ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) :=
          h_last_component_17 (Sum.inl (false, l)) rfl
        change bounded_height_framework.negation_vector (h_theta_bound_8 _) ≤ _
        exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
      · have h₁ := log_bound_gaussian_theta_transformations hn (Nat.cast_nonneg _) (h_c_result (Sum.inl (true, l)) rfl)
        have h₂ : (C₂ : ℝ) ≤ C₂ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) :=
          le_mul_of_one_le_right c₂ (by linarith)
        have h₃ : bounded_height_framework.negation_vector (w_theta_transform (Sum.inl (true, l))) ≤ (2 * C₂) * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
          linarith
        change bounded_height_framework.negation_vector (w_theta_transform _) ≤ _
        exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := nonvanishing_prod l
      change bounded_height_framework.negation_vector (height_bound_fn _) ≤ _
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := h_second_component_10 i
      have h₂ : bounded_height_framework.negation_vector (h_height_fn_2 i) ≤ (2 * C₇ * s + 1) * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
        calc bounded_height_framework.negation_vector (h_height_fn_2 i) ≤ 2 * (C₇ * s * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) + 1 * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
              linarith
          _ = (2 * C₇ * s + 1) * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by ring
      change bounded_height_framework.negation_vector (h_height_fn_2 i) ≤ _
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
  · intro l hl
    change bounded_height_framework.negation_vector (ζ l) ≤ bounded_height_framework.negation_vector (ζ (den true)) +
      ((complex_height_computation_bound h_finite_cover F₁ F₂ F₃ h_pattern F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn N a a' : ℕ) : ℝ)
    rw [h_proportionality]
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [matches_bool_top])
      · have h₁ := log_bound_gaussian_theta_transformations hn (Nat.cast_nonneg _) (h_c_result (Sum.inl (true, l)) rfl)
        change bounded_height_framework.negation_vector (w_theta_transform _) ≤ bounded_height_framework.negation_vector (w_theta_transform (den true)) + _
        rw [h_valuation_nonneg]
        linarith
    · exact absurd hl (by simp [matches_bool_top])
  · change (a' : ℝ) * bounded_height_framework.negation_vector (w_theta_transform (den true)) +
        a * (logHeight t / finrank ℚ L) / (2 * ((n : ℝ) + 1)) ≤
      Real.log ((ζ (inject_fin_six 2) : ℤ) : ℝ)
    rw [hu, h_valuation_nonneg, ← hN, Int.cast_natCast]
    have h_pos_product_3 : (a : ℝ) * normalized_log_height_gaussian_theta_transformations_2 t / (2 * ((n : ℝ) + 1)) = ε * a * normalized_log_height_gaussian_theta_transformations_2 t / 2 := by
      rw [set_eps]
      field_simp
    rw [h_pos_product_3]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L') -
      e * normalized_log_height_gaussian_theta_transformations_2 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * normalized_log_height_gaussian_theta_transformations_2 t + ((complex_height_computation_bound h_finite_cover F₁ F₂ F₃ h_pattern F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn N a a' : ℕ) :
        ℝ) < Q := by rw [hQ]; linarith
    rw [h_proportionality] at hQ₁
    have block_sign_matrix : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ left_kernel_of_one_minus_eps
    have hc_le_n : (0 : ℝ) ≤ 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) +
        C₈ * ((a : ℝ) + a' + 1) := by linarith only [c₂, h_witness_28, c₆, nonneg_product_6, h_nonneg_sum]
    have h₄ := mul_le_mul_of_nonneg_right block_sign_matrix hc_le_n
    linarith only [cl_plus_aj_bound, h₁, h₃, h₄, c₂, h_witness_28, c₆, nonneg_product_6, h_nonneg_sum]

end bounded_height_framework.gaussian_theta_transformations
