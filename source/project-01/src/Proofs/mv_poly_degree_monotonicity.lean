import Proofs.roth_theorem_height_bound
import Proofs.size_tower_growth_bounds

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Matrix bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.number_field_data
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

namespace mv_poly_degree_monotonicity

theorem existence_bounded_integer_poly {σ : Type} {g X : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : bounded_height_number_field_conditions g P) :
    choice_admissibility X g P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hX g)⟩

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) (hg : g ≤ g') :
    bounded_height_number_field_conditions g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv g q)
    (hg : g ≤ g') : bounded_univariate_poly_of_mv g' q :=
  ⟨h.1.trans hg, fun k => poly_degree_monotone_algebraic_independence_bounding (h.2 k) hg⟩

theorem bounded_algebraic_dependence_degree_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : has_small_degree_annihilator e t) (he : e ≤ e') :
    has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb he, hz⟩

theorem system_condition_monotone_degree {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g g' : ℕ} (h : 𝒮.size_bound_class ρ g) (hg : g ≤ g') : 𝒮.size_bound_class ρ g' :=
  ⟨h.1.trans hg, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h.2.1 hg, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h.2.2.1 hg,
    fun l => poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (h.2.2.2.1 l) hg, fun i => poly_degree_monotone_algebraic_independence_bounding (h.2.2.2.2 i) hg⟩

theorem zero_polynomials_implies_system_property {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (h : 𝒮.size_bound_class 0 g) (hρ : ∀ i, bounded_height_number_field_conditions g (ρ i)) : 𝒮.size_bound_class ρ g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hρ⟩

theorem rename_preserves_variable_rename_invariance_2 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (rename E P) = mv_polynomial_coefficient_sum_abs P := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem property_invariant_under_rename {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility X b P) :
    choice_admissibility X b (rename E P) := by
  refine ⟨?_, (rename_preserves_variable_rename_invariance_2 E P).le.trans h.2⟩
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
  exact h.1

theorem boundedness_decreases {F ι : Type} [Field F] {s r : ℕ} {x : ι → F} {A : Matrix (Fin s) ι F}
    {ν : Matrix (Fin r) ι F} {q q' : F → Prop} (h : hermite_reduction_conditions x A ν q) (hq : ∀ t, q t → q' t) : hermite_reduction_conditions x A ν q' := by
  obtain ⟨B, hB, ratio_le_sum_cross⟩ := h
  exact ⟨B, hB, fun b y hy l => hq _ (ratio_le_sum_cross b y hy l)⟩

theorem bounded_height_factorization_monotone_in_bound {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ} {x : σ ⊕ ι → F}
    {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Λ Λ' : ℝ} (h : bounded_height_matrix_factorization x V A Λ) (hΛ : Λ ≤ Λ') :
    bounded_height_matrix_factorization x V A Λ' := by
  obtain ⟨r, Γ, m, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, Γ, m, h1, h2, h3.trans hΛ, h4,
    fun w => boundedness_decreases (h5 w) fun t ht => ht.trans (Real.exp_le_exp.2 hΛ)⟩

theorem ht_nonneg_height_degree_bounds_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem two_pow_plus_two_le_two_pow_succ (n : ℕ) : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have := Nat.one_le_two_pow (n := n)
  omega

theorem two_plus_sq_le_two_pow (g : ℕ) : 2 + g ^ 2 ≤ 2 ^ (2 * g + 2) := by
  have h1 : g ^ 2 ≤ 2 ^ (2 * g) := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * g) := by rw [← pow_mul, mul_comm]
  have h2 := Nat.one_le_two_pow (n := 2 * g)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

theorem poly_exp_bound_mv_poly_degree_monotonicity {n g Q S : ℕ} (hn : n ≤ Q) (hg : g ≤ Q) (h_q_lt_two_pow : 8 * Q + 14 ≤ S) :
    3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) ≤ 2 ^ S := by
  calc 3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2))
      ≤ 2 ^ 2 * (2 ^ (n + 2)) ^ 5 * (2 ^ n * 2 ^ (2 * g + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (two_pow_plus_two_le_two_pow_succ n) 5))
          (Nat.mul_le_mul le_rfl (two_plus_sq_le_two_pow g))
    _ = 2 ^ (2 + (n + 2) * 5 + (n + (2 * g + 2))) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_weighted_exp_bound {n g Q S X : ℕ} (hX : 2 ≤ X) (hn : n ≤ Q) (hg : g ≤ Q) (h_q_lt_two_pow : 8 * Q + 14 ≤ S) {γ : Type}
    [Fintype γ] (hγ : card γ ≤ g) (h : γ → ℝ) (hh : ∀ k, h k ≤ g * Real.log X) :
    3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k)) ≤ 2 ^ S * Real.log X := by
  have nonvanishing_log_representation : (1 : ℝ) / 2 ≤ Real.log X :=
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hsum : ∑ k, h k ≤ g * (g * Real.log X) := by
    calc ∑ k, h k ≤ ∑ _k : γ, (g * Real.log X) := Finset.sum_le_sum fun k _ => hh k
      _ = card γ * (g * Real.log X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * Real.log X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by positivity)
  have h1 : 1 + ∑ k, h k ≤ ((2 + g ^ 2 : ℕ) : ℝ) * Real.log X := by push_cast; nlinarith
  have logHeight_nat_bound : ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
    exact_mod_cast poly_exp_bound_mv_poly_degree_monotonicity hn hg h_q_lt_two_pow
  calc 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k))
      ≤ 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (((2 + g ^ 2 : ℕ) : ℝ) * Real.log X)) := by gcongr
    _ = ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) * Real.log X := by push_cast; ring
    _ ≤ ((2 ^ S : ℕ) : ℝ) * Real.log X := by gcongr
    _ = 2 ^ S * Real.log X := by push_cast; ring

theorem tower_iterate_size_bound (hF : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (a L : ℕ) :
    (tower_growth_function_number_field_approximation_and_witt_vectors ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L + threshold_power a 1 + 2 * threshold_power a 2)) ≤
      size (L + threshold_power a 1 + 3 * threshold_power a 2) := by
  have h0 := (hF ((a + 1) ^ (a + 1))).2.1 (9 ^ 5) (size (L + threshold_power a 1 + 2 * threshold_power a 2))
  refine h0.trans ?_
  clear h0
  generalize hi : 9 ^ 5 = i
  have hi' : i = 59049 := by rw [← hi]; norm_num
  subst hi'
  generalize hM : L + threshold_power a 1 + 2 * threshold_power a 2 = M
  have norm_inv_two_complex_le_one : threshold_power a 2 = 1000000 * ((a + 1) * (a + 1)) := by simp only [threshold_power]; ring
  have hL2 : L + threshold_power a 1 + 3 * threshold_power a 2 = M + threshold_power a 2 := by omega
  rw [hL2]
  generalize hb : a + 1 = b at norm_inv_two_complex_le_one ⊢
  generalize hB : b * b = B at norm_inv_two_complex_le_one
  have hb1 : 1 ≤ b := by omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.mul_pos hb1 hb1
  have h_place_height_2 : b ^ b ≤ 2 ^ B := by
    calc b ^ b ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ B := by rw [← pow_mul, hB]
  have b_mul_m_eq_one : B + 1 ≤ 2 ^ M := by
    have h4 : B + 1 ≤ M := by omega
    exact h4.trans (Nat.lt_two_pow_self (n := M)).le
  have hsize : b ^ b + 2 ≤ size M := by
    have h2 : 2 ^ B + 2 ≤ 2 ^ (B + 1) := by
      have h5 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
      rw [pow_succ]; rw [pow_one] at h5; omega
    exact (Nat.add_le_add_right h_place_height_2 2).trans (h2.trans (Nat.pow_le_pow_right (by norm_num) b_mul_m_eq_one))
  have hsum : b ^ b + size M + 2 ≤ 2 ^ 2 ^ (M + 1) := by
    have h3 : 2 ^ 2 ^ (M + 1) = size M * size M := by
      unfold size; rw [pow_succ, pow_mul, sq]
    rw [h3]
    have := floor_exp_lower_bound M
    nlinarith
  have hE : (b ^ b + 11) ^ (2 * 59049) ≤ 2 ^ ((B + 4) * (2 * 59049)) := by
    have reduction_coordinate_height_dichotomy : b ^ b + 11 ≤ 2 ^ (B + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
      have := Nat.one_le_two_pow (n := B)
      omega
    exact (Nat.pow_le_pow_left reduction_coordinate_height_dichotomy _).trans (by rw [← pow_mul])
  unfold size
  calc (b ^ b + 2 ^ 2 ^ M + 2) ^ (b ^ b + 11) ^ (2 * 59049)
      ≤ (2 ^ 2 ^ (M + 1)) ^ 2 ^ ((B + 4) * (2 * 59049)) :=
        (Nat.pow_le_pow_left hsum _).trans (Nat.pow_le_pow_right (by positivity) hE)
    _ = 2 ^ 2 ^ (M + 1 + (B + 4) * (2 * 59049)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ (M + threshold_power a 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [norm_inv_two_complex_le_one]
        omega

theorem sum_squared_bound (a : ℕ) : threshold_power a 1 + 3 * threshold_power a 2 + threshold_power a 3 + 2 ≤ threshold_power a 4 ∧ 1 ≤ threshold_power a 1 := by
  have h1 : 1000 ≤ threshold_power a 1 := by simp only [threshold_power, pow_one]; omega
  have hk : ∀ k, 1000 * threshold_power a k ≤ threshold_power a (k + 1) := fun k => by
    rw [tower_succ_step_height_bound_roth_theorem]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * threshold_power a 1 ≤ threshold_power a 2 := hk 1
  have h3 : 1000 * threshold_power a 2 ≤ threshold_power a 3 := hk 2
  have h4 : 1000 * threshold_power a 3 ≤ threshold_power a 4 := hk 3
  omega

theorem germ_bound_trivial_at_zero {F σ : Type} [Field F] {r s : ℕ} (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (e : Fin s ↪ σ)
    (x : σ ⊕ Fin r → F) (ξ : σ ⊕ Fin r → 𝒢.K) (h_z_comp_eq_x : 𝒢.z.val ∘ ξ = x) (xi_comp_inl_eq : ξ ∘ .inl ∘ e = 𝒢.T ∘ j) {X' B : ℕ}
    (hno : ¬ ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ choice_admissibility X' (size B) H ∧ aeval (x ∘ .inl ∘ e) H = 0)
    {a Y L' k : ℕ} (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L') (hY : 2 ≤ Y) (hYX : Y ≤ X') (hk : L' + threshold_power a k ≤ B) :
    𝒢.valuation_compatibility_state_machine_expansion a Y L' k := by
  refine ⟨hs, h_a_le_l, hY, fun H hH eval_homogeneous_scaling_integral_nullstellensatz aeval_homogeneous_scaling_independence_valuation => hno ⟨rename j.symm H, ?_, ?_, ?_⟩⟩
  · exact fun h0 => hH (rename_injective _ j.symm.injective (by simpa using h0))
  · exact property_invariant_under_rename j.symm (monotone_in_Y_bound (by omega) hYX (size_monotone_inductive_step_arithmetic hk) eval_homogeneous_scaling_integral_nullstellensatz)
  · have h_sum_elim_eq : (x ∘ .inl ∘ e) ∘ j.symm = 𝒢.z.val ∘ 𝒢.T := by
      funext i
      have h1 := congrFun xi_comp_inl_eq (j.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      simp only [Function.comp_apply, ← h_z_comp_eq_x, h1]
    rw [aeval_rename, h_sum_elim_eq]
    exact aeval_homogeneous_scaling_independence_valuation

end mv_poly_degree_monotonicity

open mv_poly_degree_monotonicity in
theorem final_conclusion_chain_holds_height_bound_roth_theorem : mv_poly_degree_monotonicity := by
  intro h_left_kernel_5 _ h_intro_53 h_smooth_param_2 h_extra_35 symplectic_faithful h_intro_138 h_witt_matrix h_last_14
  intro F σ _ _ _ _ a X L r s e ρ P x V A hcard h_a_le_l hX hx hρ hT hA submatrix_from_rows hP S
  obtain ⟨h_c_sq_bound, hc1⟩ := sum_squared_bound a
  have sigma_a_def : card σ + r ≤ a := by omega
  obtain ⟨𝒢, j, ξ, hU, h_z_comp_eq_x, xi_comp_inl_eq, gauge_condition, hrows⟩ :=
    h_intro_53 F σ a X L r s e ρ P x V A sigma_a_def h_a_le_l hX hx (fun i => existence_bounded_integer_poly hX (hρ i)) hT hA submatrix_from_rows hP
  by_cases hrel : ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ choice_admissibility (X ^ 2 ^ S) S H ∧ aeval (x ∘ .inl ∘ e) H = 0
  · exact Or.inr (Or.inl hrel)
  have orthogonal_bracket_yields_scalar : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  have hss : 𝒢.s = s := by simpa using (Fintype.card_congr j).symm
  have hsa : 𝒢.s ≤ a := by omega
  have h_idempotent_eq : X ≤ X ^ 2 ^ S := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos S)) X
  have hX' : 2 ≤ X ^ 2 ^ S := hX.trans h_idempotent_eq
  have ready : ∀ {Y L' k : ℕ}, a ≤ L' → 2 ≤ Y → Y ≤ X ^ 2 ^ S → L' + threshold_power a k ≤ L + threshold_power a 4 →
      𝒢.valuation_compatibility_state_machine_expansion a Y L' k :=
    fun h_germ_bound hY hYX hk => germ_bound_trivial_at_zero 𝒢 j e x ξ h_z_comp_eq_x xi_comp_inl_eq hrel hsa h_germ_bound hY hYX hk
  obtain ⟨L1, complexification_tensor_lift_2⟩ : ∃ L1, L1 = L + threshold_power a 1 := ⟨_, rfl⟩
  have h_compat_ready : 𝒢.valuation_compatibility_state_machine_expansion a X L 3 := ready h_a_le_l hX h_idempotent_eq (by omega)
  have val_compat_ready : 𝒢.valuation_compatibility_state_machine_expansion a X L1 2 := ready (by omega) hX h_idempotent_eq (by omega)
  have h_garnered : 𝒢.valuation_compatibility_state_machine_expansion a (X ^ 2 ^ S) (L1 + 3 * threshold_power a 2) 3 := ready (by omega) hX' le_rfl (by omega)
  have extension_defect : 𝒢.lifting_hypotheses a X L1 ξ := by rw [complexification_tensor_lift_2]; exact hU
  obtain ⟨γ, _, 𝒮, c, ϑ, h_intro_115, hc, h_threshold_pos, hgen, hvalid⟩ := h_smooth_param_2 F σ 𝒢 a X L1 s r e j ξ val_compat_ready extension_defect xi_comp_inl_eq
  have hg2 : size (L1 + 2 * threshold_power a 2) ≤ size (L1 + 3 * threshold_power a 2) := size_monotone_inductive_step_arithmetic (by omega)
  have h_log_height_nonneg_4 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h_log_nonneg_19 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_log_max_bound : Real.log ((X ^ 2 ^ S : ℕ) : ℝ) = 2 ^ S * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_log_x_ge_one : Real.log X ≤ Real.log ((X ^ 2 ^ S : ℕ) : ℝ) :=
    Real.log_le_log h_log_height_nonneg_4 (by exact_mod_cast h_idempotent_eq)
  obtain ⟨hreg, hypothesis_name, eventually_near_zero_2, h_deformation⟩ := h_extra_35 F γ σ 𝒢 a (X ^ 2 ^ S) (L1 + 3 * threshold_power a 2) s r j ξ 𝒮 c ϑ h_garnered
    (𝒢.finite_set_monotone le_rfl (by omega) h_idempotent_eq (by omega) extension_defect) (system_condition_monotone_degree h_intro_115 hg2)
    (fun k => (hc k).trans (mul_le_mul (by exact_mod_cast hg2) h_log_x_ge_one h_log_nonneg_19 (Nat.cast_nonneg _)))
    (𝒢.germ_monotone_in_L (by omega) h_idempotent_eq le_rfl h_threshold_pos) hgen
  have ht' : (x ∘ .inl) ∘ e = 𝒢.z.val ∘ 𝒢.T ∘ j := by
    funext i
    rw [← h_z_comp_eq_x]
    exact congrArg 𝒢.z.val (congrFun xi_comp_inl_eq i)
  have hcx : 𝒮.coeff_in_W_of_sum_mem (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = x := hypothesis_name.trans h_z_comp_eq_x
  have g_in_closure : L ≤ L1 + 2 * threshold_power a 2 := by omega
  have hfin : finrank ℚ F ≤ size (L1 + 2 * threshold_power a 2) :=
    (by omega : finrank ℚ F ≤ L).trans ((L_le_size_L L).trans (size_monotone_inductive_step_arithmetic g_in_closure))
  have house_pow_le_pow_house : (card σ + r + 1) ^ (card σ + 1) ≤ (a + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h_size_param_3 : 𝒮.size_bound_class ρ (size (L1 + 2 * threshold_power a 2)) :=
    zero_polynomials_implies_system_property h_intro_115 fun i => poly_degree_monotone_algebraic_independence_bounding (hρ i) (size_monotone_inductive_step_arithmetic g_in_closure)
  have h_level_bounds : 𝒮.analytic_extension_into_cone (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) := by rw [ht']; exact hreg
  have h_comp_inl : 𝒮.coeff_in_W_of_sum_mem (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) ∘ .inl = x ∘ .inl := by
    rw [ht', hcx]
  have n_lt_q : (tower_growth_function_number_field_approximation_and_witt_vectors ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * threshold_power a 2)) ≤ size (L1 + 3 * threshold_power a 2) := by
    rw [complexification_tensor_lift_2]; exact tower_iterate_size_bound h_left_kernel_5 a L
  have h_q_lt_two_pow : size (L1 + 3 * threshold_power a 2) ≤ S := size_monotone_inductive_step_arithmetic (by omega)
  rcases h_intro_138 ((a + 1) ^ (a + 1)) F γ σ s r (size (L1 + 2 * threshold_power a 2)) e 𝒮 ρ c (x ∘ .inl) (𝒢.z.val ϑ) hfin house_pow_le_pow_house
    h_size_param_3 (hvalid ρ gauge_condition) h_level_bounds h_comp_inl with hex | hw
  · exact Or.inl (bounded_algebraic_dependence_degree_monotone hex (Nat.pow_le_pow_right (by norm_num) (n_lt_q.trans h_q_lt_two_pow)))
  refine Or.inr (Or.inr ?_)
  generalize (tower_growth_function_number_field_approximation_and_witt_vectors ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * threshold_power a 2)) = n at hw n_lt_q
  have sum_abs_nonneg : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => ht_nonneg_height_degree_bounds_3 (c k)
  have h1 : (1 : ℝ) ≤ 2 ^ n * (1 + ∑ k, ht (c k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  obtain ⟨z, h_house_bound_5, hsome, subfield_membership_2⟩ := h_witt_matrix γ σ s r _ 𝒮 ρ c _ h1 hw
  have hQ : 4 ≤ size (L1 + 3 * threshold_power a 2) := by
    have := size_monotone_inductive_step_arithmetic (show 1 ≤ L1 + 3 * threshold_power a 2 by omega)
    simpa [size] using this
  have q_ge_four : size (L1 + 3 * threshold_power a 2) ^ 4 ≤ S := by
    have h4 : size (L1 + 3 * threshold_power a 2) ^ 4 = size (L1 + 3 * threshold_power a 2 + 2) := by
      generalize L1 + 3 * threshold_power a 2 = M
      unfold size; rw [pow_add, ← pow_mul]; norm_num
    rw [h4]; exact size_monotone_inductive_step_arithmetic (by omega)
  have h_size_bound : 64 * size (L1 + 3 * threshold_power a 2) ≤ size (L1 + 3 * threshold_power a 2) ^ 4 := by
    calc 64 * size (L1 + 3 * threshold_power a 2) = 4 ^ 3 * size (L1 + 3 * threshold_power a 2) := by norm_num
      _ ≤ size (L1 + 3 * threshold_power a 2) ^ 3 * size (L1 + 3 * threshold_power a 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 3)
      _ = size (L1 + 3 * threshold_power a 2) ^ 4 := by ring
  have h_log_bound_33 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤ 2 ^ S * Real.log X := by
    have h_sqm_bound : 8 * size (L1 + 3 * threshold_power a 2) + 14 ≤ S := by omega
    have hb := log_weighted_exp_bound hX n_lt_q hg2 h_sqm_bound h_intro_115.1 (fun k => ht (c k)) hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have h_norm_nonzero : 0 ≤ 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) :=
    mul_nonneg (by positivity) (by linarith)
  have h_lambda_nonneg_2 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤
      size (L1 + 3 * threshold_power a 2) * Real.log ((X ^ 2 ^ S : ℕ) : ℝ) := by
    rw [h_log_max_bound]
    have h_q_plus_one_bound : (1 : ℝ) ≤ size (L1 + 3 * threshold_power a 2) := by exact_mod_cast (by omega : 1 ≤ size (L1 + 3 * threshold_power a 2))
    have hS0 : 0 ≤ (2 : ℝ) ^ S * Real.log X := mul_nonneg (pow_nonneg (by norm_num) _) h_log_nonneg_19
    calc _ ≤ (2 : ℝ) ^ S * Real.log X := h_log_bound_33
      _ = 1 * ((2 : ℝ) ^ S * Real.log X) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h_q_plus_one_bound hS0
  have inductive_bound := symplectic_faithful 𝒢.K γ σ s r 𝒮 c (𝒢.T ∘ j) ϑ ξ z hgen hsome
  have h_local_var := h_deformation z (fun b k => (h_house_bound_5 b k).trans h_lambda_nonneg_2) inductive_bound
  have hC := h_last_14 F γ σ s r e 𝒮 ρ (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ)
    (fun b k => (z b k : F)) V A _ h_norm_nonzero (by rw [hcx]; exact hx) (by rw [hcx]; exact hT) submatrix_from_rows
    (fun i l => by rw [eventually_near_zero_2 i l, hrows h_compat_ready i, hcx, ← h_z_comp_eq_x]; rfl) h_local_var (fun b => subfield_membership_2 F _ _ hreg b)
  rw [hcx] at hC
  exact bounded_height_factorization_monotone_in_bound hC h_log_bound_33

end bounded_height_framework_2.V.height_bound_roth_theorem
