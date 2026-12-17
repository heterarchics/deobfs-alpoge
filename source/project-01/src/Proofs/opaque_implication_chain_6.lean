module
public import Proofs.germ_inequality_vojta_bounds
public import Proofs.derivation_matrix_independence
public import Proofs.germ_reindexing_invariance

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup valuation_derivation_germ_bounds recurrence_cost_and_monotonicity
open Fintype (card)

theorem opaque_implication_chain_6 : valuation_derivation_germ_bounds := by
  intro hPL h_alg_indep_basis effective_transfer_property_holds bound_result_2 h_ga_le_as hFH effective_transfer_hyp hr_applied h_reg_cond h_etale_field h_transfer_step h_quadratic_bound_5 hDF hypothesis_param hCB h_obtained_21 h_tl_upper_bound 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka homogeneous_poly_norm_bound_variety_ideal_tools hA h_bound_mono_exp bound_mono_exp hG term_oibpae hΛ h_transfer_property_2
  obtain ⟨frobenius_twist_evaluation, b_witness_2, h_twist_cond, hInv⟩ := bound_mono_exp
  obtain ⟨θ, h_siegel_exists, hθ⟩ := h_transfer_property_2
  have hX : 2 ≤ X := h_bound_mono_exp.2.2.2.1
  have h_g_le_a : 𝒢.s ≤ a' := h_bound_mono_exp.1
  have h_le_3 : a' ≤ L := h_bound_mono_exp.2.1
  have l_pos : 0 < L := h_bound_mono_exp.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) h_siegel_exists
    · exact h
  have h_card_le_6 : 𝒢.s ≤ card ι := by simpa using b_witness_2.fintype_card_le_finrank
  have h_partition : card ι ≤ a := frobenius_twist_evaluation.1.1
  have hrs : r + card β = 𝒢.s := by simpa using h_twist_cond.2
  have hra : r ≤ a := by omega
  have h_upper_bound_11 := (upper_bound_on_up_function hra hka).trans homogeneous_poly_norm_bound_variety_ideal_tools
  obtain ⟨h4, h_abs_bound_3, h_det_norm_lower_bound⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at h_upper_bound_11 ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at h_upper_bound_11 ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (opaque_fn_positive a' 10).trans hA
  have exp_cancel : threshold_power a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have c1_nonneg : ∀ N, N ≤ threshold_power a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans exp_cancel).trans (Nat.le_mul_of_pos_right _ l_pos)
  have h_cost_bound_8 : ∀ N, N ≤ threshold_power a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans exp_cancel)
  have h_cost_tower_bound : 1 + threshold_power a' 9 ≤ threshold_power a' 10 := by simpa [tower_base_zero] using sum_pow_le_max_succ a' 0 9
  have supported_by_k : ∀ N, N ≤ threshold_power a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N l_pos) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (h_cost_tower_bound.trans exp_cancel))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ threshold_power a' 10 := fun N hN =>
    have h1 : a' ≤ threshold_power a' 1 := le_pow_base le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ threshold_power a' 1 * threshold_power a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = threshold_power a' 2 := (tower_add_split a' 1 1).symm
      _ ≤ threshold_power a' 10 := function_monotone_in_k a' (by norm_num)
  have left_kernel_of_one_minus_eps : ∀ N, N ≤ threshold_power a' 10 → (N : ℝ) ≤ J := fun N hN => germ_bound_implies_n_le_j h_bound_mono_exp (c1_nonneg N hN)
  have h_key := ((hr_applied ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_bound_mono_exp).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (frobenius_twist_evaluation.1.2 l).2
  have hfR : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (f l) := fun l => (frobenius_twist_evaluation.1.2 l).1
  have h_val_compat_7 : 𝒢.valuation_compatibility_state_machine_expansion a' X L 4 := (h_key a' L 0 h_g_le_a h_le_3 l_pos).2.1 4 (supported_by_k _ (function_monotone_in_k a' (by norm_num)))
  have h_span_range : ∀ (h_full_equiv : Germ ℚ) (d : Derivation ℚ h_full_equiv.K h_full_equiv.K), d ∈ Submodule.span h_full_equiv.K (Set.range h_full_equiv.D) :=
    fun h_full_equiv d => by
      rw [(hr_applied ℚ h_full_equiv 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have lin_indep_row : LinearIndependent ℚ (𝒢.row_at_label (Sum.elim v u) f).row :=
    linear_independence_from_wronskian hr_applied h_reg_cond h_val_compat_7 (by simpa using h_g_le_a) h_twist_cond.1 (germ_derivation_independent_embedding hr_applied 𝒢 hX) hfR
      (fun _ => h_span_range 𝒢 _) b_witness_2
  have lin_indep_row_3 : LinearIndependent ℚ (𝒢.row_at_label v f).row := by
    rw [derivation_matrix_sum_decomposition] at lin_indep_row
    exact lin_indep_row.comp Sum.inl Sum.inl_injective
  have hng : ¬ witt_vector_bound (𝒢.z.val ∘ f) (empty_index_matrix ι) (𝒢.row_at_label v f) (2 * J) :=
    negation_of_under_germ_conditions h_quadratic_bound_5 h_ga_le_as bound_result_2 hr_applied h_reg_cond ha0
      ((h_key a L _ (h_card_le_6.trans h_partition) (by omega) l_pos).1
        (h_cost_bound_8 _ ((tower_monotone_base 9 (by omega)).trans (function_monotone_in_k a' (by norm_num)))))
      ⟨frobenius_twist_evaluation, b_witness_2, h_twist_cond, hInv⟩ hG term_oibpae
  have h_approx_bound_13 := log_height_bound_for_inverse_submatrix_solution hFH _ _ θ hx frobenius_twist_evaluation.2 (left_kernel_of_one_minus_eps _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := existence_nonsingular_submatrix_with_height_bound hPL h_alg_indep_basis effective_transfer_property_holds _ _ θ _ hx lin_indep_row_3 hθ none
  set M₀ := scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I₀ with h_continuous_bound
  set γ₀ := M₀⁻¹ *ᵥ θ with bdd_above_cond
  have h_eigenvector_eq : M₀ *ᵥ γ₀ = θ := by
    rw [bdd_above_cond, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => h_siegel_exists (by rw [← h_eigenvector_eq, h, mulVec_zero]))
  
  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have block_decomp_2 : 0 < threshold_power a' 6 * L := Nat.mul_pos (binomial_coefficient_positivity a' 6) l_pos
  obtain ⟨𝒢', ε, c, X', L', h_property_9, existence_n_tau, -, hs', hc, hT, construction_property_2⟩ :=
    h_transfer_step 𝒢 a' X (threshold_power a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := function_monotone_in_k a' (show 3 ≤ 10 by norm_num); omega)
      ((h_key a' _ _ h_g_le_a (h_le_3.trans (Nat.le_mul_of_pos_left L (binomial_coefficient_positivity a' 6))) block_decomp_2).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (power_inequality_with_exponential_bound hr h4 hA)))
  have hX' : 2 ≤ X' := construction_property_2.2.2.2.1
  have h_s_le_a : 𝒢'.s ≤ a' := construction_property_2.1
  have lattice_eq : L ≤ L' := (Nat.le_mul_of_pos_left L (binomial_coefficient_positivity a' 6)).trans existence_n_tau
  have h_cost_bound_2 : threshold_power a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ l_pos).trans existence_n_tau
  have h_a_le_l_2 : a' ≤ L' := h_le_3.trans lattice_eq
  have h_distance : 0 < L' := l_pos.trans_le lattice_eq
  have nested_result := ((hr_applied ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ construction_property_2).2
  have h_cost_bound_5 : L' + threshold_power a' 6 ≤ 2 * A * L' :=
    calc L' + threshold_power a' 6 ≤ L' + L' := Nat.add_le_add_left h_cost_bound_2 _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have valuation_compat_step : ∀ L₁ k₁, L₁ + threshold_power a' k₁ ≤ L' + threshold_power a' 6 → L' ≤ L₁ → 𝒢'.valuation_compatibility_state_machine_expansion a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (nested_result a' L₁ 0 h_s_le_a (h_a_le_l_2.trans h') (h_distance.trans_le h')).2.1 k₁ (h.trans h_cost_bound_5)
  have hc3 : ∀ j, j ≤ 5 → L' + threshold_power a' j + threshold_power a' 1 ≤ L' + threshold_power a' 6 := fun j hj => by
    have h1 := sum_pow_le_max_succ a' j 1
    have h2 : threshold_power a' (max j 1 + 1) ≤ threshold_power a' 6 := function_monotone_in_k a' (by omega)
    omega
  have h_double_le_succ : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + threshold_power a' j + threshold_power a' j' ≤ L' + threshold_power a' 5 := fun j j' hj hj' => by
    have h1 := sum_pow_le_max_succ a' j j'
    have h2 : threshold_power a' (max j j' + 1) ≤ threshold_power a' 5 := function_monotone_in_k a' (by omega)
    omega
  have cost_bound : ∀ j, j ≤ 5 → L' + threshold_power a' 5 + threshold_power a' j ≤ L' + threshold_power a' 6 := fun j hj => by
    have h1 := sum_pow_le_max_succ a' 5 j
    have h2 : threshold_power a' (max 5 j + 1) ≤ threshold_power a' 6 := function_monotone_in_k a' (by omega)
    omega
  have h_z_nonzero : ∀ h_full_equiv : Germ ℚ, h_full_equiv.z.val 0 = 0 := fun h_full_equiv => by
    simp only [bounded_height_framework_2.V.pointed_stalk_hom.val, h_full_equiv.z.A.zero_mem, ↓reduceDIte]
    exact map_zero h_full_equiv.z.φ
  have h_det_bound_3 : ∀ h_full_equiv : Germ ℚ, h_full_equiv.z.val 1 = 1 := fun h_full_equiv => by
    simp only [bounded_height_framework_2.V.pointed_stalk_hom.val, h_full_equiv.z.A.one_mem, ↓reduceDIte]
    exact map_one h_full_equiv.z.φ
  obtain ⟨n₁, v', u', hB', hlift, h_lift_exists⟩ :=
    hypothesis_param 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨germ_deriv_approx_monotone (by omega) h_property_9 lattice_eq h_twist_cond.1, h_twist_cond.2⟩
  have lift_compat_2 : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have h_valuation_compat : 𝒢.valuation_compatibility_state_machine_expansion a' X L 2 := (h_key a' L 0 h_g_le_a h_le_3 l_pos).2.1 2 (supported_by_k _ (function_monotone_in_k a' (by norm_num)))
  have h_boolean_weight : 𝒢.independent_pair_structure X L v := derivation_family_reindex h_twist_cond.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.lifting_hypotheses a' X L f := finite_set_monotone (by omega) (by omega) le_rfl le_rfl frobenius_twist_evaluation.1
  have v_i_f_l_in_g_z_a : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((hr_applied ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) h_valuation_compat (hfR l) (fun m => h_boolean_weight.2 i m)).1
  have valuation_subring_closure_3 : ∀ l, 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X' L' (ε.j (f l)) := fun l =>
    h_etale_field.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (germ_monotone_in_L (by omega) h_property_9 lattice_eq (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (embedding_preserves_valuation ε (hfR l).1).2
  have h_lifting_hypotheses : 𝒢'.lifting_hypotheses a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨valuation_subring_closure_3 l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (h_lifting_hypotheses.2 l).2 (by simp [h0, h_z_nonzero])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have valuation_conditions : ∀ i, 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using germ_bound_one (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have z_comp_g0_eq : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, h_det_bound_3]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have h_component_weight : 𝒢'.independent_pair_structure X' L' v' := derivation_family_reindex hB'.1 Sum.inl Sum.inl_injective
  
  obtain ⟨bool_flag_fin4, tuple_x, b, hbF, h_li, h_last_component_15⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (valuation_compat_step L' 4 (by have := function_monotone_in_k a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => h_lifting_hypotheses.2 (I₀ i)⟩ valuation_conditions h_component_weight (h_lift_exists hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => span_surjectivity_valuation_derivation_germ_bounds ε f I₀ v v' hr_applied h_valuation_compat h_boolean_weight hfU lift_compat_2 hI₀ y)
    (fun d hd h => derivation_vanishing_implies_zero_valuation_derivation_germ_bounds ε f I₀ v v' hr_applied h_valuation_compat h_boolean_weight hfU lift_compat_2 hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with r_def
  have r_nonneg : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have h_scaled_bound_12 : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have h_antidiag_degree : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans h_det_norm_lower_bound
  have h_r_le_a_prime : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (h_scaled_bound_12.trans h_antidiag_degree)
  have h_card_bound_27 : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans h_det_norm_lower_bound).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => log_deriv_pairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => evaluation_in_ring_and_valued ε f I₀ v v' hr_applied h_valuation_compat h_boolean_weight hfU lift_compat_2 g₀ (fun i => (valuation_conditions i).1) i
  have coeff_eval_eq : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, z_comp_g0_eq, mulVec_smul, ← h_continuous_bound, h_eigenvector_eq]
  have theta_diff_eq : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have prime_spec : 𝒢'.row_at_label (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.row_at_label v f := by
    ext i l
    simp only [Germ.row_at_label, Matrix.of_apply, Function.comp_apply, lift_compat_2]
    exact (embedding_preserves_valuation ε (v_i_f_l_in_g_z_a i l)).2
  obtain ⟨n, f', h_result_27, f_exists, hγ⟩ := h_tl_upper_bound 𝒢' a' X' (L' + threshold_power a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (valuation_compat_step _ 4 (by have := h_double_le_succ 3 4 (by norm_num) (by norm_num); have := function_monotone_in_k a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    h_r_le_a_prime (finite_set_monotone (by omega) le_rfl le_rfl (by omega) h_lifting_hypotheses)
    (germ_deriv_approx_monotone (by omega) le_rfl (by omega) (derivation_family_reindex h_component_weight Sum.inl Sum.inl_injective))
    (fun i => wronskian_height_bound_single hr_applied _ _ _ (valuation_compat_step L' 2 (by have := function_monotone_in_k a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      h_card_bound_27 (fun i => valuation_subring_closure_3 _) valuation_conditions (fun m => h_component_weight.2 _ m))
    (fun I hI => by
      rw [theta_diff_eq, prime_spec] at hI ⊢
      rw [coeff_eval_eq, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact h_approx_bound_13 I hI)
  
  have gram_det : L' + threshold_power a' 3 + threshold_power a' 4 ≤ L' + threshold_power a' 5 := h_double_le_succ 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + threshold_power a' j + threshold_power a' j' ≤ L' + threshold_power a' 6 := fun j j' hj hj' => by
    have := h_double_le_succ j j' hj hj'
    have := function_monotone_in_k a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + threshold_power a' 5 with hL₂
  have le_add_right_2 : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, log_deriv_pairing (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ bounded_ratio_condition_height_bound_roth_theorem R F γ := fun I hI => by
    obtain ⟨γ, gamma_bound_3, scaled_norm_sq_le, h_gamma_witness, hγt⟩ := hγ I (by rwa [theta_diff_eq, prime_spec])
    refine ⟨γ, fun i => germ_monotone_in_L (by omega) le_rfl gram_det (gamma_bound_3 i), ?_, h_gamma_witness, ?_⟩
    · rw [scaled_norm_sq_le, theta_diff_eq, prime_spec, coeff_eval_eq, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, h_gamma_witness, hγt⟩ := hγ' I₀ hI₀
    have h_n : γ = g₀ := evaluation_injective_valuation_derivation_germ_bounds ε f I₀ v v' hr_applied h_valuation_compat h_boolean_weight hfU lift_compat_2 hI₀ γ g₀ h_gamma_witness
    rw [h_n] at hγt
    intro i
    simpa [hg₀, i.2] using gamma_value_in_range_or_shifted r_nonneg F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, local_smoothness⟩ := effective_transfer_hyp ι (𝒢.z.val ∘ f) R
  have h_val_compat_4 : 𝒢'.valuation_compatibility_state_machine_expansion a' X' L₂ 4 := valuation_compat_step L₂ 4 (cost_bound 4 (by norm_num)) le_add_right_2
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := h_result_27.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h_partition) _))
  have h_ring : ∀ l, 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨germ_monotone_in_L (by omega) le_rfl le_add_right_2 (valuation_subring_closure_3 l), (h_lifting_hypotheses.2 l).2⟩
    · exact ⟨germ_monotone_in_L (by omega) le_rfl gram_det (h_result_27.2 l).1, (h_result_27.2 l).2⟩
  have h_main_20 : 𝒢'.lifting_hypotheses a' X' L₂ F := ⟨by simp; omega, h_ring⟩
  have h_indep_pair_11 : 𝒢'.independent_pair_structure X' L₂ b :=
    germ_deriv_approx_monotone (by omega) le_rfl (by have := function_monotone_in_k a' (show 4 ≤ 5 by norm_num); omega) hbF
  have h_indep_pair_struct : 𝒢'.independent_pair_structure X' (L' + threshold_power a' 4) v' := germ_deriv_approx_monotone (by omega) le_rfl (Nat.le_add_right _ _) h_component_weight
  have mem_span_range : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← h_li]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, h_reduction_bound, h_sc_reaches⟩ := derivation_span_matrix_existence h_reg_cond (valuation_compat_step _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    h_indep_pair_struct hbF.2 mem_span_range
  have h_card_le_aprime : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact h_s_le_a
  have h_independent_pair : 𝒢'.independent_pair_structure X' L₂ (Sum.elim v' u') := germ_deriv_approx_monotone (by omega) le_rfl le_add_right_2 hB'.1
  have h_linear_independent_3 : LinearIndependent ℚ (𝒢'.row_at_label (Sum.elim v' u') F).row :=
    independence_transfer_via_germ_morphism hr_applied h_reg_cond ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF h_valuation_compat h_val_compat_4
      (by omega) hfR h_twist_cond ⟨h_independent_pair, hB'.2⟩ (fun i => germ_monotone_in_L (by omega) le_rfl le_add_right_2 (hc i).1) lin_indep_row
  have h_b_prime := derivation_in_span_valuation_derivation_germ_bounds hr_applied (⟨h_independent_pair, hB'.2⟩ : 𝒢'.is_t_function_of_n X' L₂ v' u')
  have galois_row_independent : LinearIndependent ℚ (𝒢'.row_at_label b F).row :=
    linear_independence_from_wronskian hr_applied h_reg_cond h_val_compat_4 h_card_le_aprime h_indep_pair_11 h_independent_pair (fun l => (h_ring l).1) (fun i => h_b_prime _) h_linear_independent_3
  
  have h_val_compat_6 : 𝒢'.valuation_compatibility_state_machine_expansion a' X' L₂ 2 := valuation_compat_step L₂ 2 (cost_bound 2 (by norm_num)) le_add_right_2
  have h_result_26 : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((hr_applied ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) h_val_compat_6 (h_ring l).1 (fun i => h_independent_pair.2 (.inl m) i)).1
  have v_eval_ratio_eq : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (embedding_preserves_valuation ε (v_i_f_l_in_g_z_a i l)).2
  have huF : 𝒢.independent_pair_structure X L u := derivation_family_reindex h_twist_cond.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (embedding_preserves_valuation ε ((hr_applied ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) h_valuation_compat (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with h_p_def_4
  have hP : (𝒢'.row_at_label v' F).submatrix id Sum.inl = P * 𝒢.row_at_label v f := by
    ext (m | m) l
    · simp [h_p_def_4, Matrix.mul_apply, Germ.row_at_label, hF, lift_compat_2, v_eval_ratio_eq]
    · simp [h_p_def_4, Matrix.mul_apply, Germ.row_at_label, hF, hnew, h_z_nonzero]
  have surj_witness : (𝒢'.row_at_label u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.row_at_label v f + (1 : Matrix β β ℚ) * (𝒢.row_at_label u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.row_at_label, hF, (hlift _).2.2, hul]
  have hω : ∀ m, log_deriv_pairing (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (log_deriv_pairing (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (log_deriv_pairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun coeff_eval_eq m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [h_p_def_4, mulVec, dotProduct]
    · have h0 : log_deriv_pairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [log_deriv_pairing, hnew]
      rw [h0, h_z_nonzero]
      exact ⟨𝒢'.z.A.zero_mem, by simp [h_p_def_4, mulVec, dotProduct]⟩
  have h_approx_preservation := approximation_preservation_under_derivation F Sum.inl (𝒢.z.val ∘ f) (𝒢.row_at_label v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP h_result_26 (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (h_reduction_bound y m).1) h_sc_reaches
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, log_deriv_pairing (F ∘ I) γ (b y) = log_deriv_pairing (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ bounded_ratio_condition_height_bound_roth_theorem R F γ ∧
      ∀ i, 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X' L₂ (γ i) ∧ (weighted_norm_adelic_transcendence_setup w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, h_effective_field⟩ := existence_nonsingular_submatrix_with_height_bound hPL h_alg_indep_basis effective_transfer_property_holds _ _ θ _ hx lin_indep_row_3 hθ w
    obtain ⟨γ, gamma_bound_3, scaled_norm_sq_le, h_gamma_witness, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => evaluation_agrees_on_span _ _ _ _ v' (fun m => ?_) (mem_span_range y), hγt,
      fun i => ⟨gamma_bound_3 i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact h_gamma_witness m
      · simp [log_deriv_pairing, hnew, hF]
    · have h_lt_self : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label v f) I)⁻¹ *ᵥ θ) i :=
        congrFun scaled_norm_sq_le i
      rw [h_lt_self, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact h_effective_field i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have main_construction := h_obtained_21 𝒢' a' X' L₂ R bool_flag_fin4 tuple_x (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S h_val_compat_4 h_main_20
    ⟨by simp; omega, fun i => ⟨germ_monotone_in_L (by omega) le_rfl le_add_right_2 (valuation_subring_closure_3 _), (h_lifting_hypotheses.2 _).2⟩⟩
    (fun i => germ_monotone_in_L (by omega) le_rfl le_add_right_2 (valuation_conditions i)) h_indep_pair_11 galois_row_independent h_last_component_15 hi₀ r_nonneg h_approx_preservation hper
  
  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have wronskian_valuation_bounds : witt_vector_bound (𝒢'.z.val ∘ F) (𝒢'.row_at_label v' F) (𝒢'.row_at_label u' F) G :=
    bound_result_2.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.row_at_label v f) (𝒢.row_at_label u f)
      (𝒢'.row_at_label v' F) (𝒢'.row_at_label u' F) P 0 1 (Equiv.refl β) G G le_rfl hP surj_witness (by simp) (by rw [hxF]; exact term_oibpae)
  have deriv_matrix_lc := derivation_matrix_linear_change 𝒢' b v' N F h_sc_reaches (fun y m => (h_reduction_bound y m).1) h_result_26
  have term_wlvqbu : witt_vector_bound (𝒢'.z.val ∘ F) (𝒢'.row_at_label b F) (𝒢'.row_at_label u' F) G :=
    bound_result_2.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.row_at_label v' F) (𝒢'.row_at_label u' F) (𝒢'.row_at_label b F) (𝒢'.row_at_label u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using deriv_matrix_lc) (by simp) (by simp) wronskian_valuation_bounds
  have hσ : Matrix.fromRows (𝒢'.row_at_label (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.row_at_label (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.row_at_label b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have field_descent_to_valuation := bound_result_2.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.row_at_label b F) (𝒢'.row_at_label u' F)
    (Matrix.fromRows (𝒢'.row_at_label (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.row_at_label (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.row_at_label u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact submatrix_as_selection_matrix_product _ _) (by simp) (by simp) term_wlvqbu
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    span_swap_preserves_independence hbF.1 h_li hB'.1.1
  set Φ : (Fin bool_flag_fin4 ⊕ (Fin tuple_x ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin bool_flag_fin4) (Fin tuple_x) Unit).symm (Equiv.refl β) with he₁
  have h_phi_eq : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have h_indep_pair_9 : 𝒢'.independent_pair_structure X' L₂ Φ := by
    refine ⟨h_phi_eq ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [h_indep_pair_11.2 _ m, h_indep_pair_11.2 _ m, h_indep_pair_11.2 _ m, h_independent_pair.2 (.inr i) m]
  have h_scaling_equiv_rows : 𝒢'.row_at_label Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.row_at_label (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.row_at_label (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.row_at_label u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have lin_indep_galois : LinearIndependent ℚ (𝒢'.row_at_label Φ F).row :=
    linear_independence_from_wronskian hr_applied h_reg_cond h_val_compat_4 h_card_le_aprime h_indep_pair_9 h_independent_pair (fun l => (h_ring l).1) (fun i => h_b_prime _) h_linear_independent_3
  rw [h_scaling_equiv_rows] at lin_indep_galois
  have h_implication_3 := h_ga_le_as (ι ⊕ Fin n) (Fin bool_flag_fin4) (Fin tuple_x ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.row_at_label u' F) G _
    (fun l => (h_ring l).2) lin_indep_galois field_descent_to_valuation main_construction
  set b_prime_decomposition := (Fintype.equivFin ((Fin tuple_x ⊕ Unit) ⊕ β)).symm with h_remainder_30
  set u'' : Fin (card ((Fin tuple_x ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (b_prime_decomposition i) with hu''
  have h_scaling_equiv : 𝒢'.row_at_label u'' F = (Matrix.fromRows (𝒢'.row_at_label (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.row_at_label u' F)).submatrix b_prime_decomposition id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.row_at_label, Matrix.of_apply]
    generalize b_prime_decomposition i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin bool_flag_fin4) + card (Fin tuple_x ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := same_span_same_cardinality hbF.1 h_component_weight.1 h_li
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have h_cast_left : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin bool_flag_fin4) + card (Fin tuple_x ⊕ Unit) + card β + 1) ^ 2) ≤ threshold_power a' 10 := by
    have h1 : card (Fin bool_flag_fin4) + card (Fin tuple_x ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin bool_flag_fin4) + card (Fin tuple_x ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = threshold_power a' 3 := by rw [threshold_power]; ring
      _ ≤ threshold_power a' 10 := function_monotone_in_k a' (by norm_num)
  have h_aeval_ne_zero : witt_vector_bound (𝒢'.z.val ∘ F) (𝒢'.row_at_label (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.row_at_label u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine germ_bound_monotone_decreasing (bound_result_2.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.row_at_label (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.row_at_label u'' F) 1 0 1 b_prime_decomposition _ _ le_rfl (by simp) (by simp [h_scaling_equiv]) (by simp) h_implication_3) ?_
    have hc : tuple_x + 2 ≤ 2 * r := by simpa using h_last_component_15.rank.2
    have log_sum_bound : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      local_smoothness.trans (by simpa using mul_le_mul_of_nonneg_left frobenius_twist_evaluation.2 (by norm_num : (0 : ℝ) ≤ 2))
    have h_left_kernel_6 := left_kernel_of_one_minus_eps _ h_cast_left
    have := germ_inequality_with_min_lambda (G := G) (Λ := Λ) hr hc ha0 hk log_sum_bound (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin bool_flag_fin4) + card (Fin tuple_x ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at h_left_kernel_6 ⊢; linarith)
    push_cast at this ⊢
    linarith
  
  have h_commutator_cond : 𝒢'.fundamental_strip a' X' L₂ (A * L₂) J :=
    (nested_result a' L₂ (A * L₂) h_s_le_a (h_a_le_l_2.trans le_add_right_2) (h_distance.trans_le le_add_right_2)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((function_monotone_in_k a' (by norm_num)).trans h_cost_bound_2) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ threshold_power a' 1 := le_pow_base le_rfl
    have h2 : r * R ≤ threshold_power a' 1 * threshold_power a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact left_kernel_of_one_minus_eps _ (h2.trans ((tower_add_split a' 1 1).symm.le.trans (function_monotone_in_k a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := h_det_norm_lower_bound
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (left_kernel_of_one_minus_eps 0 (Nat.zero_le _))
  have h_bounded_by_iterate_2 : 𝒢'.bounded_by_iterate_transcendence_lift_instances a' X' L₂ J F := by
    refine ⟨h_main_20, ?_⟩
    rw [Fintype.sum_sum_type]
    refine sum_bound_by_scaled_j j_squared_eq_neg_one ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using frobenius_twist_evaluation.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using f_exists m
  have hDF : LinearIndependent ℚ (𝒢'.row_at_label 𝒢'.D F).row :=
    linear_independence_from_wronskian hr_applied h_reg_cond h_val_compat_4 h_card_le_aprime (germ_derivation_independent_embedding hr_applied 𝒢' hX') h_independent_pair (fun l => (h_ring l).1)
      (fun i => h_b_prime _) h_linear_independent_3
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin bool_flag_fin4)) b_prime_decomposition).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize b_prime_decomposition z = w
      rcases w with w | w <;> rfl
  have germ_base_hyp : 𝒢'.germ_base_hypothesis a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨h_bounded_by_iterate_2, hDF, ⟨hΦ₂ ▸ derivation_family_reindex h_indep_pair_9 e₂ e₂.injective, ?_⟩, h_last_component_15.span_kernel_image⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set lift_upper_half_plane := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), bool_flag_fin4, card ((Fin tuple_x ⊕ Unit) ⊕ β), F ∘ lift_upper_half_plane, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using h_last_component_15.rank.1, h_commutator_cond, germ_condition_reindexing_invariance lift_upper_half_plane germ_base_hyp, ?_⟩
  have h1 : 𝒢'.row_at_label (b ∘ Sum.inl ∘ Sum.inl) (F ∘ lift_upper_half_plane) = (𝒢'.row_at_label (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id lift_upper_half_plane := rfl
  have h2 : 𝒢'.row_at_label u'' (F ∘ lift_upper_half_plane) = (𝒢'.row_at_label u'' F).submatrix id lift_upper_half_plane := rfl
  unfold Germ.germ_height_bound
  rw [h1, h2]
  exact reindexing_invariance_valuation_derivation_germ_bounds bound_result_2 lift_upper_half_plane h_aeval_ne_zero

end bounded_height_framework_2.V.height_bound_roth_theorem
