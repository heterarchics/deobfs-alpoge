module
public import Proofs.derivation_span_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open Fintype (card)

private lemma implies_nonneg_height_bound_roth_theorem {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b : ℝ}
    (hW : submodule_bounded_height W b) : 0 ≤ b := by
  obtain ⟨m, B, -, -, hB⟩ := hW
  exact le_trans (by unfold matrix_log_height; exact logHeight_nonneg _) hB

private lemma monotone_upper_height_bound_roth_theorem {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b b' : ℝ}
    (hW : submodule_bounded_height W b) (hb : b ≤ b') : submodule_bounded_height W b' := by
  obtain ⟨m, B, h1, h2, h3⟩ := hW
  exact ⟨m, B, h1, h2, h3.trans hb⟩

private lemma bot_nonneg {ν : Type} [Fintype ν] {b : ℝ} (hb : 0 ≤ b) :
    submodule_bounded_height (⊥ : Submodule ℚ (ν → ℚ)) b := by
  refine ⟨0, 0, linearIndependent_empty_type, ?_, ?_⟩
  · simp [Set.range_eq_empty]
  · unfold matrix_log_height
    rw [logHeight_eq_zero_of_subsingleton]
    exact hb

private lemma iterated_deriv_zero_is_bot (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) :
    𝒢.germ_rational_submodule v Ψ 0 = ⊥ := by
  unfold Germ.germ_rational_submodule
  simp

private lemma iterated_deriv_monotone (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    {i j : ℕ} (hij : i ≤ j) : 𝒢.germ_rational_submodule v Ψ i ≤ 𝒢.germ_rational_submodule v Ψ j := by
  unfold Germ.germ_rational_submodule
  apply Submodule.span_mono
  rintro x ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ hij, rfl⟩

private lemma deriv_one_contains_val (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) : 𝒢.z.val ∘ Ψ ∈ 𝒢.germ_rational_submodule v Ψ 1 :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

private lemma reindex_height_bound_roth_theorem (𝒢 : Germ ℚ) {ι ι' κ ν : Type} [Fintype ν] (g : ι → 𝒢.K)
    (F : ι' → 𝒢.K) (e : ι → ι') (he : ∀ k, F (e k) = g k) (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) (j : ℕ) (hg : 𝒢.germ_basis_condition g v Ψ j) : 𝒢.germ_basis_condition F v Ψ j := by
  intro w
  obtain ⟨m, b, Q, h1, h2, h3, h4, h5⟩ := hg w
  refine ⟨m, b, Q, h1, h2, h3, fun i l => ?_, h5⟩
  obtain ⟨k, c, hk, hw⟩ := h4 i l
  exact ⟨e k, c, by rw [he]; exact hk, by rw [he]; exact hw⟩

private lemma mono_submodule_stabilizes {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (O : ℕ → Submodule ℚ V) (hmono : ∀ i j, i ≤ j → O i ≤ O j) (h1 : O 1 ≠ ⊥) :
    ∃ j, 1 ≤ j ∧ j ≤ Module.finrank ℚ V ∧ O j = O (j + 1) := by
  by_contra hno
  push Not at hno
  have key : ∀ t, t ≤ Module.finrank ℚ V → t + 1 ≤ Module.finrank ℚ (O (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.mp h)
    | succ t ih =>
      intro ht
      have hlt : O (t + 1) < O (t + 1 + 1) :=
        lt_of_le_of_ne (hmono _ _ (by omega)) (hno (t + 1) (by omega) ht)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (O (Module.finrank ℚ V + 1))
  omega

private lemma four_a_plus_eight_le_two_pow (A : ℕ) (hA : 4 ≤ A) : 4 * A + 8 ≤ 2 ^ (A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [pow_succ]
    linarith

private lemma hundred_a_four_lt_J (A L' X : ℕ) (J : ℝ) (hA : 4 ≤ A) (a_jl_decomposition : A ≤ L') (hX : 2 ≤ X)
    (left_kernel_of_one_minus_eps : ((2 ^ size L' : ℕ) : ℝ) * Real.log X ≤ J) : 100 * (A : ℝ) ^ 4 < J := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 4 * A + 8 ≤ 2 ^ (A + 1) := four_a_plus_eight_le_two_pow A hA
  have h3 : 2 ^ (A + 1) ≤ 2 ^ 2 ^ A := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ 2 ^ A ≤ size L' := by
    unfold size
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) a_jl_decomposition)
  have h5 : 200 * A ^ 4 ≤ 2 ^ size L' := by
    calc 200 * A ^ 4 ≤ 2 ^ 8 * (2 ^ A) ^ 4 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1.le 4)
      _ = 2 ^ (4 * A + 8) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (le_trans h2 (h3.trans h4))
  have h_log_two_nonneg : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_log_x_ge_one : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have reduction_coordinate_height_dichotomy : 200 * (A : ℝ) ^ 4 ≤ ((2 ^ size L' : ℕ) : ℝ) := by exact_mod_cast h5
  have h_num_ne_zero : (0 : ℝ) < A := by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have h7 : 200 * (A : ℝ) ^ 4 * Real.log X ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by linarith)) left_kernel_of_one_minus_eps
  have z_sub_x_ne_zero : 100 * (A : ℝ) ^ 4 < 200 * A ^ 4 * Real.log X := by nlinarith [pow_pos h_num_ne_zero 4]
  linarith

private lemma exponential_bound_n_delta (A n h k r : ℕ) (J : ℝ) (hA : 16 ≤ A) (hn : 2 ≤ n) (hnA : n ≤ A) (hh : h ≤ A)
    (transition_matrix_existence : 0 < k) (hk : k ≤ A) (hr : r ≤ A) (left_kernel_of_one_minus_eps : 100 * (A : ℝ) ^ 4 < J) :
    0 ≤ Real.log n + r * Real.log 12 ∧
      (k : ℝ) * ((2 * h * k + 1) * (Real.log n + r * Real.log 12) + 2 * n) < J ∧
      3 * (n : ℝ) ^ 2 ≤ J ∧ Real.log n + r * Real.log 12 < J / k := by
  have h_coeff_bounded_2 : (16 : ℝ) ≤ A := by exact_mod_cast hA
  have hnR : (n : ℝ) ≤ A := by exact_mod_cast hnA
  have n_ge_two : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h_valuation_subring : (h : ℝ) ≤ A := by exact_mod_cast hh
  have h_k_le_d : (k : ℝ) ≤ A := by exact_mod_cast hk
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast transition_matrix_existence
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := by linarith
  have log_le_log_height : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have h_log_nonneg_20 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have log_12_le_12 : Real.log 12 ≤ 12 := Real.log_le_self (by norm_num)
  have h_log_nonneg_9 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  generalize hS : Real.log n + r * Real.log 12 = S
  have hS0 : 0 ≤ S := hS ▸ add_nonneg h_log_nonneg_20 (mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_9)
  have hSA : S ≤ 13 * A := by
    have := mul_le_mul hrR log_12_le_12 h_log_nonneg_9 h_poly_coeff_nonneg
    linarith
  have hA2 : (A : ℝ) ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have homogeneous_ideal_mem : (0 : ℝ) ≤ A ^ 4 := by positivity
  have v_le_bound_expr : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) < J := by
    have e0 : (h : ℝ) * k ≤ A * A := mul_le_mul h_valuation_subring h_k_le_d (Nat.cast_nonneg _) h_poly_coeff_nonneg
    have e1 : (2 * h * k + 1 : ℝ) ≤ 2 * A * A + 1 := by linarith only [e0]
    have e2 : (2 * h * k + 1 : ℝ) * S ≤ (2 * A * A + 1) * (13 * A) :=
      mul_le_mul e1 hSA hS0 (by positivity)
    have phi_preserves_sum_condition : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) ≤ A * ((2 * A * A + 1) * (13 * A) + 2 * A) :=
      mul_le_mul h_k_le_d (by linarith only [e2, hnR]) (by positivity) h_poly_coeff_nonneg
    have bounded_rational_projection_from_linear_map : (A : ℝ) * ((2 * A * A + 1) * (13 * A) + 2 * A) = 26 * A ^ 4 + 15 * A ^ 2 := by ring
    linarith only [phi_preserves_sum_condition, bounded_rational_projection_from_linear_map, hA2, homogeneous_ideal_mem, left_kernel_of_one_minus_eps]
  refine ⟨hS0, v_le_bound_expr, ?_, ?_⟩
  · have : (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by gcongr
    linarith only [this, hA2, homogeneous_ideal_mem, left_kernel_of_one_minus_eps]
  · rw [lt_div_iff₀ h_k_pos]
    have bounded_height_and_index_main_implication : (k : ℝ) * S ≤ k * ((2 * h * k + 1) * S + 2 * n) := by
      apply mul_le_mul_of_nonneg_left _ h_k_pos.le
      have : 0 ≤ (2 * h * k : ℝ) * S := by positivity
      linarith only [this, n_ge_two]
    linarith only [bounded_height_and_index_main_implication, v_le_bound_expr]

theorem implication_chain_8_2 : implication_chain_main_dichotomy := by
  intro hD hr_applied hIB orbit_separation term_hsghie hSR 𝒢 a a' k h j₀ X L r J ι ν _ _ f v Ψ hk hka ha' sieve_bound hhk h_bound_mono_exp frobenius_twist_evaluation
    h_indep_pair_7 hli hcomm h_card_bound_30 mul_le_mul_bound
  classical
  obtain ⟨hsA, a_jl_decomposition, l_pos, hX2, -⟩ := id h_bound_mono_exp
  obtain ⟨h_dl_witness, hDL⟩ := (hr_applied ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_bound_mono_exp
  have h_j_lower_bound : 1 ≤ j₀ := by omega
  have house_pow_le_pow_house : 1 ≤ j₀ ^ r := Nat.one_le_pow _ _ h_j_lower_bound
  have hn2 : 2 ≤ card ν := by omega
  have h_bound_111 : 1 ≤ card ν ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hnA : card ν ≤ a' := h_card_bound_30.1
  have pow_k_eq_16 : 16 * (h + 1) ≤ 16 * card ν ^ 6 * (h + 1) := by
    calc 16 * (h + 1) = 16 * 1 * (h + 1) := by ring
      _ ≤ 16 * card ν ^ 6 * (h + 1) := by gcongr
  have x_minus_base : h ≤ a' := by omega
  have h_mul_le_mul_24 : k ≤ a' := by omega
  have a_lower_bound : 16 ≤ a' := by omega
  have hnn : card ν ≤ card ν ^ 6 := by
    calc card ν = card ν ^ 1 := (pow_one _).symm
      _ ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have reduction_coordinate_height_dichotomy : 16 * card ν ^ 6 ≤ 16 * card ν ^ 6 * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnlt : card ν < a' := by omega
  have h_odd_integer_exists : 4 * card ν ^ 4 ≤ a' := by
    have : card ν ^ 4 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have r_le_a_prime : r ≤ a' := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have := frobenius_twist_evaluation.1.1
    omega
  have height_bound_3 : ∀ i ≤ 6, threshold_power a' i ≤ threshold_power a' 6 := fun i hi => by
    unfold threshold_power
    exact Nat.pow_le_pow_right (by omega) hi
  have cost_sum_bound : threshold_power a' 5 + threshold_power a' 2 ≤ threshold_power a' 6 := by
    unfold threshold_power
    generalize hB' : 1000 * (a' + 1) = B
    have hB : 2 ≤ B := by omega
    have linear_bound_sq : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc B ^ 5 + B ^ 2 ≤ B ^ 5 * 2 := by omega
      _ ≤ B ^ 5 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 6 := (pow_succ B 5).symm
  have ready : ∀ c k₁, c + threshold_power a' k₁ ≤ threshold_power a' 6 → 𝒢.valuation_compatibility_state_machine_expansion a' X (L + c) k₁ := fun c k₁ hc =>
    (hDL a' (L + c) (L + c) hsA (by omega) (by omega)).2.1 k₁ (by omega)
  have h_det_norm_lower_bound : 100 * (a' : ℝ) ^ 4 < J :=
    hundred_a_four_lt_J a' (L + threshold_power a' 6) X J (by omega) (by omega) hX2 h_dl_witness
  clear h_dl_witness
  have prop_preserved_equiv : 𝒢.valuation_compatibility_state_machine_expansion a' X L 5 := by simpa using ready 0 5 (by simpa using height_bound_3 5 (by norm_num))
  have r_ge_four : 𝒢.valuation_compatibility_state_machine_expansion a' X L 4 := by simpa using ready 0 4 (by simpa using height_bound_3 4 (by norm_num))
  have h_val_compat_8 : 𝒢.valuation_compatibility_state_machine_expansion a' X (L + threshold_power a' 5) 2 := ready _ 2 cost_sum_bound
  have cost_bound : threshold_power a' 5 ≤ threshold_power a' 6 := height_bound_3 5 (by norm_num)
  clear hDL height_bound_3 cost_sum_bound ready
  have monotone_conditions : ∀ L₀ L₁ g, L₀ ≤ L₁ → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₀ g → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ g := fun L₀ L₁ g hL hg =>
    (hr_applied ℚ 𝒢 a' X L₀).1 X L₁ g (by omega) le_rfl hL hg
  have term_dgsrdp : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (Ψ l) := fun l => (h_card_bound_30.2 l).1
  have h_index_3 := (hIB 𝒢 a' X L (card ν + 1) (Fin r) ν v Ψ r_ge_four hnA (by omega) h_indep_pair_7 term_dgsrdp).1
  have : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
  have has_fderiv_at : 𝒢.z.val ∘ Ψ ≠ 0 := fun h0 =>
    (h_card_bound_30.2 (Classical.arbitrary ν)).2 (congrFun h0 (Classical.arbitrary ν))
  obtain ⟨hS0, v_le_bound_expr, inequality_bound_result, h_intro_25⟩ := exponential_bound_n_delta a' (card ν) h k r J a_lower_bound hn2 hnA x_minus_base hk h_mul_le_mul_24 r_le_a_prime h_det_norm_lower_bound
  have h_alg_indep_apply : 0 ≤ (card ν : ℝ) * h * J + card ν ^ 2 := by
    have : 0 < J := by linarith only [inequality_bound_result, show (0:ℝ) < card ν ^ 2 by positivity]
    positivity
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ card ν,
      (∀ i ≤ j, submodule_bounded_height (𝒢.germ_rational_submodule v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2)) →
      ¬ 𝒢.germ_extension_condition a' X (L + threshold_power a' 6) J f v (J / k) →
      submodule_bounded_height (𝒢.germ_rational_submodule v Ψ (j + 1)) ((card ν : ℝ) * h * J + card ν ^ 2) ∧
        𝒢.germ_rational_submodule v Ψ (j + 1) ≠ ⊤ := by
    intro j hj hS hno
    have hch := fun i : Fin (j + 1) => orbit_separation 𝒢 a' X L i ((card ν : ℝ) * h * J + card ν ^ 2)
      (Fin r) ν v Ψ prop_preserved_equiv h_odd_integer_exists (by have := i.isLt; omega) h_indep_pair_7 term_dgsrdp (hS i (by have := i.isLt; omega))
    choose N g hgU g_le_poly_bound g_plus_two_le_error using hch
    let e := Fintype.equivFin (Σ i : Fin (j + 1), Fin (N i))
    let f' : Fin (card (Σ i : Fin (j + 1), Fin (N i))) → 𝒢.K := fun m => g (e.symm m).1 (e.symm m).2
    have hcard : card (Σ i : Fin (j + 1), Fin (N i)) ≤ (j + 1) * (4 * card ν ^ 4) := by
      rw [Fintype.card_sigma]
      calc ∑ i, card (Fin (N i)) ≤ ∑ _i : Fin (j + 1), 4 * card ν ^ 4 :=
            Finset.sum_le_sum fun i _ => (hgU i).1
        _ = (j + 1) * (4 * card ν ^ 4) := by simp
    have h_antidiag_card_bound : card (Σ i : Fin (j + 1), Fin (N i)) ≤ 8 * card ν ^ 5 := by
      have bounded_rational_projection_from_linear_map : (j + 1) * (4 * card ν ^ 4) ≤ (2 * card ν) * (4 * card ν ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have bounded_height_and_index_main_implication : 2 * card ν * (4 * card ν ^ 4) = 8 * card ν ^ 5 := by ring
      omega
    have diff_continuous : ∀ x, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a' 5) (Sum.elim f f' x) := by
      rintro (l | m)
      · exact monotone_conditions _ _ _ (by omega) (frobenius_twist_evaluation.1.2 l).1
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).1
    have h_val_ne_zero_5 : ∀ x, 𝒢.z.val (Sum.elim f f' x) ≠ 0 := by
      rintro (l | m)
      · exact (frobenius_twist_evaluation.1.2 l).2
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).2
    have j_squared_eq_neg_one : 0 ≤ J := by linarith only [inequality_bound_result, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
    have h_bounded_by_iterate_2 : 𝒢.bounded_by_iterate_transcendence_lift_instances a' X (L + threshold_power a' 6) J (Sum.elim f f') := by
      refine ⟨⟨?_, fun x => ⟨monotone_conditions _ _ _ (by omega) (diff_continuous x), h_val_ne_zero_5 x⟩⟩, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_fin]
        have := frobenius_twist_evaluation.1.1
        have : card ν ^ 5 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · rw [Fintype.sum_sum_type]
        have h1 := frobenius_twist_evaluation.2
        have h2 : ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) *
            ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) := by
          calc ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ ∑ _m : Fin (card (Σ i : Fin (j + 1), Fin (N i))),
                ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) :=
                Finset.sum_le_sum fun m _ => g_le_poly_bound (e.symm m).1 (e.symm m).2
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc : (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) ≤ 8 * card ν ^ 5 := by
          exact_mod_cast h_antidiag_card_bound
        have valuation_subring_integral : (0 : ℝ) ≤ card ν * h * J + card ν ^ 2 + 5 * card ν ^ 3 := by positivity
        have p1 := mul_le_mul_of_nonneg_right hc valuation_subring_integral
        have main_composite_result_height_bounds : (16 : ℝ) * card ν ^ 6 * (3 * card ν ^ 2) ≤ 16 * card ν ^ 6 * J :=
          mul_le_mul_of_nonneg_left inequality_bound_result (by positivity)
        have primrec2_pair_fst : (card ν : ℝ) ^ 7 ≤ card ν ^ 8 :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card ν by omega)) (by norm_num)
        have primrec2_const_second : (0 : ℝ) ≤ card ν ^ 6 * h * J := by positivity
        have a_plus_bound_le_a_prime : (a : ℝ) + 16 * card ν ^ 6 * (h + 1) ≤ a' := by exact_mod_cast ha'
        have mul_le_mul_right_2 := mul_le_mul_of_nonneg_right a_plus_bound_le_a_prime j_squared_eq_neg_one
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
        linarith only [h1, h2, p1, main_composite_result_height_bounds, primrec2_pair_fst, primrec2_const_second, mul_le_mul_right_2]
    have h_germ_basis : ∀ i ≤ j, 𝒢.germ_basis_condition (Sum.elim f f') v Ψ i := by
      intro i hi
      refine reindex_height_bound_roth_theorem 𝒢 (g ⟨i, by omega⟩) (Sum.elim f f')
        (fun p => Sum.inr (e ⟨⟨i, by omega⟩, p⟩)) (fun p => ?_) v Ψ i (g_plus_two_le_error ⟨i, by omega⟩)
      simp only [f', Sum.elim_inr]
      rw [Equiv.symm_apply_apply]
    have lin_indep_row_2 : LinearIndependent ℚ (𝒢.row_at_label v (Sum.elim f f')).row := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : ι → ι ⊕ _))
      exact hli
    rcases hD (ι ⊕ Fin (card (Σ i : Fin (j + 1), Fin (N i)))) (Fin r) (𝒢.z.val ∘ Sum.elim f f')
      (𝒢.row_at_label v (Sum.elim f f')) (Real.exp (J / k)) (fun x => h_val_ne_zero_5 x) lin_indep_row_2 (Real.exp_pos _)
      with h_finite_dim_field | hSB
    · exact (hno ⟨_, f', h_bounded_by_iterate_2, h_finite_dim_field⟩).elim
    have h_analytic_8 : ∀ x, Sum.elim f f' x ∈ 𝒢.z.A ∧ 𝒢.z.val (Sum.elim f f' x) ≠ 0 ∧
        ∀ i, v i (Sum.elim f f' x) ∈ 𝒢.z.A := fun x =>
      ⟨(diff_continuous x).1, h_val_ne_zero_5 x, fun i => ((hr_applied ℚ 𝒢 a' X (L + threshold_power a' 5)).2.2.2.2.2.1 _ (v i) h_val_compat_8
        (diff_continuous x) fun t => monotone_conditions _ _ _ (by omega) (h_indep_pair_7.2 i t)).1⟩
    have fold_derivations_mem : ∀ ℓ : List (Fin r), ℓ.length ≤ j → ∀ l, fold_derivations v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ hℓ l => (h_index_3 ℓ (by omega) l).1
    obtain ⟨p, hp, h_bound_16⟩ := term_hsghie 𝒢 j _ (Fin r) ν (Sum.elim f f') v Ψ
      (12 ^ card (Fin r) / Real.exp (J / k)) h_analytic_8 fold_derivations_mem h_germ_basis (by positivity) hcomm has_fderiv_at hSB
    have quadratic_form_real_part_nonnegativity : (card ν : ℝ) ≠ 0 := by exact_mod_cast (show card ν ≠ 0 by omega)
    have nonvanishing_log_representation : Real.log (card ν * (12 ^ card (Fin r) / Real.exp (J / k))) =
        (Real.log (card ν) + r * Real.log 12) - J / k := by
      rw [Fintype.card_fin, Real.log_mul quadratic_form_real_part_nonnegativity (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [nonvanishing_log_representation] at h_bound_16
    have hm : Module.finrank ℚ (𝒢.germ_rational_submodule v Ψ (j + 1)) ≤ card ν :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
    have hlh : (Module.finrank ℚ (𝒢.germ_rational_submodule v Ψ (j + 1)) : ℝ) * logHeight (𝒢.z.val ∘ Ψ) ≤
        card ν * (h * J) := by
      calc _ ≤ (Module.finrank ℚ (𝒢.germ_rational_submodule v Ψ (j + 1)) : ℝ) * (h * J) :=
            mul_le_mul_of_nonneg_left mul_le_mul_bound (Nat.cast_nonneg _)
        _ ≤ card ν * (h * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have hpS : (p : ℝ) * (Real.log (card ν) + r * Real.log 12 - J / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [h_intro_25])
    refine ⟨monotone_upper_height_bound_roth_theorem h_bound_16 (by linarith only [hlh, hpS]), fun htop => ?_⟩
    have hmn : Module.finrank ℚ (𝒢.germ_rational_submodule v Ψ (j + 1)) = card ν := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hp' := hp j₀
    rw [hmn, Fintype.card_fin] at hp'
    have h2p : card ν * (2 * h * k + 1) ≤ 2 * p := by
      have nonzero_weight_existence_main_implication_chains_2 : card ν ≤ 2 * (card ν - j₀ ^ r) := by
        generalize j₀ ^ r = t at sieve_bound ⊢
        omega
      calc card ν * (2 * h * k + 1) ≤ card ν * j₀ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhk)
        _ ≤ 2 * (card ν - j₀ ^ r) * j₀ := Nat.mul_le_mul_right _ nonzero_weight_existence_main_implication_chains_2
        _ = 2 * ((card ν - j₀ ^ r) * j₀) := by ring
        _ ≤ 2 * p := Nat.mul_le_mul_left _ hp'
    have hnn := implies_nonneg_height_bound_roth_theorem h_bound_16
    rw [hmn] at hnn
    have hnpos : (0 : ℝ) < card ν := by exact_mod_cast (show 0 < card ν by omega)
    have h_card_bound_33 : (card ν : ℝ) * (2 * h * k + 1) ≤ 2 * p := by exact_mod_cast h2p
    generalize h_s_def_3 : Real.log (card ν) + r * Real.log 12 = S at hnn h_intro_25 v_le_bound_expr
    have hc : 0 < J / k - S := by linarith only [h_intro_25]
    have h1 : (p : ℝ) * (J / k - S) ≤ card ν * h * J + card ν ^ 2 := by
      have := mul_le_mul_of_nonneg_left mul_le_mul_bound (Nat.cast_nonneg (card ν))
      linarith only [hnn, this]
    have h3 : (card ν : ℝ) * (2 * h * k + 1) * (J / k - S) ≤ 2 * (card ν * h * J + card ν ^ 2) := by
      have := mul_le_mul_of_nonneg_right h_card_bound_33 hc.le
      linarith only [this, h1]
    have h4 : (2 * h * k + 1) * (J / k - S) ≤ 2 * h * J + 2 * card ν := by
      have h_weight_3 : (card ν : ℝ) * ((2 * h * k + 1) * (J / k - S)) ≤
          card ν * (2 * h * J + 2 * card ν) := by
        linarith only [h3]
      exact le_of_mul_le_mul_left h_weight_3 hnpos
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h4 h_k_pos.le
    have h_inv_k_le_h_j : (k : ℝ) * (J / k) = J := by field_simp
    have h5 : (k : ℝ) * ((2 * h * k + 1) * (J / k - S)) =
        (2 * h * k + 1) * (k * (J / k)) - k * (2 * h * k + 1) * S := by
      ring
    rw [h_inv_k_le_h_j] at h5
    linarith only [reduction_coordinate_height_dichotomy, h5, v_le_bound_expr]
  by_cases hSA : 𝒢.germ_extension_condition a' X (L + threshold_power a' 6) J f v (J / k)
  · exact Or.inl hSA
  right
  have derivation_coefficient_uniqueness : ∀ j ≤ card ν, ∀ i ≤ j,
      submodule_bounded_height (𝒢.germ_rational_submodule v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2) ∧ 𝒢.germ_rational_submodule v Ψ i ≠ ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [iterated_deriv_zero_is_bot]
      exact ⟨bot_nonneg h_alg_indep_apply, bot_ne_top⟩
    | succ j ih =>
      intro hj i hi
      have IH := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · exact IH i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact step j (by omega) (fun i hi => (IH i hi).1) hSA
  have h1 : 𝒢.germ_rational_submodule v Ψ 1 ≠ ⊥ := fun h0 => by
    have := deriv_one_contains_val 𝒢 v Ψ
    rw [h0, Submodule.mem_bot] at this
    exact has_fderiv_at this
  obtain ⟨j, hj1, hjn, h_witt_eval_idiom⟩ := mono_submodule_stabilizes (fun j => 𝒢.germ_rational_submodule v Ψ j)
    (fun i j hij => iterated_deriv_monotone 𝒢 v Ψ hij) h1
  rw [Module.finrank_fintype_fun_eq_card] at hjn
  obtain ⟨h_coefficient, hTop⟩ := derivation_coefficient_uniqueness j hjn j le_rfl
  obtain ⟨y, hy0, hsum, hy⟩ := hSR 𝒢 a' X L j _ (Fin r) ν v Ψ prop_preserved_equiv hnA (by omega) (by omega) h_indep_pair_7
    term_dgsrdp h_coefficient h_witt_eval_idiom hTop
  refine ⟨y, hy0, hsum, fun l =>
    ⟨monotone_conditions _ _ _ (by omega) (hy l).1, (hy l).2.1.trans ?_, (hy l).2.2⟩⟩
  push_cast
  linarith only [inequality_bound_result, show (0 : ℝ) ≤ card ν ^ 2 by positivity]

end bounded_height_framework_2.V.height_bound_roth_theorem
