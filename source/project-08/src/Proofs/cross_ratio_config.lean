module

public import Proofs.quadratic_field_height_bounds_5
public import Proofs.quadratic_field_height

public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Module diophantine_approximation_height_bounds valuation_height_bounds_4.mordell_heights_and_laurent_derivatives valuation_height_bounds_4.collinear_cospherical_decomposition

private theorem encard_injective_injection {α : Type*} {S : Set α} {k : ℕ}
    (h : (k : ℕ∞) ≤ S.encard) : ∃ f : Fin k → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hcard : Nat.card T = k := by
    rw [Nat.card_coe_set_eq, ← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, hT]
  have : Finite T := hfin
  let g : Fin k ≃ T := (finCongr hcard.symm).trans (Finite.equivFin T).symm
  exact ⟨fun i => g i, Subtype.val_injective.comp g.injective, fun i => hTS (g i).2⟩

variable {K : Type} [Field K]

private theorem cross_ratio_nonzero_quadratic_field_height_bounds {a b c z : K} (hab : a ≠ b) (hac : a ≠ c) (hzb : z ≠ b)
    (coeff_complex_height_bound : z ≠ c) : row_update_pair a b c z ≠ 0 := by
  rw [row_update_pair]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hzb))
    (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 coeff_complex_height_bound))

variable [NumberField K]

private theorem real_inequality_chain_quadratic_field_height_bounds {x y p q r J C : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (hC : 0 ≤ C)
    (hx : x ≤ y + 4 * (1 + p + q + r)) (hp : p ≤ J) (hq : q ≤ J) (hr : r ≤ J)
    (hy : y ≤ (x + J) / 68 + C) : x + J ≤ 2 * C + 34 * J ∧ y ≤ J / 2 + 2 * C := by
  have h : x + J ≤ 2 * C + 34 * J := by linarith
  exact ⟨h, by linarith⟩

private def bounded_cross_ratio_config (S : Set K) (M J : ℕ) : Prop :=
  1 ≤ J ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ e : Fin M → K, distinct_nonzero_tuple e ∧
    (∀ i, e i ∈ row_update_pair a b c '' (S \ {c})) ∧ ∀ i, ht (e i) ≤ J

private theorem bounded_config_exists (hCF : mobius_transform_preserves_structure) (σ : K ≃ₐ[ℚ] K) {S : Set K} {M : ℕ}
    (hS : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard) : ∃ J, bounded_cross_ratio_config S M J := by
  obtain ⟨f, hf, bilinear_form_action_on_f_i⟩ := encard_injective_injection hS
  have kernel_nonzero {p q : Fin (M + 3)} (h : p.val ≠ q.val) : f p ≠ f q :=
    fun hpq => h (congrArg Fin.val (hf hpq))
  set a := f (Fin.natAdd M 0)
  set b := f (Fin.natAdd M 1)
  set c := f (Fin.natAdd M 2)
  have hab : a ≠ b := kernel_nonzero (by simp)
  have hac : a ≠ c := kernel_nonzero (by simp)
  have hbc : b ≠ c := kernel_nonzero (by simp)
  have hwb (i : Fin M) : f (Fin.castAdd 3 i) ≠ b := kernel_nonzero (by simp; omega)
  have hwc (i : Fin M) : f (Fin.castAdd 3 i) ≠ c := kernel_nonzero (by simp; omega)
  obtain ⟨hinj, -, -, -⟩ := hCF K σ S a b c hab hac hbc
  set e : Fin M → K := fun i => row_update_pair a b c (f (Fin.castAdd 3 i))
  refine ⟨⌈∑ i, ht (e i)⌉₊ + 1, Nat.le_add_left _ _, a, bilinear_form_action_on_f_i _, b, bilinear_form_action_on_f_i _, c, bilinear_form_action_on_f_i _, hab, hac, hbc,
    e, ⟨fun i j h => Fin.castAdd_injective _ _ (hf (hinj (Set.mem_compl_singleton_iff.2 (hwc i))
      (Set.mem_compl_singleton_iff.2 (hwc j)) h)), fun i => cross_ratio_nonzero_quadratic_field_height_bounds hab hac (hwb i) (hwc i)⟩,
    fun i => ⟨_, Set.mem_sdiff_singleton.2 ⟨bilinear_form_action_on_f_i _, hwc i⟩, rfl⟩, fun i => ?_⟩
  calc ht (e i) ≤ ∑ j, ht (e j) :=
        Finset.single_le_sum (fun j _ => height_nonneg_height_reduction_main_theorem (e j)) (Finset.mem_univ i)
    _ ≤ ⌈∑ j, ht (e j)⌉₊ := Nat.le_ceil _
    _ ≤ ((⌈∑ j, ht (e j)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _

theorem main_result_19 : main_conjecture := by
  intro h_charpoly_eval hCF h_n_ne_zero_2 B M n R C formally_smooth K _ _ σ S hK hS hB hN
  classical
  have hM3 : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard := by
    refine le_trans ?_ hN.le
    rw [bound_expression_mrc]
    exact_mod_cast (by generalize R + M ^ 4 + cardinality_bound_function (138 * C + 136) = x; omega :
      M + 3 ≤ R + M ^ 4 + cardinality_bound_function (138 * C + 136) + M + 3)
  have hex := bounded_config_exists hCF σ hM3
  obtain ⟨hJ1, a, ha, b, hb, c, hc, hab, hac, hbc, e, he, bilinear_form_action_on_e_j, h_coeff_in_filter⟩ := Nat.find_spec hex
  set J := Nat.find hex with def_j_eq
  obtain ⟨-, analyticity_hyp, h_lift_bound, h_card_avoidance⟩ := hCF K σ S a b c hab hac hbc
  have one_le_j : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have valuation_compat_3 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  obtain ⟨P, hP0, h_find_spec, hX⟩ := formally_smooth K σ _ e J hK (h_lift_bound ha hb hc hS) (h_card_avoidance B hB) he bilinear_form_action_on_e_j one_le_j h_coeff_in_filter
  refine ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, h_find_spec, ?_⟩
  set S' := row_update_pair a b c '' (S \ {c}) with hS'
  let T : Fin M × Fin M × Fin M → Set K := fun t => {z ∈ S' | (∀ i, z ≠ e i) ∧ t.1 ≠ t.2.1 ∧
    t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ht (row_update_pair (e t.1) (e t.2.1) (e t.2.2) z) ≤ (ht z + J) / 68 + C}
  have hsub : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ⊆
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧
        j ≠ l ∧ ht (row_update_pair (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C)} ∪ ⋃ t, T t := by
    rintro z ⟨h_witness_2, element_in_b⟩
    by_cases h : (∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ht (row_update_pair (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C
    · obtain ⟨h_pos_im, i, j, l, hij, zero_set_degree_bound_degree_bounds_and_linear_dependence, hjl, hχ⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨(i, j, l), h_witness_2, h_pos_im, hij, zero_set_degree_bound_degree_bounds_and_linear_dependence, hjl, hχ⟩)
    · exact Or.inl ⟨h_witness_2, element_in_b, h⟩
  have existence_special_eigenvector : ∀ t, ∀ z ∈ T t, ht z + J ≤ 2 * C + 34 * J ∧
      ht (row_update_pair (e t.1) (e t.2.1) (e t.2.2) z) ≤ J / 2 + 2 * C := by
    rintro ⟨i, j, l⟩ z ⟨-, h_pos_im, hij, zero_set_degree_bound_degree_bounds_and_linear_dependence, hjl, hχ⟩
    exact real_inequality_chain_quadratic_field_height_bounds one_le_j valuation_compat_3
      (h_charpoly_eval K _ _ _ z (he.1.ne hij) (he.1.ne zero_set_degree_bound_degree_bounds_and_linear_dependence) (he.1.ne hjl) (h_pos_im l)) (h_coeff_in_filter i) (h_coeff_in_filter j) (h_coeff_in_filter l) hχ
  have hU : (⋃ t, T t).encard ≤ ((M ^ 4 : ℕ) : ℕ∞) + (cardinality_bound_function (138 * C + 136) : ℕ∞) := by
    by_cases h1 : ∃ t, (M : ℕ∞) ≤ (T t).encard
    · refine le_add_left ?_
      obtain ⟨⟨i, j, l⟩, h_le_submodule⟩ := h1
      obtain ⟨f, hf, h_exists_11⟩ := encard_injective_injection h_le_submodule
      obtain ⟨-, -, hij, zero_set_degree_bound_degree_bounds_and_linear_dependence, hjl, -⟩ := h_exists_11 ⟨0, i.pos⟩
      obtain ⟨a', ha', hai⟩ := bilinear_form_action_on_e_j i
      obtain ⟨b', hb', hbj⟩ := bilinear_form_action_on_e_j j
      obtain ⟨c', hc', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := bilinear_form_action_on_e_j l
      rw [Set.mem_sdiff_singleton] at ha' hb' hc'
      obtain ⟨hinj, -, -, -⟩ :=
        hCF K σ S (e i) (e j) (e l) (he.1.ne hij) (he.1.ne zero_set_degree_bound_degree_bounds_and_linear_dependence) (he.1.ne hjl)
      have hJ' : bounded_cross_ratio_config S M ⌈(J : ℝ) / 2 + 2 * C⌉₊ := by
        refine ⟨Nat.ceil_pos.2 (by linarith), a', ha'.1, b', hb'.1, c', hc'.1,
          fun h => he.1.ne hij (by rw [← hai, ← hbj, h]),
          fun h => he.1.ne zero_set_degree_bound_degree_bounds_and_linear_dependence (by rw [← hai, ← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h]),
          fun h => he.1.ne hjl (by rw [← hbj, ← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h]),
          fun m => row_update_pair (e i) (e j) (e l) (f m),
          ⟨fun m m' h => hf (hinj (Set.mem_compl_singleton_iff.2 ((h_exists_11 m).2.1 l))
            (Set.mem_compl_singleton_iff.2 ((h_exists_11 m').2.1 l)) h),
            fun m => cross_ratio_nonzero_quadratic_field_height_bounds (he.1.ne hij) (he.1.ne zero_set_degree_bound_degree_bounds_and_linear_dependence) ((h_exists_11 m).2.1 j) ((h_exists_11 m).2.1 l)⟩,
          fun m => ?_, fun m => (existence_special_eigenvector (i, j, l) (f m) (h_exists_11 m)).2.trans (Nat.le_ceil _)⟩
        obtain ⟨w, hw, h_wm_formula⟩ := (h_exists_11 m).1
        rw [Set.mem_sdiff_singleton] at hw
        have w_ne_c_prime : w ≠ c' := fun h => (h_exists_11 m).2.1 l (by rw [← h_wm_formula, ← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h])
        refine ⟨w, Set.mem_sdiff_singleton.2 ⟨hw.1, w_ne_c_prime⟩, ?_⟩
        change row_update_pair a' b' c' w = row_update_pair (e i) (e j) (e l) (f m)
        rw [← hai, ← hbj, ← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, ← h_wm_formula]
        exact (analyticity_hyp a' b' c' w ha'.2 hb'.2 hc'.2 hw.2).symm
      have h_period_domain_exists : (J : ℝ) < J / 2 + 2 * C + 1 :=
        (Nat.cast_le.2 (Nat.find_min' hex hJ')).trans_lt (Nat.ceil_lt_add_one (by positivity))
      have h_support_subset : ⋃ t, T t ⊆ {z : K | ht z ≤ ((138 * C + 136 : ℕ) : ℝ)} := by
        intro z hz
        obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hz
        have := (existence_special_eigenvector t z hzt).1
        simp only [Set.mem_ofPred_eq]
        push_cast
        linarith
      exact (Set.encard_le_encard h_support_subset).trans (h_n_ne_zero_2 _ K hK)
    · push Not at h1
      refine le_add_right ?_
      calc (⋃ t, T t).encard ≤ ∑ t, (T t).encard := Set.encard_iUnion_le_of_fintype T
        _ ≤ ∑ _t : Fin M × Fin M × Fin M, (M : ℕ∞) := Finset.sum_le_sum fun t _ => (h1 t).le
        _ = ((M ^ 4 : ℕ) : ℕ∞) := by simp; ring
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (R : ℕ∞) + (((M ^ 4 : ℕ) : ℕ∞) + (cardinality_bound_function (138 * C + 136) : ℕ∞)) :=
      add_le_add hX hU
    _ ≤ bound_expression_mrc M R C := by
      rw [bound_expression_mrc]
      exact_mod_cast (by generalize M ^ 4 = x; generalize cardinality_bound_function _ = y; omega :
        R + (M ^ 4 + cardinality_bound_function (138 * C + 136)) ≤
          R + M ^ 4 + cardinality_bound_function (138 * C + 136) + M + 3)

end valuation_height_bounds_4.quadratic_field_height_bounds
