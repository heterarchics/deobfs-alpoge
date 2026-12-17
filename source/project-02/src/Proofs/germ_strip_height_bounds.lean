module
public import Proofs.germ_inductive_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup

namespace germ_strip_height_bounds

lemma germ_bound_monotone_decreasing {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : G' ≤ G) (hg : witt_vector_bound x V U G) : witt_vector_bound x V U G' := by
  obtain ⟨o, hf, hG, ho⟩ := hg
  exact ⟨o, hf, h.trans hG, ho⟩

lemma binom_mono {a b : ℕ} (k : ℕ) (h : a ≤ b) : threshold_power a k ≤ threshold_power b k :=
  Nat.pow_le_pow_left (by omega) k

lemma germ_J_nonneg {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.commutator_square_condition a X L L' J) : 0 ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hm

lemma germ_widen_params_germ_strip_height_bounds_2 (field_ext_intro : germ_closure_properties_height_bound_roth_theorem_2) {𝒢 : Germ ℚ} {a X L L' a₁ L₁ L₁' : ℕ} {J : ℝ}
    (h : 𝒢.commutator_square_condition a X L L' J) (hs : 𝒢.s ≤ a₁) (ha : a₁ ≤ L₁) (hL : 0 < L₁) (hL' : L₁' ≤ L') :
    𝒢.commutator_square_condition a₁ X L₁ L₁' J :=
  (((field_ext_intro ℚ 𝒢 a X L).2.2.2.2.2.2 L' J h).2 a₁ L₁ L₁' hs ha hL).1 hL'

lemma germ_widen_params_germ_strip_height_bounds_3 (field_ext_intro : germ_closure_properties_height_bound_roth_theorem_2) {𝒢 : Germ ℚ} {a a₂ X L L₂ : ℕ} {J : ℝ} {ι β : Type} [Fintype ι]
    [Fintype β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (ha : a ≤ a₂) (hL : L ≤ L₂) (hX : 1 ≤ X) (left_kernel_of_one_minus_eps : 0 ≤ J) (h : 𝒢.germ_base_hypothesis a X L J f v u) :
    𝒢.germ_base_hypothesis a₂ X L₂ J f v u := by
  obtain ⟨⟨⟨hc, hf⟩, hsum⟩, hli, ⟨⟨tendsto_v, coord_i_le_k_sq⟩, hcard⟩, hinv⟩ := h
  have mono : ∀ g, 𝒢.is_wth_power_form X L g → 𝒢.is_wth_power_form X L₂ g := fun g hg => (field_ext_intro ℚ 𝒢 a X L).1 X L₂ g hX le_rfl hL hg
  refine ⟨⟨⟨hc.trans ha, fun l => ⟨mono _ (hf l).1, (hf l).2⟩⟩, hsum.trans ?_⟩, hli,
    ⟨⟨tendsto_v, fun b i => mono _ (coord_i_le_k_sq b i)⟩, hcard⟩, hinv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) left_kernel_of_one_minus_eps

lemma germ_sum_elim (h_defect_term_2 : submatrix_bound_and_trivial_cases) {𝒢 : Germ ℚ} {ι β : Type} [Fintype β] [DecidableEq β] {r m : ℕ}
    (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) {G : ℝ}
    (h : 𝒢.germ_height_bound f v u G) : 𝒢.germ_height_bound (Sum.elim f f') v u G :=
  h_defect_term_2.1 ι (ι ⊕ Fin m) (Fin r) (Fin r) β β (𝒢.z.val ∘ Sum.elim f f') Sum.inl (𝒢.row_at_label v f) (𝒢.row_at_label u f)
    (𝒢.row_at_label v (Sum.elim f f')) (𝒢.row_at_label u (Sum.elim f f')) 1 0 1 (Equiv.refl β) G G le_rfl
    (by rw [Matrix.one_mul]; rfl) (by rw [Matrix.zero_mul, zero_add, Matrix.one_mul]; rfl) (by simp) h

lemma linear_indep_preserved_under_sum_elim {𝒢 : Germ ℚ} {ι : Type} {m : ℕ} (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K)
    (h : LinearIndependent ℚ (𝒢.row_at_label 𝒢.D f).row) : LinearIndependent ℚ (𝒢.row_at_label 𝒢.D (Sum.elim f f')).row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ Sum.inl) h

lemma J_over_a_prime_le_bound {n r k : ℕ} {J : ℝ} (hr : r ≤ n) (left_kernel_of_one_minus_eps : 0 ≤ J) :
    ((n : ℝ) + 2) ^ 2 * J / k ≤
      (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k + min (-(J / k)) (r * -(J / k)) - 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg left_kernel_of_one_minus_eps (Nat.cast_nonneg k)
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have exists_orthogonal_nilpotent_element : -((r : ℝ) + 1) * (J / k) ≤ min (-(J / k)) (r * -(J / k)) :=
    le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht]) (by nlinarith)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr') ht, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht]

lemma two_J_over_k_le_n_plus_two_sq (n k : ℕ) {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) : 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg left_kernel_of_one_minus_eps (Nat.cast_nonneg k)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht

end germ_strip_height_bounds

open germ_strip_height_bounds in
theorem main_implication_chain_two_assertion : germ_strip_height_bounds := by
  intro h_defect_term_2 field_ext_intro h_intro_var_55 h_intro_63 h_skew_product h_intro_93 n
  induction n with
  | zero => intro 𝒢 a k X L r J ι β _ _ _ f v u hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
  intro 𝒢 a k X L r J ι β _ _ _ f v u hr hk hka h_bound_mono_exp bound_mono_exp hQ
  have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  have left_kernel_of_one_minus_eps : 0 ≤ J := germ_J_nonneg h_bound_mono_exp
  have hs : 𝒢.s ≤ a := h_bound_mono_exp.1
  have l_pos : 0 < L := h_bound_mono_exp.2.2.1
  have hX : 1 ≤ X := by have := h_bound_mono_exp.2.2.2.1; omega
  set a' := up n a
  set b := up n a'
  set S := tower_exponent_bound_height_bound_roth_theorem n b ^ 4
  have h_le_trans : a ≤ a' := (h_intro_var_55.1 n n a a le_rfl le_rfl).1
  have a_le_b : a' ≤ b := (h_intro_var_55.1 n n a' a' le_rfl le_rfl).1
  have h_upper_bound_6 : up r a ≤ a' := (h_intro_var_55.1 r n a a hrn le_rfl).2.1
  have upper_bound_le_b : up r a' ≤ b := (h_intro_var_55.1 r n a' a' hrn le_rfl).2.1
  have h_lin_indep_9 : b ≤ S := (h_intro_var_55.1 n n b b le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
  have hsym : tower_exponent_bound_height_bound_roth_theorem r a' ^ 4 ≤ S :=
    Nat.pow_le_pow_left (h_intro_var_55.1 r n a' b hrn a_le_b).2.2.2.1 4
  have floor_log_pos : 0 < summand_weight n b := (h_intro_var_55.1 n n b b le_rfl le_rfl).2.2.2.2.1
  have h_a_not_in_c : a' ≤ S := a_le_b.trans h_lin_indep_9
  set L₁ := S * L with hL₁
  set L₂ := L₁ + threshold_power a' 7 with hL₂
  have h_s_le_l1 : S ≤ L₁ := Nat.le_mul_of_pos_right S l_pos
  have h_le_l2 : S ≤ L₂ := h_s_le_l1.trans (Nat.le_add_right _ _)
  have l1_pos : 0 < L₁ := by omega
  have l2_pos : 0 < L₂ := by omega
  set c := 1000 * (S + 1) with hc
  set Y := threshold_power S 13 * summand_weight n b with hY
  set A := threshold_power b 10 * summand_weight n b with hA
  have h_nonzero_conductor : summand_weight (n + 1) a = Y ^ (2 * n + 6) := rfl
  have height_bound_3 : ∀ j, threshold_power S j = c ^ j := fun j => rfl
  have hSc : S ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have h_cost_bound_9 : threshold_power b 10 ≤ c ^ 10 := (binom_mono 10 h_lin_indep_9).trans (height_bound_3 10).le
  have h_cost_bound_3 : threshold_power a' 7 ≤ c ^ 7 := (binom_mono 7 h_a_not_in_c).trans (height_bound_3 7).le
  have monomial_in_a : summand_weight n b ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hY' : Y = c ^ 13 * summand_weight n b := by rw [hY, height_bound_3]
  clear_value a' b S c Y A L₁ L₂
  subst hY' hA
  clear hY
  have h_r_bound_le_qy : 1 ≤ c ^ 13 * summand_weight n b := Nat.mul_pos (Nat.pow_pos hc1) floor_log_pos
  have h_pow_bound : c ^ 8 ≤ c ^ 13 * summand_weight n b :=
    (Nat.pow_le_pow_right hc1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ floor_log_pos)
  have h_at_a_eq_y : threshold_power b 10 * summand_weight n b ≤ c ^ 13 * summand_weight n b :=
    Nat.mul_le_mul_right _ (h_cost_bound_9.trans (Nat.pow_le_pow_right hc1 (by norm_num)))
  have l2_bound : L₂ ≤ c ^ 8 * L := by
    have h1 : S * L ≤ c ^ 7 * L := Nat.mul_le_mul_right _ (hSc.trans (Nat.le_self_pow (by norm_num) c))
    have h2 : threshold_power a' 7 ≤ c ^ 7 * L := h_cost_bound_3.trans (Nat.le_mul_of_pos_right _ l_pos)
    have h3 : 2 * (c ^ 7 * L) ≤ c ^ 8 * L := by
      calc 2 * (c ^ 7 * L) ≤ c * (c ^ 7 * L) := Nat.mul_le_mul_right _ (by omega)
        _ = c ^ 8 * L := by rw [pow_succ' c 7, mul_assoc]
    omega
  have aeval_rename_eq_3 : ∀ j, j ≤ 2 * n + 6 → (c ^ 13 * summand_weight n b) ^ j * L ≤ summand_weight (n + 1) a * L := fun j hj => by
    rw [h_nonzero_conductor]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_r_bound_le_qy hj)
  have h_commutator : 𝒢.commutator_square_condition a' X L₁ (L₁ + threshold_power a' 7) J := by
    refine germ_widen_params_germ_strip_height_bounds_2 field_ext_intro h_bound_mono_exp (hs.trans h_le_trans) (h_a_not_in_c.trans h_s_le_l1) l1_pos ?_
    rw [← hL₂]
    calc L₂ ≤ c ^ 8 * L := l2_bound
      _ ≤ (c ^ 13 * summand_weight n b) ^ 1 * L := Nat.mul_le_mul_right _ (by rw [pow_one]; exact h_pow_bound)
      _ ≤ _ := aeval_rename_eq_3 1 (by omega)
  have germ_base_hypothesis_2 : 𝒢.germ_base_hypothesis a X L₁ J f v u :=
    germ_widen_params_germ_strip_height_bounds_3 field_ext_intro le_rfl (hL₁ ▸ Nat.le_mul_of_pos_left L (by omega)) hX left_kernel_of_one_minus_eps bound_mono_exp
  rcases h_intro_63 𝒢 a a' k X L₁ r J ι β f v u hk hka h_upper_bound_6 h_commutator germ_base_hypothesis_2 with hSA | hAlg
  ·
    rw [← hL₂] at hSA
    obtain ⟨m, f', frobenius_twist_evaluation, h_finite_dim_field⟩ := hSA
    have h_germ_base_hypothesis : 𝒢.germ_base_hypothesis a' X L₂ J (Sum.elim f f') v u := by
      obtain ⟨-, hli, hbasis, hinv⟩ := germ_widen_params_germ_strip_height_bounds_3 (L₂ := L₂) field_ext_intro h_le_trans (by omega) hX left_kernel_of_one_minus_eps germ_base_hypothesis_2
      exact ⟨frobenius_twist_evaluation, linear_indep_preserved_under_sum_elim f f' hli, hbasis, hinv⟩
    have h_commutator_bound : 𝒢.commutator_square_condition b X L₂ ((threshold_power b 10 * summand_weight n b) ^ (2 * r + 3) * L₂) J := by
      refine germ_widen_params_germ_strip_height_bounds_2 field_ext_intro h_bound_mono_exp (hs.trans (h_le_trans.trans a_le_b)) (h_lin_indep_9.trans h_le_l2) l2_pos ?_
      calc (threshold_power b 10 * summand_weight n b) ^ (2 * r + 3) * L₂ ≤
            (c ^ 13 * summand_weight n b) ^ (2 * r + 3) * ((c ^ 13 * summand_weight n b) * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h_at_a_eq_y _) (l2_bound.trans (Nat.mul_le_mul_right _ h_pow_bound))
        _ = (c ^ 13 * summand_weight n b) ^ (2 * r + 3 + 1) * L := by rw [← mul_assoc, ← pow_succ]
        _ ≤ _ := aeval_rename_eq_3 _ (by omega)
    have h_min_spec : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k :=
      div_nonneg (mul_nonneg (sq_nonneg _) left_kernel_of_one_minus_eps) (Nat.cast_nonneg k)
    have hΛ : -J ≤ -(J / k) := neg_le_neg (div_le_self left_kernel_of_one_minus_eps (by exact_mod_cast hk))
    obtain ⟨𝒢', X', L', m', r', b', f'', v', u', hr', construction_property_2, germ_base_hyp, hQ'⟩ :=
      h_intro_93 𝒢 a' b k (threshold_power b 10 * summand_weight n b) X L₂ r J _ (-(J / k)) (ι ⊕ Fin m) β (Sum.elim f f') v u hk
        (hka.trans h_le_trans) upper_bound_le_b (Nat.le_mul_of_pos_right _ floor_log_pos) h_commutator_bound h_germ_base_hypothesis h_min_spec
        (germ_sum_elim h_defect_term_2 f f' v u hQ) hΛ (by rwa [neg_neg])
    have h_comm_sq_cond : 𝒢'.commutator_square_condition b X' L' (summand_weight n b * L') J :=
      germ_widen_params_germ_strip_height_bounds_2 field_ext_intro construction_property_2 construction_property_2.1 construction_property_2.2.1 construction_property_2.2.2.1 (Nat.mul_le_mul_right _ monomial_in_a)
    exact ih 𝒢' b k X' L' r' J (Fin m') (Fin b') f'' v' u' (by omega) hk (hka.trans (h_le_trans.trans a_le_b))
      h_comm_sq_cond germ_base_hyp (germ_bound_monotone_decreasing (J_over_a_prime_le_bound hrn left_kernel_of_one_minus_eps) hQ')
  ·
    rw [← hL₂] at hAlg
    have commutator_square_condition_2 : 𝒢.commutator_square_condition S X L₂ (threshold_power S 11 * L₂) J := by
      refine germ_widen_params_germ_strip_height_bounds_2 field_ext_intro h_bound_mono_exp (hs.trans (h_le_trans.trans h_a_not_in_c)) h_le_l2 l2_pos ?_
      calc threshold_power S 11 * L₂ ≤ c ^ 11 * (c ^ 8 * L) := Nat.mul_le_mul (le_of_eq (height_bound_3 11)) l2_bound
        _ = c ^ 19 * L := by rw [← mul_assoc, ← pow_add]
        _ ≤ (c ^ 13) ^ 2 * L := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
        _ ≤ (c ^ 13 * summand_weight n b) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.le_mul_of_pos_right _ floor_log_pos) 2)
        _ ≤ _ := aeval_rename_eq_3 2 (by omega)
    exact h_skew_product 𝒢 a' S k X L₂ r J ι β f v u hk (hka.trans h_le_trans) hsym commutator_square_condition_2
      (germ_widen_params_germ_strip_height_bounds_3 (L₂ := L₂) field_ext_intro h_le_trans (by omega) hX left_kernel_of_one_minus_eps germ_base_hypothesis_2) hAlg
      (germ_bound_monotone_decreasing (two_J_over_k_le_n_plus_two_sq (n + 1) k left_kernel_of_one_minus_eps) hQ)

end bounded_height_framework.V.height_bound_roth_theorem
