module
public import Proofs.germ_inductive_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

private theorem four_n_sq_le_two_pow_two_pow_n (n : ℕ) : 4 * n ^ 2 ≤ 2 ^ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      have h1 : n + 1 ≤ 2 * n ^ 2 := by nlinarith
      rw [h]
      calc 4 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ ≤ (4 * n ^ 2) ^ 2 := by nlinarith
        _ ≤ (2 ^ 2 ^ n) ^ 2 := Nat.pow_le_pow_left ih 2

private theorem binom_monotone {a b k l : ℕ} (hab : a ≤ b) (exists_compatible_beta : k ≤ l) : threshold_power a k ≤ threshold_power b l :=
  calc (1000 * (a + 1)) ^ k ≤ (1000 * (b + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (1000 * (b + 1)) ^ l := Nat.pow_le_pow_right (by omega) exists_compatible_beta

private theorem binomial_coefficient_positivity (a k : ℕ) : 0 < threshold_power a k := by
  unfold threshold_power
  exact pow_pos (by omega) k

private theorem le_pow_base {a k : ℕ} (hk : 0 < k) : a ≤ threshold_power a k :=
  calc a ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ k := Nat.le_self_pow hk.ne' _

private theorem g_prime_lower_bound {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ t) :
    (s + 2) ^ 2 * t + 2 * t ≤ (s + 4) ^ 2 * t - c := by
  nlinarith [mul_nonneg hs ht]

private theorem germ_bound_monotone_height_bound_roth_theorem {𝒢 : Germ ℚ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {G G' : ℝ} (h : G' ≤ G)
    (hG : 𝒢.germ_height_bound f v u G) : 𝒢.germ_height_bound f v u G' := by
  unfold Germ.germ_height_bound witt_vector_bound at *
  obtain ⟨o, ho, hle, hb⟩ := hG
  exact ⟨o, ho, h.trans hle, hb⟩

theorem main_implication_chain_three_conclusion : main_implication_chain_three_height_bound_roth_theorem := by
  intro h_defect_term_2 h_frobenius_2 field_ext_intro h_intro_var_55 h_intro_93 h_frobenius_ctx 𝒢 s a k X L J ι _ f hs hk hka h_bound_mono_exp frobenius_twist_evaluation h_ae_linear
  obtain ⟨hM, -⟩ := h_intro_var_55
  have hsa : 𝒢.s ≤ a := h_bound_mono_exp.1
  have h_a_le_l : a ≤ L := h_bound_mono_exp.2.1
  have hL : 0 < L := h_bound_mono_exp.2.2.1
  have hX : 2 ≤ X := h_bound_mono_exp.2.2.2.1
  have a_leq_up_s : a ≤ up s a := (hM s s a a le_rfl le_rfl).1
  have h_up_s_le_up_s_up : up s a ≤ up s (up s a) := (hM s s (up s a) (up s a) le_rfl le_rfl).1
  have h_up_iterate_le : up s (up s a) ≤ tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.1
  have tower_exponent_le_pow : tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ≤ tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have h_summand_weight_pos : 0 < summand_weight s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.2.2.1
  have h_weight_mono_2 : summand_weight s (up s a) ≤ summand_weight s (up s (up s a)) := (hM s s _ _ le_rfl h_up_s_le_up_s_up).2.2.2.2.2
  have h_up_le : up 𝒢.s a ≤ up s a := (hM 𝒢.s s a a hs le_rfl).2.1
  have height_bound_3 : threshold_power (up s a) 10 ≤ threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 :=
    binom_monotone (h_up_s_le_up_s_up.trans (h_up_iterate_le.trans tower_exponent_le_pow)) (by norm_num)
  have h_summand_eq : summand_weight (s + 1) a =
      (threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 * summand_weight s (up s (up s a))) ^ (2 * s + 6) := by
    rw [summand_weight]
  have hcpos : 0 < threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 := binomial_coefficient_positivity _ _
  have h_cost_bound_6 : threshold_power (up s a) 10 ≤ threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 * summand_weight s (up s (up s a)) :=
    calc threshold_power (up s a) 10 ≤ threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 := height_bound_3
      _ ≤ threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 * summand_weight s (up s (up s a)) := Nat.le_mul_of_pos_right _ h_summand_weight_pos
  have summand_weight_bound : summand_weight s (up s a) ≤ threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 * summand_weight s (up s (up s a)) :=
    calc summand_weight s (up s a) ≤ summand_weight s (up s (up s a)) := h_weight_mono_2
      _ ≤ threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 * summand_weight s (up s (up s a)) := Nat.le_mul_of_pos_left _ hcpos
  have hA1 : 0 < threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 * summand_weight s (up s (up s a)) := Nat.mul_pos hcpos h_summand_weight_pos
  generalize hA : threshold_power (tower_exponent_bound_height_bound_roth_theorem s (up s (up s a)) ^ 4) 13 * summand_weight s (up s (up s a)) = A at h_summand_eq h_cost_bound_6 summand_weight_bound hA1
  have h_succ_le_pow_two : up s a ≤ A := (le_pow_base (by norm_num)).trans h_cost_bound_6
  have hL₁ : L ≤ A ^ 3 * L := Nat.le_mul_of_pos_left _ (pow_pos hA1 3)
  have up_le_cubic_bound : up s a ≤ A ^ 3 * L :=
    h_succ_le_pow_two.trans ((Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ hL))
  have h_comm_sq : 𝒢.commutator_square_condition a X L (summand_weight (s + 1) a * L) J := h_bound_mono_exp
  have h_extracted := (field_ext_intro ℚ 𝒢 a X L).2.2.2.2.2.2 _ J h_comm_sq
  have h_commutator_sq : 𝒢.commutator_square_condition (up s a) X (A ^ 3 * L) (A ^ (2 * 𝒢.s + 3) * (A ^ 3 * L)) J := by
    refine (h_extracted.2 (up s a) (A ^ 3 * L) _ (hsa.trans a_leq_up_s) up_le_cubic_bound (Nat.mul_pos (pow_pos hA1 3) hL)).1 ?_
    rw [h_summand_eq, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have h_deformation : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range 𝒢.D) := by
    intro d
    rw [(field_ext_intro ℚ 𝒢 a X L).2.2.1 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_indep_pair_6 := (field_ext_intro ℚ 𝒢 a X (A ^ 3 * L)).2.1 hX
  have bound_mono_exp : 𝒢.germ_base_hypothesis a X (A ^ 3 * L) J f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) := by
    refine ⟨⟨⟨frobenius_twist_evaluation.1.1, fun l => ⟨(field_ext_intro ℚ 𝒢 a X L).1 X _ (f l) (by omega) le_rfl hL₁ (frobenius_twist_evaluation.1.2 l).1,
      (frobenius_twist_evaluation.1.2 l).2⟩⟩, frobenius_twist_evaluation.2⟩, h_ae_linear, ⟨⟨?_, ?_⟩, by simp⟩, fun v _ h _ => h_deformation _⟩
    · have he : (Sum.elim 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K)) =
          𝒢.D ∘ Equiv.sumEmpty (Fin 𝒢.s) Empty := by
        funext x; rcases x with x | x
        · rfl
        · exact x.elim
      rw [he]
      exact h_indep_pair_6.1.1.comp _ (Equiv.injective _)
    · rintro (x | x) i
      · exact h_indep_pair_6.1.2 x i
      · exact x.elim
  have hQ : 𝒢.germ_height_bound f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 0 := by
    have hrows : 𝒢.row_at_label (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) f = empty_index_matrix ι := Matrix.ext fun e _ => e.elim
    unfold Germ.germ_height_bound
    rw [hrows]
    exact (h_defect_term_2.2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.row_at_label 𝒢.D f) 0).1.mpr le_rfl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have h_det_product_inverse := h_extracted.1
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) h_det_product_inverse
  have house_pow_le_pow_house : 4 * a ^ 2 ≤ 2 ^ size (summand_weight (s + 1) a * L) := by
    have h_summand_pos : 0 < summand_weight (s + 1) a := (hM (s + 1) (s + 1) a a le_rfl le_rfl).2.2.2.2.1
    have h_germ_bound : a ≤ summand_weight (s + 1) a * L := h_a_le_l.trans (Nat.le_mul_of_pos_left _ h_summand_pos)
    have h2 : a ≤ 2 ^ (summand_weight (s + 1) a * L) := h_germ_bound.trans (Nat.lt_two_pow_self).le
    unfold size
    exact (four_n_sq_le_two_pow_two_pow_n a).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  have h_log_12_le : Real.log 12 ≤ 4 * Real.log 2 := by
    calc Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h_log_x_ge_one : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have nonvanishing_log_representation : (𝒢.s : ℝ) * Real.log 12 ≤ J / k := by
    rw [le_div_iff₀ h_k_pos]
    calc (𝒢.s : ℝ) * Real.log 12 * k = ((𝒢.s * k : ℕ) : ℝ) * Real.log 12 := by push_cast; ring
      _ ≤ ((a * a : ℕ) : ℝ) * (4 * Real.log 2) :=
          mul_le_mul (by exact_mod_cast Nat.mul_le_mul hsa hka) h_log_12_le (Real.log_nonneg (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * a ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ ((2 ^ size (summand_weight (s + 1) a * L) : ℕ) : ℝ) * Real.log X :=
          mul_le_mul (by exact_mod_cast house_pow_le_pow_house) h_log_x_ge_one (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ J := h_det_product_inverse
  set Λ : ℝ := (s + 4) ^ 2 * J / k - 𝒢.s * Real.log 12 with h_lambda_def
  have height_of_finite_family_nonneg : 0 ≤ J / k := div_nonneg j_squared_eq_neg_one h_k_pos.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hΛ : ((s : ℝ) + 2) ^ 2 * J / k + 2 * J / k ≤ Λ := by
    rw [h_lambda_def, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact g_prime_lower_bound hs0 height_of_finite_family_nonneg nonvanishing_log_representation
  have h_norm_nonzero : 0 ≤ Λ := by
    have h1 : 0 ≤ ((s : ℝ) + 2) ^ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (sq_nonneg _) height_of_finite_family_nonneg
    have h2 : 0 ≤ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (by norm_num) height_of_finite_family_nonneg
    linarith only [h1, h2, hΛ]
  have h_neg_j_le_lambda : -J ≤ Λ := by linarith only [h_norm_nonzero, j_squared_eq_neg_one]
  rcases h_frobenius_2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.row_at_label 𝒢.D f) (Real.exp (-Λ)) (fun l => (frobenius_twist_evaluation.1.2 l).2) h_ae_linear
    (Real.exp_pos _) with h_finite_dim_field | hSB
  · exfalso
    obtain ⟨𝒢', X', L', n, r', b, f', v', u', hr', construction_property_2, germ_base_hyp, h_last_10⟩ :=
      h_intro_93 𝒢 a (up s a) k A X (A ^ 3 * L) 𝒢.s J 0 Λ ι Empty f 𝒢.D _ hk hka h_up_le h_cost_bound_6 h_commutator_sq bound_mono_exp le_rfl hQ
        h_neg_j_le_lambda h_finite_dim_field
    have hr1 : (1 : ℝ) ≤ 𝒢.s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r') hr')
    have hs' : 𝒢'.s ≤ up s a := construction_property_2.1
    have h_up_le_lower : up s a ≤ L' := construction_property_2.2.1
    have hL' : 0 < L' := construction_property_2.2.2.1
    have h_comm_sq_cond : 𝒢'.commutator_square_condition (up s a) X' L' (summand_weight s (up s a) * L') J :=
      (((field_ext_intro ℚ 𝒢' (up s a) X' L').2.2.2.2.2.2 _ J construction_property_2).2 (up s a) L' _ hs' h_up_le_lower hL').1
        (Nat.mul_le_mul_right _ summand_weight_bound)
    refine h_frobenius_ctx s 𝒢' (up s a) k X' L' r' J (Fin n) (Fin b) f' v' u' (hr'.trans_le hs) hk (hka.trans a_leq_up_s) h_comm_sq_cond
      germ_base_hyp (germ_bound_monotone_height_bound_roth_theorem ?_ h_last_10)
    rw [min_eq_left (le_mul_of_one_le_left h_norm_nonzero hr1)]
    linarith only [hΛ]
  · convert hSB using 1
    rw [Fintype.card_fin, Real.exp_neg, div_inv_eq_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 12),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [h_lambda_def]
    ring

end bounded_height_framework.V.height_bound_roth_theorem
