import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace valuation_order_properties

theorem eq_of_val_and_v_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') (ho : valuation_int_part γ = valuation_int_part γ') :
    γ = γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem companion_anti_monotone {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') (hle : γ ≤ γ') :
    valuation_int_part γ' ≤ valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe] at hle
  have := Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_le_neg h2

theorem flat {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (g : F) (hg : g ≠ 0) (hle : ∀ d, S.w d g ≤ S.base_valuation g) :
    ∀ d, S.w d g = S.base_valuation g := by
  have h0 : ∀ d, 0 ≤ valuation_int_part (S.w d g) := fun d => by
    have := companion_anti_monotone ((S.w d).ne_zero_iff.mpr hg) (S.base_valuation.ne_zero_iff.mpr hg) (S.size d g) (hle d)
    rw [S.valuation_int_zero] at this
    exact this
  have hz : ∀ d, valuation_int_part (S.w d g) = 0 := by
    intro d
    have hs := S.sum g
    have hfin := S.fin g
    rw [finsum_eq_sum _ hfin] at hs
    by_contra kernel_nonzero_3
    have hmem : d ∈ hfin.toFinset := by simpa using kernel_nonzero_3
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs d hmem
    exact kernel_nonzero_3 this
  intro d
  exact eq_of_val_and_v_eq ((S.w d).ne_zero_iff.mpr hg) (S.base_valuation.ne_zero_iff.mpr hg) (S.size d g)
    (by rw [hz, S.valuation_int_zero])

theorem valuation_strictly_antitone {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') (hlt : γ < γ') :
    valuation_int_part γ' < valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_lt_coe] at hlt
  have := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_lt_neg h2

theorem valuation_weight_sign_existence {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (g : F) (hg1 : S.base_valuation g ≤ 1)
    (hc : ∀ c : K, ¬ S.base_valuation (g - algebraMap K F c) < 1) :
    (∃ d, valuation_int_part (S.w d g) < 0) ∧ ∃ d, 0 < valuation_int_part (S.w d g) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have degree_bound_eq_2 : ∃ d, valuation_int_part (S.w d g) < 0 := by
    by_contra hno
    push Not at hno
    have hreg : ∀ d, S.w d g ≤ 1 := by
      intro d
      by_contra hgt
      push Not at hgt
      have := valuation_strictly_antitone (S.base_valuation.ne_zero_iff.mpr hg) ((S.w d).ne_zero_iff.mpr hg)
        (S.size d g).symm (lt_of_le_of_lt hg1 hgt)
      rw [S.valuation_int_zero] at this
      exact absurd (hno d) (not_le.mpr this)
    obtain ⟨c, hc'⟩ := S.regular g hreg
    exact hc c hc'
  refine ⟨degree_bound_eq_2, ?_⟩
  obtain ⟨d0, moller_character_formula⟩ := degree_bound_eq_2
  by_contra hno
  push Not at hno
  have hs := S.sum g
  have hfin := S.fin g
  rw [finsum_eq_sum _ hfin] at hs
  have hmem : d0 ∈ hfin.toFinset := by simpa using moller_character_formula.ne
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hno i)).mp hs d0 hmem
  exact moller_character_formula.ne this

theorem valuation_quotient_lt_one_valuation_order_properties {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w a < w b) : w (a / b) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))]
  exact h

theorem valuation_sum_dominance_valuation_order_properties {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (h : w (a + b) < w a) : w (b / a - algebraMap K F (-1)) < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have e : b / a - algebraMap K F (-1) = (a + b) / a := by
    rw [map_neg, map_one]
    field_simp
    ring
  rw [e]
  exact valuation_quotient_lt_one_valuation_order_properties w ha h

theorem valuation_ratio_small {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (ha : a ≠ 0) (h : w b < w a) : w (b / a - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero]
  exact valuation_quotient_lt_one_valuation_order_properties w ha h

theorem valuation_self_ratio_shift {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a : F} (ha : a ≠ 0) : w (a / a - algebraMap K F 1) < 1 := by
  rw [map_one, div_self ha, sub_self, map_zero]
  exact zero_lt_one

theorem quotient_approx_preserved_under_valuation {F : Type} [Field F] (w : Valuation F Γ) {a b A B : F} (ha : w a ≤ 1)
    (hb : w b = 1) (hA : w (a - A) < 1) (hB : w (b - B) < 1) : w (a / b - A / B) < 1 := by
  have hB1 : w B = 1 := by
    have h := Valuation.map_sub_eq_of_lt_left w (x := b) (y := b - B) (by rw [hb]; exact hB)
    rwa [sub_sub_cancel, hb] at h
  have hA1 : w A ≤ 1 := by
    have h := Valuation.map_sub w a (a - A)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le ha hA.le)
  have corollary_Q : b ≠ 0 := by
    rw [← w.ne_zero_iff, hb]
    exact one_ne_zero
  have hB0 : B ≠ 0 := by
    rw [← w.ne_zero_iff, hB1]
    exact one_ne_zero
  have e : a / b - A / B = (B * (a - A) - A * (b - B)) / (b * B) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hb, hB1, mul_one, div_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, hB1, one_mul]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA1) hB

theorem ratio_valuation_trichotomy {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    S.base_valuation (u 1 / u 3) = 1 ∧ (∀ c : K, ¬ S.base_valuation ((u 1 / u 3) - algebraMap K F c) < 1) ∧
    ∀ d, (S.w d (u 1) < S.w d (u 3) ↔ S.w d (u 1 / u 3) < 1) ∧ (S.w d (u 3) < S.w d (u 1) ↔ 1 < S.w
      d (u 1 / u 3)) := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    exact h
  have hle : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have height_zero_one_bound : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u := hN.2.2.2.2.2.1.2.1
  have h23 : S.base_valuation (u 2 + u 3) < norm_sup S.base_valuation u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact height_zero_one_bound
  have eval_sum_result : S.base_valuation (u 1 + u 0) < norm_sup S.base_valuation u := by rw [add_comm]; exact height_zero_one_bound
  have h32 : S.base_valuation (u 3 + u 2) < norm_sup S.base_valuation u := by rw [add_comm]; exact h23
  have pair : ∀ a b : F, S.base_valuation (a + b) < norm_sup S.base_valuation u → S.base_valuation a = norm_sup S.base_valuation u → S.base_valuation b = norm_sup S.base_valuation u := by
    intro a b hab ha
    have h := Valuation.map_sub_eq_of_lt_right S.base_valuation (x := a + b) (y := a) (by rw [ha]; exact hab)
    rwa [add_sub_cancel_left, ha] at h
  have h13 : S.base_valuation (u 1) = S.base_valuation (u 3) := by
    by_contra h_neq
    have H : (S.base_valuation (u 0) < norm_sup S.base_valuation u ∧ S.base_valuation (u 1) < norm_sup S.base_valuation u) ∨
        (S.base_valuation (u 2) < norm_sup S.base_valuation u ∧ S.base_valuation (u 3) < norm_sup S.base_valuation u) := by
      rcases (hle 1).lt_or_eq with h1 | h1
      · left
        refine ⟨?_, h1⟩
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ height_zero_one_bound h0) h1.ne
      · rcases (hle 3).lt_or_eq with h3 | h3
        · right
          refine ⟨?_, h3⟩
          rcases (hle 2).lt_or_eq with h2 | h2
          · exact h2
          · exact absurd (pair _ _ h23 h2) h3.ne
        · exact absurd (h1.trans h3.symm) h_neq
    obtain ⟨i, j, hi, hj⟩ := hM
    obtain ⟨c, hc⟩ : ∃ c : K, S.base_valuation (u j / u i - algebraMap K F c) < 1 := by
      rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hi (ne_of_lt ha)
        | exact absurd hi (ne_of_lt hb)
        | exact ⟨1, valuation_self_ratio_shift S.base_valuation (hu.ne _)⟩
        | exact ⟨-1, valuation_sum_dominance_valuation_order_properties S.base_valuation (lt_of_lt_of_eq height_zero_one_bound hi.symm)⟩
        | exact ⟨-1, valuation_sum_dominance_valuation_order_properties S.base_valuation (lt_of_lt_of_eq eval_sum_result hi.symm)⟩
        | exact ⟨-1, valuation_sum_dominance_valuation_order_properties S.base_valuation (lt_of_lt_of_eq h23 hi.symm)⟩
        | exact ⟨-1, valuation_sum_dominance_valuation_order_properties S.base_valuation (lt_of_lt_of_eq h32 hi.symm)⟩
        | exact ⟨0, valuation_ratio_small S.base_valuation (hu.ne _) (lt_of_lt_of_eq ha hi.symm)⟩
        | exact ⟨0, valuation_ratio_small S.base_valuation (hu.ne _) (lt_of_lt_of_eq hb hi.symm)⟩
    exact hj c hc
  have hpos : ∀ i, S.base_valuation (u i) ≠ 0 := fun i => (S.base_valuation.ne_zero_iff).mpr (hu.ne i)
  have h1 : S.base_valuation (u 1 / u 3) = 1 := by
    rw [map_div₀, h13, div_self (hpos 3)]
  have h_approx_const_eq : S.base_valuation (u 3) = norm_sup S.base_valuation u := by
    rcases (hle 3).lt_or_eq with h3 | h3
    · exfalso
      have h_coeff_eq_9 : S.base_valuation (u 1) < norm_sup S.base_valuation u := h13 ▸ h3
      have h0 : S.base_valuation (u 0) < norm_sup S.base_valuation u := by
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ height_zero_one_bound h0) h_coeff_eq_9.ne
      have h2 : S.base_valuation (u 2) < norm_sup S.base_valuation u := by
        rcases (hle 2).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd (pair _ _ h23 h2) h3.ne
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.base_valuation (u i))
      have hk' : norm_sup S.base_valuation u = S.base_valuation (u k) := hk
      fin_cases k
      · exact absurd hk' (ne_of_gt h0)
      · exact absurd hk' (ne_of_gt h_coeff_eq_9)
      · exact absurd hk' (ne_of_gt h2)
      · exact absurd hk' (ne_of_gt h3)
    · exact h3
  have h_pos_n : 0 < norm_sup S.base_valuation u := by
    rw [← h_approx_const_eq]
    exact zero_lt_iff.mpr (hpos 3)
  refine ⟨h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, j, hi, hj⟩ := hM
    have e0 : S.base_valuation (u 0 / u 3 - algebraMap K F (-c)) < 1 := by
      have e : u 0 / u 3 - algebraMap K F (-c) =
          (u 0 + u 1) / u 3 - (u 1 / u 3 - algebraMap K F c) := by
        rw [map_neg]
        ring
      rw [e]
      exact Valuation.map_sub_lt S.base_valuation
        (valuation_quotient_lt_one_valuation_order_properties S.base_valuation (hu.ne 3) (lt_of_lt_of_eq height_zero_one_bound h_approx_const_eq.symm)) hc
    have e2 : S.base_valuation (u 2 / u 3 - algebraMap K F (-1)) < 1 :=
      valuation_sum_dominance_valuation_order_properties S.base_valuation (lt_of_lt_of_eq h32 h_approx_const_eq.symm)
    have ratio_bilinear_derivation_difference : S.base_valuation (u 3 / u 3 - algebraMap K F 1) < 1 := valuation_self_ratio_shift S.base_valuation (hu.ne 3)
    have hk : ∀ k, ∃ e : K, S.base_valuation (u k / u 3 - algebraMap K F e) < 1 := by
      intro k
      fin_cases k
      exacts [⟨-c, e0⟩, ⟨c, hc⟩, ⟨-1, e2⟩, ⟨1, ratio_bilinear_derivation_difference⟩]
    obtain ⟨block_index_injection, explicit_5x5_matrix⟩ := hk i
    obtain ⟨moment_generating_function, h_e_s_in_j⟩ := hk j
    have ha : S.base_valuation (u j / u 3) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (hpos 3)), h_approx_const_eq]
      exact hle j
    have hb : S.base_valuation (u i / u 3) = 1 := by
      rw [map_div₀, hi, h_approx_const_eq, div_self h_pos_n.ne']
    have hq := quotient_approx_preserved_under_valuation S.base_valuation ha hb h_e_s_in_j explicit_5x5_matrix
    apply hj (moment_generating_function / block_index_injection)
    have e : u j / u i = u j / u 3 / (u i / u 3) := by
      have := hu.ne 3
      have := hu.ne i
      field_simp
    rw [e, map_div₀]
    exact hq
  · intro d
    have hp : 0 < S.w d (u 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr (hu.ne 3))
    rw [map_div₀, div_lt_one₀ hp, one_lt_div₀ hp]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem valuation_order_preservation_valuation_order_properties {γ γ' : Γ} (h : γ ≠ 0) (h0 : valuation_int_part γ = 0) (hl : log_cubed_bound γ' = log_cubed_bound γ)
    (hlt : γ < 1) : γ' < 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rcases eq_or_ne γ' 0 with rfl | h'
  · exact WithZero.zero_lt_coe 1
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl h0
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt ⊢
  have ha := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  apply Multiplicative.toAdd_lt.mp
  apply Prod.Lex.lt_iff.mpr
  simp only [toAdd_one] at ha ⊢
  left
  rcases ha with h1 | ⟨h1, h2⟩
  · rw [hl]; exact h1
  · exfalso
    rw [h0] at h2
    exact lt_irrefl _ h2

theorem valuation_equal_from_small_quotient {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w ((a + b) / b) < 1) : w a = w b := by
  have hb' : (0 : Γ) < w b := zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)
  rw [Valuation.map_div, div_lt_one₀ hb'] at h
  have e : a = (a + b) + -b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem valuation_pairwise_equal_identity {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (height_zero_one_bound : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : sorted_index_map w u = u := by
  simp [sorted_index_map, height_zero_one_bound, h23]

theorem valuation_pairwise_max_formula {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (height_zero_one_bound : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : norm_sup w u = max (w (u 1)) (w (u 3)) := by
  simp only [norm_sup]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by rfl]
  simp [Finset.sup_insert, height_zero_one_bound, h23]

theorem gamma_algebraic_simplification (a b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    a * a * Y ^ 4 / (b * m) ^ 2 * (a / b) ^ 2 * m ^ 2 = (a / b * Y) ^ 4 := by
  field_simp

theorem gamma_cancellation_identity (b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    b * b * Y ^ 4 / (b * m) ^ 2 * m ^ 2 = Y ^ 4 := by
  field_simp

theorem derivation_valuation_fourth_power_relations {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h3 : u 3 ≠ 0)
    (height_zero_one_bound : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) :
    def_delta_applied_term D w δ u * w (u 1 / u 3) ^ 2 * max 1 (w (u 1 / u 3)) ^ 2 =
        w (-(u 1 / u 3 * linear_expression D δ u 0)) ^ 4 ∧
      def_delta_applied_term D w δ (swap_last_two u) * max 1 (w (u 1 / u 3)) ^ 2 = w (linear_expression D δ (swap_last_two u) 0) ^ 4 := by
  have hb : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h3
  have hb' : (0 : Γ) < w (u 3) := zero_lt_iff.mpr hb
  have hn : norm_sup w u = w (u 3) * max 1 (w (u 1 / u 3)) := by
    rw [valuation_pairwise_max_formula w u height_zero_one_bound h23, Valuation.map_div]
    rcases le_total (w (u 1)) (w (u 3)) with h | h
    · rw [max_eq_right h, max_eq_left ((div_le_one₀ hb').mpr h), mul_one]
    · rw [max_eq_left h, max_eq_right ((one_le_div₀ hb').mpr h)]
      field_simp
  have hna : norm_sup w (swap_last_two u) = norm_sup w u := by
    rw [valuation_pairwise_max_formula w u height_zero_one_bound h23,
      valuation_pairwise_max_formula w (swap_last_two u) (by simpa [swap_last_two] using h23) (by simpa [swap_last_two] using height_zero_one_bound)]
    simp [swap_last_two, max_comm]
  have hs' : sorted_index_map w (swap_last_two u) = swap_last_two u :=
    valuation_pairwise_equal_identity w (swap_last_two u) (by simpa [swap_last_two] using h23) (by simpa [swap_last_two] using height_zero_one_bound)
  have hc : ¬ w (swap_last_two u 0) < w (swap_last_two u 1) := by simp [swap_last_two, h23]
  have ha0 : swap_last_two u 0 = u 2 := rfl
  have imaginary_part_inequality : swap_last_two u 1 = u 3 := rfl
  generalize h_half_dim : max 1 (w (u 1 / u 3)) = m at hn
  have hm : m ≠ 0 := by
    rw [← h_half_dim]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  refine ⟨?_, ?_⟩
  · simp only [def_delta_applied_term, def_delta_weighted_term, valuation_pairwise_equal_identity w u height_zero_one_bound h23, height_zero_one_bound, lt_irrefl, ite_false, hn]
    simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_div, height_zero_one_bound]
    exact gamma_algebraic_simplification _ _ _ _ hb hm
  · simp only [def_delta_applied_term, def_delta_weighted_term, hs', hc, ite_false, hna, hn]
    rw [ha0, imaginary_part_inequality]
    simp only [Valuation.map_mul, Valuation.map_pow, h23]
    exact gamma_cancellation_identity _ _ _ hb hm

theorem derivation_valuation_fourth_power_with_section {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    def_delta_applied_term D S.base_valuation S.δ0 u = S.base_valuation (-(u 1 / u 3 * linear_expression D S.δ0 u 0)) ^ 4 ∧ def_delta_applied_term D S.base_valuation S.δ0 (swap_last_two u) = S.base_valuation
      (linear_expression D S.δ0 (swap_last_two u) 0) ^ 4 ∧
    ∀ d, def_delta_applied_term D (S.w d) (S.δ d) u * S.w d (u 1 / u 3) ^ 2 * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (-(u
      1 / u 3 * linear_expression D (S.δ d) u 0)) ^ 4 ∧
      def_delta_applied_term D (S.w d) (S.δ d) (swap_last_two u) * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (linear_expression D (S.δ d) (swap_last_two
        u) 0) ^ 4 := by
  have hA := (ratio_valuation_trichotomy hu S hN morphism_evaluation_at_points hT hM).1
  have kernel_nonzero_3 := hu.ne
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have h_intro_45 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hlt : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u := hN.2.2.2.2.2.1.2.1
  have h13 : S.base_valuation (u 1) = S.base_valuation (u 3) := by
    rw [Valuation.map_div, div_eq_one_iff_eq (S.base_valuation.ne_zero_iff.mpr (kernel_nonzero_3 3))] at hA
    exact hA
  have hc0 : S.base_valuation (u 0 + u 1) < S.base_valuation (u 1) := by
    by_contra hc
    rw [not_lt] at hc
    have l_ne_one : S.base_valuation (u 1) < norm_sup S.base_valuation u := lt_of_le_of_lt hc hlt
    have permuted_u_nonzero : S.base_valuation (u 0) < norm_sup S.base_valuation u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.base_valuation _ _) (max_lt hlt l_ne_one)
    have g2 : S.base_valuation (u 2) < norm_sup S.base_valuation u := by
      have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination h4
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.base_valuation _ _)
        (max_lt (by rwa [Valuation.map_neg]) (h13 ▸ l_ne_one))
    have unit_valuation_of_u3 : S.base_valuation (u 3) < norm_sup S.base_valuation u := h13 ▸ l_ne_one
    have cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (u i) < norm_sup S.base_valuation u := by
      intro i
      fin_cases i
      · exact permuted_u_nonzero
      · exact l_ne_one
      · exact g2
      · exact unit_valuation_of_u3
    exact lt_irrefl _ ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt)).mpr fun i _ => cubic_diophantine_bound_for_helper_fn i)
  have h_c0_ne_zero : S.base_valuation ((u 0 + u 1) / u 1) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr (kernel_nonzero_3 1)))]
    exact hc0
  have h_c_sq_bound_2 : S.base_valuation ((u 2 + u 3) / u 3) < 1 := by
    rw [h_intro_45, Valuation.map_div, Valuation.map_neg,
      div_lt_one₀ (zero_lt_iff.mpr (S.base_valuation.ne_zero_iff.mpr (kernel_nonzero_3 3))), ← h13]
    exact hc0
  have hd : ∀ d, S.w d ((u 0 + u 1) / u 1) < 1 ∧ S.w d ((u 2 + u 3) / u 3) < 1 := fun d =>
    ⟨valuation_order_preservation_valuation_order_properties (S.base_valuation.ne_zero_iff.mpr (div_ne_zero hoff (kernel_nonzero_3 1))) (S.valuation_int_zero _)
        (S.size d _) h_c0_ne_zero,
      valuation_order_preservation_valuation_order_properties (S.base_valuation.ne_zero_iff.mpr (div_ne_zero (hu.off 2 3 (by decide)) (kernel_nonzero_3 3)))
        (S.valuation_int_zero _) (S.size d _) h_c_sq_bound_2⟩
  have e0 := derivation_valuation_fourth_power_relations (D := D) S.base_valuation S.δ0 u (kernel_nonzero_3 3) (valuation_equal_from_small_quotient S.base_valuation (kernel_nonzero_3 1) h_c0_ne_zero)
    (valuation_equal_from_small_quotient S.base_valuation (kernel_nonzero_3 3) h_c_sq_bound_2)
  rw [hA] at e0
  refine ⟨?_, ?_, fun d => derivation_valuation_fourth_power_relations (D := D) (S.w d) (S.δ d) u (kernel_nonzero_3 3)
    (valuation_equal_from_small_quotient _ (kernel_nonzero_3 1) (hd d).1) (valuation_equal_from_small_quotient _ (kernel_nonzero_3 3) (hd d).2)⟩
  · simpa using e0.1
  · simpa using e0.2

theorem valuation_sum_square_bound {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y + z) ^ 2 < Θ := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add y z) 2) ?_
  rcases max_choice (w y) (w z) with h | h <;> rw [h] <;> assumption

theorem valuation_diff_square_bound {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y - z) ^ 2 < Θ := by
  rw [sub_eq_add_neg]
  exact valuation_sum_square_bound w hy (by rwa [Valuation.map_neg])

theorem valuation_product_square_bound {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ≤ 1) : w (y * z) ^ 2 < Θ := by
  rw [map_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le hz) 2) hy

theorem valuation_below_one_from_square_bound {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y : F}
    (hy : w y ^ 2 < Θ) (hΘ : Θ < 1) : w y < 1 :=
  (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hy.trans hΘ)

theorem valuation_power_bound_implication {x Θ t : Γ} (h_cast_nonneg_3 : Θ ≠ 0) (h_defect_lower_bound : Θ < 1) (ht : t < 1)
    (hx : x ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) : x ^ 2 < Θ := by
  have hpos : 0 < Θ := zero_lt_iff.mpr h_cast_nonneg_3
  by_contra hc
  push Not at hc
  have h1 : Θ ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7) ^ 2 := by
    calc Θ ^ 7 ≤ (x ^ 2) ^ 7 := pow_le_pow_left₀ zero_le hc 7
      _ = (x ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ zero_le hx 2
  rcases max_choice (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h <;> rw [h] at h1
  · have h_one_le_pow_9 : t ^ 14 * Θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le h_defect_lower_bound.le) (pow_lt_one₀ zero_le ht (by norm_num))
    have e : (t ^ 7 * Θ ^ 4) ^ 2 = (t ^ 14 * Θ) * Θ ^ 7 := by
      rw [mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
    rw [e] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left (pow_pos hpos 7) h_one_le_pow_9))
  · rw [← pow_mul] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hpos h_defect_lower_bound (by norm_num)))

theorem valuation_equality_from_small_sum {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {a c : F}
    (hc : w c ≤ N) (hs : w (a + c) < N) : w a = N → w c = N := by
  intro h
  by_contra hc'
  have hlt : w c < w a := h ▸ lt_of_le_of_ne hc hc'
  rw [w.map_add_eq_of_lt_left hlt, h] at hs
  exact lt_irrefl _ hs

theorem derivation_log_ratio_identity_valuation_order_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x : F) (hx : x ≠ 0) (rep_zero_witness : D x ≠ 0) (hbx : b - x ≠ 0) :
    D b / (D x / x) = b + D ((b - x) / x) / ((b - x) / x) / (D x / x) * (b - x) := by
  rw [Derivation.leibniz_div, map_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem iterated_log_ratio_derivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x t : F) (hx : x ≠ 0) (rep_zero_witness : D x ≠ 0) (hβ : D b / (D x / x) = b + t * (b - x)) :
    D (D b / (D x / x)) / (D x / x) =
      D b / (D x / x) + D t / (D x / x) * (b - x) + t * (D b / (D x / x) - x) := by
  have e : D (D b / (D x / x)) = D (b + t * (b - x)) := by rw [hβ]
  rw [e, map_add, Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem valuation_bounds_four_quantities {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    S.base_valuation ((u 0 + u 1) / u 3) ^ 2 < Θ ∧ S.base_valuation (ratio_over_lam D u) ^ 2 < Θ ∧ S.base_valuation (D ((u 0 + u 1) / u 3) / lam D
      u) ^ 2 < Θ ∧
    S.base_valuation (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ^ 2 < Θ := by
  obtain ⟨hx1, -, -⟩ := ratio_valuation_trichotomy hu S hN morphism_evaluation_at_points hT hM
  unfold def_property_L_Theta at hN
  obtain ⟨l_pos, -, h_cast_nonneg_3, -, mf_height_exponent_bound, h_identity_fixes_period, -⟩ := hN
  unfold valuation_dichotomy_main.One at h_identity_fixes_period
  obtain ⟨hL, hlt, hH, -⟩ := h_identity_fixes_period
  have kernel_nonzero_3 := hu.ne
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_defect_lower_bound : Θ < 1 := mf_height_exponent_bound
  have hpos : 0 < Θ := zero_lt_iff.mpr h_cast_nonneg_3
  have hle : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have h23 : S.base_valuation (u 2 + u 3) < norm_sup S.base_valuation u := by
    have hs := hu.eq
    rw [Fin.sum_univ_four] at hs
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
    rw [this, Valuation.map_neg]
    exact hlt
  have dot_product_expand : S.base_valuation (u 1) = S.base_valuation (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq ((S.base_valuation.ne_zero_iff).mpr (kernel_nonzero_3 3))).mp hx1
  have product_le_c_m_sq_both_le_m : S.base_valuation (u 1) = norm_sup S.base_valuation u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (u i))
    have hk' : S.base_valuation (u k) = norm_sup S.base_valuation u := hk.symm
    fin_cases k
    · exact valuation_equality_from_small_sum S.base_valuation (hle 1) hlt hk'
    · exact hk'
    · exact dot_product_expand.trans (valuation_equality_from_small_sum S.base_valuation (hle 3) h23 hk')
    · exact dot_product_expand.trans hk'
  have drop_first_var_aeval : S.base_valuation (u 0) = norm_sup S.base_valuation u :=
    valuation_equality_from_small_sum S.base_valuation (hle 0) (by rwa [add_comm]) product_le_c_m_sq_both_le_m
  have product_le_c_m_sq_one_le_cm_sym : S.base_valuation (u 3) = norm_sup S.base_valuation u := dot_product_expand.symm.trans product_le_c_m_sq_both_le_m
  have product_le_c_m_sq_one_le_cm : S.base_valuation (u 2) = norm_sup S.base_valuation u :=
    valuation_equality_from_small_sum S.base_valuation (hle 2) (by rwa [add_comm]) product_le_c_m_sq_one_le_cm_sym
  have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := product_le_c_m_sq_both_le_m ▸ (S.base_valuation.ne_zero_iff).mpr (kernel_nonzero_3 1)
  have sorted_index_id : sorted_index_map S.base_valuation u = u := by
    unfold sorted_index_map
    simp [drop_first_var_aeval, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym]
  rw [sorted_index_id] at hL hH
  unfold single_map_equivalence_data at hH
  obtain ⟨-, growth_bound, h_t_pow_le_j_2, -, -⟩ := hH product_le_c_m_sq_one_le_cm_sym
  have hb : S.base_valuation ((u 0 + u 1) / u 3) ^ 2 < Θ := valuation_power_bound_implication h_cast_nonneg_3 h_defect_lower_bound h2 growth_bound
  have h_upper_unipotent_apply : S.base_valuation (u 0 / u 1) = 1 := by rw [map_div₀, drop_first_var_aeval, product_le_c_m_sq_both_le_m, div_self valuation_bound_submodule_2]
  have htA : S.base_valuation (ratio_over_lam D u) ^ 2 < Θ := by
    rw [map_mul, h_upper_unipotent_apply, one_mul, map_pow, hx1, one_pow, div_one] at h_t_pow_le_j_2
    exact valuation_power_bound_implication h_cast_nonneg_3 h_defect_lower_bound h2 h_t_pow_le_j_2
  have is_homogeneous : lam D u = D (u 1 / u 3) / (u 1 / u 3) := rfl
  have h_log_height_nonneg_3 : u 1 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h_lam_nonneg : lam D u ≠ 0 := fun h => l_pos (by rw [← hL, h, map_zero])
  have hDX : D (u 1 / u 3) ≠ 0 := by
    intro h
    apply h_lam_nonneg
    rw [is_homogeneous, h, zero_div]
  have hb1 : S.base_valuation ((u 0 + u 1) / u 3) < 1 := valuation_below_one_from_square_bound S.base_valuation hb h_defect_lower_bound
  have v_exp_map_bound : S.base_valuation (ratio_over_lam D u) < 1 := valuation_below_one_from_square_bound S.base_valuation htA h_defect_lower_bound
  have hbx : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hx1] at hb1
    exact lt_irrefl _ hb1
  have h_delta_bound_2 : S.base_valuation ((u 0 + u 1) / u 3 - u 1 / u 3) ≤ 1 :=
    (S.base_valuation.map_sub _ _).trans (max_le hb1.le hx1.le)
  have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
    field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
    ring
  have h_exp_map_def : ratio_over_lam D u = D (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) /
      (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) / (D (u 1 / u 3) / (u 1 / u 3)) := by
    unfold ratio_over_lam derivative_ratio_valuation_dichotomy_main lam derivative_ratio_valuation_dichotomy_main
    rw [hq]
  have h_final_2 : D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) =
      (u 0 + u 1) / u 3 + ratio_over_lam D u * ((u 0 + u 1) / u 3 - u 1 / u 3) := by
    rw [h_exp_map_def]
    exact derivation_log_ratio_identity_valuation_order_properties D _ _ h_log_height_nonneg_3 hDX hbx
  have hβ : S.base_valuation (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [h_final_2]
    exact valuation_sum_square_bound S.base_valuation hb (valuation_product_square_bound S.base_valuation htA h_delta_bound_2)
  have one_le_exp_beta : S.base_valuation (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) - u 1 / u 3) ≤ 1 :=
    (S.base_valuation.map_sub _ _).trans (max_le (valuation_below_one_from_square_bound S.base_valuation hβ h_defect_lower_bound).le hx1.le)
  have coeff_complex_height_bound : S.base_valuation (elliptic_curve_x_map D u 1) ^ 2 < Θ := by
    have hz := morphism_evaluation_at_points.1
    unfold def_case_split_term at hz
    rw [if_pos (product_le_c_m_sq_one_le_cm.trans product_le_c_m_sq_one_le_cm_sym.symm), sorted_index_id] at hz
    unfold def_weighted_product_term at hz
    rw [if_neg (by rw [drop_first_var_aeval, product_le_c_m_sq_both_le_m]; exact lt_irrefl _)] at hz
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, drop_first_var_aeval, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym, mul_comm,
      mul_div_assoc, ← pow_three', div_self (pow_ne_zero 3 valuation_bound_submodule_2), mul_one] at hz
    have hsq : (S.base_valuation (elliptic_curve_x_map D u 1) ^ 2) ^ 2 ≤ (S.base_valuation 2 ^ 2 * Θ) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      exact hz
    have := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
    exact lt_of_le_of_lt this (mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le h2 two_ne_zero))
  have h_exp_map_eq : D (ratio_over_lam D u) / (D (u 1 / u 3) / (u 1 / u 3)) = elliptic_curve_x_map D u 1 - ratio_over_lam D u - ratio_over_lam D u ^ 2 := by
    unfold elliptic_curve_x_map
    rw [is_homogeneous]
    ring
  have h_kronecker_sq_lt : S.base_valuation (D (ratio_over_lam D u) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [h_exp_map_eq, pow_two (ratio_over_lam D u)]
    exact valuation_diff_square_bound S.base_valuation (valuation_diff_square_bound S.base_valuation coeff_complex_height_bound htA) (valuation_product_square_bound S.base_valuation htA v_exp_map_bound.le)
  rw [is_homogeneous]
  refine ⟨hb, htA, hβ, ?_⟩
  rw [iterated_log_ratio_derivative D _ _ _ h_log_height_nonneg_3 hDX h_final_2]
  exact valuation_sum_square_bound S.base_valuation (valuation_sum_square_bound S.base_valuation hβ (valuation_product_square_bound S.base_valuation h_kronecker_sq_lt h_delta_bound_2))
    (valuation_product_square_bound S.base_valuation htA one_le_exp_beta)

theorem power_inequality_t_four_lt_Y {between_points_inequality t m Θ Y : Γ} (exists_lift_with_decomposition : between_points_inequality ≠ 0) (ht : t ≤ between_points_inequality * m) (hm : m ^ 2 < Θ)
    (hY : between_points_inequality ^ 4 * Θ ^ 2 ≤ Y) : t ^ 4 < Y := by
  calc t ^ 4 ≤ (between_points_inequality * m) ^ 4 := pow_le_pow_left₀ zero_le ht 4
    _ = between_points_inequality ^ 4 * (m ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
    _ < between_points_inequality ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm zero_le two_ne_zero)
          (pow_pos (zero_lt_iff.mpr exists_lift_with_decomposition) 4)
    _ ≤ Y := hY

theorem max_square_lt_theta {a c Θ : Γ} (ha : a ^ 2 < Θ) (hc : c ^ 2 < Θ) : max a c ^ 2 < Θ := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h]; exact ha

theorem square_lt_one_implies_lt_one {a Θ : Γ} (ha : a ^ 2 < Θ) (hΘ : Θ < 1) : a < 1 := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (one_le_pow₀ hc) (ha.trans hΘ)) (lt_irrefl _)

theorem log_ratio_simplification {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β : F) (hx : x ≠ 0) (hbx : b - x ≠ 0) (hl : l ≠ 0) (rep_zero_witness : D x = l * x)
    (h_param_power_bound : D b = l * β) : derivative_ratio_valuation_dichotomy_main D ((b - x) / x) / l = (β - b) / (b - x) := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul, map_sub, rep_zero_witness, h_param_power_bound]
  field_simp
  ring

theorem second_log_ratio_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β y : F) (hbx : b - x ≠ 0) (hl : l ≠ 0) (rep_zero_witness : D x = l * x) (h_param_power_bound : D b = l * β)
    (h_valuation_bound_14 : D β = l * y) :
    D ((β - b) / (b - x)) / l = ((y - β) * (b - x) - (β - b) * (β - x)) / (b - x) ^ 2 := by
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, rep_zero_witness, h_param_power_bound, h_valuation_bound_14]
  field_simp

theorem fourth_power_valuation_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    ∀ d, S.base_valuation ((-(u 1 / u 3 * linear_expression D (S.δ d) u 0)) - (-(u 1 / u 3 * linear_expression D S.δ0 u 0))) ^ 4 < def_max_delta_term D S.base_valuation
      S.δ0 u ∧
    S.base_valuation ((2 * (u 1 * sum_ratio_term D (S.δ d) u / lam D u)) - (2 * (u 1 * sum_ratio_term D S.δ0 u / lam D u))) ^ 4 < def_max_delta_term D
      S.base_valuation S.δ0 u := by
  intro d
  have kernel_nonzero_3 := hu.ne
  have h1 : u 1 ≠ 0 := kernel_nonzero_3 1
  have h3 : u 3 ≠ 0 := kernel_nonzero_3 3
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_9 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hx1, -, -⟩ := ratio_valuation_trichotomy hu S hN morphism_evaluation_at_points hT hM
  obtain ⟨hb, htA, hβ, hy⟩ := valuation_bounds_four_quantities hu S hN morphism_evaluation_at_points hT hM
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g
    have := hφ g
    simpa using this
  have exists_lift_with_decomposition : S.base_valuation (2 : F) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact h_9
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h_defect_lower_bound : Θ < 1 := hN.2.2.2.2.1
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have rep_zero_witness : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [lam, derivative_ratio_valuation_dichotomy_main, div_mul_cancel₀ _ hx0]
  have exponential_inverse_for_level_two : max (max (S.base_valuation ((u 0 + u 1) / u 3)) (S.base_valuation (ratio_over_lam D u)))
      (max (S.base_valuation (D ((u 0 + u 1) / u 3) / lam D u))
        (S.base_valuation (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) ^ 2 < Θ :=
    max_square_lt_theta (max_square_lt_theta hb htA) (max_square_lt_theta hβ hy)
  set m := max (max (S.base_valuation ((u 0 + u 1) / u 3)) (S.base_valuation (ratio_over_lam D u)))
      (max (S.base_valuation (D ((u 0 + u 1) / u 3) / lam D u))
        (S.base_valuation (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) with hm
  have main_result_assembled_ultrametric_germ_davenport : S.base_valuation ((u 0 + u 1) / u 3) ≤ m := le_max_of_le_left (le_max_left _ _)
  have htm : S.base_valuation (ratio_over_lam D u) ≤ m := le_max_of_le_left (le_max_right _ _)
  have h_beta_in_span : S.base_valuation (D ((u 0 + u 1) / u 3) / lam D u) ≤ m := le_max_of_le_right (le_max_left _ _)
  have integrality_result : S.base_valuation (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ≤ m :=
    le_max_of_le_right (le_max_right _ _)
  have hb1 := square_lt_one_implies_lt_one hb h_defect_lower_bound
  have one_le_exp_beta := square_lt_one_implies_lt_one hβ h_defect_lower_bound
  have hTm : S.base_valuation (D (ratio_over_lam D u) / lam D u) ≤ m := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hbx : S.base_valuation ((u 0 + u 1) / u 3 - u 1 / u 3) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hx1]; exact hb1)]
      exact hx1
    have h_ratio_nonzero : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
      intro h
      rw [h, map_zero] at hbx
      exact zero_ne_one hbx
    have h_param_power_bound : D ((u 0 + u 1) / u 3) = lam D u * (D ((u 0 + u 1) / u 3) / lam D u) := by
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hl).symm
    have h_valuation_bound_14 : D (D ((u 0 + u 1) / u 3) / lam D u) =
        lam D u * (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) := by
      field_simp
    have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
      field_simp
      ring
    have gamma_inv_in_a : ratio_over_lam D u = (D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3) /
        ((u 0 + u 1) / u 3 - u 1 / u 3) := by
      rw [ratio_over_lam, hq]
      exact log_ratio_simplification D _ _ _ _ hx0 h_ratio_nonzero hl rep_zero_witness h_param_power_bound
    rw [gamma_inv_in_a, second_log_ratio_formula D _ _ _ _ _ h_ratio_nonzero hl rep_zero_witness h_param_power_bound h_valuation_bound_14, map_div₀, map_pow, hbx, one_pow,
      div_one]
    apply Valuation.map_sub_le
    · rw [map_mul, hbx, mul_one]
      exact Valuation.map_sub_le _ integrality_result h_beta_in_span
    · rw [map_mul, ← mul_one m]
      exact mul_le_mul' (Valuation.map_sub_le _ h_beta_in_span main_result_assembled_ultrametric_germ_davenport)
        (Valuation.map_sub_le _ one_le_exp_beta.le hx1.le)
  have hK : φ * D (ratio_over_lam D u) = φ * D (u 1 / u 3) / (u 1 / u 3) * (D (ratio_over_lam D u) / lam D u) := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [ratio_over_lam, hl]
    · rw [rep_zero_witness]
      field_simp
  refine ⟨power_inequality_t_four_lt_Y exists_lift_with_decomposition ?_ exponential_inverse_for_level_two hT.1, power_inequality_t_four_lt_Y exists_lift_with_decomposition ?_ exponential_inverse_for_level_two hT.1⟩
  · have fiber_product_construction : (-(u 1 / u 3 * linear_expression D (S.δ d) u 0)) - (-(u 1 / u 3 * linear_expression D S.δ0 u 0)) =
        -(u 1 / u 3) * ((S.δ d (ratio_over_lam D u) - S.δ0 (ratio_over_lam D u) - φ * D (ratio_over_lam D u)) -
          (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
            (D (ratio_over_lam D u) / lam D u)) := by
      simp only [linear_expression, zero_mul, add_zero]
      linear_combination (-(u 1 / u 3)) * hK
    rw [fiber_product_construction, map_mul, Valuation.map_neg, hx1, one_mul]
    apply Valuation.map_sub_le
    · exact (he _).trans (mul_le_mul' le_rfl htm)
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hTm
  · rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have fiber_product_construction : (2 * (u 1 * sum_ratio_term D (S.δ d) u / lam D u)) - (2 * (u 1 * sum_ratio_term D S.δ0 u / lam D u)) =
        (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
          (D ((u 0 + u 1) / u 3) / lam D u) -
        (S.δ d ((u 0 + u 1) / u 3) - S.δ0 ((u 0 + u 1) / u 3) - φ * D ((u 0 + u 1) / u 3)) := by
      simp only [sum_ratio_term, delta_symbol_half, symbol]
      rw [rep_zero_witness]
      field_simp
      ring
    rw [fiber_product_construction]
    apply Valuation.map_sub_le
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) h_beta_in_span
    · exact (he _).trans (mul_le_mul' le_rfl main_result_assembled_ultrametric_germ_davenport)

theorem square_lt_implies_fourth_power {a b : Γ} (h : a ^ 2 < b) : a ^ 4 < b ^ 2 := by
  have h' : (a ^ 2) ^ 2 < b ^ 2 := pow_lt_pow_left₀ h zero_le two_ne_zero
  rwa [← pow_mul] at h'

theorem lambda_negation_under_swap {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (swap_last_two u) = -lam D u := by
  have he : (swap_last_two u) 1 / (swap_last_two u) 3 = (u 1 / u 3)⁻¹ := by
    simp [swap_last_two, inv_div]
  simp only [lam, derivative_ratio_valuation_dichotomy_main, he, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem transformed_log_derivative_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (hb : 1 + (u 0 + u 1) / u 3 ≠ 0) :
    ratio_over_lam D (swap_last_two u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
  have h3 := hu.ne 3
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : (swap_last_two u) 0 / (swap_last_two u) 1 = -(1 + (u 0 + u 1) / u 3) := by
    simp only [swap_last_two]
    simp
    field_simp
    linear_combination hs
  rw [ratio_over_lam, h23, lambda_negation_under_swap (hu.ne 1) h3]
  have hb' : -(1 + (u 0 + u 1) / u 3) ≠ 0 := neg_ne_zero.mpr hb
  simp only [derivative_ratio_valuation_dichotomy_main, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
  by_cases hl : lam D u = 0
  · simp [hl]
  · field_simp

theorem fourth_power_bound_transformed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    ∀ d, S.base_valuation ((linear_expression D (S.δ d) (swap_last_two u) 0) - (linear_expression D S.δ0 (swap_last_two u) 0)) ^ 4 < def_max_delta_term D S.base_valuation S.δ0 u := by
  intro d
  obtain ⟨valuation_bound_5, -, h_valuation_bound_18, h_valuation_bound_20⟩ := valuation_bounds_four_quantities hu S hN morphism_evaluation_at_points hT hM
  obtain ⟨-, -, h_cast_nonneg_3, -, mf_height_exponent_bound, -⟩ := hN
  have h_eval_pair := hT.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hφ' : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g
    simpa using hφ g
  have h_two_pow_bound : S.base_valuation 2 ≤ 1 := by
    have := S.base_valuation.map_add 1 1
    rwa [one_add_one_eq_two, S.base_valuation.map_one, max_self] at this
  have h_pow_le_pow_6 : S.base_valuation 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have h_defect_lower_bound : Θ ≤ 1 := mf_height_exponent_bound.le
  have h_valuation_bound_10 : ∀ a : Γ, a ^ 2 < Θ → a < 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact absurd (ha.trans_le h_defect_lower_bound) (not_lt.mpr (one_le_pow₀ hc))
  have hb1 : S.base_valuation (1 + (u 0 + u 1) / u 3) = 1 := Valuation.map_one_add_of_lt _ (h_valuation_bound_10 _ valuation_bound_5)
  have corollary_Q : 1 + (u 0 + u 1) / u 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have h_teichmuller_zero := transformed_log_derivative_formula (K := K) (D := D) hu corollary_Q
  have is_homogeneous := lambda_negation_under_swap (K := K) (D := D) h1 h3
  set tower_function_growth_tower_construction := (u 0 + u 1) / u 3 with h_place_height_2
  set β := D tower_function_growth_tower_construction / lam D u with hβ
  set γ := D β / lam D u with hγ
  set auxiliary_expr_a23 := ratio_over_lam D (swap_last_two u) with aux_expr_def
  set x' := (swap_last_two u) 1 / (swap_last_two u) 3 with hx'
  have h_log_height_nonneg : x' ≠ 0 := by simp [x', swap_last_two, h1, h3]
  set rho_to_e_map := lam D (swap_last_two u) with h_alg_indep
  set E := D auxiliary_expr_a23 / rho_to_e_map with hE
  have h_intro_24 : E = γ / (1 + tower_function_growth_tower_construction) - β ^ 2 / (1 + tower_function_growth_tower_construction) ^ 2 := by
    rw [hE, h_teichmuller_zero, is_homogeneous]
    by_cases hl : lam D u = 0
    · simp [hβ, hγ, hl]
    · have h_param_power_bound : D tower_function_growth_tower_construction = β * lam D u := by rw [hβ]; field_simp
      have h_valuation_bound_14 : D β = γ * lam D u := by rw     [hγ]; field_simp
      rw [Derivation.leibniz_div, map_neg,          map_add, Derivation.map_one_eq_zero, zero_add, h_param_power_bound, h_valuation_bound_14]
      simp only [smul_eq_mul]
      field_simp
      ring
  have key : D auxiliary_expr_a23 = rho_to_e_map * E := by
    by_cases hl : rho_to_e_map = 0
    · have : auxiliary_expr_a23 = 0 := by
        simp only [auxiliary_expr_a23, ratio_over_lam]
        rw [show lam D (swap_last_two u) = 0 from hl, div_zero]
      rw [this, D.map_zero, hl, zero_mul]
    · rw [hE]
      field_simp
  have hyc : linear_expression D (S.δ d) (swap_last_two u) 0 - linear_expression D S.δ0 (swap_last_two u) 0 =
      (S.δ d auxiliary_expr_a23 - S.δ0 auxiliary_expr_a23 - φ * D auxiliary_expr_a23) - (S.δ d x' - S.δ0 x' - φ * D x') / x' * E +
        φ * (D auxiliary_expr_a23 - D x' / x' * E) := by
    show (S.δ d auxiliary_expr_a23 - S.δ d x' / x' * D auxiliary_expr_a23 / rho_to_e_map + 0 * auxiliary_expr_a23 * 2 * delta_ratio_over_lam D (S.δ d) (swap_last_two u)) -
      (S.δ0 auxiliary_expr_a23 - S.δ0 x' / x' * D auxiliary_expr_a23 / rho_to_e_map + 0 * auxiliary_expr_a23 * 2 * delta_ratio_over_lam D S.δ0 (swap_last_two u)) = _
    rw [hE]
    ring
  have hz : D auxiliary_expr_a23 - D x' / x' * E = 0 := sub_eq_zero.mpr key
  rw [hyc, hz, mul_zero, add_zero]
  set M := max (S.base_valuation β) (max (S.base_valuation γ) (S.base_valuation β ^ 2)) with matrix_def_proof
  have h_kronecker_eq : S.base_valuation auxiliary_expr_a23 = S.base_valuation β := by
    rw [h_teichmuller_zero, map_div₀, Valuation.map_neg, hb1, div_one]
  have pow_in_set : S.base_valuation E ≤ max (S.base_valuation γ) (S.base_valuation β ^ 2) := by
    rw [h_intro_24]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_div₀, hb1, div_one]
    · rw [map_div₀, map_pow, map_pow, hb1, one_pow, div_one]
  have e2_intertwining : S.base_valuation ((S.δ d x' - S.δ0 x' - φ * D x') / x') ≤ S.base_valuation 2 := by
    have hx0 : S.base_valuation x' ≠ 0 := (Valuation.ne_zero_iff _).mpr h_log_height_nonneg
    rw [map_div₀]
    calc S.base_valuation (S.δ d x' - S.δ0 x' - φ * D x') / S.base_valuation x' ≤ S.base_valuation 2 * S.base_valuation x' / S.base_valuation x' := by
          gcongr <;> first | exact hφ' x' | exact zero_le
      _ = S.base_valuation 2 := by field_simp
  have hdiff : S.base_valuation ((S.δ d auxiliary_expr_a23 - S.δ0 auxiliary_expr_a23 - φ * D auxiliary_expr_a23) -
      (S.δ d x' - S.δ0 x' - φ * D x') / x' * E) ≤ S.base_valuation 2 * M := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hφ' auxiliary_expr_a23).trans ?_
      rw [h_kronecker_eq]
      gcongr
      exact le_max_left _ _
    · rw [map_mul]
      calc _ ≤ S.base_valuation 2 * S.base_valuation E := by gcongr
        _ ≤ S.base_valuation 2 * M := by
          gcongr
          exact pow_in_set.trans (le_max_right     _ _)
  have hM2 : M ^ 2 < Θ := by
    have one_le_exp_beta : S.base_valuation β ^ 2 ≤ 1 := (h_valuation_bound_18.trans_le h_defect_lower_bound).le
    have h_delta_lt_6 : (S.base_valuation β ^ 2) ^ 2 < Θ :=
      lt_of_le_of_lt (pow_le_of_le_one zero_le one_le_exp_beta two_ne_zero) h_valuation_bound_18
    rcases max_choice (S.base_valuation β) (max (S.base_valuation γ) (S.base_valuation β ^ 2)) with h | h <;> rw [matrix_def_proof, h]
    · exact h_valuation_bound_18
    · rcases max_choice (S.base_valuation γ) (S.base_valuation β ^ 2) with h' | h' <;> rw [h']
      · exact h_valuation_bound_20
      · exact h_delta_lt_6
  calc _ ≤ (S.base_valuation 2 * M) ^ 4 := pow_le_pow_left₀ zero_le hdiff 4
    _ = S.base_valuation 2 ^ 4 * M ^ 4 := mul_pow _ _ _
    _ < S.base_valuation 2 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (square_lt_implies_fourth_power hM2) (pow_pos (zero_lt_iff.mpr h_pow_le_pow_6) 4)
    _ ≤ _ := h_eval_pair

theorem log_order_preserving_valuation_order_properties {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.toAdd_lt.mp (Prod.Lex.lt_iff.mpr (Or.inl hl))

theorem equal_order_log_strictly_increasing {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = valuation_int_part γ')
    (hlt : γ < γ') : log_cubed_bound γ < log_cubed_bound γ' := by
  rcases lt_trichotomy (log_cubed_bound γ) (log_cubed_bound γ') with hl | hl | hl
  · exact hl
  · exact absurd (eq_of_val_and_v_eq h h' hl ho) hlt.ne
  · exact absurd (log_order_preserving_valuation_order_properties h' h hl) (not_lt.mpr hlt.le)

theorem valuation_sum_zero_characterization {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (height_zero_one_bound : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) ≤ w (u 3)) :
    sorted_index_map w u = u ∧ w (u 3) = norm_sup w u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have ratio_maps_to_one : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have eval_sum_result : ¬ w (u 1) < w (u 0) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at height_zero_one_bound
    exact absurd (height_zero_one_bound.trans h) (lt_irrefl _)
  have h32 : ¬ w (u 3) < w (u 2) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at ratio_maps_to_one
    rw [ratio_maps_to_one] at h
    exact absurd ((h.trans height_zero_one_bound).trans_le h13) (lt_irrefl _)
  have h2' : ¬ w (u 2) < w (u 3) := by
    intro h
    have := w.map_add_eq_of_lt_right h
    rw [this] at ratio_maps_to_one
    rw [← ratio_maps_to_one] at height_zero_one_bound
    exact absurd (height_zero_one_bound.trans_le h13) (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · funext i
    simp [sorted_index_map, eval_sum_result, h32]
  · refine le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact (not_lt.mp eval_sum_result).trans h13
    · exact h13
    · exact not_lt.mp h32
    · exact le_rfl

theorem valuation_sum_bound_four_elements {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (h13 : w (u 1) = w (u 3)) (hlt : w (u 0 + u 1) < norm_sup w u) :
    w (u 0 + u 1) < w (u 1) := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have ratio_maps_to_one : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hle : w (u 1) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  rcases hle.lt_or_eq with h1 | h1
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    change norm_sup w u = w (u i) at hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi] at h1 hlt
      rw [w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.mk_one] at hi
      rw [hi] at h1
      exact lt_irrefl _ h1
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      rw [hi, ← ratio_maps_to_one, w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      exact lt_irrefl _ h1
  · rw [h1]
    exact hlt

theorem derivation_valuation_bound_and_ratio {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    S.base_valuation (2 * (u 1 * sum_ratio_term D S.δ0 u / lam D u)) ^ 4 ≤ def_max_delta_term D S.base_valuation S.δ0 u ∧ ∀ d, S.w d (u 1 / u 3) < 1 →
    S.w d (2 * (u 1 * sum_ratio_term D (S.δ d) u / lam D u)) ^ 2 = S.base_valuation (2 * (u 1 * sum_ratio_term D S.δ0 u / lam D u)) ^
      2 * S.w d (u 1 / u 3) := by
  have left_factor_ne_zero : S.base_valuation 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hx1 : S.base_valuation (u 1 / u 3) = 1 := (ratio_valuation_trichotomy hu S hN morphism_evaluation_at_points hT hM).1
  have h_neq_2 : S.base_valuation (u 3) ≠ 0 := (S.base_valuation.ne_zero_iff).mpr (hu.ne 3)
  have h13 : S.base_valuation (u 1) = S.base_valuation (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq h_neq_2).mp hx1
  obtain ⟨-, h_finite_family, h_alg_indep_apply, -⟩ := hN.2.2.2.2.2.1
  have height_zero_one_bound : S.base_valuation (u 0 + u 1) < S.base_valuation (u 1) := valuation_sum_bound_four_elements S.base_valuation hu.eq h13 h_finite_family
  obtain ⟨term_lwadwe, quadratic_form_real_part_nonnegativity⟩ := valuation_sum_zero_characterization S.base_valuation hu.eq height_zero_one_bound h13.le
  rw [term_lwadwe] at h_alg_indep_apply
  have j_squared_eq_neg_one := (h_alg_indep_apply quadratic_form_real_part_nonnegativity).2.2.2.2
  simp only [height_zero_one_bound, ↓reduceIte, hx1, mul_one] at j_squared_eq_neg_one
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_pow, show S.base_valuation (u 1 * sum_ratio_term D S.δ0 u / lam D u) ^ 4 =
      (S.base_valuation (u 1 * sum_ratio_term D S.δ0 u / lam D u) ^ 2) ^ 2 by rw [← pow_mul], j_squared_eq_neg_one]
    exact hT.1
  · intro d hd
    have h_17 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
    have hlg : log_cubed_bound (S.base_valuation (u 0 + u 1)) < log_cubed_bound (S.base_valuation (u 1)) :=
      equal_order_log_strictly_increasing ((S.base_valuation.ne_zero_iff).mpr h_17) ((S.base_valuation.ne_zero_iff).mpr (hu.ne 1))
        (by rw [S.valuation_int_zero, S.valuation_int_zero]) height_zero_one_bound
    have h_weight_decrease : S.w d (u 0 + u 1) < S.w d (u 1) := by
      apply log_order_preserving_valuation_order_properties ((S.w d).ne_zero_iff.mpr h_17) ((S.w d).ne_zero_iff.mpr (hu.ne 1))
      rw [S.size, S.size]
      exact hlg
    have w_ne_zero_2 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hu.ne 3)
    have h_weight_bound_28 : S.w d (u 1) ≤ S.w d (u 3) := by
      rw [map_div₀] at hd
      have := (div_lt_one₀ (zero_lt_iff.mpr w_ne_zero_2)).mp hd
      exact this.le
    obtain ⟨-, -, h_diff_on_ball_2, -⟩ := hN.2.2.2.2.2.2 d
    obtain ⟨valuation_sum_witness, hnd⟩ := valuation_sum_zero_characterization (S.w d) hu.eq h_weight_decrease h_weight_bound_28
    rw [valuation_sum_witness] at h_diff_on_ball_2
    have matrix_j_def := (h_diff_on_ball_2 hnd).2.2.2.2
    simp only [h_weight_decrease, ↓reduceIte] at matrix_j_def
    have h_derivation_kernel : S.w d 2 = S.base_valuation 2 := by
      have s_w_d2_ne_zero : S.w d 2 ≠ 0 := by
        rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
        exact two_ne_zero
      refine eq_of_val_and_v_eq s_w_d2_ne_zero left_factor_ne_zero (S.size d 2) ?_
      rw [S.valuation_int_zero, ← map_ofNat (algebraMap K F) 2]
      exact S.const d 2
    rw [map_mul, map_mul, mul_pow, mul_pow, matrix_j_def, j_squared_eq_neg_one, h_derivation_kernel]
    exact (mul_assoc _ _ _).symm

theorem valuation_equality_from_inequality {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (g h : F) (hle : ∀ d, valuation_int_part (S.w d h) ≤ 2 * valuation_int_part (S.w d g)) :
    ∀ d, valuation_int_part (S.w d h) = 2 * valuation_int_part (S.w d g) := by
  intro d
  classical
  set T : Finset S.Dir := ((S.fin g).union (S.fin h)).toFinset with hT
  have hg : ∑ᶠ e, valuation_int_part (S.w e g) = ∑ e ∈ T, valuation_int_part (S.w e g) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inl he
  have hh : ∑ᶠ e, valuation_int_part (S.w e h) = ∑ e ∈ T, valuation_int_part (S.w e h) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inr he
  have hs : ∑ e ∈ T, (2 * valuation_int_part (S.w e g) - valuation_int_part (S.w e h)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hg, ← hh, S.sum g, S.sum h]
    simp
  have hnn : ∀ e, 0 ≤ 2 * valuation_int_part (S.w e g) - valuation_int_part (S.w e h) := fun e => by linarith [hle e]
  by_contra kernel_nonzero_3
  have hmem : d ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union]
    by_contra hc
    apply kernel_nonzero_3
    simp only [not_or, Set.mem_ofPred_eq, not_not] at hc
    rw [hc.1, hc.2]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hmem
  omega

theorem valuation_sum_squared_bound {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a + b) ^ 2 < C := by
  rcases le_total (w a) (w b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le h le_rfl)) 2) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le le_rfl h)) 2) ha

theorem valuation_diff_squared_bound {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a - b) ^ 2 < C := by
  rw [sub_eq_add_neg]
  exact valuation_sum_squared_bound w ha (by rwa [Valuation.map_neg])

theorem valuation_scaled_squared_bound {F : Type} [Field F] (w : Valuation F Γ) {e : F} {c m Θ : Γ} (hc : c ≠ 0)
    (he : w e ≤ c * m) (hm : m ^ 2 < Θ) : w e ^ 2 < c ^ 2 * Θ := by
  calc w e ^ 2 ≤ (c * m) ^ 2 := pow_le_pow_left₀ zero_le he 2
    _ = c ^ 2 * m ^ 2 := mul_pow _ _ _
    _ < c ^ 2 * Θ := mul_lt_mul_of_pos_left hm (pow_pos (zero_lt_iff.mpr hc) 2)

theorem max_valuation_squared_bound_valuation_order_properties {a b Θ : Γ} (ha : a ^ 2 < Θ) (hb : b ^ 2 < Θ) : max a b ^ 2 < Θ := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem additive_map_zero_at_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 := (Valuation.zero_iff w).mp (le_antisymm h1 zero_le)
  linear_combination -h2

theorem additive_map_negation_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : approximation_sequence 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w 2 * w g := by
  have h1 := h.add g (-g)
  rw [add_neg_cancel, additive_map_zero_at_zero h, Valuation.map_neg, max_self, Nat.cast_ofNat] at h1
  have h2 : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rwa [h2, Valuation.map_neg]

theorem derivation_additivity_mod_correction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g + h) - δ x * D (g + h) / D x) - (δ g - δ x * D g / D x) - (δ h - δ x * D h / D x) =
      δ (g + h) - δ g - δ h := by
  rw [map_add]; ring

theorem derivation_negation_mod_correction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g : F) :
    (δ (-g) - δ x * D (-g) / D x) + (δ g - δ x * D g / D x) = δ (-g) + δ g := by
  rw [map_neg]; ring

theorem derivation_product_mod_correction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g * h) - δ x * D (g * h) / D x) - g * (δ h - δ x * D h / D x) -
      h * (δ g - δ x * D g / D x) = δ (g * h) - g * δ h - h * δ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem derivation_valuation_fourth_power_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    S.base_valuation ((-(u 1 / u 3 * linear_expression D S.δ0 u 0)) - (u 1 / u 3) * ((S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) -
      S.δ0 (u 1 / u 3) * D (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) - (S.δ0 ((u 0 + u 1) /
      u 3) - S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3))) / ((u 1 / u 3) - ((u 0 + u
      1) / u 3))) ^ 4 < def_max_delta_term D S.base_valuation S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := ratio_valuation_trichotomy hu S hN morphism_evaluation_at_points hT hM
  obtain ⟨hb, htA, hβ, -⟩ := valuation_bounds_four_quantities hu S hN morphism_evaluation_at_points hT hM
  have hTop := hT.1
  obtain ⟨-, -, h_cast_nonneg_3, -, mf_height_exponent_bound, h_identity_fixes_period, -⟩ := hN
  obtain ⟨-, hlt, h_level2_nonvanishing, -⟩ := h_identity_fixes_period
  have kernel_nonzero_3 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have h_decomp_5 : S.base_valuation (u 3) ≠ 0 := (S.base_valuation.ne_zero_iff).mpr (kernel_nonzero_3 3)
  have h_delta_eq_5 : S.base_valuation (u 1) = S.base_valuation (u 3) := by
    have h := hx1; rwa [map_div₀, div_eq_one_iff_eq h_decomp_5] at h
  have hle : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have hM1 : S.base_valuation (u 1) = norm_sup S.base_valuation u := by
    refine le_antisymm (hle 1) (not_lt.mp fun h => ?_)
    have h3 : S.base_valuation (u 3) < norm_sup S.base_valuation u := by rw [← h_delta_eq_5]; exact h
    have h23 : S.base_valuation (u 2 + u 3) < norm_sup S.base_valuation u := by
      have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
      rw [e, Valuation.map_neg]; exact hlt
    have h0 : S.base_valuation (u 0) < norm_sup S.base_valuation u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]; exact S.base_valuation.map_sub_lt hlt h
    have h2 : S.base_valuation (u 2) < norm_sup S.base_valuation u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact S.base_valuation.map_sub_lt h23 h3
    have key : ∀ j, S.base_valuation (u j) < norm_sup S.base_valuation u := by
      intro j; fin_cases j
      exacts [h0, h, h2, h3]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (u i))
    exact (key i).ne hi.symm
  have h_kronecker_eq_4 : S.base_valuation (u 3) = norm_sup S.base_valuation u := h_delta_eq_5.symm.trans hM1
  have h_valuation_bound_10 : S.base_valuation (u 0 + u 1) < S.base_valuation (u 1) := hlt.trans_eq hM1.symm
  have sorted_index_id : sorted_index_map S.base_valuation u = u := by
    have n1 : ¬ S.base_valuation (u 1) < S.base_valuation (u 0) := not_lt.mpr ((hle 0).trans hM1.ge)
    have norm_of_two_eq_half : ¬ S.base_valuation (u 3) < S.base_valuation (u 2) := not_lt.mpr ((hle 2).trans h_kronecker_eq_4.ge)
    unfold sorted_index_map; simp only [n1, norm_of_two_eq_half, ↓reduceIte]; rfl
  rw [sorted_index_id] at h_level2_nonvanishing
  have left_kernel_of_one_minus_eps := (h_level2_nonvanishing h_kronecker_eq_4).2.2.2.2
  simp only [h_valuation_bound_10, ↓reduceIte] at left_kernel_of_one_minus_eps
  rw [hx1, mul_one] at left_kernel_of_one_minus_eps
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have corollary_Q : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_measure_bound := kernel_nonzero_3 0
  have hne1 := kernel_nonzero_3 1
  have h_valid_configuration := kernel_nonzero_3 3
  have rep_zero_witness : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hl : lam D u = 0 := by simp only [lam, derivative_ratio_valuation_dichotomy_main, h0, zero_div]
    rw [hl, div_zero, map_zero, zero_pow two_ne_zero] at left_kernel_of_one_minus_eps
    exact h_cast_nonneg_3 left_kernel_of_one_minus_eps.symm
  have h_9 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have norm_inv_two_complex_le_one : S.base_valuation 2 ≠ 0 := (S.base_valuation.ne_zero_iff).mpr h_9
  have h_delta_lt_one_2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_sc_reaches : u 1 * sum_ratio_term D S.δ0 u / lam D u = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) / 2 := by
    simp only [sum_ratio_term, delta_symbol_half, symbol, lam, derivative_ratio_valuation_dichotomy_main]
    field_simp
    ring
  have kronecker_delta_index_expr : S.base_valuation (S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) ^ 2 = S.base_valuation 2 ^ 2 * Θ := by
    rw [h_sc_reaches, map_div₀, Valuation.map_neg, div_pow, div_eq_iff (pow_ne_zero 2 norm_inv_two_complex_le_one)] at left_kernel_of_one_minus_eps
    rw [left_kernel_of_one_minus_eps, mul_comm]
  have exp_map_fractional_identity : ratio_over_lam D u * ((u 0 + u 1) / u 3 - u 1 / u 3) =
      D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3 := by
    have hy : u 0 / u 1 * (u 1 / u 3) = (u 0 + u 1) / u 3 - u 1 / u 3 := by
      field_simp; ring
    have h_d_eq_eval := congrArg D hy
    rw [Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul] at h_d_eq_eval
    have hY : D (u 0 / u 1) = (D ((u 0 + u 1) / u 3) - D (u 1 / u 3) -
        u 0 / u 1 * D (u 1 / u 3)) / (u 1 / u 3) := by
      rw [eq_div_iff hx0]; linear_combination h_d_eq_eval
    simp only [ratio_over_lam, lam, derivative_ratio_valuation_dichotomy_main]
    rw [hY]
    field_simp
    ring
  have hyc : linear_expression D S.δ0 u 0 = S.δ0 (ratio_over_lam D u) - S.δ0 (u 1 / u 3) * D (ratio_over_lam D u) / D (u 1 / u 3) := by
    simp only [linear_expression, zero_mul, add_zero]
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl]
    field_simp
  rw [hyc]
  have h_defect_lower_bound : Θ < 1 := mf_height_exponent_bound
  have term_mftdnc : ∀ γ : Γ, γ ^ 2 < Θ → γ < 1 := fun γ h =>
    lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow]; exact h.trans h_defect_lower_bound)
  set x := u 1 / u 3 with hxd
  set b := (u 0 + u 1) / u 3 with homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  set t := ratio_over_lam D u with htd
  set β := D b / lam D u with h_le_min
  obtain ⟨N, hN⟩ : ∃ N : F → F, N = fun h => S.δ0 h - S.δ0 x * D h / D x := ⟨_, rfl⟩
  have denominator_bound_bound_expression_positivity : ∀ h, S.δ0 h - S.δ0 x * D h / D x = N h := fun h => by rw [hN]
  rw [denominator_bound_bound_expression_positivity t, denominator_bound_bound_expression_positivity β, denominator_bound_bound_expression_positivity b]
  rw [denominator_bound_bound_expression_positivity b] at kronecker_delta_index_expr
  have hb1 : S.base_valuation b < 1 := term_mftdnc _ hb
  have kronecker_delta : S.base_valuation (x - b) = 1 := by rw [S.base_valuation.map_sub_eq_of_lt_left (hb1.trans_eq hx1.symm), hx1]
  have kronecker_delta_eq_one_3 : S.base_valuation (b - x) = 1 := by rw [S.base_valuation.map_sub_swap, kronecker_delta]
  have h_val_nonzero_4 : x - b ≠ 0 := (S.base_valuation.ne_zero_iff).mp (by rw [kronecker_delta]; exact one_ne_zero)
  have h_kronecker_delta_4 : S.base_valuation (-x) = 1 := by rw [Valuation.map_neg, hx1]
  have h_descent_approx : N x = 0 := by rw [hN]; simp only; rw [mul_div_assoc, div_self rep_zero_witness, mul_one, sub_self]
  have bound_add_diophantine_approximation_bounds_7 : ∀ g h, S.base_valuation (S.δ0 (g + h) - S.δ0 g - S.δ0 h) ≤ S.base_valuation 2 * max (S.base_valuation g) (S.base_valuation h) :=
    fun g h => by have := S.alpha_idempotent_on_projection.add g h; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ g h, S.base_valuation (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) ≤
      S.base_valuation 2 * (S.base_valuation g * S.base_valuation h) :=
    fun g h => by have := S.alpha_idempotent_on_projection.mul g h; rwa [Nat.cast_ofNat] at this
  have hneg := additive_map_negation_bound S.alpha_idempotent_on_projection
  have weighted_finsupp_sum_def : S.base_valuation (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    have e : N (t * (b - x)) - t * N (b - x) - (b - x) * N t =
        S.δ0 (t * (b - x)) - t * S.δ0 (b - x) - (b - x) * S.δ0 t := by
      rw [hN]; exact derivation_product_mod_correction D S.δ0 x t (b - x)
    rw [e]
    refine valuation_scaled_squared_bound S.base_valuation norm_inv_two_complex_le_one ?_ htA
    have := hmul t (b - x); rwa [kronecker_delta_eq_one_3, mul_one] at this
  have E2 : S.base_valuation (N (β + -b) - N β - N (-b)) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    have e : N (β + -b) - N β - N (-b) = S.δ0 (β + -b) - S.δ0 β - S.δ0 (-b) := by
      rw [hN]; exact derivation_additivity_mod_correction D S.δ0 x β (-b)
    rw [e]
    refine valuation_scaled_squared_bound S.base_valuation norm_inv_two_complex_le_one (bound_add_diophantine_approximation_bounds_7 β (-b)) (max_valuation_squared_bound_valuation_order_properties hβ ?_)
    rwa [Valuation.map_neg]
  have lie_adjugation_intertwining : S.base_valuation (N (-b) + N b) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    have e : N (-b) + N b = S.δ0 (-b) + S.δ0 b := by
      rw [hN]; exact derivation_negation_mod_correction D S.δ0 x b
    rw [e]
    exact valuation_scaled_squared_bound S.base_valuation norm_inv_two_complex_le_one (hneg b) hb
  have weight_decomposition_proximity : S.base_valuation (t * (N (b + -x) - N b - N (-x))) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    have e : N (b + -x) - N b - N (-x) = S.δ0 (b + -x) - S.δ0 b - S.δ0 (-x) := by
      rw [hN]; exact derivation_additivity_mod_correction D S.δ0 x b (-x)
    rw [e]
    refine valuation_scaled_squared_bound S.base_valuation norm_inv_two_complex_le_one ?_ htA
    have h1 := bound_add_diophantine_approximation_bounds_7 b (-x)
    rw [h_kronecker_delta_4, max_eq_right hb1.le, mul_one] at h1
    rw [map_mul, mul_comm (S.base_valuation 2)]
    exact mul_le_mul' le_rfl h1
  have valuation_integrality_spectral : S.base_valuation (t * (N (-x) + N x)) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    have e : N (-x) + N x = S.δ0 (-x) + S.δ0 x := by
      rw [hN]; exact derivation_negation_mod_correction D S.δ0 x x
    rw [e]
    refine valuation_scaled_squared_bound S.base_valuation norm_inv_two_complex_le_one ?_ htA
    have h1 := hneg x
    rw [hx1, mul_one] at h1
    rw [map_mul, mul_comm (S.base_valuation 2)]
    exact mul_le_mul' le_rfl h1
  have E6 : S.base_valuation (t * N b) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    rw [map_mul, mul_pow, kronecker_delta_index_expr]
    refine mul_lt_of_lt_one_left ?_ (htA.trans h_defect_lower_bound)
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 norm_inv_two_complex_le_one) h_cast_nonneg_3)
  have h1 : N (t * (b - x)) = N (β + -b) := by rw [exp_map_fractional_identity, sub_eq_add_neg]
  have h2 : N (b - x) = N (b + -x) := by rw [sub_eq_add_neg]
  have h_expand_product_2 : (b - x) * N t - (N β - N b) =
      (N (β + -b) - N β - N (-b)) + (N (-b) + N b) - t * N b - t * (N (-x) + N x) -
        t * (N (b + -x) - N b - N (-x)) - (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) := by
    linear_combination h1 - t * h2 + t * h_descent_approx
  have hR : S.base_valuation ((b - x) * N t - (N β - N b)) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    rw [h_expand_product_2]
    exact valuation_diff_squared_bound _ (valuation_diff_squared_bound _ (valuation_diff_squared_bound _ (valuation_diff_squared_bound _
      (valuation_sum_squared_bound _ E2 lie_adjugation_intertwining) E6) valuation_integrality_spectral) weight_decomposition_proximity) weighted_finsupp_sum_def
  have hgoal : -(x * N t) - x * (N β - N b) / (x - b) =
      x / (x - b) * ((b - x) * N t - (N β - N b)) := by
    field_simp; ring
  rw [hgoal, map_mul, map_div₀, hx1, kronecker_delta, div_one, one_mul]
  calc S.base_valuation ((b - x) * N t - (N β - N b)) ^ 4
        = (S.base_valuation ((b - x) * N t - (N β - N b)) ^ 2) ^ 2 := by rw [← pow_mul]
    _ < (S.base_valuation 2 ^ 2 * Θ) ^ 2 := pow_lt_pow_left₀ hR zero_le two_ne_zero
    _ = S.base_valuation 2 ^ 4 * Θ ^ 2 := by rw [mul_pow, ← pow_mul]
    _ ≤ def_max_delta_term D S.base_valuation S.δ0 u := hTop

theorem valuation_sum_squared_bound_alt {F : Type} [Field F] (w : Valuation F Γ) {a c : F} {T : Γ}
    (ha : w a ^ 2 < T) (hc : w c ^ 2 < T) : w (a + c) ^ 2 < T := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add a c) 2) ?_
  rcases max_choice (w a) (w c) with h | h <;> rw [h] <;> assumption

theorem valuation_scaled_bound_alt {F : Type} [Field F] (w : Valuation F Γ) {a : F} {e s Θ : Γ}
    (he : e ≠ 0) (ha : w a ≤ e * s) (hs : s ^ 2 < Θ) : w a ^ 2 < e ^ 2 * Θ := by
  calc w a ^ 2 ≤ (e * s) ^ 2 := pow_le_pow_left₀ zero_le ha 2
    _ = e ^ 2 * s ^ 2 := mul_pow e s 2
    _ < e ^ 2 * Θ := mul_lt_mul_of_pos_left hs (zero_lt_iff.mpr (pow_ne_zero 2 he))

theorem valuation_linear_combination_bound_valuation_order_properties {F : Type} [Field F] (w : Valuation F Γ) {A B C : F} {e : Γ}
    (h : w (A - B - C) ≤ e) (hA : w A ≤ e) (hB : w B ≤ e) : w C ≤ e := by
  have : C = A - B - (A - B - C) := by ring
  rw [this]
  exact w.map_sub_le (w.map_sub_le hA hB) h

theorem delta_preserves_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)

theorem delta_one_valuation_bound_valuation_order_properties {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  simpa using h

theorem n_multiplicative_approximation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a * c) - a * N c - c * N a) ≤ w 2 * (w a * w c) := by
  have e : N (a * c) - a * N c - c * N a = δ (a * c) - a * δ c - c * δ a := by
    simp only [hN, Derivation.leibniz, smul_eq_mul]; ring
  rw [e]
  simpa using hap.mul a c

theorem n_additive_approximation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : approximation_sequence 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a + c) - N a - N c) ≤ w 2 * max (w a) (w c) := by
  have e : N (a + c) - N a - N c = δ (a + c) - δ a - δ c := by
    simp only [hN, map_add]; ring
  rw [e]
  simpa using hap.add a c

theorem derivation_inverse_negation_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (rep_zero_witness : D x ≠ 0) (hb : 1 + b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (-(1 + b)) / derivative_ratio_valuation_dichotomy_main D x⁻¹ = -(D b / derivative_ratio_valuation_dichotomy_main D x) / (1 + b) := by
  have hb' : -(1 + b) ≠ 0 := neg_ne_zero.mpr hb
  simp only [derivative_ratio_valuation_dichotomy_main, map_neg, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
    smul_eq_mul]
  field_simp

theorem delta_inverse_rewrite_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x t j : F) (hx : x ≠ 0) (rep_zero_witness : D x ≠ 0) :
    δ t - δ x⁻¹ / x⁻¹ * D t / derivative_ratio_valuation_dichotomy_main D x⁻¹ + 0 * t * 2 * j =
      (δ t - δ x * D t / D x) + (δ x / x + x * δ x⁻¹) * (D t / derivative_ratio_valuation_dichotomy_main D x) := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_inv, smul_eq_mul, zero_mul, add_zero]
  field_simp
  ring

theorem derivation_quotient_identity_valuation_order_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (β h l : F) (hh : h ≠ 0) (hl : l ≠ 0) (hD : D h = β * l) :
    D (-β / h) / l = -(D β / l) / h + β ^ 2 / h ^ 2 := by
  rw [Derivation.leibniz_div, map_neg, hD]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem valuation_sum_bound_valuation_order_properties {F : Type} [Field F] (w : Valuation F Γ) {T : Γ}
    (twisted_coeval_term nb imaginary_part_le_norm_sq lie_subalgebra_construction n1 h_twisted_term auxiliary_expr_a23 h E dt : F) (hh : h ≠ 0) (hw : w h = 1)
    (h1 : w (imaginary_part_le_norm_sq - auxiliary_expr_a23 * lie_subalgebra_construction - h * twisted_coeval_term) ^ 2 < T) (h2 : w (nb + imaginary_part_le_norm_sq) ^ 2 < T)
    (h3 : w (auxiliary_expr_a23 * (lie_subalgebra_construction - n1 - h_twisted_term)) ^ 2 < T) (h4 : w (auxiliary_expr_a23 * n1) ^ 2 < T)
    (h5 : w (auxiliary_expr_a23 * h_twisted_term) ^ 2 < T) (reduction_coordinate_height_dichotomy : w (E * dt) ^ 2 < T) :
    w (twisted_coeval_term + E * dt + nb / h) ^ 2 < T := by
  have e : twisted_coeval_term + E * dt + nb / h = -(imaginary_part_le_norm_sq - auxiliary_expr_a23 * lie_subalgebra_construction - h * twisted_coeval_term) / h + (nb + imaginary_part_le_norm_sq) / h +
      -(auxiliary_expr_a23 * (lie_subalgebra_construction - n1 - h_twisted_term)) / h + -(auxiliary_expr_a23 * n1) / h + -(auxiliary_expr_a23 * h_twisted_term) / h + E * dt := by
    field_simp
    ring
  have hd : ∀ a : F, w (-a / h) = w a := fun a => by
    rw [Valuation.map_div, Valuation.map_neg, hw, div_one]
  have hd' : ∀ a : F, w (a / h) = w a := fun a => by
    rw [Valuation.map_div, hw, div_one]
  rw [e]
  refine valuation_sum_squared_bound_alt w (valuation_sum_squared_bound_alt w (valuation_sum_squared_bound_alt w
    (valuation_sum_squared_bound_alt w (valuation_sum_squared_bound_alt w ?_ ?_) ?_) ?_) ?_) reduction_coordinate_height_dichotomy
  · rwa [hd]
  · rwa [hd']
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]

theorem fourth_power_valuation_bound_complex {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    S.base_valuation ((linear_expression D S.δ0 (swap_last_two u) 0) + (S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) - S.δ0 (u 1 / u 3) * D
      (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) / (1 + ((u 0 + u 1) / u 3))) ^ 4 < def_max_delta_term D
      S.base_valuation S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := ratio_valuation_trichotomy hu S hN morphism_evaluation_at_points hT hM
  obtain ⟨hb2, -, h_norm_sq_2, h_val_bound_8⟩ := valuation_bounds_four_quantities hu S hN morphism_evaluation_at_points hT hM
  have h_eval_pair := hT.1
  obtain ⟨l_pos, -, h_cast_nonneg_3, -, mf_height_exponent_bound, h_identity_fixes_period, -⟩ := hN
  have ap := S.alpha_idempotent_on_projection
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation 2 < 1 := by simpa using S.small
  have h_w2_ne_zero : S.base_valuation 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have h_defect_lower_bound : Θ ≤ 1 := mf_height_exponent_bound.le
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h_decomp_5 : S.base_valuation (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h3
  have hw1 : S.base_valuation (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hb1 : S.base_valuation ((u 0 + u 1) / u 3) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le hb2 h_defect_lower_bound) (not_lt.mpr (one_le_pow₀ hc))
  have delta_index_eq_3 : S.base_valuation (u 1) = S.base_valuation (u 3) := by
    have e := hx1
    rw [Valuation.map_div, div_eq_one_iff_eq h_decomp_5] at e
    exact e
  have h_delta_lt_4 : S.base_valuation (u 0 + u 1) < S.base_valuation (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ h3).symm
    rw [e, Valuation.map_mul]
    calc _ < 1 * S.base_valuation (u 3) := mul_lt_mul_of_pos_right hb1 (zero_lt_iff.mpr h_decomp_5)
      _ = _ := one_mul _
  have hw0 : S.base_valuation (u 0) = S.base_valuation (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, delta_index_eq_3]; exact h_delta_lt_4),
      Valuation.map_neg]
  have exists_lift_with_decomposition : S.base_valuation (u 2) = S.base_valuation (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact h_delta_lt_4), Valuation.map_neg]
  have hnA : norm_sup S.base_valuation u = S.base_valuation (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (hw0.trans delta_index_eq_3).le
      · exact delta_index_eq_3.le
      · exact exists_lift_with_decomposition.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ 3)
  have sorted_index_id : sorted_index_map S.base_valuation u = u := by
    have c1 : ¬ S.base_valuation (u 1) < S.base_valuation (u 0) := by rw [hw0]; exact lt_irrefl _
    have c2 : ¬ S.base_valuation (u 3) < S.base_valuation (u 2) := by rw [exists_lift_with_decomposition]; exact lt_irrefl _
    simp only [sorted_index_map, if_neg c1, if_neg c2, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨hL, -, h_level2_nonvanishing, -⟩ := h_identity_fixes_period
  rw [sorted_index_id] at hL h_level2_nonvanishing
  have is_homogeneous : lam D u ≠ 0 := fun h => l_pos (by rw [← hL, h, map_zero])
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have rep_zero_witness : D (u 1 / u 3) ≠ 0 := fun h => is_homogeneous (by simp only [lam, derivative_ratio_valuation_dichotomy_main, h, zero_div])
  have h4 := (h_level2_nonvanishing (by rw [hnA])).2.2.2.1
  have h_kronecker_one_2 : S.base_valuation (u 0 / u 1) = 1 := by rw [Valuation.map_div, hw0, div_self hw1]
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_kronecker_one_2, one_pow, one_mul,
    max_eq_right (pow_le_one₀ zero_le aeval_homogeneous_scaling_span_integrality_transcendence.le)] at h4
  have h_is_integral_2 : S.base_valuation (delta_ratio_over_lam D S.δ0 u) ≤ 1 := by
    by_contra hc
    push Not at hc
    exact absurd h4 (not_le.mpr (one_lt_pow₀ hc (by norm_num)))
  obtain ⟨N, hN⟩ : ∃ N : F → F, ∀ a, N a = S.δ0 a - S.δ0 (u 1 / u 3) * D a / D (u 1 / u 3) :=
    ⟨_, fun a => rfl⟩
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := fun h => h_w2_ne_zero (by rw [h, map_zero])
  have hg0 : u 0 / u 1 ≠ 0 := div_ne_zero h0 h1
  have h_param_bound_4 : N (u 0 / u 1) = 2 * (u 0 / u 1) * delta_ratio_over_lam D S.δ0 u := by
    rw [hN]
    simp only [delta_ratio_over_lam, delta_symbol_half, symbol, lam, derivative_ratio_valuation_dichotomy_main]
    field_simp
  have h_delta_index_le_2 : S.base_valuation (N (u 0 / u 1)) ≤ S.base_valuation 2 := by
    rw [h_param_bound_4, Valuation.map_mul, Valuation.map_mul, h_kronecker_one_2, mul_one]
    exact mul_le_of_le_one_right' h_is_integral_2
  have hN1 : N 1 = S.δ0 1 := by rw [hN, Derivation.map_one_eq_zero]; simp
  have h_delta_one_bound : S.base_valuation (N 1) ≤ S.base_valuation 2 := hN1 ▸ delta_one_valuation_bound_valuation_order_properties ap
  have valuation_bound_submodule_2 : N 0 = 0 := by rw [hN, delta_preserves_zero ap, map_zero]; simp
  have h_descent_approx : N (u 1 / u 3) = 0 := by rw [hN, mul_div_assoc, div_self rep_zero_witness, mul_one, sub_self]
  have hX : u 1 / u 3 * (u 3 / u 1) = 1 := by field_simp
  have as_ideal_in_x : S.base_valuation (u 3 / u 1) = 1 := by rw [Valuation.map_div, delta_index_eq_3, div_self h_decomp_5]
  have h_delta_le : S.base_valuation (N (u 3 / u 1)) ≤ S.base_valuation 2 := by
    have hm := n_multiplicative_approximation D ap (u 1 / u 3) N hN (u 1 / u 3) (u 3 / u 1)
    rw [hX, h_descent_approx, mul_zero, sub_zero, hx1, as_ideal_in_x, mul_one, mul_one] at hm
    have e : u 1 / u 3 * N (u 3 / u 1) = N 1 - (N 1 - u 1 / u 3 * N (u 3 / u 1)) := by ring
    have := S.base_valuation.map_sub_le h_delta_one_bound hm
    rw [← e, Valuation.map_mul, hx1, one_mul] at this
    exact this
  have hI0 : u 0 / u 1 + 1 = (u 0 + u 1) / u 3 * (u 3 / u 1) := by field_simp
  have kronecker_delta_bound : S.base_valuation (N ((u 0 + u 1) / u 3 * (u 3 / u 1))) ≤ S.base_valuation 2 := by
    have ha := n_additive_approximation D ap (u 1 / u 3) N hN (u 0 / u 1) 1
    rw [h_kronecker_one_2, map_one, max_self, mul_one, hI0] at ha
    have e : N ((u 0 + u 1) / u 3 * (u 3 / u 1)) = (N ((u 0 + u 1) / u 3 * (u 3 / u 1)) -
        N (u 0 / u 1) - N 1) + N (u 0 / u 1) + N 1 := by ring
    rw [e]
    exact S.base_valuation.map_add_le (S.base_valuation.map_add_le ha h_delta_index_le_2) h_delta_one_bound
  have delta_index_le : S.base_valuation (N ((u 0 + u 1) / u 3)) ≤ S.base_valuation 2 := by
    have hm := n_multiplicative_approximation D ap (u 1 / u 3) N hN ((u 0 + u 1) / u 3) (u 3 / u 1)
    rw [as_ideal_in_x, mul_one] at hm
    have hB : S.base_valuation ((u 0 + u 1) / u 3 * N (u 3 / u 1)) ≤ S.base_valuation 2 := by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' hb1.le).trans h_delta_le
    have := valuation_linear_combination_bound_valuation_order_properties S.base_valuation (hm.trans (mul_le_of_le_one_right' hb1.le)) kronecker_delta_bound hB
    rwa [Valuation.map_mul, as_ideal_in_x, one_mul] at this
  have inv_kronecker_eq : u 3 / u 1 = (u 1 / u 3)⁻¹ := (inv_div _ _).symm
  have linear_map_diff : S.base_valuation (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have corollary_Q : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at linear_map_diff
    exact zero_ne_one linear_map_diff
  have u_sq_le_u_cube : u 2 / u 3 = -(1 + (u 0 + u 1) / u 3) := by
    rw [show u 2 = -(u 0 + u 1 + u 3) by linear_combination hsum]
    field_simp
    ring
  have h_teichmuller_zero : ratio_over_lam D (swap_last_two u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
    have := derivation_inverse_negation_identity D (u 1 / u 3) ((u 0 + u 1) / u 3) hx0 rep_zero_witness corollary_Q
    rw [← u_sq_le_u_cube, ← inv_kronecker_eq] at this
    exact this
  have hg : linear_expression D S.δ0 (swap_last_two u) 0 = N (ratio_over_lam D (swap_last_two u)) +
      (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
        (D (ratio_over_lam D (swap_last_two u)) / lam D u) := by
    have := delta_inverse_rewrite_identity D S.δ0 (u 1 / u 3) (ratio_over_lam D (swap_last_two u)) (delta_ratio_over_lam D S.δ0 (swap_last_two u)) hx0 rep_zero_witness
    rw [← inv_kronecker_eq, ← hN] at this
    exact this
  have hE : S.base_valuation (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) ≤ S.base_valuation 2 := by
    have hm := ap.mul (u 1 / u 3) (u 3 / u 1)
    rw [hX, hx1, as_ideal_in_x, mul_one, mul_one] at hm
    have e : S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1) = S.δ0 1 -
        (S.δ0 1 - u 1 / u 3 * S.δ0 (u 3 / u 1) - u 3 / u 1 * S.δ0 (u 1 / u 3)) := by
      rw [inv_kronecker_eq]
      field_simp
      ring
    rw [e]
    exact S.base_valuation.map_sub_le (delta_one_valuation_bound_valuation_order_properties ap) (by simpa using hm)
  rw [← hN, hg, h_teichmuller_zero]
  set b := (u 0 + u 1) / u 3 with homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  set β := D b / lam D u with h_le_min
  set h := 1 + b with h_div_case
  have weight_diff_eq_g : S.base_valuation (-β / h) = S.base_valuation β := by rw [Valuation.map_div, Valuation.map_neg, linear_map_diff, div_one]
  have div_mul_cancel_2 : -β / h * h = -β := div_mul_cancel₀ _ corollary_Q
  have hdt := derivation_quotient_identity_valuation_order_properties D β h (lam D u) corollary_Q is_homogeneous
    (by rw [h_div_case, map_add, Derivation.map_one_eq_zero, zero_add, h_le_min, div_mul_cancel₀ _ is_homogeneous])
  have one_le_exp_beta : S.base_valuation β ^ 2 ≤ 1 := h_norm_sq_2.le.trans h_defect_lower_bound
  have h_delta_sq_lt : S.base_valuation (D (-β / h) / lam D u) ^ 2 < Θ := by
    rw [hdt]
    refine valuation_sum_squared_bound_alt S.base_valuation ?_ ?_
    · rwa [Valuation.map_div, Valuation.map_neg, linear_map_diff, div_one]
    · rw [Valuation.map_div, Valuation.map_pow, Valuation.map_pow, linear_map_diff, one_pow, div_one]
      exact lt_of_le_of_lt (by rw [sq (S.base_valuation β ^ 2)]; exact mul_le_of_le_one_right' one_le_exp_beta) h_norm_sq_2
  have product_le_c_m_sq_both_le_m : S.base_valuation (N (-β) - -β / h * N h - h * N (-β / h)) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    have hm := n_multiplicative_approximation D ap (u 1 / u 3) N hN (-β / h) h
    rw [div_mul_cancel_2, weight_diff_eq_g, linear_map_diff, mul_one] at hm
    exact valuation_scaled_bound_alt S.base_valuation h_w2_ne_zero hm h_norm_sq_2
  have product_le_c_m_sq_one_le_cm : S.base_valuation (N β + N (-β)) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    have ha := n_additive_approximation D ap (u 1 / u 3) N hN β (-β)
    rw [add_neg_cancel, valuation_bound_submodule_2, Valuation.map_neg, max_self] at ha
    have e : N β + N (-β) = -(0 - N β - N (-β)) := by ring
    rw [e, Valuation.map_neg]
    exact valuation_scaled_bound_alt S.base_valuation h_w2_ne_zero ha h_norm_sq_2
  have product_le_c_m_sq_one_le_cm_sym : S.base_valuation (-β / h * (N h - N 1 - N b)) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    have ha := n_additive_approximation D ap (u 1 / u 3) N hN 1 b
    rw [map_one, max_eq_left hb1.le, mul_one] at ha
    refine valuation_scaled_bound_alt S.base_valuation h_w2_ne_zero ?_ h_norm_sq_2
    rw [Valuation.map_mul, weight_diff_eq_g, mul_comm]
    exact mul_le_mul_of_nonneg_right ha zero_le
  have scaled_product_le_c_m_sq_c_le_one : S.base_valuation (-β / h * N 1) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    refine valuation_scaled_bound_alt S.base_valuation h_w2_ne_zero ?_ h_norm_sq_2
    rw [Valuation.map_mul, weight_diff_eq_g, mul_comm]
    exact mul_le_mul_of_nonneg_right h_delta_one_bound zero_le
  have product_le_c_m_sq_both_le_cm_c_le_one : S.base_valuation (-β / h * N b) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    refine valuation_scaled_bound_alt S.base_valuation h_w2_ne_zero ?_ h_norm_sq_2
    rw [Valuation.map_mul, weight_diff_eq_g, mul_comm]
    exact mul_le_mul_of_nonneg_right delta_index_le zero_le
  have bounded_isotropic_set_cardinality : S.base_valuation ((S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
      (D (-β / h) / lam D u)) ^ 2 < S.base_valuation 2 ^ 2 * Θ := by
    refine valuation_scaled_bound_alt S.base_valuation h_w2_ne_zero ?_ h_delta_sq_lt
    rw [Valuation.map_mul]
    exact mul_le_mul_of_nonneg_right hE zero_le
  have key := valuation_sum_bound_valuation_order_properties S.base_valuation (N (-β / h)) (N β) (N (-β)) (N h) (N 1) (N b) (-β / h) h
    (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) (D (-β / h) / lam D u)
    corollary_Q linear_map_diff product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm product_le_c_m_sq_one_le_cm_sym scaled_product_le_c_m_sq_c_le_one product_le_c_m_sq_both_le_cm_c_le_one bounded_isotropic_set_cardinality
  refine lt_of_lt_of_le ?_ h_eval_pair
  have bounded_rational_projection_from_linear_map : ∀ a : Γ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by rw [← pow_mul]
  rw [bounded_rational_projection_from_linear_map, bounded_rational_projection_from_linear_map, ← mul_pow]
  exact pow_lt_pow_left₀ key zero_le two_ne_zero

theorem field_algebraic_simplification {F : Type} [Field F] (u0 u1 witt_vector_generator_root_height_bounds_3_2 x_value h_main_bound formal_derivative_coefficientwise integrally_bounded : F) (h1 : u1 ≠ 0)
    (h3 : witt_vector_generator_root_height_bounds_3_2 ≠ 0) (hs : u0 + u1 ≠ 0) (hD : formal_derivative_coefficientwise ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (u1 * ((u0 + u1) * ((x_value * integrally_bounded - h_main_bound * formal_derivative_coefficientwise) / (u1 / witt_vector_generator_root_height_bounds_3_2 * ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2)) / 2) / (u1 * witt_vector_generator_root_height_bounds_3_2))
      / (formal_derivative_coefficientwise / (u1 / witt_vector_generator_root_height_bounds_3_2))) = -(h_main_bound - x_value * integrally_bounded / formal_derivative_coefficientwise) := by
  field_simp
  ring

theorem valuation_fourth_power_sum_le {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 ≤ Y) (hc : w c ^ 4 ≤ Y) : w (a + c) ^ 4 ≤ Y := by
  rcases le_total (w a) (w c) with h | h
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4).trans hc
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4).trans ha

theorem valuation_fourth_power_sum_lt {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 < Y) (hc : w c ^ 4 < Y) : w (a + c) ^ 4 < Y := by
  rcases le_total (w a) (w c) with h | h
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4) hc
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4) ha

theorem valuation_combined_bound {F : Type} [Field F] (w : Valuation F Γ) (x b frobenius_element h_common_witness f g J : F) (Y : Γ)
    (hY : Y ≠ 0) (hx : w x = 1) (hb : w b < 1) (left_kernel_of_one_minus_eps : J = -frobenius_element) (hf : w f ^ 4 ≤ Y)
    (hJY : w J ^ 4 ≤ Y) (hG : w (f - x * (h_common_witness - frobenius_element) / (x - b)) ^ 4 < Y)
    (hH : w (g + h_common_witness / (1 + b)) ^ 4 < Y) : w (f + g - J) ^ 4 < Y := by
  have hxb : w (x - b) = 1 := by rw [w.map_sub_eq_of_lt_left (by rw [hx]; exact hb), hx]
  have h1b : w (1 + b) = 1 := by
    rw [w.map_add_eq_of_lt_left (by rw [w.map_one]; exact hb), w.map_one]
  have h_val_nonzero_4 : x - b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at hxb
    exact zero_ne_one hxb
  have h_one_add_b_ne_zero : 1 + b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at h1b
    exact zero_ne_one h1b
  have hE : w (h_common_witness - frobenius_element) = w (x * (h_common_witness - frobenius_element) / (x - b)) := by
    rw [map_div₀, map_mul, hx, hxb, one_mul, div_one]
  have weight_decomp_proximity : w (h_common_witness - frobenius_element) ^ 4 ≤ Y := by
    rw [hE]
    have : x * (h_common_witness - frobenius_element) / (x - b) = f + -(f - x * (h_common_witness - frobenius_element) / (x - b)) := by ring
    rw [this]
    exact valuation_fourth_power_sum_le w _ _ Y hf (by rw [w.map_neg]; exact hG.le)
  have h_sc_reaches : w frobenius_element ^ 4 ≤ Y := by
    rw [left_kernel_of_one_minus_eps, w.map_neg] at hJY
    exact hJY
  have h_norm_not_dvd : w h_common_witness ^ 4 ≤ Y := by
    have : h_common_witness = (h_common_witness - frobenius_element) + frobenius_element := by ring
    rw [this]
    exact valuation_fourth_power_sum_le w _ _ Y weight_decomp_proximity h_sc_reaches
  have h_vanishing_lift : w b ^ 4 < 1 := pow_lt_one₀ zero_le hb (by norm_num)
  have h_dot_product_pos : 0 < Y := zero_lt_iff.mpr hY
  have h_j_bound_2 : ∀ m : F, w m ^ 4 ≤ Y → (w b * w m) ^ 4 < Y := fun m hm => by
    rw [mul_pow]
    calc w b ^ 4 * w m ^ 4 ≤ w b ^ 4 * Y := mul_le_mul_right hm _
      _ < Y := mul_lt_of_lt_one_left h_dot_product_pos h_vanishing_lift
  have hR : w (b * (h_common_witness - frobenius_element) / (x - b) + h_common_witness * b / (1 + b)) ^ 4 < Y := by
    apply valuation_fourth_power_sum_lt
    · rw [map_div₀, map_mul, hxb, div_one]
      exact h_j_bound_2 _ weight_decomp_proximity
    · rw [map_div₀, map_mul, h1b, div_one, mul_comm]
      exact h_j_bound_2 _ h_norm_not_dvd
  have key : f + g - J = (f - x * (h_common_witness - frobenius_element) / (x - b)) + (g + h_common_witness / (1 + b)) +
      (b * (h_common_witness - frobenius_element) / (x - b) + h_common_witness * b / (1 + b)) := by
    rw [left_kernel_of_one_minus_eps]
    field_simp
    ring
  rw [key]
  exact valuation_fourth_power_sum_lt w _ _ Y (valuation_fourth_power_sum_lt w _ _ Y hG hH) hR

theorem fourth_power_valuation_bound_alt {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {L Θ : Γ}
    (hN : def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : def_upper_bound_property u S Θ) (hT : def_lower_bound_property u S Θ) (hM : row_op_closed_property u S) :
    S.base_valuation ((-(u 1 / u 3 * linear_expression D S.δ0 u 0)) + (linear_expression D S.δ0 (swap_last_two u) 0) - (2 * (u 1 * sum_ratio_term D S.δ0 u / lam
      D u))) ^ 4 < def_max_delta_term D S.base_valuation S.δ0 u := by
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  obtain ⟨hx1, -, -⟩ := ratio_valuation_trichotomy hu S hN morphism_evaluation_at_points hT hM
  have hC := (valuation_bounds_four_quantities hu S hN morphism_evaluation_at_points hT hM).1
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by simpa using S.small
  have hb1 : S.base_valuation ((u 0 + u 1) / u 3) < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow_of_one_le' h 2
    exact absurd (lt_of_lt_of_le hC hN.2.2.2.2.1.le) (not_lt.mpr this)
  have h_decomp_5 : S.base_valuation (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu3
  have h13 : S.base_valuation (u 1) = S.base_valuation (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq h_decomp_5).mp hx1
  have hlt : S.base_valuation (u 0 + u 1) < S.base_valuation (u 3) := by
    have : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := by field_simp
    rw [this, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_decomp_5) hb1
  have height_zero_one_bound : S.base_valuation (u 0) = S.base_valuation (u 1) := by
    have : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [this, S.base_valuation.map_add_eq_of_lt_left (by rw [S.base_valuation.map_neg, h13]; exact hlt), S.base_valuation.map_neg]
  have h23 : S.base_valuation (u 2) = S.base_valuation (u 3) := by
    have he := hu.eq
    rw [Fin.sum_univ_four] at he
    have : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination he
    rw [this, S.base_valuation.map_add_eq_of_lt_left (by rw [S.base_valuation.map_neg, S.base_valuation.map_neg]; exact hlt),
      S.base_valuation.map_neg]
  have sorted_index_id : sorted_index_map S.base_valuation u = u := by simp [sorted_index_map, height_zero_one_bound, h23]
  have rep_zero_witness : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hL := (hN.2.2.2.2.2.1).1
    rw [sorted_index_id, show lam D u = 0 by simp [lam, derivative_ratio_valuation_dichotomy_main, h0], map_zero] at hL
    exact hN.1 hL.symm
  have left_kernel_of_one_minus_eps : 2 * (u 1 * sum_ratio_term D S.δ0 u / lam D u) = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) := by
    have h_9 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2, Ne, map_eq_zero]
      exact two_ne_zero
    simp only [sum_ratio_term, delta_symbol_half, symbol, lam, derivative_ratio_valuation_dichotomy_main]
    exact field_algebraic_simplification _ _ _ _ _ _ _ hu1 hu3 hs rep_zero_witness h_9
  have hB := (derivation_valuation_fourth_power_with_section hu S hN morphism_evaluation_at_points hT hM).1
  have hF := (derivation_valuation_bound_and_ratio hu S hN morphism_evaluation_at_points hT hM).1
  have hf : S.base_valuation (-(u 1 / u 3 * linear_expression D S.δ0 u 0)) ^ 4 ≤ def_max_delta_term D S.base_valuation S.δ0 u := by
    rw [← hB]
    unfold def_max_delta_term
    exact le_max_left _ _
  have h_eval_pair : def_max_delta_term D S.base_valuation S.δ0 u ≠ 0 := by
    have h2 : S.base_valuation 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.base_valuation 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  exact valuation_combined_bound S.base_valuation (u 1 / u 3) ((u 0 + u 1) / u 3) _ _ _ _ _ _ h_eval_pair hx1 hb1 left_kernel_of_one_minus_eps hf hF
    (derivation_valuation_fourth_power_bound hu S hN morphism_evaluation_at_points hT hM) (fourth_power_valuation_bound_complex hu S hN morphism_evaluation_at_points hT hM)

theorem valuation_functions_multiplicative {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' ∧ valuation_int_part (γ * γ') = valuation_int_part γ + valuation_int_part γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add]
  simp

theorem valuation_functions_unit_trivial : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp [log_cubed_bound, valuation_int_part] <;> rfl

theorem valuation_powers_linear {γ : Γ} (h : γ ≠ 0) (n : ℕ) :
    log_cubed_bound (γ ^ n) = n * log_cubed_bound γ ∧ valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  induction n with
  | zero => simpa using valuation_functions_unit_trivial
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := valuation_functions_multiplicative (pow_ne_zero n h) h
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem lex_order_characterization {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ log_cubed_bound γ < log_cubed_bound γ' ∨ (log_cubed_bound γ = log_cubed_bound γ' ∧ valuation_int_part γ' < valuation_int_part γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]

theorem derivation_weight_order_preserving {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hg : g ≠ 0) (hlt : S.base_valuation h < S.base_valuation g)
    (d : S.Dir) : S.w d h < S.w d g := by
  by_cases hh : h = 0
  · rw [hh, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hg)
  rw [lex_order_characterization (S.base_valuation.ne_zero_iff.mpr hh) (S.base_valuation.ne_zero_iff.mpr hg), S.valuation_int_zero, S.valuation_int_zero] at hlt
  rw [lex_order_characterization ((S.w d).ne_zero_iff.mpr hh) ((S.w d).ne_zero_iff.mpr hg), S.size,
    S.size]
  rcases hlt with hlt | ⟨_, hlt⟩
  · exact Or.inl hlt
  · exact absurd hlt (lt_irrefl 0)

theorem existence_of_maximal_weight_direction {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (x pair_zero_eq_encode_decode_state permuted_u_nonzero eisenstein_lambert_series : F) (fd kernel_induced_distance : S.Dir → F) (a b : S.Dir → Γ) (a0 index_three : Γ)
    (hx1 : S.base_valuation x = 1) (hxc : ∀ c : K, ¬ S.base_valuation (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.base_valuation pair_zero_eq_encode_decode_state ^ 4) (corollary_Q : index_three = S.base_valuation permuted_u_nonzero ^ 4) (hM : max a0 index_three ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (kernel_induced_distance d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 index_three)
    (h_approx_bound_6 : ∀ d, S.base_valuation (fd d - pair_zero_eq_encode_decode_state) ^ 4 < max a0 index_three ∧ S.base_valuation (kernel_induced_distance d - permuted_u_nonzero) ^ 4 < max a0 index_three)
    (hR : S.base_valuation (pair_zero_eq_encode_decode_state + permuted_u_nonzero - eisenstein_lambert_series) ^ 4 < max a0 index_three)
    (left_kernel_of_one_minus_eps : S.base_valuation eisenstein_lambert_series ^ 4 < max a0 index_three) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 index_three) ∨ (1 < S.w d x ∧ b d = max a0 index_three) := by
  set M := max a0 index_three with matrix_def_proof
  have nonneg_eight_m0 : ∀ γ γ' : Γ, γ ^ 4 < γ' ^ 4 ↔ γ < γ' := fun γ γ' =>
    pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
  have hsum : S.base_valuation (pair_zero_eq_encode_decode_state + permuted_u_nonzero) ^ 4 < M := by
    have hle : S.base_valuation (pair_zero_eq_encode_decode_state + permuted_u_nonzero) ≤ max (S.base_valuation (pair_zero_eq_encode_decode_state + permuted_u_nonzero - eisenstein_lambert_series)) (S.base_valuation eisenstein_lambert_series) := by
      have := S.base_valuation.map_add (pair_zero_eq_encode_decode_state + permuted_u_nonzero - eisenstein_lambert_series) eisenstein_lambert_series
      rwa [sub_add_cancel] at this
    rcases le_total (S.base_valuation (pair_zero_eq_encode_decode_state + permuted_u_nonzero - eisenstein_lambert_series)) (S.base_valuation eisenstein_lambert_series) with h | h
    · rw [max_eq_right h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) left_kernel_of_one_minus_eps
    · rw [max_eq_left h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hR
  have hfg : S.base_valuation pair_zero_eq_encode_decode_state = S.base_valuation permuted_u_nonzero := by
    by_contra kernel_nonzero_3
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hsum
      have e : M = S.base_valuation permuted_u_nonzero ^ 4 := by
        rw [matrix_def_proof, ha0, corollary_Q]
        exact max_eq_right (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hsum
      have e : M = S.base_valuation pair_zero_eq_encode_decode_state ^ 4 := by
        rw [matrix_def_proof, ha0, corollary_Q]
        exact max_eq_left (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
  have hMf : M = S.base_valuation pair_zero_eq_encode_decode_state ^ 4 := by rw [matrix_def_proof, ha0, corollary_Q, hfg, max_self]
  have hMg : M = S.base_valuation permuted_u_nonzero ^ 4 := by rw [hMf, hfg]
  have rational_in_zmultiples_implies_zero : pair_zero_eq_encode_decode_state ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMf]
    simp
  have hg0 : permuted_u_nonzero ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMg]
    simp
  have coord_ne_zero : x ≠ 0 := by
    rintro rfl
    simp at hx1
  have h_log_cubed_zero_2 : ∀ d, log_cubed_bound (S.w d x) = 0 := fun d => by rw [S.size, hx1, valuation_functions_unit_trivial.1]
  have hfd : ∀ d, S.w d (fd d) = S.w d pair_zero_eq_encode_decode_state := fun d => by
    have h0 : S.base_valuation (fd d - pair_zero_eq_encode_decode_state) < S.base_valuation pair_zero_eq_encode_decode_state := (nonneg_eight_m0 _ _).mp (by rw [← hMf]; exact (h_approx_bound_6 d).1)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (derivation_weight_order_preserving S rational_in_zmultiples_implies_zero h0 d)
    rwa [sub_add_cancel] at this
  have hgf : ∀ d, S.w d permuted_u_nonzero = S.w d pair_zero_eq_encode_decode_state := fun d => by
    have h0 : S.base_valuation (pair_zero_eq_encode_decode_state + permuted_u_nonzero) < S.base_valuation pair_zero_eq_encode_decode_state := (nonneg_eight_m0 _ _).mp (by rw [← hMf]; exact hsum)
    have h1 : S.w d (pair_zero_eq_encode_decode_state + permuted_u_nonzero) < S.w d (-pair_zero_eq_encode_decode_state) := by
      rw [Valuation.map_neg]
      exact derivation_weight_order_preserving S rational_in_zmultiples_implies_zero h0 d
    have := Valuation.map_add_eq_of_lt_right (S.w d) h1
    have e : pair_zero_eq_encode_decode_state + permuted_u_nonzero + -pair_zero_eq_encode_decode_state = permuted_u_nonzero := by ring
    rwa [e, Valuation.map_neg] at this
  have hgd : ∀ d, S.w d (kernel_induced_distance d) = S.w d pair_zero_eq_encode_decode_state := fun d => by
    have h0 : S.base_valuation (kernel_induced_distance d - permuted_u_nonzero) < S.base_valuation permuted_u_nonzero := (nonneg_eight_m0 _ _).mp (by rw [← hMg]; exact (h_approx_bound_6 d).2)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (derivation_weight_order_preserving S hg0 h0 d)
    rwa [sub_add_cancel, hgf] at this
  have hF : ∀ d, S.w d pair_zero_eq_encode_decode_state ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr rational_in_zmultiples_implies_zero
  have log_cubed_and_int_part : log_cubed_bound M = 4 * log_cubed_bound (S.base_valuation pair_zero_eq_encode_decode_state) ∧ valuation_int_part M = 0 := by
    have e := valuation_powers_linear (S.base_valuation.ne_zero_iff.mpr rational_in_zmultiples_implies_zero) 4
    rw [hMf, e.1, e.2, S.valuation_int_zero]
    norm_num
  have key : ∀ d, a d ≠ 0 ∧ log_cubed_bound (a d) = log_cubed_bound M ∧
      (S.w d x ≤ 1 → valuation_int_part (a d) + 2 * valuation_int_part (S.w d x) = 4 * valuation_int_part (S.w d pair_zero_eq_encode_decode_state)) ∧
      valuation_int_part (S.w d x) ≤ 2 * valuation_int_part (S.w d pair_zero_eq_encode_decode_state) := by
    intro d
    obtain ⟨ha, hb⟩ := hab d
    rw [hfd] at ha
    rw [hgd] at hb
    have hX := (S.w d).ne_zero_iff.mpr coord_ne_zero
    have h_deriv_on_ratfunc : max 1 (S.w d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have block_sign_matrix : a d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← ha, h] at this
      simp at this
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← hb, h] at this
      simp at this
    have e1 := valuation_functions_multiplicative (mul_ne_zero block_sign_matrix (pow_ne_zero 2 hX)) (pow_ne_zero 2 h_deriv_on_ratfunc)
    have e2 := valuation_functions_multiplicative block_sign_matrix (pow_ne_zero 2 hX)
    have ratio_bilinear_derivation_difference := valuation_powers_linear hX 2
    have bounded_rational_projection_from_linear_map := valuation_powers_linear h_deriv_on_ratfunc 2
    have bounded_height_and_index_main_implication := valuation_powers_linear (hF d) 4
    have nonzero_weight_existence_main_implication_chains_2 := valuation_functions_multiplicative homogeneous_poly_eval_bound_galois_valuation_analytic_structure (pow_ne_zero 2 h_deriv_on_ratfunc)
    have la := congrArg log_cubed_bound ha
    have option_elim_int := congrArg valuation_int_part ha
    have lb := congrArg log_cubed_bound hb
    have open_ball := congrArg valuation_int_part hb
    rw [e1.1, e2.1, ratio_bilinear_derivation_difference.1, bounded_rational_projection_from_linear_map.1, bounded_height_and_index_main_implication.1] at la
    rw [e1.2, e2.2, ratio_bilinear_derivation_difference.2, bounded_rational_projection_from_linear_map.2, bounded_height_and_index_main_implication.2] at option_elim_int
    rw [nonzero_weight_existence_main_implication_chains_2.1, bounded_rational_projection_from_linear_map.1, bounded_height_and_index_main_implication.1] at lb
    rw [nonzero_weight_existence_main_implication_chains_2.2, bounded_rational_projection_from_linear_map.2, bounded_height_and_index_main_implication.2] at open_ball
    have hlm : log_cubed_bound (max 1 (S.w d x)) = 0 := by
      rcases le_total 1 (S.w d x) with h | h
      · rw [max_eq_right h, h_log_cubed_zero_2]
      · rw [max_eq_left h, valuation_functions_unit_trivial.1]
    rw [hlm, h_log_cubed_zero_2, S.size] at la
    rw [hlm, S.size] at lb
    have hla : log_cubed_bound (a d) = log_cubed_bound M := by
      rw [log_cubed_and_int_part.1]
      push_cast at la
      linarith
    have hlb : log_cubed_bound (b d) = log_cubed_bound M := by
      rw [log_cubed_and_int_part.1]
      push_cast at lb
      linarith
    have h_base_change_neg : 0 ≤ valuation_int_part (a d) := by
      have := companion_anti_monotone block_sign_matrix hM hla (le_trans (le_max_left _ _) (htop d))
      rwa [log_cubed_and_int_part.2] at this
    have h_approximation_4 : 0 ≤ valuation_int_part (b d) := by
      have := companion_anti_monotone homogeneous_poly_eval_bound_galois_valuation_analytic_structure hM hlb (le_trans (le_max_right _ _) (htop d))
      rwa [log_cubed_and_int_part.2] at this
    push_cast at option_elim_int open_ball
    refine ⟨block_sign_matrix, hla, fun h => ?_, ?_⟩
    · rw [max_eq_left h, valuation_functions_unit_trivial.2] at option_elim_int
      linarith
    · rcases le_total (S.w d x) 1 with h | h
      · rw [max_eq_left h, valuation_functions_unit_trivial.2] at option_elim_int
        linarith
      · rw [max_eq_right h] at open_ball
        linarith
  have heq := valuation_equality_from_inequality S pair_zero_eq_encode_decode_state x (fun d => (key d).2.2.2)
  obtain ⟨d, hd⟩ := (valuation_weight_sign_existence S x hx1.le hxc).2
  have hX := (S.w d).ne_zero_iff.mpr coord_ne_zero
  have hlt : S.w d x < 1 := by
    rw [lex_order_characterization hX one_ne_zero, h_log_cubed_zero_2, valuation_functions_unit_trivial.1, valuation_functions_unit_trivial.2]
    exact Or.inr ⟨rfl, hd⟩
  refine ⟨d, Or.inl ⟨hlt, ?_⟩⟩
  have h1 := (key d).2.2.1 hlt.le
  have h2 := heq d
  have specialized_chart_implication : valuation_int_part (a d) = 0 := by linarith
  exact eq_of_val_and_v_eq (key d).1 hM (key d).2.1 (by rw [specialized_chart_implication, log_cubed_and_int_part.2])

theorem valuation_monotone_valuation_order_properties {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    log_cubed_bound γ ≤ log_cubed_bound γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe] at hle
  rcases Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle) with h1 | ⟨h2, _⟩
  · exact h1.le
  · exact h2.le

theorem valuation_strict_order_from_first_component {γ γ' : Γ} (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  by_contra hc
  exact absurd (valuation_monotone_valuation_order_properties h' h (not_lt.mp hc)) (not_le.mpr hl)

theorem derivation_weight_strict_order {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hlt : S.base_valuation g < S.base_valuation h)
    (d : S.Dir) : S.w d g < S.w d h := by
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation h ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hh : h ≠ 0 := S.base_valuation.ne_zero_iff.mp height_bound_with_discriminant_height_and_lattice_definitions
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hh)
  have hg0 : S.base_valuation g ≠ 0 := S.base_valuation.ne_zero_iff.mpr hg
  have hl : log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
    rcases lt_or_eq_of_le (valuation_monotone_valuation_order_properties hg0 height_bound_with_discriminant_height_and_lattice_definitions hlt.le) with h1 | h1
    · exact h1
    · exact absurd (eq_of_val_and_v_eq hg0 height_bound_with_discriminant_height_and_lattice_definitions h1 (by rw [S.valuation_int_zero, S.valuation_int_zero])) hlt.ne
  apply valuation_strict_order_from_first_component ((S.w d).ne_zero_iff.mpr hh)
  rw [S.size, S.size]
  exact hl

theorem fourth_power_strictly_increasing {γ γ' : Γ} (h : γ ^ 4 < γ' ^ 4) : γ < γ' :=
  lt_of_pow_lt_pow_left₀ 4 zero_le h

theorem fourth_power_as_square_of_square (γ : Γ) : γ ^ 4 = (γ ^ 2) ^ 2 := by
  rw [← pow_mul]

theorem valuation_sum_fourth_power_bound {F : Type} [Field F] (v : Valuation F Γ) {a b : F} {M : Γ}
    (ha : v a ^ 4 < M) (hb : v b ^ 4 < M) : v (a + b) ^ 4 < M := by
  rcases le_total (v a) (v b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) 4) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) 4) ha

theorem existence_maximal_weight_direction_extended {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (x pair_zero_eq_encode_decode_state permuted_u_nonzero eisenstein_lambert_series : F) (fd kernel_induced_distance : S.Dir → F) (a b : S.Dir → Γ) (a0 index_three : Γ)
    (hx1 : S.base_valuation x = 1) (hxc : ∀ c : K, ¬ S.base_valuation (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.base_valuation pair_zero_eq_encode_decode_state ^ 4) (corollary_Q : index_three = S.base_valuation permuted_u_nonzero ^ 4) (hM : max a0 index_three ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (kernel_induced_distance d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 index_three)
    (h_approx_bound_6 : ∀ d, S.base_valuation (fd d - pair_zero_eq_encode_decode_state) ^ 4 < max a0 index_three ∧ S.base_valuation (kernel_induced_distance d - permuted_u_nonzero) ^ 4 < max a0 index_three)
    (hR : S.base_valuation (pair_zero_eq_encode_decode_state + permuted_u_nonzero - eisenstein_lambert_series) ^ 4 < max a0 index_three)
    (nonvanishing_evaluation_set : S.Dir → F) (left_kernel_of_one_minus_eps : S.base_valuation eisenstein_lambert_series ^ 4 = max a0 index_three)
    (matrix_j_def : ∀ d, S.w d x < 1 → S.w d (nonvanishing_evaluation_set d) ^ 2 = S.base_valuation eisenstein_lambert_series ^ 2 * S.w d x)
    (h_kronecker_bound_9 : ∀ d, S.base_valuation (nonvanishing_evaluation_set d - eisenstein_lambert_series) ^ 4 < max a0 index_three) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 index_three) ∨ (1 < S.w d x ∧ b d = max a0 index_three) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx1
    exact zero_ne_one hx1
  have h_pow_ne_zero_2 : ∀ d, S.w d x ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hx0
  have h_kronecker_delta_eq_2 : ∀ d, S.base_valuation (nonvanishing_evaluation_set d) = S.base_valuation eisenstein_lambert_series := by
    intro d
    have h1 : S.base_valuation (nonvanishing_evaluation_set d - eisenstein_lambert_series) < S.base_valuation eisenstein_lambert_series := fourth_power_strictly_increasing (by rw [left_kernel_of_one_minus_eps]; exact h_kronecker_bound_9 d)
    have h2 := S.base_valuation.map_add_eq_of_lt_left h1
    rwa [show eisenstein_lambert_series + (nonvanishing_evaluation_set d - eisenstein_lambert_series) = nonvanishing_evaluation_set d by ring] at h2
  have hJx : ∀ d, S.w d x < 1 → S.w d (nonvanishing_evaluation_set d) ^ 4 = max a0 index_three * S.w d x ^ 2 := by
    intro d hd
    rw [fourth_power_as_square_of_square, matrix_j_def d hd, mul_pow, ← fourth_power_as_square_of_square, left_kernel_of_one_minus_eps]
  have h_j_bound_2 : ∀ d e, S.base_valuation e ^ 4 < max a0 index_three → S.w d e < S.w d (nonvanishing_evaluation_set d) := by
    intro d e he
    apply derivation_weight_strict_order S _ d
    rw [h_kronecker_delta_eq_2 d]
    exact fourth_power_strictly_increasing (by rw [left_kernel_of_one_minus_eps]; exact he)
  obtain ⟨⟨dp, factorial_smul_divided_power⟩, ⟨delta_zero_at_zero, det_nonzero⟩⟩ := valuation_weight_sign_existence S x hx1.le hxc
  have hxz : S.w delta_zero_at_zero x < 1 := by
    by_contra hc
    have h1 := companion_anti_monotone (S.base_valuation.ne_zero_iff.mpr hx0) (h_pow_ne_zero_2 delta_zero_at_zero) (S.size delta_zero_at_zero x).symm
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.valuation_int_zero] at h1
    omega
  have hxp : 1 < S.w dp x := by
    by_contra hc
    have h1 := companion_anti_monotone (h_pow_ne_zero_2 dp) (S.base_valuation.ne_zero_iff.mpr hx0) (S.size dp x)
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.valuation_int_zero] at h1
    omega
  rcases eq_or_lt_of_le (le_max_right a0 index_three) with bm_def | bm_def
  ·
    have h_vec_mul_zero : S.base_valuation permuted_u_nonzero ^ 4 = max a0 index_three := by rw [← corollary_Q]; exact bm_def
    have hg0 : S.base_valuation permuted_u_nonzero ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at h_vec_mul_zero
      exact hM h_vec_mul_zero.symm
    have gcd_ne_zero : permuted_u_nonzero ≠ 0 := S.base_valuation.ne_zero_iff.mp hg0
    have hgd : ∀ d, S.w d (kernel_induced_distance d) = S.w d permuted_u_nonzero := by
      intro d
      have h1 : S.base_valuation (kernel_induced_distance d - permuted_u_nonzero) < S.base_valuation permuted_u_nonzero := fourth_power_strictly_increasing (by rw [h_vec_mul_zero]; exact (h_approx_bound_6 d).2)
      have h2 := (S.w d).map_add_eq_of_lt_left (derivation_weight_strict_order S h1 d)
      rwa [show permuted_u_nonzero + (kernel_induced_distance d - permuted_u_nonzero) = kernel_induced_distance d by ring] at h2
    have hP : ∀ d, S.w d permuted_u_nonzero ^ 4 ≤ max a0 index_three * S.w d x ^ 2 := by
      intro d
      rcases lt_or_ge (S.w d x) 1 with hxd | hxd
      · have hfd : S.w d (fd d) ≤ S.w d (nonvanishing_evaluation_set d) := by
          apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) zero_le
          rw [← (hab d).1, max_eq_left hxd.le, one_pow, mul_one, hJx d hxd]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (htop d)) zero_le
        have hE : S.base_valuation (fd d + kernel_induced_distance d - nonvanishing_evaluation_set d) ^ 4 < max a0 index_three := by
          have e : fd d + kernel_induced_distance d - nonvanishing_evaluation_set d =
              (fd d - pair_zero_eq_encode_decode_state) + ((kernel_induced_distance d - permuted_u_nonzero) + ((pair_zero_eq_encode_decode_state + permuted_u_nonzero - eisenstein_lambert_series) + -(nonvanishing_evaluation_set d - eisenstein_lambert_series))) := by ring
          rw [e]
          exact valuation_sum_fourth_power_bound _ (h_approx_bound_6 d).1 (valuation_sum_fourth_power_bound _ (h_approx_bound_6 d).2
            (valuation_sum_fourth_power_bound _ hR (by rw [Valuation.map_neg]; exact h_kronecker_bound_9 d)))
        have h_valuation_bound_3 : S.w d (kernel_induced_distance d) ≤ S.w d (nonvanishing_evaluation_set d) := by
          have e : kernel_induced_distance d = (nonvanishing_evaluation_set d - fd d) + (fd d + kernel_induced_distance d - nonvanishing_evaluation_set d) := by ring
          rw [e]
          exact (S.w d).map_add_le ((S.w d).map_sub_le le_rfl hfd) (h_j_bound_2 d _ hE).le
        rw [← hgd d, ← hJx d hxd]
        exact pow_le_pow_left₀ zero_le h_valuation_bound_3 4
      · have h2 := (hab d).2
        rw [max_eq_right hxd, hgd d] at h2
        rw [← h2]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (htop d)) zero_le
    by_contra hno
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b dp ≠ max a0 index_three := fun h => hno ⟨dp, Or.inr ⟨hxp, h⟩⟩
    have hbd' : b dp < max a0 index_three := lt_of_le_of_ne ((le_max_right _ _).trans (htop dp)) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hstrict : S.w dp permuted_u_nonzero ^ 4 < max a0 index_three * S.w dp x ^ 2 := by
      have h2 := (hab dp).2
      rw [max_eq_right hxp.le, hgd dp] at h2
      rw [← h2]
      exact mul_lt_mul_of_pos_right hbd' (zero_lt_iff.mpr (pow_ne_zero 2 (h_pow_ne_zero_2 dp)))
    have hy : permuted_u_nonzero ^ 2 / x ≠ 0 := div_ne_zero (pow_ne_zero 2 gcd_ne_zero) hx0
    have hconv : ∀ d, S.w d (permuted_u_nonzero ^ 2 / x) ≤ S.base_valuation (permuted_u_nonzero ^ 2 / x) := by
      intro d
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_le_iff₀ (zero_lt_iff.mpr (h_pow_ne_zero_2 d))]
      apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) zero_le
      rw [← fourth_power_as_square_of_square, mul_pow, ← fourth_power_as_square_of_square, h_vec_mul_zero]
      exact hP d
    have homogeneous_lift_valuation_coefficient_matrix_encoding := flat S _ hy hconv
    have hlt : S.w dp (permuted_u_nonzero ^ 2 / x) < S.base_valuation (permuted_u_nonzero ^ 2 / x) := by
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_lt_iff₀ (zero_lt_iff.mpr (h_pow_ne_zero_2 dp))]
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [← fourth_power_as_square_of_square, mul_pow, ← fourth_power_as_square_of_square, h_vec_mul_zero]
      exact hstrict
    exact absurd (homogeneous_lift_valuation_coefficient_matrix_encoding dp) hlt.ne
  ·
    refine ⟨delta_zero_at_zero, Or.inl ⟨hxz, ?_⟩⟩
    have hg : S.base_valuation (-permuted_u_nonzero) ^ 4 < max a0 index_three := by rw [Valuation.map_neg, ← corollary_Q]; exact bm_def
    have hE : S.base_valuation (fd delta_zero_at_zero - nonvanishing_evaluation_set delta_zero_at_zero) ^ 4 < max a0 index_three := by
      have e : fd delta_zero_at_zero - nonvanishing_evaluation_set delta_zero_at_zero = (fd delta_zero_at_zero - pair_zero_eq_encode_decode_state) + ((pair_zero_eq_encode_decode_state + permuted_u_nonzero - eisenstein_lambert_series) + (-permuted_u_nonzero + -(nonvanishing_evaluation_set delta_zero_at_zero - eisenstein_lambert_series))) := by
        ring
      rw [e]
      exact valuation_sum_fourth_power_bound _ (h_approx_bound_6 delta_zero_at_zero).1 (valuation_sum_fourth_power_bound _ hR (valuation_sum_fourth_power_bound _ hg
        (by rw [Valuation.map_neg]; exact h_kronecker_bound_9 delta_zero_at_zero)))
    have hf : S.w delta_zero_at_zero (fd delta_zero_at_zero) = S.w delta_zero_at_zero (nonvanishing_evaluation_set delta_zero_at_zero) := by
      have h1 := (S.w delta_zero_at_zero).map_add_eq_of_lt_left (h_j_bound_2 delta_zero_at_zero _ hE)
      rwa [show nonvanishing_evaluation_set delta_zero_at_zero + (fd delta_zero_at_zero - nonvanishing_evaluation_set delta_zero_at_zero) = fd delta_zero_at_zero by ring] at h1
    have h2 := (hab delta_zero_at_zero).1
    rw [max_eq_left hxz.le, one_pow, mul_one, hf, hJx delta_zero_at_zero hxz] at h2
    exact mul_right_cancel₀ (pow_ne_zero 2 (h_pow_ne_zero_2 delta_zero_at_zero)) h2

end valuation_order_properties

theorem valuation_order_properties : degenerate_existence_property := by
  intro K F _ _ _ _ _ D u hu S L Θ hN morphism_evaluation_at_points hT hM
  obtain ⟨hx1, hxc, hdir⟩ := valuation_order_properties.ratio_valuation_trichotomy hu S hN morphism_evaluation_at_points hT hM
  obtain ⟨ha0, corollary_Q, hab⟩ := valuation_order_properties.derivation_valuation_fourth_power_with_section hu S hN morphism_evaluation_at_points hT hM
  have hDf := valuation_order_properties.fourth_power_valuation_bounds hu S hN morphism_evaluation_at_points hT hM
  have h_valuation_bound_7 := valuation_order_properties.fourth_power_bound_transformed hu S hN morphism_evaluation_at_points hT hM
  obtain ⟨h_j_le_integral, matrix_j_def⟩ := valuation_order_properties.derivation_valuation_bound_and_ratio hu S hN morphism_evaluation_at_points hT hM
  have hR := valuation_order_properties.fourth_power_valuation_bound_alt hu S hN morphism_evaluation_at_points hT hM
  have h_eval_pair : def_max_delta_term D S.base_valuation S.δ0 u ≠ 0 := by
    have h2 : S.base_valuation 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.base_valuation 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  have key : ∃ d, (S.w d (u 1 / u 3) < 1 ∧ def_delta_applied_term D (S.w d) (S.δ d) u = def_max_delta_term D S.base_valuation S.δ0 u) ∨
      (1 < S.w d (u 1 / u 3) ∧ def_delta_applied_term D (S.w d) (S.δ d) (swap_last_two u) = def_max_delta_term D S.base_valuation S.δ0 u) := by
    rcases lt_or_eq_of_le h_j_le_integral with hlt | heq
    · exact valuation_order_properties.existence_of_maximal_weight_direction S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * linear_expression D (S.δ d) u 0))
        (fun d => linear_expression D (S.δ d) (swap_last_two u) 0) (fun d => def_delta_applied_term D (S.w d) (S.δ d) u)
        (fun d => def_delta_applied_term D (S.w d) (S.δ d) (swap_last_two u)) _ _ hx1 hxc ha0 corollary_Q h_eval_pair hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, h_valuation_bound_7 d⟩) hR hlt
    · exact valuation_order_properties.existence_maximal_weight_direction_extended S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * linear_expression D (S.δ d) u 0))
        (fun d => linear_expression D (S.δ d) (swap_last_two u) 0) (fun d => def_delta_applied_term D (S.w d) (S.δ d) u)
        (fun d => def_delta_applied_term D (S.w d) (S.δ d) (swap_last_two u)) _ _ hx1 hxc ha0 corollary_Q h_eval_pair hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, h_valuation_bound_7 d⟩) hR (fun d => 2 * (u 1 * sum_ratio_term D (S.δ d) u / lam D u)) heq matrix_j_def
        (fun d => (hDf d).2)
  obtain ⟨d, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := key
  · exact ⟨u, by simp, d, (hdir d).1.mpr hx, hy⟩
  · refine ⟨swap_last_two u, by simp, d, ?_, hy⟩
    simpa [swap_last_two] using (hdir d).2.mpr hx

end bounded_height_framework.valuation_geometric_conditions
