import Proofs.kaehler_rank_formula

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open Classical bounded_height_framework.derivation_valuation_complex Polynomial IntermediateField Module

namespace padic_valuation_approximation

theorem padic_norm_p_lt_one_padic_valuation_approximation (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by
    exact (map_natCast _ p).symm
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem padic_small_norm_factorization (p : ℕ) [Fact p.Prime] (c : PadicAlgCl p) (hc : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, good_sequence_properties c 0 ρ := by
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨(p : PadicAlgCl p), Or.inr rfl, ?_, padic_norm_p_lt_one_padic_valuation_approximation p, ?_⟩
    · exact_mod_cast (Fact.out : p.Prime).ne_zero
    · simp only [norm_zero, max_eq_right (norm_nonneg _)]
      exact norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
    have hn : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have h_delta_bound_4 : ρ ≠ 0 := by rintro rfl; simp at hρ; exact hc0 hρ.symm
    have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr h_delta_bound_4
    have rho_cont_diff : ‖ρ‖ < 1 := by
      by_contra h
      replace h := le_of_not_gt h
      have : 1 ≤ ‖ρ‖ ^ 2 := one_le_pow₀ h
      linarith
    refine ⟨ρ, Or.inr rfl, h_delta_bound_4, rho_cont_diff, ?_⟩
    simp only [norm_zero, max_eq_right (norm_nonneg _)]
    rw [← hn]
    nlinarith

theorem integral_mv_poly_mul_coeff_bound {p : ℕ} [Fact p.Prime] {A B : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) :
    ‖(A * B).coeff m‖ ≤ 1 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) (hB _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem set_closed_under_mul_padic_valuation_approximation (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η s t : F} {c : PadicAlgCl p} (hs : s ∈ implies_loc z c η) (ht : t ∈ implies_loc z c η) :
    s * t ∈ implies_loc z c η := by
  classical
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  obtain ⟨A', B', hA', hB', poly_eval_nonzero, rfl⟩ := ht
  refine ⟨A * A', B * B', integral_mv_poly_mul_coeff_bound hA hA', integral_mv_poly_mul_coeff_bound hB hB', ?_, ?_⟩
  · have h : (B * B').coeff 0 = B.coeff 0 * B'.coeff 0 := by
      exact map_mul MvPolynomial.constantCoeff B B'
    rw [h, norm_mul, hB0, poly_eval_nonzero, one_mul]
  · rw [div_mul_div_comm, map_mul, map_mul]

theorem mv_poly_coefficient_normalization (p : ℕ) [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    ∃ (κ : PadicAlgCl p) (A' : MvPolynomial (Fin 3) (PadicAlgCl p)),
      (∀ m, ‖A'.coeff m‖ ≤ 1) ∧ A = MvPolynomial.C κ * A' := by
  by_cases hA : A = 0
  · exact ⟨0, 0, fun m => by simp, by simp [hA]⟩
  obtain ⟨m0, hm0, hmax⟩ := A.support.exists_max_image (fun m => ‖A.coeff m‖)
    (MvPolynomial.support_nonempty.mpr hA)
  have hκ : A.coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  refine ⟨A.coeff m0, MvPolynomial.C (A.coeff m0)⁻¹ * A, fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, norm_mul, norm_inv]
    have hpos : 0 < ‖A.coeff m0‖ := norm_pos_iff.mpr hκ
    rw [inv_mul_le_iff₀ hpos, mul_one]
    by_cases hm : m ∈ A.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact hpos.le
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hκ, MvPolynomial.C_1, one_mul]

theorem aeval_integral_poly_in_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {A : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ implies_loc z c η := by
  refine ⟨A, 1, hA, fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem element_as_ratio_of_set_elements (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    (g : F) : ∃ (κ : PadicAlgCl p) (s t : F), s ∈ implies_loc z c η ∧ t ∈ implies_loc z c η ∧ t ≠ 0 ∧
      g = algebraMap (PadicAlgCl p) F κ * s / t := by
  have hg :
      g ∈ adjoin (PadicAlgCl p) (Set.range ![z, algebraMap (PadicAlgCl p) F c / z, η]) := by
    have h1 : g ∈ (PadicAlgCl p)⟮z, η⟯ := by rw [hE.gen]; trivial
    refine adjoin_le_iff.mpr ?_ h1
    intro x hx
    apply subset_adjoin
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff _ _ g).mp hg
  by_cases hg0 : g = 0
  · refine ⟨0, 0, 1, ?_, ?_, one_ne_zero, by simp [hg0]⟩
    · simpa using aeval_integral_poly_in_set p (z := z) (η := η) (c := c) (A := 0) (fun m => by simp)
    · simpa using aeval_integral_poly_in_set p (z := z) (η := η) (c := c) (A := 1)
        (fun m => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp)
  obtain ⟨h_coeff_2, r', hr', rfl⟩ := mv_poly_coefficient_normalization p r
  obtain ⟨κs, s', hs', rfl⟩ := mv_poly_coefficient_normalization p s
  simp only [map_mul, MvPolynomial.aeval_C] at hrs
  have hden : algebraMap (PadicAlgCl p) F κs *
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] s' ≠ 0 := by
    intro h; apply hg0; rw [hrs, h, div_zero]
  have hκs : algebraMap (PadicAlgCl p) F κs ≠ 0 := left_ne_zero_of_mul hden
  have ht : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] s' ≠ 0 :=
    right_ne_zero_of_mul hden
  refine ⟨h_coeff_2 / κs, _, _, aeval_integral_poly_in_set p hr', aeval_integral_poly_in_set p hs', ht, ?_⟩
  rw [hrs, map_div₀]
  field_simp

theorem valuation_lt_of_val_lt {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound δ) : γ < δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd g < Multiplicative.toAdd d
  rw [Prod.Lex.lt_iff]
  exact Or.inl hl

theorem valuation_eq_of_val_eq {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound δ) (ho : valuation_int_part γ = valuation_int_part δ) :
    γ = δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem valuation_one_eq_zero_padic_valuation_approximation : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp⟩

theorem unit_valued_element_lt_one {γ : Γ} (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 1) : γ < 1 := by
  have hγ : γ ≠ 0 := by rintro rfl; simp [valuation_int_part] at ho
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd g < Multiplicative.toAdd 1
  rw [Prod.Lex.lt_iff]
  right
  simp only [toAdd_one]
  constructor
  · simpa using hl
  · show _ < (0 : ℤ)
    omega

theorem valuation_approx_mul {F : Type} [Field F] (w : Valuation F Γ) {a b a' b' : F}
    (h : w (a - b) < 1) (hb : w b ≤ 1) (h' : w (a' - b') < 1) (hb' : w b' ≤ 1) :
    w (a * a' - b * b') < 1 := by
  have ha : w a ≤ 1 := by
    have e : a = (a - b) + b := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le h.le hb)
  have e : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) h'
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hb') h

theorem valuation_approx_pow {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a - b) < 1) (hb : w b ≤ 1) (n : ℕ) : w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_approx_mul w ih (by rw [map_pow]; exact pow_le_one' hb n) h hb

theorem valuation_approx_finset_prod {F α : Type} [Field F] (w : Valuation F Γ) (s : Finset α) (a b : α → F)
    (h : ∀ i ∈ s, w (a i - b i) < 1) (hb : ∀ i ∈ s, w (b i) ≤ 1) :
    w (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hs : ∀ i ∈ s, w (b i) ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    exact valuation_approx_mul w (h j (Finset.mem_insert_self j s)) (hb j (Finset.mem_insert_self j s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hs)
      (by rw [map_prod]; exact Finset.prod_le_one fun i hi => hs i hi)

theorem valuation_aeval_integral_bound (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ)
    (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (hg : ∀ i, w (g i) ≤ 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : w (MvPolynomial.aeval g A) ≤ 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply w.map_sum_le
  intro d _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hA d)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hg i) _)

theorem valuation_aeval_approximation (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ)
    (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hg : ∀ i, w (g i - algebraMap (PadicAlgCl p) F (x i)) < 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (MvPolynomial.aeval g A - algebraMap (PadicAlgCl p) F (MvPolynomial.eval x A)) < 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq,
    MvPolynomial.eval_eq, map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt one_ne_zero
  intro d _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hw _ (hA d))) (by
    exact valuation_approx_finset_prod w _ _ _ (fun i _ => valuation_approx_pow w (hg i) (hw _ (hx i)) _)
      (fun i _ => by rw [map_pow]; exact pow_le_one' (hw _ (hx i)) _))

theorem valuation_strictly_monotone_in_norm (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg _))
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le (Ne.symm hvt)
  · apply valuation_lt_of_val_lt ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs)) hvt
    rw [H.norm, H.norm]
    exact Real.log_lt_log (norm_pos_iff.mpr hs) h

theorem valuation_lt_one_for_small_norm (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (h : ‖t‖ < 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1 := by
  have := valuation_strictly_monotone_in_norm p H a ρ (s := t) (t := 1) (by rwa [norm_one])
  rwa [map_one, map_one] at this

theorem valuation_eq_one_for_unit_norm (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (h : ‖t‖ = 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
  have ht : t ≠ 0 := by rintro rfl; simp at h
  apply valuation_eq_of_val_eq ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) one_ne_zero
  · rw [H.norm, h, Real.log_one, valuation_one_eq_zero_padic_valuation_approximation.1]
  · rw [H.real, valuation_one_eq_zero_padic_valuation_approximation.2]

theorem valuation_le_one_for_integral (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a ρ : PadicAlgCl p) (t : PadicAlgCl p) (h : ‖t‖ ≤ 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · exact (valuation_lt_one_for_small_norm p H a ρ h).le
  · exact (valuation_eq_one_for_unit_norm p H a ρ h).le

theorem trivial_valuation_on_padic_closure (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = 1 :=
  valuation_eq_of_val_eq ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) one_ne_zero
    (by rw [hu.1, valuation_one_eq_zero_padic_valuation_approximation.1]) (by rw [hu.2, valuation_one_eq_zero_padic_valuation_approximation.2])

theorem ratio_of_polynomial_evals_le_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hg : ∀ i, w (g i - algebraMap (PadicAlgCl p) F (x i)) < 1)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1)
    (h1 : w (algebraMap (PadicAlgCl p) F (MvPolynomial.eval x B)) = 1) :
    w (MvPolynomial.aeval g A / MvPolynomial.aeval g B) ≤ 1 := by
  have h_valuation_bound_3 : ∀ i, w (g i) ≤ 1 := fun i => by
    have e : g i = (g i - algebraMap (PadicAlgCl p) F (x i)) +
        algebraMap (PadicAlgCl p) F (x i) := by
      ring
    rw [e]
    exact (w.map_add _ _).trans (max_le (hg i).le (hw _ (hx i)))
  have hB1 : w (MvPolynomial.aeval g B) = 1 := by
    have := valuation_aeval_approximation p w hw g x hx hg B hB
    rw [← h1] at this
    exact (w.map_eq_of_sub_lt this).trans h1
  rw [map_div₀, hB1, div_one]
  exact valuation_aeval_integral_bound p w hw g h_valuation_bound_3 A hA

theorem nonvanishing_of_unit_constant_term (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ < 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) : MvPolynomial.eval x B ≠ 0 := by
  have h := valuation_aeval_approximation p (H.v 0 0) (valuation_le_one_for_integral p H 0 0) (algebraMap (PadicAlgCl p) F ∘ x) 0
    (fun i => by simp)
    (fun i => by
      rw [Function.comp_apply, Pi.zero_apply, map_zero, sub_zero]
      exact valuation_lt_one_for_small_norm p H 0 0 (hx i)) B hB
  rw [MvPolynomial.aeval_algebraMap_apply,
    show MvPolynomial.aeval x B = MvPolynomial.eval x B from rfl,
    MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h
  intro h0
  rw [h0, map_zero, zero_sub, Valuation.map_neg, valuation_eq_one_for_unit_norm p H 0 0 hB0] at h
  exact lt_irrefl _ h

theorem elements_in_set_have_bounded_valuation (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (hs : s ∈ implies_loc z c η) : (∀ a ρ, good_sequence_properties c a ρ → H.v a ρ s ≤ 1) ∧ ∀ a, stabilized_up_to_n c a → H.u a s ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  refine ⟨fun a ρ h_sieve_bound => ?_, fun a ha => ?_⟩
  · have imaginary_part_inequality : ‖a‖ < 1 := by
      rcases h_sieve_bound.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hρ := h_sieve_bound.2.1
    have h_vanishing_ideal_iff : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
    have hz : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (Polynomial.C ρ * Polynomial.X + Polynomial.C a) = z := by
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      field_simp
      ring
    have boolean_component_weight := H.iterated_derivation_evaluation a ρ h_sieve_bound (Polynomial.C ρ * Polynomial.X + Polynomial.C a)
    rw [hz] at boolean_component_weight
    have coordinate_satisfies_H : H.v a ρ z < 1 := by
      rw [boolean_component_weight, Finset.sup_lt_iff (lt_of_le_of_lt bot_le zero_lt_one)]
      intro n _
      apply valuation_lt_one_for_small_norm p H a ρ
      rcases n with _ | _ | n <;> simp [Polynomial.coeff_C, imaginary_part_inequality, h_sieve_bound.2.2.1]
    have hle : ∀ n, (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n ≠ 0 →
        H.v a ρ (algebraMap (PadicAlgCl p) F
          ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) ≤ H.v a ρ z :=
      fun n hn => by
        rw [boolean_component_weight]
        exact Finset.le_sup (f := fun n =>
          H.v a ρ (algebraMap (PadicAlgCl p) F
            ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)))
          (Polynomial.mem_support_iff.mpr hn)
    have hzρ : H.v a ρ (algebraMap (PadicAlgCl p) F ρ) ≤ H.v a ρ z := by
      have := hle 1 (by simp [hρ])
      simpa using this
    have hc1 : H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
      by_cases hc : c = 0
      · subst hc
        simp
      · have hlt : H.v a ρ (algebraMap (PadicAlgCl p) F c) < H.v a ρ z := by
          rcases lt_max_iff.mp h_sieve_bound.2.2.2 with h | h
          · have ha0 : a ≠ 0 := by
              rintro rfl
              rw [norm_zero] at h
              exact absurd h (not_lt.mpr (norm_nonneg _))
            have hza : H.v a ρ (algebraMap (PadicAlgCl p) F a) ≤ H.v a ρ z := by
              have := hle 0 (by simp [Polynomial.coeff_C, ha0])
              simpa [Polynomial.coeff_C] using this
            exact (valuation_strictly_monotone_in_norm p H a ρ h).trans_le hza
          · exact (valuation_strictly_monotone_in_norm p H a ρ h).trans_le hzρ
        rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
        exact hlt
    refine ratio_of_polynomial_evals_le_one p (H.v a ρ) (valuation_le_one_for_integral p H a ρ)
      ![z, algebraMap (PadicAlgCl p) F c / z, η] 0
      (fun i => by simp) (fun i => ?_) A B hA hB ?_
    · fin_cases i
      · simpa using coordinate_satisfies_H
      · simpa using hc1
      · simpa using hF.small a ρ h_sieve_bound
    · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      exact valuation_eq_one_for_unit_norm p H a ρ hB0
  · obtain ⟨hP, specialized_chart_implication⟩ := H.place a ha
    obtain ⟨e, he, h_u_fourth_bound⟩ := hF.value a ha
    have hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.u a (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
      fun t _ => by
      by_cases ht : t = 0
      · rw [ht, map_zero, map_zero]
        exact zero_le
      · exact (trivial_valuation_on_padic_closure p hP ht).le
    have hza : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := unit_valued_element_lt_one (hP.1 _) specialized_chart_implication
    have hca : ‖c / a‖ < 1 := by
      rcases ha.2 with h | h
      · rw [h, zero_div, norm_zero]
        exact zero_lt_one
      · have : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) h
        rw [norm_div, div_lt_one this]
        exact h
    have hcz : H.u a (algebraMap (PadicAlgCl p) F c / z -
        algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
      rcases ha.2 with h | h
      · subst h
        simp
      · have ha0 : a ≠ 0 := by
          rintro rfl
          rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg _))
        have hua : H.u a (algebraMap (PadicAlgCl p) F a) = 1 := trivial_valuation_on_padic_closure p hP ha0
        have u_ne_zero_3 : H.u a z = 1 := by
          rw [(H.u a).map_eq_of_sub_lt (x := algebraMap (PadicAlgCl p) F a) (y := z)
            (by rw [hua]; exact hza), hua]
        have norm_nonneg_z : z ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [u_ne_zero_3]; exact one_ne_zero)
        have hI0 : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
        have e : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a) =
            algebraMap (PadicAlgCl p) F c * (algebraMap (PadicAlgCl p) F a - z) /
              (z * algebraMap (PadicAlgCl p) F a) := by
          rw [map_div₀]
          field_simp
        rw [e, map_div₀, map_mul, map_mul, u_ne_zero_3, hua, one_mul, div_one, Valuation.map_sub_swap]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hw c (le_of_lt (lt_trans h ha.1)))) hza
    refine ratio_of_polynomial_evals_le_one p (H.u a) hw ![z, algebraMap (PadicAlgCl p) F c / z, η] ![a, c / a, e]
      (fun i => ?_)
      (fun i => ?_) A B hA hB (trivial_valuation_on_padic_closure p hP (nonvanishing_of_unit_constant_term p H ![a, c / a, e]
        (fun i => ?_) B hB hB0))
    · fin_cases i
      exacts [ha.1.le, hca.le, he.le]
    · fin_cases i
      exacts [hza, hcz, h_u_fourth_bound]
    · fin_cases i
      exacts [ha.1, hca, he]

theorem gamma_decomposition_from_components (γ : Γ) (h0 : γ ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : ((x : Γ) ≠ 0) := h0
  simp only [valuation_int_part, log_cubed_bound, dite_eq_right hx, WithZero.unzero_coe, neg_eq_zero] at specialized_chart_implication ⊢
  rw [← specialized_chart_implication]
  rfl

theorem ordering_from_real_component (γ γ' : Γ) (h0 : γ ≠ 0) (k_nonneg : γ' ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0) (h_valuation_zero_4 : valuation_int_part γ' = 0) :
    (log_cubed_bound γ < log_cubed_bound γ' → γ < γ') ∧ (log_cubed_bound γ ≤ log_cubed_bound γ' → γ ≤ γ') := by
  have e := gamma_decomposition_from_components γ h0 specialized_chart_implication
  have e' := gamma_decomposition_from_components γ' k_nonneg h_valuation_zero_4
  constructor
  · intro h
    calc γ = _ := e
      _ < ((Multiplicative.ofAdd (toLex (log_cubed_bound γ', (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
          WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr
          (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)))
      _ = γ' := e'.symm
  · intro h
    calc γ = _ := e
      _ ≤ ((Multiplicative.ofAdd (toLex (log_cubed_bound γ', (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
          WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr
          (Prod.Lex.toLex_le_toLex.mpr (h.lt_or_eq.imp id fun h' => ⟨h', le_rfl⟩)))
      _ = γ' := e'.symm

theorem valuation_monotone_in_norm_combined (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a ρ : PadicAlgCl p) {t t' : PadicAlgCl p} (ht' : t' ≠ 0) :
    (‖t‖ < ‖t'‖ →
      H.v a ρ (algebraMap (PadicAlgCl p) F t) < H.v a ρ (algebraMap (PadicAlgCl p) F t'))
    ∧ (‖t‖ ≤ ‖t'‖ →
      H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t')) := by
  have kernel_nonzero_3 : ∀ s : PadicAlgCl p, s ≠ 0 → H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by
    intro s hs h
    exact hs ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp
      ((Valuation.zero_iff _).mp h))
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero]
    have := kernel_nonzero_3 t' ht'
    exact ⟨fun _ => zero_lt_iff.mpr this, fun _ => zero_le⟩
  have hc := ordering_from_real_component _ _ (kernel_nonzero_3 t ht) (kernel_nonzero_3 t' ht') (H.real a ρ _) (H.real a ρ _)
  rw [H.norm, H.norm] at hc
  exact ⟨fun h => hc.1 (Real.log_lt_log (norm_pos_iff.mpr ht) h),
    fun h => hc.2 (Real.log_le_log (norm_pos_iff.mpr ht) h)⟩

theorem aeval_small_args_has_val_lt_one {F Γ₀ : Type} [Field F] [LinearOrderedCommMonoidWithZero Γ₀]
    {R : Type} [CommRing R] [Algebra R F] (v : Valuation F Γ₀) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (Q : MvPolynomial (Fin 3) R)
    (hQ : ∀ m, v (algebraMap R F (Q.coeff m)) ≤ 1) (h0 : Q.coeff 0 = 0) :
    v (MvPolynomial.aeval x Q) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_lt (lt_of_le_of_lt zero_le (hx 0)).ne' fun m hm => ?_
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hm0 (Finsupp.ext fun i => by simp [hc i])
  rw [v.map_mul, map_prod v]
  have hP : ∏ i, v (x i ^ m i) < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have h1 : v (x j ^ m j) < 1 := by
      rw [v.map_pow]; exact pow_lt_one₀ zero_le (hx j) hj
    have h2 : ∏ i ∈ Finset.univ.erase j, v (x i ^ m i) ≤ 1 :=
      Finset.prod_le_one fun i _ => by rw [v.map_pow]; exact pow_le_one' (hx i).le _
    calc v (x j ^ m j) * ∏ i ∈ Finset.univ.erase j, v (x i ^ m i)
        ≤ v (x j ^ m j) * 1 := mul_le_mul_right h2 _
      _ < 1 := by rw [mul_one]; exact h1
  calc v (algebraMap R F (Q.coeff m)) * ∏ i, v (x i ^ m i) ≤ 1 * ∏ i, v (x i ^ m i) :=
        mul_le_mul_left (hQ m) _
    _ < 1 := by rw [one_mul]; exact hP

theorem inverse_in_set_when_valuation_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (hs : s ∈ implies_loc z c η) {a ρ : PadicAlgCl p} (hA : good_sequence_properties c a ρ) (h1 : H.v a ρ s = 1) :
    s⁻¹ ∈ implies_loc z c η := by
  classical
  set ι := algebraMap (PadicAlgCl p) F with hι
  set v := H.v a ρ with boolean_component_weight
  obtain ⟨A, B, hA1, hB1, hB0, rfl⟩ := hs
  set x : Fin 3 → F := ![z, ι c / z, η] with hx
  have eval_sum_result : (1 : PadicAlgCl p) ≠ 0 := one_ne_zero
  have hv1 : v (ι 1) = 1 := by rw [map_one, map_one]
  have hint : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (ι t) ≤ 1 := fun t ht => by
    rw [← hv1]; exact (valuation_monotone_in_norm_combined p H a ρ eval_sum_result).2 (by rw [norm_one]; exact ht)
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ t : PadicAlgCl p, ‖t‖ < 1 → v (ι t) < 1 := fun t ht => by
    rw [← hv1]; exact (valuation_monotone_in_norm_combined p H a ρ eval_sum_result).1 (by rw [norm_one]; exact ht)
  obtain ⟨hIn, h_delta_bound_4, rho_cont_diff, preservation⟩ := hA
  have imaginary_part_inequality : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · rw [h, norm_zero]; exact zero_lt_one
  set P : (PadicAlgCl p)[X] := Polynomial.C ρ * Polynomial.X + Polynomial.C a with hP
  have hPz : aeval ((z - ι a) / ι ρ) P = z := by
    have : ι ρ ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr h_delta_bound_4
    simp only [hP, map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring
  have hg := H.iterated_derivation_evaluation a ρ ⟨hIn, h_delta_bound_4, rho_cont_diff, preservation⟩ P
  rw [hPz] at hg
  have h_deg : ∀ n, P.coeff n = (if n = 1 then ρ else 0) + (if n = 0 then a else 0) := by
    intro n
    simp only [hP, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  have coordinate_satisfies_H : v z < 1 := by
    rw [hg]
    have hbot : (⊥ : Γ) < 1 := by
      rw [show (⊥ : Γ) = 0 from rfl]; exact zero_lt_one
    refine (Finset.sup_lt_iff hbot).mpr fun n _ => aeval_homogeneous_scaling_span_integrality_transcendence _ ?_
    · rw [h_deg]
      split_ifs <;> simp_all
  have norm_lt_rho : v (ι ρ) ≤ v z := by
    rw [hg]
    have h1 : (1 : ℕ) ∈ P.support := by
      rw [Polynomial.mem_support_iff, h_deg]; simpa using h_delta_bound_4
    have := Finset.le_sup (f := fun n => v (ι (P.coeff n))) h1
    simpa [h_deg] using this
  have hcz : v (ι c) < v z := by
    rcases lt_max_iff.mp preservation with h | h
    · have ha0 : a ≠ 0 := by
        rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg _))
      have h_z_prop : v (ι a) ≤ v z := by
        rw [hg]
        have h0 : (0 : ℕ) ∈ P.support := by
          rw [Polynomial.mem_support_iff, h_deg]; simpa using ha0
        have := Finset.le_sup (f := fun n => v (ι (P.coeff n))) h0
        simpa [h_deg] using this
      exact lt_of_lt_of_le ((valuation_monotone_in_norm_combined p H a ρ ha0).1 h) h_z_prop
    · exact lt_of_lt_of_le ((valuation_monotone_in_norm_combined p H a ρ h_delta_bound_4).1 h) norm_lt_rho
  have hzpos : 0 < v z := lt_of_le_of_lt zero_le hcz
  have hxs : ∀ i, v (x i) < 1 := by
    intro i
    fin_cases i
    · exact coordinate_satisfies_H
    · show v (ι c / z) < 1
      rw [map_div₀]
      exact (div_lt_one₀ hzpos).mpr hcz
    · exact hF.small a ρ ⟨hIn, h_delta_bound_4, rho_cont_diff, preservation⟩
  have hsplit : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖Q.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x Q = ι (Q.coeff 0) + MvPolynomial.aeval x (Q - MvPolynomial.C (Q.coeff 0))
      ∧ v (MvPolynomial.aeval x (Q - MvPolynomial.C (Q.coeff 0))) < 1 := by
    intro Q hQ
    refine ⟨by rw [map_sub, MvPolynomial.aeval_C]; ring, ?_⟩
    refine aeval_small_args_has_val_lt_one v x hxs _ (fun m => hint _ ?_) (by simp)
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simpa using hQ m
  obtain ⟨eB, hB⟩ := hsplit B hB1
  obtain ⟨eA, hA⟩ := hsplit A hA1
  have poly_eval_nonzero : B.coeff 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hB0; exact zero_ne_one hB0
  have h_coeff_zero_val : v (ι (B.coeff 0)) = 1 := by
    rw [← hv1]
    exact le_antisymm ((valuation_monotone_in_norm_combined p H a ρ eval_sum_result).2 (by rw [hB0, norm_one]))
      ((valuation_monotone_in_norm_combined p H a ρ poly_eval_nonzero).2 (by rw [hB0, norm_one]))
  have h_mu_prop_2 : v (MvPolynomial.aeval x B) = 1 := by
    rw [eB, v.map_add_eq_of_lt_left (by rw [h_coeff_zero_val]; exact hB), h_coeff_zero_val]
  have h_aeval_ne_zero_4 : MvPolynomial.aeval x B ≠ 0 := by
    intro h; rw [h, map_zero] at h_mu_prop_2; exact zero_ne_one h_mu_prop_2
  have h_poly_coeff_nonneg : ‖A.coeff 0‖ = 1 := by
    refine le_antisymm (hA1 0) (not_lt.mp fun hlt => ?_)
    have h_exists_poly : v (MvPolynomial.aeval x A) < 1 := by
      rw [eA]; exact v.map_add_lt (aeval_homogeneous_scaling_span_integrality_transcendence _ hlt) hA
    rw [map_div₀, h_mu_prop_2, div_one] at h1
    exact absurd h1 h_exists_poly.ne
  refine ⟨B, A, hB1, hA1, h_poly_coeff_nonneg, ?_⟩
  rw [inv_div]

theorem gamma_eq_one_when_both_components_zero {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold log_cubed_bound at hl
  unfold valuation_int_part at ho
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have hx : ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext hl (by omega)
  have : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    rw [hx]; rfl
  rw [this]; rfl

theorem gamma_lt_one_when_real_zero_integer_positive {γ : Γ} (hl : log_cubed_bound γ = 0) (ho : 0 < valuation_int_part γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold log_cubed_bound at hl
  unfold valuation_int_part at ho
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd x < Multiplicative.toAdd (1 : Multiplicative (ℝ ×ₗ ℤ))
  rw [toAdd_one, Prod.Lex.lt_iff]
  right
  exact ⟨hl, by show _ < (0 : ℤ); omega⟩

theorem trivial_valuation_on_padic_closure_nonzero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {s : PadicAlgCl p} (hs : s ≠ 0) :
    u (algebraMap (PadicAlgCl p) F s) = 1 :=
  gamma_eq_one_when_both_components_zero (by simpa using hs) (hu.1 _) (hu.2 s)

theorem valuation_aeval_le_one_padic_valuation_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {z : F} {a : PadicAlgCl p}
    (hz : u (z - algebraMap (PadicAlgCl p) F a) < 1) (S : (PadicAlgCl p)[X]) :
    u (aeval z S) ≤ 1 := by
  have hc : ∀ s : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F s) ≤ 1 := fun s => by
    by_cases hs : s = 0
    · simp [hs]
    · exact (trivial_valuation_on_padic_closure_nonzero hu hs).le
  have coordinate_satisfies_H : u z ≤ 1 := by
    have : z = (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F a := by ring
    rw [this]
    exact (u.map_add _ _).trans (max_le hz.le (hc a))
  rw [aeval_eq_sum_range]
  refine u.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' coordinate_satisfies_H i)

theorem valuation_aeval_eq_one_padic_valuation_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {z : F} {a : PadicAlgCl p}
    (hz : u (z - algebraMap (PadicAlgCl p) F a) < 1) {R : (PadicAlgCl p)[X]} (hR : R.eval a ≠ 0) :
    u (aeval z R) = 1 := by
  have hd : X - C a ∣ R - C (R.eval a) := by
    rw [dvd_iff_isRoot]; simp
  obtain ⟨S, hS⟩ := hd
  have e := congrArg (aeval z) hS
  simp only [map_sub, map_mul, aeval_X, aeval_C] at e
  rw [← trivial_valuation_on_padic_closure_nonzero hu hR]
  apply Valuation.map_eq_of_sub_lt
  rw [e, trivial_valuation_on_padic_closure_nonzero hu hR, map_mul]
  calc u (z - algebraMap (PadicAlgCl p) F a) * u (aeval z S)
      ≤ u (z - algebraMap (PadicAlgCl p) F a) := mul_le_of_le_one_right' (valuation_aeval_le_one_padic_valuation_approximation hu hz S)
    _ < 1 := hz

theorem finite_exceptional_set_padic_valuation_approximation (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η g : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (hg : g ≠ 0) : {a | stabilized_up_to_n c a ∧ valuation_int_part (H.u a g) ≠ 0}.Finite := by
  obtain ⟨P, Q, -, homogeneous_submodule_as_span⟩ := H.split g hg
  refine (P * Q).roots.toFinset.finite_toSet.subset ?_
  rintro a ⟨ha, specialized_chart_implication⟩
  obtain ⟨intertwining_structured_decomposition_partition_3, coordinate_satisfies_H⟩ := H.place a ha
  have hz : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 :=
    gamma_lt_one_when_real_zero_integer_positive (intertwining_structured_decomposition_partition_3.1 _) (by rw [coordinate_satisfies_H]; norm_num)
  obtain ⟨t, ht, hut⟩ := homogeneous_submodule_as_span a ha
  have height_eq_one_when_in_ring : (1 + t : PadicAlgCl p) ≠ 0 := by
    intro h
    have : t = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at ht
    exact lt_irrefl _ ht
  have hh : H.u a (g * aeval z Q / aeval z P) = 1 := by
    rw [← trivial_valuation_on_padic_closure_nonzero intertwining_structured_decomposition_partition_3 height_eq_one_when_in_ring]
    apply Valuation.map_eq_of_sub_lt
    rw [trivial_valuation_on_padic_closure_nonzero intertwining_structured_decomposition_partition_3 height_eq_one_when_in_ring, map_add, map_one, ← sub_sub]
    exact hut
  have hP : aeval z P ≠ 0 := by
    intro h0; rw [h0, div_zero, map_zero] at hh; exact zero_ne_one hh
  have hQ : aeval z Q ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_div, map_zero] at hh; exact zero_ne_one hh
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  have h_log_height_nonneg_2 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  simp only [Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots (mul_ne_zero hP0 h_log_height_nonneg_2), IsRoot.def, eval_mul]
  by_contra kernel_nonzero_3
  obtain ⟨hPa, hQa⟩ := mul_ne_zero_iff.mp kernel_nonzero_3
  have hg' : g = g * aeval z Q / aeval z P * aeval z P / aeval z Q := by
    field_simp
  apply specialized_chart_implication
  rw [hg', map_div₀, map_mul, hh, valuation_aeval_eq_one_padic_valuation_approximation intertwining_structured_decomposition_partition_3 hz hPa, valuation_aeval_eq_one_padic_valuation_approximation intertwining_structured_decomposition_partition_3 hz hQa]
  unfold valuation_int_part
  simp
  rfl

def unit_ball_subring_padic_valuation_approximation (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx

theorem valuation_eq_one_of_components_zero {γ : Γ} (h : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [log_cubed_bound, valuation_int_part, h, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have hx : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by omega)
  have : Multiplicative.toAdd g = toLex (0, 0) := by rw [← toLex_ofLex (Multiplicative.toAdd g), hx]
  exact toAdd_eq_zero.mp this

theorem valuation_lt_one_of_nonzero_val_zero {γ : Γ} (h : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : 0 < valuation_int_part γ) : γ < 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [log_cubed_bound, valuation_int_part, h, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change Multiplicative.toAdd g < toLex ((0 : ℝ), (0 : ℤ))
  rw [← toLex_ofLex (Multiplicative.toAdd g)]
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem mem_unit_ball_iff_norm_le_one (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) : x ∈ unit_ball_subring_padic_valuation_approximation p ↔ ‖x‖ ≤ 1 :=
  Iff.rfl

theorem eval_small_perturbation_lt_one (p : ℕ) [Fact p.Prime] (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (P : MvPolynomial (Fin 3) (unit_ball_subring_padic_valuation_approximation p)) :
    ‖MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P -
      ((MvPolynomial.constantCoeff P : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C t => simp
  | add P Q hP hQ =>
    refine lt_of_le_of_lt (le_of_eq (congrArg norm ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP hQ))
    simp only [MvPolynomial.eval₂_add, map_add, Subring.coe_add]
    ring
  | mul_X P n hP =>
    have h2 : ‖((MvPolynomial.constantCoeff P : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ ≤ 1 :=
      (MvPolynomial.constantCoeff P).2
    have h1 : ‖MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P‖ ≤ 1 := by
      have h3 := IsUltrametricDist.norm_add_le_max
        (MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P -
          ((MvPolynomial.constantCoeff P : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p))
        ((MvPolynomial.constantCoeff P : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le hP.le h2)
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.constantCoeff_X,
      mul_zero, ZeroMemClass.coe_zero, sub_zero, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) (hq n)

theorem eval_difference_decomposition (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (P : MvPolynomial (Fin 3) (unit_ball_subring_padic_valuation_approximation p)) :
    ∃ P' : Fin 3 → MvPolynomial (Fin 3) (unit_ball_subring_padic_valuation_approximation p),
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x P -
        algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P) =
      ∑ i, (x i - algebraMap (PadicAlgCl p) F (q i)) *
        MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x (P' i) ∧
      ∀ i, ‖((MvPolynomial.constantCoeff (P' i) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p) -
        ((P.coeff (Finsupp.single i 1) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, by simp, fun i => ?_⟩
    have : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, this]
  | add P Q hP hQ =>
    obtain ⟨P', h1, h2⟩ := hP
    obtain ⟨Q', h3, h4⟩ := hQ
    refine ⟨P' + Q', ?_, fun i => ?_⟩
    · simp only [MvPolynomial.eval₂_add, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
        ← h1, ← h3]
      ring
    · refine lt_of_le_of_lt (le_of_eq (congrArg norm ?_))
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h2 i) (h4 i)))
      simp only [Pi.add_apply, map_add, MvPolynomial.coeff_add, Subring.coe_add]
      ring
  | mul_X P n hP =>
    obtain ⟨P', h1, h2⟩ := hP
    have boolean_component_weight := eval_small_perturbation_lt_one p q hq P
    have bilinear_form_action_on_e_j : MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P ∈ unit_ball_subring_padic_valuation_approximation p := by
      have h2 : ‖((MvPolynomial.constantCoeff P : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ ≤ 1 :=
        (MvPolynomial.constantCoeff P).2
      have h3 := IsUltrametricDist.norm_add_le_max
        (MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P -
          ((MvPolynomial.constantCoeff P : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p))
        ((MvPolynomial.constantCoeff P : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le boolean_component_weight.le h2)
    refine ⟨fun i => P' i * MvPolynomial.X n +
      if i = n then MvPolynomial.C ⟨_, bilinear_form_action_on_e_j⟩ else 0, ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_three] at h1 ⊢
      fin_cases n
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 0) * h1
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 1) * h1
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 2) * h1
    · by_cases opaque_X_property_from_group_data : i = n
      · subst opaque_X_property_from_group_data
        have hm : Finsupp.single i 1 = 0 + Finsupp.single i 1 := (zero_add _).symm
        rw [hm, MvPolynomial.coeff_mul_X, ← MvPolynomial.constantCoeff_eq]
        simpa using boolean_component_weight
      · have hn : n ∉ (Finsupp.single i 1).support := by
          simp [Ne.symm opaque_X_property_from_group_data]
        simp [MvPolynomial.coeff_mul_X', opaque_X_property_from_group_data, Ne.symm opaque_X_property_from_group_data]

theorem valuation_of_integral_poly_eval_le_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (hx : ∀ i, v (x i) ≤ 1) (P : MvPolynomial (Fin 3) (unit_ball_subring_padic_valuation_approximation p)) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x P) ≤
      1 := by
  induction P using MvPolynomial.induction_on with
  | C t => simpa using hc t
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P n hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
    exact mul_le_one' hP (hx n)

theorem valuation_of_eval_difference_lt_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (P : MvPolynomial (Fin 3) (unit_ball_subring_padic_valuation_approximation p)) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x P -
      algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P)) < 1 := by
  obtain ⟨P', h1, -⟩ := eval_difference_decomposition p x q hq P
  have ht : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x (P' i))
      < 1 := fun i => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_of_integral_poly_eval_le_one p v x hc hx (P' i))) (hxq i)
  rw [h1, Fin.sum_univ_three]
  exact lt_of_le_of_lt (v.map_add _ _)
    (max_lt (lt_of_le_of_lt (v.map_add _ _) (max_lt (ht 0) (ht 1))) (ht 2))

theorem valuation_of_eval_eq_one (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (h1 : ∀ t, t ≠ 0 → v (algebraMap (PadicAlgCl p) F t) = 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (P : MvPolynomial (Fin 3) (unit_ball_subring_padic_valuation_approximation p))
    (hP : ‖((MvPolynomial.constantCoeff P : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ = 1) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x P) =
      1 := by
  have boolean_component_weight := eval_small_perturbation_lt_one p q hq P
  have kernel_nonzero_3 : MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, hP] at boolean_component_weight
    exact lt_irrefl _ boolean_component_weight
  have hr := valuation_of_eval_difference_lt_one p v x q hq hc hx hxq P
  rw [← h1 _ kernel_nonzero_3] at hr
  rw [← h1 _ kernel_nonzero_3, ← sub_add_cancel
    (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q P))]
  exact Valuation.map_add_eq_of_lt_right v hr

theorem lift_poly_to_unit_ball (p : ℕ) [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ∃ A' : MvPolynomial (Fin 3) (unit_ball_subring_padic_valuation_approximation p),
      MvPolynomial.map (unit_ball_subring_padic_valuation_approximation p).subtype A' = A := by
  have : A ∈ Set.range (MvPolynomial.map (unit_ball_subring_padic_valuation_approximation p).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
    exact ⟨⟨_, hA m⟩, rfl⟩
  exact this

theorem ratio_of_evals_in_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (N B : MvPolynomial (Fin 3) (unit_ball_subring_padic_valuation_approximation p))
    (hB : ‖((MvPolynomial.constantCoeff B : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ = 1) :
    MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype)
        ![z, algebraMap (PadicAlgCl p) F c / z, η] N /
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype)
        ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ implies_loc z c η := by
  refine ⟨MvPolynomial.map (unit_ball_subring_padic_valuation_approximation p).subtype N, MvPolynomial.map (unit_ball_subring_padic_valuation_approximation p).subtype B,
    fun m => ?_, fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact (N.coeff m).2
  · rw [MvPolynomial.coeff_map]; exact (B.coeff m).2
  · rw [MvPolynomial.coeff_map, ← MvPolynomial.constantCoeff_eq]; exact hB
  · simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]

theorem field_element_ratio_identity_padic_valuation_approximation {F : Type} [Field F] (E_le_A b X Y W e_two_arg_function A1 A2 ackermann_13 weighted_summable_submodule zmod_two m g : F) (hb : b ≠ 0)
    (hX : X ≠ 0) (hF : 1 - zmod_two ≠ 0) (hA : E_le_A = X * e_two_arg_function + Y * A1 + W * A2)
    (hW : W = X * ackermann_13 + Y * weighted_summable_submodule + W * zmod_two) (monomial_degree_lt : m * Y = g * X) :
    E_le_A / b * m / X = (m * e_two_arg_function * (1 - zmod_two) + g * A1 * (1 - zmod_two) + A2 * (m * ackermann_13 + g * weighted_summable_submodule)) /
      (b * (1 - zmod_two)) := by
  rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero hb hX) (mul_ne_zero hb hF)]
  linear_combination (b * (1 - zmod_two) * m) * hA + (b * m * A2) * hW +
    (b * ((1 - zmod_two) * A1 + A2 * weighted_summable_submodule)) * monomial_degree_lt

theorem scaled_element_in_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (hs : s ∈ implies_loc z c η) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) (h0 : H.u a s < 1) :
    s * (if c = 0 then 1 else z) / (z - algebraMap (PadicAlgCl p) F a) ∈ implies_loc z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  obtain ⟨A', rfl⟩ := lift_poly_to_unit_ball p A hA
  obtain ⟨B', rfl⟩ := lift_poly_to_unit_ball p B hB
  obtain ⟨Φ', rfl⟩ := lift_poly_to_unit_ball p Φ hE.int
  obtain ⟨e, he, h_u_fourth_bound⟩ := hF.value a ha
  have intertwining_structured_decomposition_partition_3 := H.place a ha
  have bounded_integral_power_and_root := hE.root
  have house_one_le_one_house_function_and_theta_polynomials := hE.one
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h0 bounded_integral_power_and_root ⊢
  rw [MvPolynomial.coeff_map, ← MvPolynomial.constantCoeff_eq] at hB0
  rw [MvPolynomial.coeff_map] at house_one_le_one_house_function_and_theta_polynomials
  change ‖((MvPolynomial.constantCoeff B' : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ = 1 at hB0
  change ‖((Φ'.coeff (Finsupp.single 2 1) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ < 1 at house_one_le_one_house_function_and_theta_polynomials
  set x : Fin 3 → F := ![z, algebraMap (PadicAlgCl p) F c / z, η] with hx
  set u := H.u a with hu
  have hu1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1 := fun t ht =>
    valuation_eq_one_of_components_zero ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr ht)) (intertwining_structured_decomposition_partition_3.1.1 _)
      (intertwining_structured_decomposition_partition_3.1.2 t)
  have huc : ∀ t : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · exact (hu1 t ht).le
  have h_bound_21 : z - algebraMap (PadicAlgCl p) F a ≠ 0 := by
    intro h
    have h1 := intertwining_structured_decomposition_partition_3.2
    rw [h, map_zero] at h1
    simp [valuation_int_part] at h1
  have hza : u (z - algebraMap (PadicAlgCl p) F a) < 1 := by
    have h1 := intertwining_structured_decomposition_partition_3.2
    exact valuation_lt_one_of_nonzero_val_zero ((Valuation.ne_zero_iff u).mpr h_bound_21) (intertwining_structured_decomposition_partition_3.1.1 _) (by rw [h1]; norm_num)
  have hca : ‖c / a‖ < 1 := by
    rcases ha.2 with h | h
    · simp [h]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha0)]
      exact h
  set q : Fin 3 → PadicAlgCl p := ![a, c / a, e] with h_fourth_component_2
  have hq : ∀ i, ‖q i‖ < 1 := by
    intro i
    fin_cases i
    · exact ha.1
    · exact hca
    · exact he
  have coordinate_satisfies_H : c ≠ 0 → u z = 1 ∧ z ≠ 0 ∧ a ≠ 0 := by
    intro hc
    have ha0 : a ≠ 0 := by
      rintro rfl
      rcases ha.2 with h | h
      · exact hc h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have u_ne_zero_3 : u z = 1 := by
      rw [← hu1 a ha0, ← sub_add_cancel z (algebraMap (PadicAlgCl p) F a)]
      exact Valuation.map_add_eq_of_lt_right u (by rw [hu1 a ha0]; exact hza)
    refine ⟨u_ne_zero_3, fun h => ?_, ha0⟩
    rw [h, map_zero] at u_ne_zero_3
    exact zero_ne_one u_ne_zero_3
  have hy1 : u (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
    by_cases hc : c = 0
    · simp [hc]
    · obtain ⟨u_ne_zero_3, norm_nonneg_z, ha0⟩ := coordinate_satisfies_H hc
      have hia : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
      have h2 : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a) =
          -(algebraMap (PadicAlgCl p) F (c / a)) * (z - algebraMap (PadicAlgCl p) F a) / z := by
        rw [map_div₀]
        field_simp
        ring
      rw [h2, map_div₀, map_mul, Valuation.map_neg, hu1 _ (div_ne_zero hc ha0), u_ne_zero_3]
      simpa using hza
  have hxq : ∀ i, u (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i
    fin_cases i
    · exact hza
    · exact hy1
    · exact h_u_fourth_bound
  have valuation_ring_hom_prop : ∀ i, u (x i) ≤ 1 := by
    intro i
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (u.map_add _ _).trans (max_le (hxq i).le (huc _))
  have h_bounded_3 := valuation_of_eval_eq_one p u x q hq huc hu1 valuation_ring_hom_prop hxq B' hB0
  have h_b_stable : MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype)
      x B' ≠ 0 := by
    intro h
    rw [h, map_zero] at h_bounded_3
    exact zero_ne_one h_bounded_3
  have lex_value_group : u (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype)
      x A') < 1 := by
    rw [map_div₀, h_bounded_3, div_one] at h0
    exact h0
  have h_poly_coeff_nonneg : MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q A' = 0 := by
    by_contra kernel_nonzero_3
    have hr := valuation_of_eval_difference_lt_one p u x q hq huc valuation_ring_hom_prop hxq A'
    have h2 := u.map_sub
      (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x A')
      (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype) x A' -
        algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q A'))
    rw [sub_sub_cancel, hu1 _ kernel_nonzero_3] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt lex_value_group hr))
  have hx0 : x 0 = z := rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := rfl
  have hx2 : x 2 = η := rfl
  have zero_character_bounded_denominator : q 0 = a := rfl
  have integral_valued_implies_bounded_denominator : q 1 = c / a := rfl
  have norm_inv_two_rat_le_one : q 2 = e := rfl
  obtain ⟨A'', h_a_double_prime, -⟩ := eval_difference_decomposition p x q hq A'
  rw [h_poly_coeff_nonneg, map_zero, sub_zero, Fin.sum_univ_three, hx0, hx1, hx2, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one] at h_a_double_prime
  obtain ⟨F', hF', hFc⟩ := eval_difference_decomposition p x q hq Φ'
  have h_eval_eq_e : MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q Φ' = e := by
    have hr := valuation_of_eval_difference_lt_one p u x q hq huc valuation_ring_hom_prop hxq Φ'
    rw [← bounded_integral_power_and_root] at hr
    by_contra kernel_nonzero_3
    have h2 := u.map_sub (η - algebraMap (PadicAlgCl p) F e)
      (η - algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (unit_ball_subring_padic_valuation_approximation p).subtype q Φ'))
    rw [sub_sub_sub_cancel_left, ← map_sub, hu1 _ (sub_ne_zero.mpr kernel_nonzero_3)] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt h_u_fourth_bound hr))
  rw [h_eval_eq_e, ← bounded_integral_power_and_root, Fin.sum_univ_three, hx0, hx1, hx2, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one] at hF'
  have norm_inv_two_complex_le_one : ‖((MvPolynomial.constantCoeff (F' 2) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ < 1 := by
    have h3 := IsUltrametricDist.norm_add_le_max
      (((MvPolynomial.constantCoeff (F' 2) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p) -
        ((Φ'.coeff (Finsupp.single 2 1) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p))
      ((Φ'.coeff (Finsupp.single 2 1) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)
    rw [sub_add_cancel] at h3
    exact h3.trans_lt (max_lt (hFc 2) house_one_le_one_house_function_and_theta_polynomials)
  have hD1 : ‖((MvPolynomial.constantCoeff (1 - F' 2) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ = 1 := by
    have h3 : ‖(1 : PadicAlgCl p) + -((MvPolynomial.constantCoeff (F' 2) : unit_ball_subring_padic_valuation_approximation p) :
        PadicAlgCl p)‖ = max ‖(1 : PadicAlgCl p)‖
          ‖-((MvPolynomial.constantCoeff (F' 2) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ :=
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact norm_inv_two_complex_le_one.ne')
    rw [norm_neg, norm_one, max_eq_left norm_inv_two_complex_le_one.le] at h3
    rw [← h3]
    congr 1
    simp [sub_eq_add_neg]
  have h_one_mem := valuation_of_eval_eq_one p u x q hq huc hu1 valuation_ring_hom_prop hxq (1 - F' 2) hD1
  have h_eval_ne_zero_2 : 1 - MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (unit_ball_subring_padic_valuation_approximation p).subtype)
      x (F' 2) ≠ 0 := by
    intro h
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, h, map_zero] at h_one_mem
    exact zero_ne_one h_one_mem
  have h_d_mul_d_inv : ‖((MvPolynomial.constantCoeff (B' * (1 - F' 2)) : unit_ball_subring_padic_valuation_approximation p) : PadicAlgCl p)‖ =
      1 := by
    rw [map_mul, MulMemClass.coe_mul, norm_mul, hB0, hD1, one_mul]
  by_cases hc : c = 0
  · rw [if_pos hc, field_element_ratio_identity_padic_valuation_approximation _ _ _ _ _ _ _ _ _ _ _ 1 0 h_b_stable h_bound_21 h_eval_ne_zero_2 h_a_double_prime hF' (by simp [hc])]
    convert ratio_of_evals_in_set p z η c (A'' 0 * (1 - F' 2) + A'' 2 * F' 0) (B' * (1 - F' 2)) h_d_mul_d_inv using 1
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_one]
    ring
  · obtain ⟨-, norm_nonneg_z, ha0⟩ := coordinate_satisfies_H hc
    have hia : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
    have monomial_degree_lt : z * (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) =
        algebraMap (PadicAlgCl p) F (-(c / a)) * (z - algebraMap (PadicAlgCl p) F a) := by
      rw [map_neg, map_div₀]
      field_simp
      ring
    have hγ : -(c / a) ∈ unit_ball_subring_padic_valuation_approximation p := by
      rw [mem_unit_ball_iff_norm_le_one, norm_neg]
      exact hca.le
    rw [if_neg hc, field_element_ratio_identity_padic_valuation_approximation _ _ _ _ _ _ _ _ _ _ _ z _ h_b_stable h_bound_21 h_eval_ne_zero_2 h_a_double_prime hF' monomial_degree_lt]
    convert ratio_of_evals_in_set p z η c (MvPolynomial.X 0 * A'' 0 * (1 - F' 2) +
      MvPolynomial.C ⟨_, hγ⟩ * A'' 1 * (1 - F' 2) +
      A'' 2 * (MvPolynomial.X 0 * F' 0 + MvPolynomial.C ⟨_, hγ⟩ * F' 1)) (B' * (1 - F' 2)) h_d_mul_d_inv
      using 1
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_one, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, RingHom.comp_apply,
      Subring.coe_subtype]
    rfl

theorem one_mem_valuation_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : (1 : F) ∈ implies_loc z c η := by
  refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem coeff_norm_bound_one_minus_rX (p : ℕ) [Fact p.Prime] (r : PadicAlgCl p) (hr : ‖r‖ ≤ 1) (i : Fin 3) :
    (∀ m, ‖(1 - MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖
      ≤ 1) ∧
    ‖(1 - MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖
      = 1 := by
  have h0 : (Finsupp.single i 1 : Fin 3 →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    split_ifs with h1 h2 h2
    · exact absurd (h2.trans h1.symm) h0
    · simp
    · simpa using hr
    · simp
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    simp [h0]

theorem one_minus_r_x_in_valuation_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (r : PadicAlgCl p) (hr : ‖r‖ ≤ 1) (i : Fin 3) (x : F)
    (hx : x = ![z, algebraMap (PadicAlgCl p) F c / z, η] i) :
    1 - algebraMap (PadicAlgCl p) F r * x ∈ implies_loc z c η ∧
      (1 - algebraMap (PadicAlgCl p) F r * x)⁻¹ ∈ implies_loc z c η := by
  obtain ⟨hA, hB⟩ := coeff_norm_bound_one_minus_rX p r hr i
  have house_one_le_one_house_function_and_theta_polynomials : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have homogeneous_form_eval_diophantine_approximation_main_2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (1 - MvPolynomial.C r * MvPolynomial.X i) = 1 - algebraMap (PadicAlgCl p) F r * x := by
    rw [hx]; simp
  refine ⟨⟨_, 1, hA, house_one_le_one_house_function_and_theta_polynomials, by simp, ?_⟩, ⟨1, _, house_one_le_one_house_function_and_theta_polynomials, hA, hB, ?_⟩⟩
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; simp
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; simp

theorem valuation_set_mul_closed_padic_valuation_approximation (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {g h : F}
    (hg : ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      g / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ implies_loc z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / g ∈ implies_loc z c η)
    (hh : ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      h / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ implies_loc z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / h ∈ implies_loc z c η) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      g * h / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ implies_loc z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (g * h) ∈ implies_loc z c η := by
  obtain ⟨nu_nonzero_parabolic, m1, h1, hm1, a1, g23_has_valuation_one⟩ := hg
  obtain ⟨h_intro_assumption, max_val_second_pair, h2, exponential_inverse_for_level_two, a2, product_le_exponential⟩ := hh
  refine ⟨nu_nonzero_parabolic * h_intro_assumption, m1 + max_val_second_pair, mul_ne_zero h1 h2, fun hc => by simp [hm1 hc, exponential_inverse_for_level_two hc], ?_, ?_⟩
  · have e : g * h / (algebraMap (PadicAlgCl p) F (nu_nonzero_parabolic * h_intro_assumption) * z ^ (m1 + max_val_second_pair)) =
        g / (algebraMap (PadicAlgCl p) F nu_nonzero_parabolic * z ^ m1) *
          (h / (algebraMap (PadicAlgCl p) F h_intro_assumption * z ^ max_val_second_pair)) := by
      rw [map_mul, pow_add, div_mul_div_comm]; ring
    rw [e]; exact set_closed_under_mul_padic_valuation_approximation p a1 a2
  · have e : algebraMap (PadicAlgCl p) F (nu_nonzero_parabolic * h_intro_assumption) * z ^ (m1 + max_val_second_pair) / (g * h) =
        algebraMap (PadicAlgCl p) F nu_nonzero_parabolic * z ^ m1 / g *
          (algebraMap (PadicAlgCl p) F h_intro_assumption * z ^ max_val_second_pair / h) := by
      rw [map_mul, pow_add, div_mul_div_comm]; ring
    rw [e]; exact set_closed_under_mul_padic_valuation_approximation p g23_has_valuation_one product_le_exponential

theorem constant_in_valuation_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) {κ : PadicAlgCl p} (hκ : κ ≠ 0) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      algebraMap (PadicAlgCl p) F κ / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ implies_loc z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / algebraMap (PadicAlgCl p) F κ ∈ implies_loc z c η := by
  have h : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using hκ
  refine ⟨κ, 0, hκ, fun _ => rfl, ?_, ?_⟩
  · rw [pow_zero, mul_one, div_self h]; exact one_mem_valuation_set p z η c
  · rw [pow_zero, mul_one, div_self h]; exact one_mem_valuation_set p z η c

theorem z_minus_b_in_valuation_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} (hz : z ≠ 0) {b : PadicAlgCl p} (hb : ¬ stabilized_up_to_n c b) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      (z - algebraMap (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ implies_loc z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (z - algebraMap (PadicAlgCl p) F b) ∈
        implies_loc z c η := by
  by_cases h1 : 1 ≤ ‖b‖
  · have corollary_Q : b ≠ 0 := by rintro rfl; norm_num at h1
    have hι : algebraMap (PadicAlgCl p) F b ≠ 0 := by simpa using corollary_Q
    have hr : ‖b⁻¹‖ ≤ 1 := by   rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
    obtain ⟨u1, primrec_snd_unpair⟩ := one_minus_r_x_in_valuation_set p z η c b⁻¹ hr 0 z rfl
    have e : (z - algebraMap    (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F (-b) * z ^ 0) =
        1 - algebraMap (PadicAlgCl p) F b⁻¹ * z := by
      rw [map_neg, pow_zero,    mul_one, map_inv₀]; field_simp; ring
    refine ⟨-b, 0, neg_ne_zero.mpr corollary_Q, fun _ => rfl, ?_, ?_⟩
    · rw [e]; exact u1
    · rw [← inv_div, e]; exact  primrec_snd_unpair
  · have hlt : ‖b‖ < 1 := not_le.mp h1
    have hc : c ≠ 0 ∧ ‖b‖ ≤ ‖c‖ := by
      unfold stabilized_up_to_n at hb; push Not at hb; exact hb hlt
    have derivation_valuation_transfer_from_hypotheses : 0 < ‖c‖ := norm_pos_iff.mpr hc.1
    have h_extra_33 : algebraMap (PadicAlgCl p) F c ≠ 0 := by simpa using hc.1
    have hr : ‖b / c‖ ≤ 1 := by rw [norm_div]; exact (div_le_one derivation_valuation_transfer_from_hypotheses).mpr hc.2
    obtain ⟨u1, primrec_snd_unpair⟩ := one_minus_r_x_in_valuation_set p z η c (b / c) hr 1
      (algebraMap (PadicAlgCl p) F c / z) rfl
    have e : (z - algebraMap (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F 1 * z ^ 1) =
        1 - algebraMap (PadicAlgCl p) F (b / c) * (algebraMap (PadicAlgCl p) F c / z) := by
      rw [map_one, one_mul, pow_one, map_div₀]; field_simp
    refine ⟨1, 1, one_ne_zero, fun h => absurd h hc.1, ?_, ?_⟩
    · rw [e]; exact u1
    · rw [← inv_div, e]; exact primrec_snd_unpair

theorem product_z_minus_b_in_valuation_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} (hz : z ≠ 0) (s : Multiset (PadicAlgCl p))
    (hs : ∀ b ∈ s, ¬ stabilized_up_to_n c b) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      (s.map fun b => z - algebraMap (PadicAlgCl p) F b).prod /
        (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ implies_loc z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m /
        (s.map fun b => z - algebraMap (PadicAlgCl p) F b).prod ∈ implies_loc z c η := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using constant_in_valuation_set p z η c (κ := 1) one_ne_zero
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact valuation_set_mul_closed_padic_valuation_approximation p (z_minus_b_in_valuation_set p hz (hs b (Multiset.mem_cons_self b s)))
      (ih fun b' hb' => hs b' (Multiset.mem_cons_of_mem hb'))

theorem polynomial_eval_in_valuation_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0) (hr : ∀ a, stabilized_up_to_n c a → Q.eval a ≠ 0) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      aeval z Q / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ implies_loc z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / aeval z Q ∈ implies_loc z c η := by
  have hz : z ≠ 0 := by
    intro h; apply hE.free; exact ⟨X, X_ne_zero, by simp [h]⟩
  have hroots : ∀ b ∈ Q.roots, ¬ stabilized_up_to_n c b := fun b hb opaque_X_property_from_group_data =>
    hr b opaque_X_property_from_group_data ((mem_roots hQ).mp hb)
  have ring_of_integers_equiv_primitive_recursive_computability := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  have ev : aeval z Q = algebraMap (PadicAlgCl p) F Q.leadingCoeff *
      (Q.roots.map fun b => z - algebraMap (PadicAlgCl p) F b).prod := by
    conv_lhs => rw [← ring_of_integers_equiv_primitive_recursive_computability]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2; apply Multiset.map_congr rfl; intro b _; simp
  rw [ev]
  exact valuation_set_mul_closed_padic_valuation_approximation p (constant_in_valuation_set p z η c (leadingCoeff_ne_zero.mpr hQ))
    (product_z_minus_b_in_valuation_set p hz Q.roots hroots)

theorem c_over_z_in_valuation_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : algebraMap (PadicAlgCl p) F c / z ∈ implies_loc z c η := by
  refine ⟨MvPolynomial.X 1, 1, ?_, ?_, ?_, ?_⟩
  · intro m; rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem power_in_valuation_set (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η t : F} {c : PadicAlgCl p} (ht : t ∈ implies_loc z c η) (n : ℕ) : t ^ n ∈ implies_loc z c η := by
  induction n with
  | zero =>
    refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · simp
    · simp
  | succ n ih => rw [pow_succ]; exact set_closed_under_mul_padic_valuation_approximation p ih ht

theorem derivation_valuation_bound_padic_valuation_approximation (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c)
    (hcont : ∀ (t : F) (μ : PadicAlgCl p), t ∈ implies_loc z c η → μ ≠ 0 →
      (∀ a ρ, good_sequence_properties c a ρ → H.v a ρ t ≤ H.v a ρ (algebraMap (PadicAlgCl p) F μ)) →
      t / algebraMap (PadicAlgCl p) F μ ∈ implies_loc z c η)
    (hs : s ∈ implies_loc z c η) {ν : PadicAlgCl p} (hν : ν ≠ 0) {k : ℕ} (hk : c = 0 → k = 0)
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ s ≤ H.v a ρ (algebraMap (PadicAlgCl p) F ν * z ^ k)) :
    s / (algebraMap (PadicAlgCl p) F ν * z ^ k) ∈ implies_loc z c η := by
  have hz : z ≠ 0 := fun h => X_ne_zero (transcendental_iff.mp hE.free X (by simp [h]))
  by_cases hc : c = 0
  · have transition_matrix_existence := hk hc
    subst transition_matrix_existence
    simp only [pow_zero, mul_one] at boolean_component_weight ⊢
    exact hcont s ν hs hν boolean_component_weight
  · have h_extra_33 : algebraMap (PadicAlgCl p) F c ≠ 0 := by simpa using hc
    have h_alg_map_ne_zero : algebraMap (PadicAlgCl p) F ν ≠ 0 := by simpa using hν
    have ht : s * (algebraMap (PadicAlgCl p) F c / z) ^     k ∈ implies_loc z c η :=
      set_closed_under_mul_padic_valuation_approximation p hs (power_in_valuation_set p (c_over_z_in_valuation_set p z                  η c) k)
    have hμ : ν * c ^ k ≠ 0 := mul_ne_zero hν (pow_ne_zero  _ hc)
    have key := hcont _ _ ht hμ (fun a ρ hA => by
      have h1 := boolean_component_weight a ρ hA
      have h_val_bound_11 : H.v a ρ z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
      rw [map_mul, map_pow] at h1
      simp only [map_mul, map_pow, map_div₀, div_pow]
      calc H.v a ρ s * (H.v a ρ (algebraMap (PadicAlgCl     p) F c) ^ k / H.v a ρ z ^ k)
          ≤ (H.v a ρ (algebraMap (PadicAlgCl p) F ν) * H.v  a ρ z ^ k) *
            (H.v a ρ (algebraMap (PadicAlgCl p) F c) ^ k    / H.v a ρ z ^ k) :=
            by gcongr
        _ = H.v a ρ (algebraMap (PadicAlgCl p) F ν) *
            H.v a ρ (algebraMap (PadicAlgCl p) F c) ^ k     := by
            rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ h_val_bound_11)])
    convert key using 1
    rw [map_mul, map_pow, div_pow]
    field_simp


namespace padic_valuation_ring_construction

theorem norm_minpoly_constant_term (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
  have hn : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
    (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hn]

theorem finite_set_subfield_uniformizer (p : ℕ) [Fact p.Prime] (T : Finset (PadicAlgCl p)) :
    ∃ (L : Subfield (PadicAlgCl p)) (ϖ : PadicAlgCl p), ‖ϖ‖ < 1 ∧ (∀ x ∈ T, x ∈ L) ∧
      ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖ := by
  classical
  set E := IntermediateField.adjoin ℚ_[p] (T : Set (PadicAlgCl p)) with h_e_def
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  set N := Module.finrank ℚ_[p] E with card_def_x
  have hN : 0 < N := Module.finrank_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_inv_in_ring : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hN
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [Padic.norm_p] at h
    simpa [PadicAlgCl.coe_eq] using h
  have h_norm_pow : ‖ϖ‖ ^ N = (p : ℝ)⁻¹ := by rw [← norm_pow, hϖ, hpn]
  have deficiency_eq_one : ‖ϖ‖ < 1 := by
    by_contra h
    have h1 : 1 ≤ ‖ϖ‖ ^ N := one_le_pow₀ (not_lt.mp h)
    rw [h_norm_pow] at h1
    exact absurd h_inv_in_ring (not_lt.mpr h1)
  refine ⟨E.toSubfield, ϖ, deficiency_eq_one, fun x hx => ?_, fun x hx hlt => ?_⟩
  · rw [IntermediateField.mem_toSubfield]
    exact IntermediateField.subset_adjoin _ _ hx
  · rw [IntermediateField.mem_toSubfield] at hx
    have hnN : (minpoly ℚ_[p] x).natDegree ≤ N := by
      have h := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : E)
      rwa [IntermediateField.minpoly_eq] at h
    have hn : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
      (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
    have hc : ‖(minpoly ℚ_[p] x).coeff 0‖ < 1 := by
      rw [← norm_minpoly_constant_term p x]
      exact pow_lt_one₀ (norm_nonneg _) hlt hn
    have hcp : ‖(minpoly ℚ_[p] x).coeff 0‖ ≤ (p : ℝ)⁻¹ := by
      have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one ((minpoly ℚ_[p] x).coeff 0) (-1)).mpr
        (by simpa using hc)
      simpa using h
    have hle : ‖x‖ ^ N ≤ ‖ϖ‖ ^ N := by
      calc ‖x‖ ^ N ≤ ‖x‖ ^ (minpoly ℚ_[p] x).natDegree :=
            pow_le_pow_of_le_one (norm_nonneg _) hlt.le hnN
        _ = ‖(minpoly ℚ_[p] x).coeff 0‖ := norm_minpoly_constant_term p x
        _ ≤ ‖ϖ‖ ^ N := h_norm_pow ▸ hcp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN.ne').mp hle

theorem norm_of_p_in_alg_closure (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem dense_norm_values (p : ℕ) [Fact p.Prime] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ ρ : PadicAlgCl p, a < ‖ρ‖ ∧ ‖ρ‖ < b := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb : 0 < b := lt_of_le_of_lt ha hab
  obtain ⟨c, hac, hc0, hcb⟩ : ∃ c : ℝ, a ≤ c ∧ 0 < c ∧ c < b :=
    ⟨max a (b / 2), le_max_left _ _, lt_max_of_lt_right (by linarith), max_lt hab (by linarith)⟩
  have hr : 1 < b / c := (one_lt_div hc0).2 hcb
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (p : ℝ) hr
  have valuation_bound_submodule_2 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [pow_zero] at hN
      linarith
    · exact h
  obtain ⟨ρ₀, h_q_pow_le_rho⟩ := IsAlgClosed.exists_pow_nat_eq ((p : PadicAlgCl p)⁻¹) valuation_bound_submodule_2
  have h_10 : ‖ρ₀‖ ^ N = p := by
    rw [← norm_pow, h_q_pow_le_rho, norm_inv, norm_of_p_in_alg_closure, inv_inv]
  have hy1 : 1 < ‖ρ₀‖ := by
    by_contra h
    rw [not_lt] at h
    have : ‖ρ₀‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    linarith
  have hyr : ‖ρ₀‖ < b / c := by
    by_contra h
    rw [not_lt] at h
    have : (b / c) ^ N ≤ ‖ρ₀‖ ^ N := pow_le_pow_left₀ (by positivity) h N
    linarith
  have h_smul_eq : c * ‖ρ₀‖ < b := by
    rw [lt_div_iff₀ hc0] at hyr
    linarith
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hb hy1
  have h1 : ‖ρ₀‖ ^ (n + 1) = ‖ρ₀‖ ^ n * ‖ρ₀‖ := zpow_add_one₀ (by linarith) n
  refine ⟨ρ₀ ^ n, ?_, ?_⟩
  · rw [norm_zpow]
    by_contra h
    rw [not_lt] at h
    have : ‖ρ₀‖ ^ n * ‖ρ₀‖ ≤ c * ‖ρ₀‖ :=
      mul_le_mul_of_nonneg_right (h.trans hac) (by linarith)
    linarith
  · rw [norm_zpow]
    exact hn1

theorem value_group_decomposition_padic_valuation_ring_construction (γ : Γ) (h0 : γ ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1 : valuation_int_part (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by simp [valuation_int_part]
  have h2 : log_cubed_bound (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by simp [log_cubed_bound]
  rw [h1, neg_eq_zero] at specialized_chart_implication
  rw [h2, ← specialized_chart_implication]
  simp

theorem lex_order_le_iff_real_le (r s : ℝ) :
    ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex (s, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ r ≤ s := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem derivation_val_of_algebraMap_eq_log (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a ρ t : PadicAlgCl p) (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) =
      ((Multiplicative.ofAdd (toLex (Real.log ‖t‖, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  have h0 : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht)
  rw [value_group_decomposition_padic_valuation_ring_construction _ h0 (H.real a ρ _), H.norm]

theorem derivation_val_properties (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c) :
    (∀ (a ρ s t : PadicAlgCl p), H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖) ∧
    (∀ (a ρ : PadicAlgCl p) (g : F), g ≠ 0 →
      ∃ x : PadicAlgCl p, x ≠ 0 ∧ H.v a ρ (algebraMap (PadicAlgCl p) F x) < H.v a ρ g) ∧
    ∀ ρ : PadicAlgCl p, good_sequence_properties c 0 ρ → H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ρ s t
    by_cases hs : s = 0
    · subst hs
      simp
    by_cases ht : t = 0
    · subst ht
      have h0 : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hs)
      rw [map_zero, map_zero, norm_zero]
      constructor
      · intro h
        exact absurd (le_zero_iff.mp h) h0
      · intro h
        exact absurd (norm_le_zero_iff.mp h) hs
    rw [derivation_val_of_algebraMap_eq_log p H a ρ s hs, derivation_val_of_algebraMap_eq_log p H a ρ t ht, lex_order_le_iff_real_le,
      Real.log_le_log_iff (norm_pos_iff.mpr hs) (norm_pos_iff.mpr ht)]
  · intro a ρ g hg
    have h0 : H.v a ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    obtain ⟨x, hx0, hx⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (Real.exp_pos (log_cubed_bound (H.v a ρ g)))
    have hx' : x ≠ 0 := norm_pos_iff.mp hx0
    refine ⟨x, hx', ?_⟩
    rw [derivation_val_of_algebraMap_eq_log p H a ρ x hx', value_group_decomposition_padic_valuation_ring_construction _ h0 (H.real a ρ g)]
    refine lt_of_le_of_ne ((lex_order_le_iff_real_le _ _).mpr ?_) ?_
    · exact ((Real.log_lt_iff_lt_exp hx0).mpr hx).le
    · intro h
      have h' := WithZero.coe_injective h
      have h'' := congrArg (fun m => (ofLex (Multiplicative.toAdd m)).1) h'
      simp only [toAdd_ofAdd, ofLex_toLex] at h''
      exact absurd h'' ((Real.log_lt_iff_lt_exp hx0).mpr hx).ne
  · intro ρ hA
    have hρ : ρ ≠ 0 := hA.2.1
    have h_one_le_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
      (map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hρ
    have key := H.iterated_derivation_evaluation 0 ρ hA (C ρ * X)
    have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X) = z := by
      simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
      exact mul_div_cancel₀ z h_one_le_rho
    rw [hz, Polynomial.support_C_mul_X hρ, Finset.sup_singleton, Polynomial.coeff_C_mul_X] at key
    simpa using key

theorem aeval_val_bound (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η) {a ρ : PadicAlgCl p} (hA : good_sequence_properties c a ρ) :
    (∀ (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (e : PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ ‖e‖) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] P) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F e)) ∧
    ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) → ‖P.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] P) = 1 := by
  classical
  obtain ⟨derivation_val, -, -⟩ := derivation_val_properties p H
  have hA' := hA
  obtain ⟨hIn, h_delta_bound_4, rho_cont_diff, h_max_image_2⟩ := hA'
  set v := H.v a ρ with v_def_x
  set ι := algebraMap (PadicAlgCl p) F with h_renamed
  have hle : ∀ s t : PadicAlgCl p, ‖s‖ ≤ ‖t‖ → v (ι s) ≤ v (ι t) :=
    fun s t h => (derivation_val a ρ s t).mpr h
  have hlt : ∀ s t : PadicAlgCl p, ‖s‖ < ‖t‖ → v (ι s) < v (ι t) := fun s t h =>
    not_le.mp fun h' => (not_le.mpr h) ((derivation_val a ρ t s).mp h')
  have padic_val_bound : ∀ s : PadicAlgCl p, ‖s‖ ≤ 1 → v (ι s) ≤ 1 := by
    intro s h
    have := hle s 1 (by simpa using h)
    simpa using this
  have h_valuation_bound_10 : ∀ s : PadicAlgCl p, ‖s‖ < 1 → v (ι s) < 1 := by
    intro s h
    have := hlt s 1 (by simpa using h)
    simpa using this
  have imaginary_part_inequality : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · simp [h]
  have rho_lift_property : ι ρ ≠ 0 := by simpa [h_renamed] using h_delta_bound_4
  have h_eventually_eq : z = Polynomial.aeval ((z - ι a) / ι ρ)
      (Polynomial.C ρ * Polynomial.X + Polynomial.C a) := by
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    field_simp
    ring
  have h_val_bound_11 : v z = (Polynomial.C ρ * Polynomial.X + Polynomial.C a).support.sup
      fun n => v (ι ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) := by
    conv_lhs => rw [h_eventually_eq]
    exact H.iterated_derivation_evaluation a ρ hA _
  have h_deg : ∀ n, ‖(Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n‖ < 1 := by
    intro n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0 <;> first | omega | simp [rho_cont_diff, imaginary_part_inequality]
  have coordinate_satisfies_H : v z < 1 := by
    rw [h_val_bound_11]
    exact (Finset.sup_lt_iff (by simp)).mpr fun n _ => h_valuation_bound_10 _ (h_deg n)
  have h_upper_tail : ∀ n ∈ (Polynomial.C ρ * Polynomial.X + Polynomial.C a).support,
      v (ι ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) ≤ v z := by
    intro n hn
    rw [h_val_bound_11]
    exact Finset.le_sup (f := fun n => v (ι ((Polynomial.C ρ * Polynomial.X +
      Polynomial.C a).coeff n))) hn
  have h_cz : v (ι c) < v z := by
    rcases lt_max_iff.mp h_max_image_2 with h | h
    · have ha0 : a ≠ 0 := by
        rintro rfl
        simp at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have hc0 : (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff 0 = a := by
        simp
      refine lt_of_lt_of_le (hlt c a h) ?_
      have := h_upper_tail 0 (by rw [Polynomial.mem_support_iff, hc0]; exact ha0)
      rwa [hc0] at this
    · have hc1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff 1 = ρ := by
        simp [Polynomial.coeff_C]
      refine lt_of_lt_of_le (hlt c ρ h) ?_
      have := h_upper_tail 1 (by rw [Polynomial.mem_support_iff, hc1]; exact h_delta_bound_4)
      rwa [hc1] at this
  have norm_nonneg_z : z ≠ 0 := by
    intro h
    rw [h, map_zero] at h_cz
    exact absurd h_cz (not_lt.mpr zero_le)
  have hcz : v (ι c / z) < 1 := by
    by_contra h
    push Not at h
    have h2 : v (ι c / z) * v z = v (ι c) := by
      rw [← map_mul, div_mul_cancel₀ _ norm_nonneg_z]
    have := le_mul_of_one_le_left' (b := v (ι c / z)) (a := v z) h
    rw [h2] at this
    exact absurd h_cz (not_lt.mpr this)
  have hη : v η < 1 := hF.small a ρ hA
  set x : Fin 3 → F := ![z, ι c / z, η] with h_x_def
  have hx : ∀ i, v (x i) < 1 := by
    intro i
    fin_cases i
    exacts [coordinate_satisfies_H, hcz, hη]
  have h_val_prod_le_one : ∀ d : Fin 3 →₀ ℕ, v (∏ i, x i ^ d i) ≤ 1 := by
    intro d
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i).le _
  have monomial_val_lt_one : ∀ d : Fin 3 →₀ ℕ, d ≠ 0 → v (∏ i, x i ^ d i) < 1 := by
    intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext h)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
    have h1 : v (x i ^ d i) < 1 := by
      rw [map_pow]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [hk, pow_succ]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (hx i).le _)) (hx i)
    have h2 : v (∏ j ∈ Finset.univ.erase i, x j ^ d j) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun j _ => by rw [map_pow]; exact pow_le_one' (hx j).le _
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  have heval : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval x P =
      ∑ d ∈ P.support, ι (P.coeff d) * ∏ i, x i ^ d i := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine ⟨fun P e hP => ?_, fun P hP h0 => ?_⟩
  · rw [heval]
    apply Valuation.map_sum_le
    intro d _
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_right' (h_val_prod_le_one d)) (hle _ _ (hP d))
  · have hsplit : P = MvPolynomial.C (P.coeff 0) + (P - MvPolynomial.C (P.coeff 0)) := by ring
    have hc0 : v (ι (P.coeff 0)) = 1 := by
      apply le_antisymm (padic_val_bound _ h0.le)
      have := hle 1 (P.coeff 0) (by simp [h0])
      simpa using this
    have h_prod_bound : v (MvPolynomial.aeval x (P - MvPolynomial.C (P.coeff 0))) < 1 := by
      rw [heval]
      apply Valuation.map_sum_lt _ one_ne_zero
      intro d hd
      have moller_character_formula : d ≠ 0 := by
        rintro rfl
        simp at hd
      have hcd : ‖(P - MvPolynomial.C (P.coeff 0)).coeff d‖ ≤ 1 := by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
        split_ifs with h
        · exact absurd h.symm moller_character_formula
        · simpa using hP d
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (padic_val_bound _ hcd)) (monomial_val_lt_one d moller_character_formula)
    rw [hsplit, map_add, MvPolynomial.aeval_C, Valuation.map_add_eq_of_lt_left]
    · exact hc0
    · rw [hc0]; exact h_prod_bound

theorem dvr_factorization {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hm : IsLocalRing.maximalIdeal R ≤ Ideal.span {x}) {a : R} (ha : a ≠ 0) :
    ∃ (d : ℕ) (b : R), IsUnit b ∧ a = x ^ d * b := by
  have htop : Ideal.span {x} ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {x}) htop
  have hex : ∃ n, a ∉ Ideal.span {x ^ n} := by
    by_contra hcon
    push Not at hcon
    apply ha
    have hmem : a ∈ ⨅ i, Ideal.span {x} ^ i :=
      Ideal.mem_iInf.mpr fun i => by rw [Ideal.span_singleton_pow]; exact hcon i
    rw [hK] at hmem
    exact Ideal.mem_bot.mp hmem
  have hn : a ∉ Ideal.span {x ^ Nat.find hex} := Nat.find_spec hex
  have quadratic_form_real_part_nonnegativity : Nat.find hex ≠ 0 := by
    intro h
    apply hn
    rw [h, pow_zero, Ideal.span_singleton_one]
    trivial
  obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = d + 1 := Nat.exists_eq_succ_of_ne_zero quadratic_form_real_part_nonnegativity
  have hd' : a ∈ Ideal.span {x ^ d} := by
    have exists_orthogonal_nilpotent_element := Nat.find_min hex (show d < Nat.find hex by omega)
    push Not at exists_orthogonal_nilpotent_element
    exact exists_orthogonal_nilpotent_element
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hd'
  refine ⟨d, b, ?_, by rw [← hb, mul_comm]⟩
  by_contra hbu
  have main_result_assembled_ultrametric_germ_davenport : b ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal b).mpr hbu
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hm main_result_assembled_ultrametric_germ_davenport)
  apply hn
  rw [hd]
  exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← hb, ← hc, pow_succ]; ring⟩

theorem poly_dichotomy_x1 (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 0 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1} := by
  classical
  set I : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1} with eq_i_def
  have h_choose_witness_3 : I ≤ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 3)) := by
    rw [eq_i_def, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩ <;> simp [RingHom.mem_ker, MvPolynomial.constantCoeff_eq, h0]
  have hI : ∀ a ∈ I, MvPolynomial.constantCoeff a = 0 := fun a ha => h_choose_witness_3 ha
  let φ : MvPolynomial (Fin 3) k ⧸ I →+* k := Ideal.Quotient.lift I MvPolynomial.constantCoeff hI
  let P := RingHom.ker φ
  have : P.IsPrime := RingHom.ker_isPrime φ
  let f : MvPolynomial (Fin 3) k →+* Localization.AtPrime P :=
    (algebraMap _ _).comp (Ideal.Quotient.mk I)
  have p_mem_prime : ∀ F, Ideal.Quotient.mk I F ∈ P ↔ F.coeff 0 = 0 := by
    intro F
    simp [P, φ, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  have hfm : ∀ F, f F ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) ↔ F.coeff 0 = 0 :=
    fun F => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).trans (p_mem_prime F)
  have hf1 : f (MvPolynomial.X 1) = 0 := by
    have main_conjunction_third_group_holds : Ideal.Quotient.mk I (MvPolynomial.X 1) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, eq_i_def]
      exact Ideal.subset_span (by simp)
    simp only [f, RingHom.comp_apply, main_conjunction_third_group_holds, map_zero]
  have hf2 : f (MvPolynomial.X 2) = f Ψ := by
    have main_conjunction_third_group_holds : Ideal.Quotient.mk I (MvPolynomial.X 2 - Ψ) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, eq_i_def]
      exact Ideal.subset_span (by simp)
    have h' : f (MvPolynomial.X 2 - Ψ) = 0 := by
      simp only [f, RingHom.comp_apply, main_conjunction_third_group_holds, map_zero]
    rwa [map_sub, sub_eq_zero] at h'
  have hΨ : Ψ ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 ^ 2} := by
    have key : Ψ ∈ Ideal.span ((fun s => MvPolynomial.monomial s (1 : k)) ''
        {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 2}) := by
      rw [MvPolynomial.mem_ideal_span_monomial_image]
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm
      have hm0 : m ≠ 0 := by rintro rfl; exact hm h0
      have exponential_inverse_for_level_two : m ≠ Finsupp.single 2 1 := by rintro rfl; exact hm h2
      by_cases a0 : m 0 = 0
      · by_cases a1 : m 1 = 0
        · refine ⟨Finsupp.single 2 2, by simp, ?_⟩
          have term_ukhbto : m = Finsupp.single 2 (m 2) := by
            ext i
            fin_cases i <;> simp [a0, a1]
          have h_measure_bound : m 2 ≠ 0 := by
            intro h
            apply hm0
            rw [term_ukhbto, h, Finsupp.single_zero]
          have hne1 : m 2 ≠ 1 := by
            intro h
            apply exponential_inverse_for_level_two
            rw [term_ukhbto, h]
          rw [Finsupp.single_le_iff]
          omega
        · refine ⟨Finsupp.single 1 1, by simp, ?_⟩
          rw [Finsupp.single_le_iff]
          omega
      · refine ⟨Finsupp.single 0 1, by simp, ?_⟩
        rw [Finsupp.single_le_iff]
        omega
    convert key using 2
    rw [MvPolynomial.X_pow_eq_monomial]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  obtain ⟨a, z, hz, hza⟩ := Ideal.mem_span_insert.mp hΨ
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp hz
  have h_mem_filter_2 : f (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (hfm _).mpr (by simp [MvPolynomial.coeff_X])
  have h_in_maximal_ideal : f (MvPolynomial.X 2) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (hfm _).mpr (by simp [MvPolynomial.coeff_X])
  have hx2 : f (MvPolynomial.X 2) ∈ Ideal.span {f (MvPolynomial.X 0)} := by
    have e : f (MvPolynomial.X 2) * (1 - f (MvPolynomial.X 2) * f c) =
        f a * f (MvPolynomial.X 0) := by
      have h' := hf2
      rw [hza, ← hbc] at h'
      simp only [map_add, map_mul, map_pow, hf1] at h'
      linear_combination h'
    have hu : IsUnit (1 - f (MvPolynomial.X 2) * f c) := by
      by_contra hn
      have h1 : 1 - f (MvPolynomial.X 2) * f c ∈ IsLocalRing.maximalIdeal _ :=
        (IsLocalRing.mem_maximalIdeal _).mpr hn
      have h2' : f (MvPolynomial.X 2) * f c ∈ IsLocalRing.maximalIdeal _ :=
        Ideal.mul_mem_right _ _ h_in_maximal_ideal
      exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top
        ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.add_mem _ h1 h2'))
    obtain ⟨u, hu'⟩ := hu
    refine Ideal.mem_span_singleton'.mpr ⟨f a * ↑u⁻¹, ?_⟩
    calc f a * ↑u⁻¹ * f (MvPolynomial.X 0)
        = f (MvPolynomial.X 2) * (1 - f (MvPolynomial.X 2) * f c) * ↑u⁻¹ := by rw [e]; ring
      _ = f (MvPolynomial.X 2) := by rw [← hu', mul_assoc, Units.mul_inv, mul_one]
  have hm : IsLocalRing.maximalIdeal (Localization.AtPrime P) ≤
      Ideal.span {f (MvPolynomial.X 0)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro y hy
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hF : F ∈ Ideal.span (MvPolynomial.X '' Set.univ) := by
      rw [MvPolynomial.mem_ideal_span_X_image]
      intro m isderm_implies_homogeneity
      have hF0 := (p_mem_prime F).mp hy
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact (MvPolynomial.mem_support_iff.mp isderm_implies_homogeneity) hF0
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hm0 (Finsupp.ext hh)
      exact ⟨i, trivial, hi⟩
    have hle : Ideal.span (MvPolynomial.X '' Set.univ) ≤
        (Ideal.span {f (MvPolynomial.X 0)}).comap f := by
      rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      fin_cases i
      · exact Ideal.subset_span rfl
      · show f (MvPolynomial.X 1) ∈ _
        rw [hf1]
        exact zero_mem _
      · exact hx2
    exact Ideal.mem_comap.mpr (Ideal.mem_comap.mp (hle hF))
  by_cases hA : f A = 0
  · left
    obtain ⟨⟨s, hs⟩, hsA⟩ :=
      (IsLocalization.map_eq_zero_iff P.primeCompl _ (Ideal.Quotient.mk I A)).mp hA
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨h, fun k_nonneg => hs ((p_mem_prime h).mpr k_nonneg), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, mul_comm]
    exact hsA
  · right
    obtain ⟨d, b, hbu, hb⟩ := dvr_factorization h_mem_filter_2 hm hA
    obtain ⟨⟨y, s⟩, unique_derivation_implies_homogeneous_irreducibility⟩ := IsLocalization.mk'_surjective P.primeCompl b
    dsimp only at unique_derivation_implies_homogeneous_irreducibility
    rw [← unique_derivation_implies_homogeneous_irreducibility] at hbu hb
    have hy := (IsLocalization.AtPrime.isUnit_mk'_iff _ P y s).mp hbu
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨h', hh'⟩ := Ideal.Quotient.mk_surjective (s : MvPolynomial (Fin 3) k ⧸ I)
    have e : algebraMap _ (Localization.AtPrime P) (Ideal.Quotient.mk I A * s) =
        algebraMap _ (Localization.AtPrime P)
          (Ideal.Quotient.mk I (MvPolynomial.X 0 ^ d * g)) := by
      have hb' : algebraMap _ (Localization.AtPrime P) (Ideal.Quotient.mk I A) =
          f (MvPolynomial.X 0) ^ d * IsLocalization.mk' _ (Ideal.Quotient.mk I g) s := hb
      rw [map_mul, hb', mul_assoc, IsLocalization.mk'_spec]
      simp only [f, RingHom.comp_apply, map_mul, map_pow]
    obtain ⟨⟨c', hc'⟩, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl _).mp e
    obtain ⟨h'', rfl⟩ := Ideal.Quotient.mk_surjective c'
    have hs' : h'.coeff 0 ≠ 0 := fun k_nonneg => s.2 (by rw [← hh']; exact (p_mem_prime h').mpr k_nonneg)
    have hg' : g.coeff 0 ≠ 0 := fun k_nonneg => hy ((p_mem_prime g).mpr k_nonneg)
    have h_constant_bound : h''.coeff 0 ≠ 0 := fun k_nonneg => hc' ((p_mem_prime h'').mpr k_nonneg)
    refine ⟨d, h' * h'', g * h'', ?_, ?_, ?_⟩
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero hs' h_constant_bound
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero hg' h_constant_bound
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [← hh'] at hc
      simp only [map_sub, map_mul, map_pow] at hc ⊢
      linear_combination hc

theorem poly_dichotomy_x0 (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 1 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
  set σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1 with hσ
  have h_sigma_exists : σ 0 = 1 := by rw [hσ]; exact Equiv.swap_apply_left 0 1
  have hσ1 : σ 1 = 0 := by rw [hσ]; exact Equiv.swap_apply_right 0 1
  have hσ2 : σ 2 = 2 := by rw [hσ]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h_involution : ∀ i, σ (σ i) = i := by intro i; rw [hσ]; exact Equiv.swap_apply_self 0 1 i
  have hr : ∀ q : MvPolynomial (Fin 3) k,
      MvPolynomial.rename σ (MvPolynomial.rename σ q) = q := by
    intro q
    rw [MvPolynomial.rename_rename]
    have fiber_product_construction : (⇑σ ∘ ⇑σ) = id := funext h_involution
    rw [fiber_product_construction, MvPolynomial.rename_id_apply]
  have hc : ∀ q : MvPolynomial (Fin 3) k, (MvPolynomial.rename σ q).coeff 0 = q.coeff 0 := by
    intro q
    rw [← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_rename,
      MvPolynomial.constantCoeff_eq]
  have pfaffian_as_determinant_of_submatrix : (MvPolynomial.rename σ Ψ).coeff (Finsupp.single 2 1) = 0 := by
    have key := MvPolynomial.coeff_rename_mapDomain σ σ.injective Ψ (Finsupp.single 2 1)
    rw [Finsupp.mapDomain_single, hσ2] at key
    rw [key, h2]
  have hI : ∀ x : MvPolynomial (Fin 3) k,
      x ∈ Ideal.span {MvPolynomial.X 2 - MvPolynomial.rename σ Ψ, MvPolynomial.X 1} →
      MvPolynomial.rename σ x ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
    intro x hx
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hx
    rw [Ideal.mem_span_pair]
    refine ⟨MvPolynomial.rename σ a, MvPolynomial.rename σ b, ?_⟩
    rw [← hab, map_add, map_mul, map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
      hσ2, hσ1, hr]
  rcases poly_dichotomy_x1 k (MvPolynomial.rename σ Ψ) (MvPolynomial.rename σ A) (by rw [hc, h0]) pfaffian_as_determinant_of_submatrix
    with ⟨h, hh, hA⟩ | ⟨d, h, g, hh, hg, hA⟩
  · left
    refine ⟨MvPolynomial.rename σ h, by rw [hc]; exact hh, ?_⟩
    have := hI _ hA
    rwa [map_mul, hr] at this
  · right
    refine ⟨d, MvPolynomial.rename σ h, MvPolynomial.rename σ g, by rw [hc]; exact hh,
      by rw [hc]; exact hg, ?_⟩
    have := hI _ hA
    rwa [map_sub, map_mul, map_mul, map_pow, MvPolynomial.rename_X, h_sigma_exists, hr] at this

theorem poly_trichotomy (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0 * MvPolynomial.X 1}) ∨
    (∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 0 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 1 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
  rcases poly_dichotomy_x1 k Ψ A h0 h2 with ⟨h1, norm_le_one_2, hA⟩ | commutator_in_r
  swap
  · exact Or.inr (Or.inl commutator_in_r)
  obtain ⟨gram_determinant_properties, height_bound_implications, hMN⟩ := Ideal.mem_span_pair.1 hA
  rcases poly_dichotomy_x0 k Ψ height_bound_implications h0 h2 with ⟨h2', h_infimum, hN⟩ | ⟨e, h2', g, h_infimum, hg, hN⟩
  · obtain ⟨M2, N2, h_mem_span_pair⟩ := Ideal.mem_span_pair.1 hN
    refine Or.inl ⟨h1 * h2', ?_, ?_⟩
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero norm_le_one_2 h_infimum
    · rw [Ideal.mem_span_pair]
      refine ⟨gram_determinant_properties * h2' + MvPolynomial.X 1 * M2, N2, ?_⟩
      linear_combination h2' * hMN + MvPolynomial.X 1 * h_mem_span_pair
  · obtain ⟨M2, N2, h_mem_span_pair⟩ := Ideal.mem_span_pair.1 hN
    refine Or.inr (Or.inr ⟨e + 1, h1 * h2', g, ?_, hg, ?_⟩)
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero norm_le_one_2 h_infimum
    · rw [Ideal.mem_span_pair]
      refine ⟨gram_determinant_properties * h2' + MvPolynomial.X 1 * M2, MvPolynomial.X 1 * N2, ?_⟩
      linear_combination h2' * hMN + MvPolynomial.X 1 * h_mem_span_pair

def valuation_ring_of_subfield (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' := fun ha hb => ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]
    exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' := fun ha => ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem mem_valuation_ring_iff_padic_valuation_ring_construction (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p))
    (x : PadicAlgCl p) : x ∈ valuation_ring_of_subfield p L ↔ x ∈ L ∧ ‖x‖ ≤ 1 := Iff.rfl

def maximal_ideal_of_valuation_ring (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    Ideal (valuation_ring_of_subfield p L) where
  carrier := {x | ‖(x : PadicAlgCl p)‖ < 1}
  add_mem' := fun {a b} ha hb => by
    show ‖((a : PadicAlgCl p) + (b : PadicAlgCl p))‖ < 1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : valuation_ring_of_subfield p L) : PadicAlgCl p)‖ < 1
    simp
  smul_mem' := fun c x hx => by
    show ‖((c : PadicAlgCl p) * (x : PadicAlgCl p))‖ < 1
    rw [norm_mul]
    calc ‖(c : PadicAlgCl p)‖ * ‖(x : PadicAlgCl p)‖ ≤ 1 * ‖(x : PadicAlgCl p)‖ :=
          mul_le_mul_of_nonneg_right ((mem_valuation_ring_iff_padic_valuation_ring_construction p L _).1 c.2).2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem mem_maximal_ideal_iff_padic_valuation_ring_construction (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p))
    (x : valuation_ring_of_subfield p L) :
    x ∈ maximal_ideal_of_valuation_ring p L ↔ ‖(x : PadicAlgCl p)‖ < 1 := Iff.rfl

theorem maximal_ideal_is_maximal (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    (maximal_ideal_of_valuation_ring p L).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · rw [mem_maximal_ideal_iff_padic_valuation_ring_construction] at h
    simp at h
  · rw [mem_maximal_ideal_iff_padic_valuation_ring_construction, not_lt] at hx
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 :=
      le_antisymm ((mem_valuation_ring_iff_padic_valuation_ring_construction p L _).1 x.2).2 hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    let y : valuation_ring_of_subfield p L := ⟨(x : PadicAlgCl p)⁻¹,
      (mem_valuation_ring_iff_padic_valuation_ring_construction p L _).2 ⟨L.inv_mem ((mem_valuation_ring_iff_padic_valuation_ring_construction p L _).1 x.2).1,
        by rw [norm_inv, hx1, inv_one]⟩⟩
    have hyx : (1 : valuation_ring_of_subfield p L) = y * x :=
      Subtype.ext (by simp [y, inv_mul_cancel₀ hx0])
    rw [hyx]
    exact J.mul_mem_left y hxJ

theorem residue_field_existence_padic_valuation_ring_construction (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    ∃ (O : Subring (PadicAlgCl p)) (k : Type) (_ : Field k) (r : O →+* k),
      (∀ x : PadicAlgCl p, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧ Function.Surjective r ∧
      ∀ x : O, r x = 0 ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  have := maximal_ideal_is_maximal p L
  exact ⟨valuation_ring_of_subfield p L, _ ⧸ maximal_ideal_of_valuation_ring p L, Ideal.Quotient.field _,
    Ideal.Quotient.mk _, mem_valuation_ring_iff_padic_valuation_ring_construction p L, Ideal.Quotient.mk_surjective,
    fun x => (Ideal.Quotient.eq_zero_iff_mem).trans (mem_maximal_ideal_iff_padic_valuation_ring_construction p L x)⟩

theorem poly_lift_to_subring_padic_valuation_ring_construction (p : ℕ) [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ O) :
    ∃ A' : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype A' = A := by
  have hr : A ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hA n⟩, rfl⟩
  exact hr

theorem poly_dichotomy_valuation_ring (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) (Φ A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h2 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (hA : ∀ m, A.coeff m ∈ L ∧ ‖A.coeff m‖ ≤ 1) :
    (∃ h M N W : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, N.coeff m ∈ L ∧ ‖N.coeff m‖ ≤ 1) ∧ (∀ m, W.coeff m ∈ L ∧ ‖W.coeff m‖ < 1) ∧
      A * h = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) ∨
    ∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W := by
  obtain ⟨O, k, _, r, hO, hr, hr0⟩ := residue_field_existence_padic_valuation_ring_construction p L
  obtain ⟨A', rfl⟩ := poly_lift_to_subring_padic_valuation_ring_construction p O A fun m => (hO _).2 (hA m)
  obtain ⟨Φ', rfl⟩ := poly_lift_to_subring_padic_valuation_ring_construction p O Φ fun m => (hO _).2 (hΦ m)
  have hc : ∀ (P : MvPolynomial (Fin 3) O) m,
      (MvPolynomial.map O.subtype P).coeff m = ((P.coeff m : O) : PadicAlgCl p) := by
    intro P m
    rw [MvPolynomial.coeff_map]
    rfl
  have hI : ∀ (P : MvPolynomial (Fin 3) O) m,
      (MvPolynomial.map O.subtype P).coeff m ∈ L ∧
        ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 := by
    intro P m
    rw [hc]
    exact (hO _).1 (P.coeff m).2
  have h_j_bound_2 : ∀ (P : MvPolynomial (Fin 3) O) m, (MvPolynomial.map r P).coeff m = 0 →
      ‖(MvPolynomial.map O.subtype P).coeff m‖ < 1 := by
    intro P m hP
    rw [hc]
    rw [MvPolynomial.coeff_map] at hP
    exact (hr0 _).1 hP
  have hunit : ∀ (P : MvPolynomial (Fin 3) O), (MvPolynomial.map r P).coeff 0 ≠ 0 →
      ‖(MvPolynomial.map O.subtype P).coeff 0‖ = 1 := by
    intro P hP
    refine le_antisymm (hI P 0).2 (not_lt.mp fun hlt => hP ?_)
    rw [hc] at hlt
    rw [MvPolynomial.coeff_map]
    exact (hr0 _).2 hlt
  have hz : ∀ m, ‖(MvPolynomial.map O.subtype Φ').coeff m‖ < 1 →
      (MvPolynomial.map r Φ').coeff m = 0 := by
    intro m hm
    rw [hc] at hm
    rw [MvPolynomial.coeff_map]
    exact (hr0 _).2 hm
  rcases poly_dichotomy_x1 k (MvPolynomial.map r Φ') (MvPolynomial.map r A') (hz 0 h0) (hz _ h2) with
    ⟨hb, corollary_Q, hmem⟩ | ⟨d, hb, gb, corollary_Q, c_pow_ne_zero, hmem⟩
  · rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    obtain ⟨h', rfl⟩ := MvPolynomial.map_surjective r hr hb
    obtain ⟨M', rfl⟩ := MvPolynomial.map_surjective r hr a
    obtain ⟨N', rfl⟩ := MvPolynomial.map_surjective r hr b
    set W' : MvPolynomial (Fin 3) O :=
      A' * h' - (MvPolynomial.X 2 - Φ') * M' - MvPolynomial.X 1 * N' with hW'
    have hW : MvPolynomial.map r W' = 0 := by
      simp only [hW', map_sub, map_mul, MvPolynomial.map_X]
      linear_combination -hab
    have heq : A' * h' = (MvPolynomial.X 2 - Φ') * M' + MvPolynomial.X 1 * N' + W' := by
      rw [hW']
      ring
    refine Or.inl ⟨MvPolynomial.map O.subtype h', MvPolynomial.map O.subtype M',
      MvPolynomial.map O.subtype N', MvPolynomial.map O.subtype W', hI h', hunit h' corollary_Q, hI N',
      fun m => ⟨(hI W' m).1, h_j_bound_2 W' m (by simp [hW])⟩, ?_⟩
    have := congrArg (MvPolynomial.map O.subtype) heq
    simp only [map_add, map_mul, map_sub, MvPolynomial.map_X] at this
    exact this
  · rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    obtain ⟨h', rfl⟩ := MvPolynomial.map_surjective r hr hb
    obtain ⟨g', rfl⟩ := MvPolynomial.map_surjective r hr gb
    obtain ⟨M', rfl⟩ := MvPolynomial.map_surjective r hr a
    obtain ⟨N', rfl⟩ := MvPolynomial.map_surjective r hr b
    set W' : MvPolynomial (Fin 3) O := A' * h' - MvPolynomial.X 0 ^ d * g' -
      (MvPolynomial.X 2 - Φ') * M' - MvPolynomial.X 1 * N' with hW'
    have hW : MvPolynomial.map r W' = 0 := by
      simp only [hW', map_sub, map_mul, map_pow, MvPolynomial.map_X]
      linear_combination -hab
    have heq : A' * h' - MvPolynomial.X 0 ^ d * g' =
        (MvPolynomial.X 2 - Φ') * M' + MvPolynomial.X 1 * N' + W' := by
      rw [hW']
      ring
    refine Or.inr ⟨d, MvPolynomial.map O.subtype h', MvPolynomial.map O.subtype g',
      MvPolynomial.map O.subtype M', MvPolynomial.map O.subtype N', MvPolynomial.map O.subtype W',
      fun m => (hI h' m).2, hunit h' corollary_Q, fun m => (hI g' m).2, hunit g' c_pow_ne_zero,
      fun m => (hI N' m).2, fun m => h_j_bound_2 W' m (by simp [hW]), ?_⟩
    have := congrArg (MvPolynomial.map O.subtype) heq
    simp only [map_add, map_mul, map_sub, map_pow, MvPolynomial.map_X] at this
    exact this

theorem coeffs_in_subring_lift_padic_valuation_ring_construction {K : Type} [CommRing K] (O : Subring K) (P : MvPolynomial (Fin 3) K)
    (hP : ∀ m, P.coeff m ∈ O) : ∃ Q : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype Q = P := by
  have h : P ∈ Set.range (MvPolynomial.map O.subtype) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ?_
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q, hQ⟩

theorem lift_modular_relation {R k : Type} [CommRing R] [Field k] (r : R →+* k)
    (hr : Function.Surjective r) (matrix_def h_obtain_2 T S : MvPolynomial (Fin 3) R)
    (hb gb : MvPolynomial (Fin 3) k)
    (hmem : MvPolynomial.map r matrix_def * hb - MvPolynomial.map r T * gb ∈
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.map r h_obtain_2, MvPolynomial.map r S}) :
    ∃ ho go bounded_exponent_product_set analytic_approximation_on_closed_ball Wo : MvPolynomial (Fin 3) R, MvPolynomial.map r ho = hb ∧
      MvPolynomial.map r go = gb ∧ MvPolynomial.map r Wo = 0 ∧
      matrix_def * ho - T * go = (MvPolynomial.X 2 - h_obtain_2) * bounded_exponent_product_set + S * analytic_approximation_on_closed_ball + Wo := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
  obtain ⟨ho, h_sum_nonneg⟩ := MvPolynomial.map_surjective r hr hb
  obtain ⟨go, h_gen_bound⟩ := MvPolynomial.map_surjective r hr gb
  obtain ⟨bounded_exponent_product_set, finite_prod_swap⟩ := MvPolynomial.map_surjective r hr a
  obtain ⟨analytic_approximation_on_closed_ball, is_open_n⟩ := MvPolynomial.map_surjective r hr b
  refine ⟨ho, go, bounded_exponent_product_set, analytic_approximation_on_closed_ball, matrix_def * ho - T * go - (MvPolynomial.X 2 - h_obtain_2) * bounded_exponent_product_set - S * analytic_approximation_on_closed_ball, h_sum_nonneg, h_gen_bound,
    ?_, by ring⟩
  simp only [map_sub, map_mul, MvPolynomial.map_X, h_sum_nonneg, h_gen_bound, finite_prod_swap, is_open_n]
  linear_combination -hab

theorem coeffs_in_subfield_norm_le_one {K : Type} [Field K] [Norm K] {L : Subfield K} {O : Subring K}
    (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) (P : MvPolynomial (Fin 3) O) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.map O.subtype P).coeff m ∈ L ∧ ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (hO _).1 (P.coeff m).2

theorem coeffs_norm_lt_one_from_kernel {K k : Type} [Field K] [Norm K] [Field k] {L : Subfield K}
    {O : Subring K} (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) {r : O →+* k}
    (existence_of_differentiable_determinant_function : ∀ x : O, r x = 0 ↔ ‖(x : K)‖ < 1) (P : MvPolynomial (Fin 3) O)
    (hP : MvPolynomial.map r P = 0) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.map O.subtype P).coeff m ∈ L ∧ ‖(MvPolynomial.map O.subtype P).coeff m‖ < 1 := by
  have h := congrArg (fun Q => Q.coeff m) hP
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h
  rw [MvPolynomial.coeff_map]
  exact ⟨((hO _).1 (P.coeff m).2).1, (existence_of_differentiable_determinant_function _).1 h⟩

theorem constant_coeff_norm_eq_one {K k : Type} [Field K] [Norm K] [Field k] {L : Subfield K}
    {O : Subring K} (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) {r : O →+* k}
    (existence_of_differentiable_determinant_function : ∀ x : O, r x = 0 ↔ ‖(x : K)‖ < 1) (P : MvPolynomial (Fin 3) O)
    (hP : (MvPolynomial.map r P).coeff 0 ≠ 0) : ‖(MvPolynomial.map O.subtype P).coeff 0‖ = 1 := by
  refine le_antisymm (coeffs_in_subfield_norm_le_one hO P 0).2 (not_lt.mp fun hlt => hP ?_)
  rw [MvPolynomial.coeff_map] at hlt ⊢
  exact (existence_of_differentiable_determinant_function _).2 hlt

theorem trichotomy_polynomial_decomposition (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) (Φ A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h2 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (hA : ∀ m, A.coeff m ∈ L ∧ ‖A.coeff m‖ ≤ 1) :
    (∃ h M N W : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, N.coeff m ∈ L ∧ ‖N.coeff m‖ ≤ 1) ∧ (∀ m, W.coeff m ∈ L ∧ ‖W.coeff m‖ < 1) ∧
      A * h = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * MvPolynomial.X 1 * N + W) ∨
    (∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) ∨
    ∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 1 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * N + W := by
  obtain ⟨O, k, _, r, hO, hsurj, existence_of_differentiable_determinant_function⟩ := residue_field_existence_padic_valuation_ring_construction p L
  obtain ⟨matrix_def, h_is_open⟩ := coeffs_in_subring_lift_padic_valuation_ring_construction O A fun m => (hO _).2 (hA m)
  obtain ⟨h_obtain_2, h_poly_subst⟩ := coeffs_in_subring_lift_padic_valuation_ring_construction O Φ fun m => (hO _).2 (hΦ m)
  have h_main_bound_2 : ∀ m, ‖Φ.coeff m‖ < 1 → (MvPolynomial.map r h_obtain_2).coeff m = 0 := by
    intro m hm
    rw [MvPolynomial.coeff_map]
    refine (existence_of_differentiable_determinant_function _).2 ?_
    have h := congrArg (fun Q => Q.coeff m) h_poly_subst
    simp only [MvPolynomial.coeff_map] at h
    rw [← h] at hm
    exact hm
  rcases poly_trichotomy k (MvPolynomial.map r h_obtain_2) (MvPolynomial.map r matrix_def) (h_main_bound_2 0 h0)
      (h_main_bound_2 _ h2) with ⟨hb, corollary_Q, hmem⟩ | ⟨d, hb, gb, corollary_Q, c_pow_ne_zero, hmem⟩ | ⟨d, hb, gb, corollary_Q, c_pow_ne_zero, hmem⟩
  · obtain ⟨ho, go, bounded_exponent_product_set, analytic_approximation_on_closed_ball, Wo, h_sum_nonneg, -, h_is_open_w, hrel⟩ :=
      lift_modular_relation r hsurj matrix_def h_obtain_2 0 (MvPolynomial.X 0 * MvPolynomial.X 1) hb 0
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, MvPolynomial.map_X, h_is_open, h_poly_subst, zero_mul,
      sub_zero] at e
    refine Or.inl ⟨_, _, _, _, coeffs_in_subfield_norm_le_one hO ho, constant_coeff_norm_eq_one hO existence_of_differentiable_determinant_function ho
      (by rw [h_sum_nonneg]; exact corollary_Q), coeffs_in_subfield_norm_le_one hO analytic_approximation_on_closed_ball, coeffs_norm_lt_one_from_kernel hO existence_of_differentiable_determinant_function Wo h_is_open_w, e⟩
  · obtain ⟨ho, go, bounded_exponent_product_set, analytic_approximation_on_closed_ball, Wo, h_sum_nonneg, h_gen_bound, h_is_open_w, hrel⟩ :=
      lift_modular_relation r hsurj matrix_def h_obtain_2 (MvPolynomial.X 0 ^ d) (MvPolynomial.X 1) hb gb
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.map_X, h_is_open, h_poly_subst] at e
    exact Or.inr (Or.inl ⟨d, _, _, _, _, _, fun m => (coeffs_in_subfield_norm_le_one hO ho m).2,
      constant_coeff_norm_eq_one hO existence_of_differentiable_determinant_function ho (by rw [h_sum_nonneg]; exact corollary_Q),
      fun m => (coeffs_in_subfield_norm_le_one hO go m).2,
      constant_coeff_norm_eq_one hO existence_of_differentiable_determinant_function go (by rw [h_gen_bound]; exact c_pow_ne_zero),
      fun m => (coeffs_in_subfield_norm_le_one hO analytic_approximation_on_closed_ball m).2, fun m => (coeffs_norm_lt_one_from_kernel hO existence_of_differentiable_determinant_function Wo h_is_open_w m).2, e⟩)
  · obtain ⟨ho, go, bounded_exponent_product_set, analytic_approximation_on_closed_ball, Wo, h_sum_nonneg, h_gen_bound, h_is_open_w, hrel⟩ :=
      lift_modular_relation r hsurj matrix_def h_obtain_2 (MvPolynomial.X 1 ^ d) (MvPolynomial.X 0) hb gb
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.map_X, h_is_open, h_poly_subst] at e
    exact Or.inr (Or.inr ⟨d, _, _, _, _, _, fun m => (coeffs_in_subfield_norm_le_one hO ho m).2,
      constant_coeff_norm_eq_one hO existence_of_differentiable_determinant_function ho (by rw [h_sum_nonneg]; exact corollary_Q),
      fun m => (coeffs_in_subfield_norm_le_one hO go m).2,
      constant_coeff_norm_eq_one hO existence_of_differentiable_determinant_function go (by rw [h_gen_bound]; exact c_pow_ne_zero),
      fun m => (coeffs_in_subfield_norm_le_one hO analytic_approximation_on_closed_ball m).2, fun m => (coeffs_norm_lt_one_from_kernel hO existence_of_differentiable_determinant_function Wo h_is_open_w m).2, e⟩)

theorem valuation_bound_x0_power (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    {A h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)} {d : ℕ}
    (hh : ∀ m, ‖h.coeff m‖ ≤ 1) (height_bound_with_discriminant_height_and_lattice_definitions : ‖h.coeff 0‖ = 1) (hg : ∀ m, ‖g.coeff m‖ ≤ 1)
    (hg0 : ‖g.coeff 0‖ = 1) (hN : ∀ m, ‖N.coeff m‖ ≤ 1) (hW : ∀ m, ‖W.coeff m‖ < 1)
    (hrel : A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) {γ μ : PadicAlgCl p}
    (boolean_component_weight : ∀ ρ, good_sequence_properties c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F μ)) :
    ‖γ‖ ≤ ‖μ‖ := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlt
    exact (not_lt.mpr (norm_nonneg μ)) hlt
  have h_sigma_gamma_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  obtain ⟨e, he1, euler_eval_in_span⟩ : ∃ e : PadicAlgCl p, ‖e‖ < 1 ∧ ∀ m, ‖W.coeff m‖ ≤ ‖e‖ := by
    rcases W.support.eq_empty_or_nonempty with hs | hs
    · refine ⟨0, by simp, fun m => ?_⟩
      by_cases hm : W.coeff m = 0
      · simp [hm]
      · have hm' := MvPolynomial.mem_support_iff.mpr hm
        simp [hs] at hm'
    · obtain ⟨m0, -, hm0⟩ := W.support.exists_max_image (fun m => ‖W.coeff m‖) hs
      refine ⟨W.coeff m0, hW m0, fun m => ?_⟩
      by_cases hm : W.coeff m = 0
      · rw [hm, norm_zero]; exact norm_nonneg _
      · exact hm0 m (MvPolynomial.mem_support_iff.mpr hm)
  have omega1_relation : 0 ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_of_le_left (norm_nonneg c)
  have hM1 : max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) < 1 :=
    max_lt hE.thin (max_lt he1 ((div_lt_one h_sigma_gamma_pos).mpr hlt))
  obtain ⟨ρ, h_tsupport_subset, rho_cont_diff⟩ := dense_norm_values p (Real.rpow_nonneg omega1_relation (((d + 1 : ℕ) : ℝ)⁻¹))
    (Real.rpow_lt_one omega1_relation hM1 (by positivity))
  have h_delta_bound_4 : 0 ≤ ‖ρ‖ := norm_nonneg ρ
  have h_pow_pos_7 : max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) < ‖ρ‖ ^ (d + 1) := by
    have hp := pow_lt_pow_left₀ h_tsupport_subset (Real.rpow_nonneg omega1_relation _) (Nat.succ_ne_zero d)
    rwa [Real.rpow_inv_natCast_pow omega1_relation (Nat.succ_ne_zero d)] at hp
  have h_rho_cond : ‖ρ‖ ^ (d + 1) ≤ ‖ρ‖ ^ d := pow_le_pow_of_le_one h_delta_bound_4 rho_cont_diff.le (Nat.le_succ d)
  have h_theta_bound : ‖ρ‖ ^ (d + 1) ≤ ‖ρ‖ := pow_le_of_le_one h_delta_bound_4 rho_cont_diff.le (Nat.succ_ne_zero d)
  have hcM : ‖c‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_left _ _
  have h_orth_nilp : ‖e‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_of_le_right (le_max_left _ _)
  have h_scale_nonzero : ‖μ‖ / ‖γ‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) :=
    le_max_of_le_right (le_max_right _ _)
  have rho_pos : 0 < ‖ρ‖ := by linarith
  have rho_ne_zero : ρ ≠ 0 := norm_pos_iff.mp rho_pos
  have hA : good_sequence_properties c 0 ρ := by
    unfold good_sequence_properties
    exact ⟨Or.inr rfl, rho_ne_zero, rho_cont_diff, by rw [norm_zero, max_eq_right h_delta_bound_4]; linarith⟩
  obtain ⟨hcmp, -, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := derivation_val_properties p H
  obtain ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_product_bound_4⟩ := aeval_val_bound p hE H hF hA
  have hlt' : ∀ s t : PadicAlgCl p, ‖s‖ < ‖t‖ →
      H.v 0 ρ (algebraMap (PadicAlgCl p) F s) < H.v 0 ρ (algebraMap (PadicAlgCl p) F t) :=
    fun s t hst => not_le.mp fun hle => absurd ((hcmp 0 ρ t s).mp hle) (not_le.mpr hst)
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ : ∃ ev : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] F,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] = ev := ⟨_, rfl⟩
  simp only [homogeneous_form_eval_diophantine_approximation_main_2] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_product_bound_4 boolean_component_weight
  have bounded_integral_power_and_root : ev Φ = η := by rw [← homogeneous_form_eval_diophantine_approximation_main_2]; exact hE.root.symm
  have h_log_height_nonneg_3 : ev (MvPolynomial.X 0) = z := by rw [← homogeneous_form_eval_diophantine_approximation_main_2]; simp
  have hX1 : ev (MvPolynomial.X 1) = algebraMap (PadicAlgCl p) F c / z := by rw [← homogeneous_form_eval_diophantine_approximation_main_2]; simp
  have hX2 : ev (MvPolynomial.X 2) = η := by rw [← homogeneous_form_eval_diophantine_approximation_main_2]; simp
  have key : ev A * ev h = z ^ d * ev g +
      (algebraMap (PadicAlgCl p) F c / z * ev N + ev W) := by
    have hr := congrArg ev hrel
    simp only [map_sub, map_mul, map_add, map_pow, h_log_height_nonneg_3, hX1, hX2, bounded_integral_power_and_root, sub_self, zero_mul,
      zero_add] at hr
    linear_combination hr
  have h_tensor_table_evaluate : H.v 0 ρ (ev h) = 1 := h_product_bound_4 h hh height_bound_with_discriminant_height_and_lattice_definitions
  have injective_power_product : H.v 0 ρ (ev g) = 1 := h_product_bound_4 g hg hg0
  have h_weight_cond_3 : H.v 0 ρ (ev N) ≤ 1 := by
    have hb := homogeneous_poly_eval_bound_galois_valuation_analytic_structure N 1 (fun m => by simpa using hN m)
    simpa using hb
  have h_t_sub : H.v 0 ρ (ev W) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F e) := homogeneous_poly_eval_bound_galois_valuation_analytic_structure W e euler_eval_in_span
  have h_val_bound_11 := evaluation_degree_bound_weighted_homogeneity_evaluation_integral ρ hA
  have hT : H.v 0 ρ (z ^ d * ev g) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    rw [Valuation.map_mul, injective_power_product, mul_one, Valuation.map_pow, h_val_bound_11, map_pow, Valuation.map_pow]
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) * H.v 0 ρ (ev N) := by
          rw [Valuation.map_mul, Valuation.map_div, h_val_bound_11, map_div₀, Valuation.map_div]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) * 1 := by gcongr
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) := mul_one _
      _ < H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := hlt' _ _ (by
          rw [norm_div, norm_pow, div_lt_iff₀ rho_pos, ← pow_succ]; linarith)
  have valuation_compat : H.v 0 ρ (ev W) < H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) :=
    lt_of_le_of_lt h_t_sub (hlt' _ _ (by rw [norm_pow]; linarith))
  have hy : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N + ev W) <
      H.v 0 ρ (z ^ d * ev g) := by
    rw [hT]; exact Valuation.map_add_lt _ hR1 valuation_compat
  have hAv : H.v 0 ρ (ev A) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    have hk := congrArg (H.v 0 ρ) key
    rw [Valuation.map_mul, h_tensor_table_evaluate, mul_one, Valuation.map_add_eq_of_lt_left _ hy, hT] at hk
    exact hk
  have hfin := boolean_component_weight ρ hA
  rw [Valuation.map_mul, hAv, ← Valuation.map_mul, ← map_mul] at hfin
  have hn := (hcmp 0 ρ _ _).mp hfin
  rw [norm_mul, norm_pow] at hn
  have hq : ‖μ‖ / ‖γ‖ < ‖ρ‖ ^ d := by linarith
  rw [div_lt_iff₀ h_sigma_gamma_pos] at hq
  linarith

theorem coeffs_bounded_by_single_element (p : ℕ) [Fact p.Prime] (W : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hW : ∀ m, ‖W.coeff m‖ < 1) : ∃ w : PadicAlgCl p, ‖w‖ < 1 ∧ ∀ m, ‖W.coeff m‖ ≤ ‖w‖ := by
  rcases W.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, by simp, fun m => ?_⟩
    have : W.coeff m = 0 := by
      rw [← MvPolynomial.notMem_support_iff, h]
      simp
    simp [this]
  · obtain ⟨m0, -, hm0⟩ := W.support.exists_max_image (fun m => ‖W.coeff m‖) h
    refine ⟨W.coeff m0, hW m0, fun m => ?_⟩
    by_cases hm : m ∈ W.support
    · exact hm0 m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact norm_nonneg _

theorem exists_padic_element_with_norm (p : ℕ) [Fact p.Prime] {x u : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hu : u < 1) (d : ℕ) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ ‖ρ‖ < (x / ‖ρ‖) ^ d ∧ u < (x / ‖ρ‖) ^ d := by
  set u' := max u ((1 + x) / 2) with h_u_prime_def
  have hu' : u' < 1 := max_lt hu (by linarith)
  have hd : (0 : ℝ) < d + 1 := by positivity
  have sieve_nonzero_cond : 0 < x * (1 - u') / (d + 1) := div_pos (mul_pos hx (by linarith)) hd
  obtain ⟨ρ, h1, h2⟩ := dense_norm_values p hx.le
    (lt_min (by linarith : x < (1 + x) / 2) (by linarith : x < x + x * (1 - u') / (d + 1)))
  set r := ‖ρ‖ with h_def_2
  have hr : 0 < r := lt_trans hx h1
  have hb1 : r < (1 + x) / 2 := lt_of_lt_of_le h2 (min_le_left _ _)
  have hb2 : r < x + x * (1 - u') / (d + 1) := lt_of_lt_of_le h2 (min_le_right _ _)
  have hb2' : (r - x) * (d + 1) < x * (1 - u') := by
    have : r - x < x * (1 - u') / (d + 1) := by linarith
    exact (lt_div_iff₀ hd).mp this
  have hxr : x / r ≤ 1 := (div_le_one hr).mpr h1.le
  have h_div_nonneg : 0 ≤ x / r := div_nonneg hx.le hr.le
  have binomial_plus_linear_inequality := one_add_mul_le_pow (a := x / r - 1) (by linarith) d
  rw [add_sub_cancel] at binomial_plus_linear_inequality
  have v_le_bound_expr : u' < 1 + (d : ℝ) * (x / r - 1) := by
    have e1 : (d : ℝ) * (x / r - 1) = -((d : ℝ) * (r - x) / r) := by
      field_simp
      ring
    rw [e1]
    have e2 : (d : ℝ) * (r - x) / r < 1 - u' := by
      rw [div_lt_iff₀ hr]
      have moller_character_formula : (0 : ℝ) ≤ d := by positivity
      have hrx : 0 ≤ r - x := by linarith
      nlinarith
    linarith
  have padic_val_bound : (1 + x) / 2 ≤ u' := le_max_right _ _
  have h_card_sum : u ≤ u' := le_max_left _ _
  refine ⟨ρ, h1, by linarith, ?_, ?_⟩ <;> linarith

theorem valuation_bound_x1_power (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η) (hc : c ≠ 0)
    {A h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)} {d : ℕ}
    (hh : ∀ m, ‖h.coeff m‖ ≤ 1) (height_bound_with_discriminant_height_and_lattice_definitions : ‖h.coeff 0‖ = 1) (hg : ∀ m, ‖g.coeff m‖ ≤ 1)
    (hg0 : ‖g.coeff 0‖ = 1) (hN : ∀ m, ‖N.coeff m‖ ≤ 1) (hW : ∀ m, ‖W.coeff m‖ < 1)
    (hrel : A * h - MvPolynomial.X 1 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * N + W) {γ μ : PadicAlgCl p}
    (boolean_component_weight : ∀ ρ, good_sequence_properties c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F μ)) :
    ‖γ‖ ≤ ‖μ‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hγ : 0 < ‖γ‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  obtain ⟨w, hw1, hz_2⟩ := coeffs_bounded_by_single_element p W hW
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨ρ, rho_cont_diff, h_pow_bound_3, rho_existence, pow_four_inv_four⟩ := exists_padic_element_with_norm p (u := max ‖w‖ (‖μ‖ / ‖γ‖)) hcpos
    hE.thin (max_lt hw1 ((div_lt_one hγ).mpr hlt)) d
  have h_sieve_bound : good_sequence_properties c 0 ρ := by
    refine ⟨Or.inr rfl, ?_, h_pow_bound_3, ?_⟩
    · rintro rfl
      rw [norm_zero] at rho_cont_diff
      linarith
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact rho_cont_diff
  obtain ⟨derivation_val, -, h_val_property⟩ := derivation_val_properties p H
  obtain ⟨h_final, aeval_val_bound_result⟩ := aeval_val_bound p hE H hF h_sieve_bound
  set ι := algebraMap (PadicAlgCl p) F with hι
  set e := MvPolynomial.aeval (R := PadicAlgCl p) ![z, ι c / z, η] with he
  set V := H.v 0 ρ with hV
  have hz : V z = V (ι ρ) := h_val_property ρ h_sieve_bound
  have homogeneous_form_eval_diophantine_approximation_main_2 : e A * e h = (ι c / z) ^ d * e g + (z * e N + e W) := by
    have h1 := congrArg e hrel
    have h_log_height_nonneg_3 : e (MvPolynomial.X 0) = z := by simp [he]
    have hX1 : e (MvPolynomial.X 1) = ι c / z := by simp [he]
    have hX2 : e (MvPolynomial.X 2) = η := by simp [he]
    have hΦ : e Φ = η := hE.root.symm
    simp only [map_sub, map_mul, map_add, map_pow, h_log_height_nonneg_3, hX1, hX2, hΦ, sub_self, zero_mul,
      zero_add] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    ring
  have h_tensor_table_evaluate : V (e h) = 1 := aeval_val_bound_result h hh height_bound_with_discriminant_height_and_lattice_definitions
  have injective_power_product : V (e g) = 1 := aeval_val_bound_result g hg hg0
  have h_weight_cond_3 : V (e N) ≤ 1 := by
    have := h_final N 1 (by simpa using hN)
    simpa using this
  have h_t_sub : V (e W) ≤ V (ι w) := h_final W w hz_2
  set q : PadicAlgCl p := (c / ρ) ^ d with hq
  have hnq : ‖q‖ = (‖c‖ / ‖ρ‖) ^ d := by rw [hq, norm_pow, norm_div]
  have h_val_pos : V ((ι c / z) ^ d) = V (ι q) := by
    rw [map_pow, map_div₀, hz, hq]
    simp only [map_pow, map_div₀]
  have hlt' : ∀ s : PadicAlgCl p, ‖s‖ < ‖q‖ → V (ι s) < V (ι q) := fun s hs =>
    lt_of_not_ge fun h' => (not_le.mpr hs) ((derivation_val 0 ρ q s).mp h')
  have h_j_bound_2 : V (z * e N + e W) < V (ι q) := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V z * V (e N) ≤ V z * 1 := by gcongr
        _ = V (ι ρ) := by rw [mul_one, hz]
        _ < V (ι q) := hlt' ρ (by rw [hnq]; exact rho_existence)
    · exact lt_of_le_of_lt h_t_sub (hlt' w (by rw [hnq]; exact lt_of_le_of_lt (le_max_left _ _) pow_four_inv_four))
  have h_det_norm_lower_bound : V ((ι c / z) ^ d * e g) = V (ι q) := by rw [map_mul, injective_power_product, mul_one, h_val_pos]
  have hA : V (e A) = V (ι q) := by
    have := congrArg V homogeneous_form_eval_diophantine_approximation_main_2
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [h_det_norm_lower_bound]; exact h_j_bound_2), h_det_norm_lower_bound, map_mul, h_tensor_table_evaluate,
      mul_one] at this
    exact this
  have h2 := boolean_component_weight ρ h_sieve_bound
  rw [map_mul, hA, ← map_mul, ← map_mul] at h2
  have h3 := (derivation_val 0 ρ (γ * q) μ).mp h2
  rw [norm_mul, hnq] at h3
  have h4 : ‖μ‖ / ‖γ‖ < (‖c‖ / ‖ρ‖) ^ d := lt_of_le_of_lt (le_max_right _ _) pow_four_inv_four
  rw [div_lt_iff₀ hγ] at h4
  linarith

theorem zero_belongs_to_good_family_loc (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : (0 : F) ∈ implies_loc z c η := by
  refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
  · intro m; simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem quotient_in_valuation_ring_padic_valuation_ring_construction (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (L : Subfield (PadicAlgCl p)) (ϖ : PadicAlgCl p) (hϖ : ‖ϖ‖ < 1)
    (hdisc : ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖) (supported_by_k : c ∈ L) (lift_seq_exists : ∀ m, Φ.coeff m ∈ L)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (a_jl_decomposition : ∀ m, A.coeff m ∈ L) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) {μ : PadicAlgCl p} (hμ : μ ≠ 0)
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) ≤
      H.v a ρ (algebraMap (PadicAlgCl p) F μ)) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F μ ∈ implies_loc z c η := by
  have hz : z ≠ 0 := fun h => X_ne_zero (transcendental_iff.mp hE.free X (by simp [h]))
  set ev := MvPolynomial.aeval (R := PadicAlgCl p) ![z, algebraMap (PadicAlgCl p) F c / z, η]
    with homogeneous_form_eval_diophantine_approximation_main_2
  have e0 : ev (MvPolynomial.X 0) = z := by simp [homogeneous_form_eval_diophantine_approximation_main_2]
  have e1 : ev (MvPolynomial.X 1) = algebraMap (PadicAlgCl p) F c / z := by simp [homogeneous_form_eval_diophantine_approximation_main_2]
  have e2 : ev (MvPolynomial.X 2) = η := by simp [homogeneous_form_eval_diophantine_approximation_main_2]
  have phi_equiv_frame : ev Φ = η := hE.root.symm
  obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ := padic_valuation_approximation.padic_small_norm_factorization p c hE.thin
  obtain ⟨derivation_val, h_derivation_val, -⟩ := derivation_val_properties p H
  have h_mu_prop_2 : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) →
      ‖P.coeff 0‖ = 1 → ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ (ev P) = 1 :=
    fun P h1 h0 a ρ hA => (aeval_val_bound p hE H hF hA).2 P h1 h0
  have hinv : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) →
      ‖P.coeff 0‖ = 1 → (ev P)⁻¹ ∈ implies_loc z c η := by
    intro P h1 h0
    refine ⟨1, P, ?_, h1, h0, ?_⟩
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · rw [map_one, one_div]
  have kernel_nonzero_3 : ∀ g : F, H.v 0 product_triple_homomorphism g = 1 → g ≠ 0 := by
    intro g hg h0
    rw [h0, map_zero] at hg
    exact zero_ne_one hg
  set t := ev A / ev B with t_def
  by_cases height_of_finite_family_nonneg : t = 0
  · rw [height_of_finite_family_nonneg, zero_div]; exact zero_belongs_to_good_family_loc p z η c
  obtain ⟨x0, hx0, eval_mul_eq⟩ := h_derivation_val 0 product_triple_homomorphism t height_of_finite_family_nonneg
  have key : ∀ n : ℕ, ∀ (γ : PadicAlgCl p) (A' : MvPolynomial (Fin 3) (PadicAlgCl p)) (w : F),
      γ ∈ L → (∀ m, A'.coeff m ∈ L ∧ ‖A'.coeff m‖ ≤ 1) → w⁻¹ ∈ implies_loc z c η →
      (∀ a ρ, good_sequence_properties c a ρ → H.v a ρ w = 1) → t = algebraMap (PadicAlgCl p) F γ * ev A' / w →
      ‖γ * ϖ ^ n‖ < ‖x0‖ → t / algebraMap (PadicAlgCl p) F μ ∈ implies_loc z c η := by
    intro n
    induction n with
    | zero =>
      intro γ A' w hγ hA' hw hvw h_const_apply hn
      exfalso
      have hA1 := (aeval_val_bound p hE H hF h_delta_bound_4).1 A' 1 (fun m => by simpa using (hA' m).2)
      simp only [map_one] at hA1
      have hγx : H.v 0 product_triple_homomorphism (algebraMap (PadicAlgCl p) F γ) ≤
          H.v 0 product_triple_homomorphism (algebraMap (PadicAlgCl p) F x0) :=
        (derivation_val 0 product_triple_homomorphism γ x0).2 (by simpa using hn.le)
      have h1 : H.v 0 product_triple_homomorphism t ≤ H.v 0 product_triple_homomorphism (algebraMap (PadicAlgCl p) F x0) := by
        rw [h_const_apply, map_div₀, hvw 0 product_triple_homomorphism h_delta_bound_4, div_one, map_mul]
        calc H.v 0 product_triple_homomorphism (algebraMap (PadicAlgCl p) F γ) * H.v 0 product_triple_homomorphism (ev A')
            ≤ H.v 0 product_triple_homomorphism (algebraMap (PadicAlgCl p) F γ) * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; exact hγx
      exact absurd eval_mul_eq (not_lt.mpr h1)
    | succ n ih =>
      intro γ A' w hγ hA' hw hvw h_const_apply hn
      have hw0 : w ≠ 0 := kernel_nonzero_3 w (hvw 0 product_triple_homomorphism h_delta_bound_4)
      have diagonalize_cover_result : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1 := fun m => ⟨lift_seq_exists m, hE.int m⟩
      have h_zero_count_bound : algebraMap (PadicAlgCl p) F γ * ev A' = t * w := by
        rw [h_const_apply]; field_simp
      have hv' : ∀ ρ, good_sequence_properties c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ *
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A') ≤
          H.v 0 ρ (algebraMap (PadicAlgCl p) F μ) := by
        intro ρ hA
        change H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * ev A') ≤ _
        rw [h_zero_count_bound, map_mul, hvw 0 ρ hA, mul_one]
        exact boolean_component_weight 0 ρ hA
      have fin : ‖γ‖ ≤ ‖μ‖ → t / algebraMap (PadicAlgCl p) F μ ∈ implies_loc z c η := by
        intro h_card_sum_le_g
        have hmem : ev (MvPolynomial.C (γ / μ) * A') ∈ implies_loc z c η := by
          refine ⟨MvPolynomial.C (γ / μ) * A', 1, ?_, ?_, ?_, ?_⟩
          · intro m
            rw [MvPolynomial.coeff_C_mul, norm_mul, norm_div]
            have h1 : ‖γ‖ / ‖μ‖ ≤ 1 := div_le_one_of_le₀ h_card_sum_le_g (norm_nonneg _)
            calc ‖γ‖ / ‖μ‖ * ‖A'.coeff m‖ ≤ 1 * 1 :=
                mul_le_mul h1 (hA' m).2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
          · simp
          · rw [map_one, div_one]
        convert padic_valuation_approximation.set_closed_under_mul_padic_valuation_approximation p hmem hw using 1
        have h_alg_map_ne_zero_2 : algebraMap (PadicAlgCl p) F μ ≠ 0 := by simpa using hμ
        rw [h_const_apply, map_mul, MvPolynomial.aeval_C, map_div₀]
        field_simp
      have zc : ∀ h N' : MvPolynomial (Fin 3) (PadicAlgCl p),
          (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) → ‖h.coeff 0‖ = 1 →
          (∀ m, N'.coeff m ∈ L ∧ ‖N'.coeff m‖ < 1) → ev A' * ev h = ev N' →
          t / algebraMap (PadicAlgCl p) F μ ∈ implies_loc z c η := by
        intro h N' hh height_bound_with_discriminant_height_and_lattice_definitions hN' hrel
        have h_tensor_table_evaluate := h_mu_prop_2 h (fun m => (hh m).2) height_bound_with_discriminant_height_and_lattice_definitions
        have ring_hom_exists : ev h ≠ 0 := kernel_nonzero_3 _ (h_tensor_table_evaluate 0 product_triple_homomorphism h_delta_bound_4)
        have valuation_bound_submodule_2 : N' ≠ 0 := by
          rintro rfl
          rw [map_zero, mul_eq_zero] at hrel
          rcases hrel with h1 | h1
          · exact height_of_finite_family_nonneg (by rw [h_const_apply, h1, mul_zero, zero_div])
          · exact ring_hom_exists h1
        have hsupp : N'.support.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
        obtain ⟨m0, hm0, hmax⟩ := N'.support.exists_max_image (fun m => ‖N'.coeff m‖) hsupp
        set e := N'.coeff m0 with euler_eval_def
        have he0 : e ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
        have hle : ∀ m, ‖N'.coeff m‖ ≤ ‖e‖ := by
          intro m
          by_cases hm : m ∈ N'.support
          · exact hmax m hm
          · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact norm_nonneg _
        have norm_e_le_norm_varpi : ‖e‖ ≤ ‖ϖ‖ := hdisc e (hN' m0).1 (hN' m0).2
        have h_a_double_prime : ∀ m, (MvPolynomial.C e⁻¹ * N').coeff m ∈ L ∧
            ‖(MvPolynomial.C e⁻¹ * N').coeff m‖ ≤ 1 := by
          intro m
          rw [MvPolynomial.coeff_C_mul]
          refine ⟨L.mul_mem (L.inv_mem (hN' m0).1) (hN' m).1, ?_⟩
          rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr he0), mul_one]
          exact hle m
        have hNe : ev N' = algebraMap (PadicAlgCl p) F e * ev (MvPolynomial.C e⁻¹ * N') := by
          rw [map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ he0,
            map_one, one_mul]
        refine ih (γ * e) (MvPolynomial.C e⁻¹ * N') (w * ev h) (L.mul_mem hγ (hN' m0).1) h_a_double_prime
          ?_ ?_ ?_ ?_
        · rw [mul_inv]; exact padic_valuation_approximation.set_closed_under_mul_padic_valuation_approximation p hw (hinv h (fun m => (hh m).2) height_bound_with_discriminant_height_and_lattice_definitions)
        · intro a ρ hA; rw [map_mul, hvw a ρ hA, h_tensor_table_evaluate a ρ hA, mul_one]
        · rw [h_const_apply, map_mul, div_eq_div_iff hw0 (mul_ne_zero hw0 ring_hom_exists)]
          calc algebraMap (PadicAlgCl p) F γ * ev A' * (w * ev h)
              = algebraMap (PadicAlgCl p) F γ * (ev A' * ev h) * w := by ring
            _ = _ := by rw [hrel, hNe]; ring
        · calc ‖γ * e * ϖ ^ n‖ = ‖γ‖ * ‖e‖ * ‖ϖ‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
            _ ≤ ‖γ‖ * ‖ϖ‖ * ‖ϖ‖ ^ n := by gcongr
            _ = ‖γ * ϖ ^ (n + 1)‖ := by rw [norm_mul, norm_pow, pow_succ]; ring
            _ < ‖x0‖ := hn
      by_cases hc : c = 0
      · rcases poly_dichotomy_valuation_ring p L Φ A' diagonalize_cover_result hE.zero hE.one hA' with
          ⟨h, M, N, W, hh, height_bound_with_discriminant_height_and_lattice_definitions, hN, hW, hrel⟩ | ⟨d, h, g, M, N, W, hh, height_bound_with_discriminant_height_and_lattice_definitions, hg, hg0, hN, hW, hrel⟩
        · refine zc h W hh height_bound_with_discriminant_height_and_lattice_definitions hW ?_
          have h1 := congrArg ev hrel
          rw [hc, map_zero, zero_div] at e1
          simp only [map_add, map_mul, map_sub, e1, e2, phi_equiv_frame, sub_self, zero_mul, zero_add] at h1
          exact h1
        · exact fin (valuation_bound_x0_power p hE H hF hh height_bound_with_discriminant_height_and_lattice_definitions hg hg0 hN hW hrel hv')
      · rcases trichotomy_polynomial_decomposition p L Φ A' diagonalize_cover_result hE.zero hE.one hA' with
          ⟨h, M, N, W, hh, height_bound_with_discriminant_height_and_lattice_definitions, hN, hW, hrel⟩ |
          ⟨d, h, g, M, N, W, hh, height_bound_with_discriminant_height_and_lattice_definitions, hg, hg0, hN, hW, hrel⟩ |
          ⟨d, h, g, M, N, W, hh, height_bound_with_discriminant_height_and_lattice_definitions, hg, hg0, hN, hW, hrel⟩
        · refine zc h (MvPolynomial.C c * N + W) hh height_bound_with_discriminant_height_and_lattice_definitions ?_ ?_
          · intro m
            rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
            refine ⟨L.add_mem (L.mul_mem supported_by_k (hN m).1) (hW m).1, ?_⟩
            have pow_le_house_pow : ‖c * N.coeff m‖ < 1 := by
              rw [norm_mul]
              exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hN m).2) hE.thin
            exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt pow_le_house_pow (hW m).2)
          · have h1 := congrArg ev hrel
            simp only [map_add, map_mul, map_sub, e0, e1, e2, phi_equiv_frame, sub_self, zero_mul,
              zero_add] at h1
            rw [h1, map_add, map_mul, MvPolynomial.aeval_C]
            congr 1
            field_simp
        · exact fin (valuation_bound_x0_power p hE H hF hh height_bound_with_discriminant_height_and_lattice_definitions hg hg0 hN hW hrel hv')
        · exact fin (valuation_bound_x1_power p hE H hF hc hh height_bound_with_discriminant_height_and_lattice_definitions hg hg0 hN hW hrel hv')
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx0) hϖ
  refine key n 1 A (ev B) L.one_mem (fun m => ⟨a_jl_decomposition m, hA m⟩) (hinv B hB hB0) (h_mu_prop_2 B hB hB0)
    ?_ ?_
  · rw [map_one, one_mul]
  · rw [one_mul, norm_pow]; exact hn

end padic_valuation_ring_construction

theorem scalar_division_preserves_membership (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η) (t : F) (μ : PadicAlgCl p)
    (ht : t ∈ implies_loc z c η) (hμ : μ ≠ 0)
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ t ≤ H.v a ρ (algebraMap (PadicAlgCl p) F μ)) :
    t / algebraMap (PadicAlgCl p) F μ ∈ implies_loc z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ht
  obtain ⟨L, ϖ, hϖ, hT, hdisc⟩ :=
    padic_valuation_ring_construction.finite_set_subfield_uniformizer p (insert c (A.support.image A.coeff ∪ Φ.support.image Φ.coeff))
  have hmem : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m ∈ P.support, P.coeff m ∈ L) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · exact hP m hm
    · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0]
      exact L.zero_mem
  exact padic_valuation_ring_construction.quotient_in_valuation_ring_padic_valuation_ring_construction p hE H hF L ϖ hϖ hdisc (hT c (Finset.mem_insert_self _ _))
    (hmem Φ fun m hm => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))))
    A B (hmem A fun m hm => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)))) hA hB hB0 hμ boolean_component_weight

theorem padic_valuation_ring_construction (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (hs : s ∈ implies_loc z c η) {ν : PadicAlgCl p} (hν : ν ≠ 0) {k : ℕ} (hk : c = 0 → k = 0)
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ s ≤ H.v a ρ (algebraMap (PadicAlgCl p) F ν * z ^ k)) :
    s / (algebraMap (PadicAlgCl p) F ν * z ^ k) ∈ implies_loc z c η := by
  exact derivation_valuation_bound_padic_valuation_approximation p hE H
    (fun t μ ht hμ hv' => scalar_division_preserves_membership p hE H hF t μ ht hμ hv') hs hν hk boolean_component_weight

theorem gamma_order_properties {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) :
    (valuation_int_part γ = 0 → γ = 1) ∧ (0 < valuation_int_part γ → γ < 1) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x = Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (ofLex (Multiplicative.toAdd x)).2)) := rfl
  simp only [log_cubed_bound, valuation_int_part, h0, ↓reduceDIte, WithZero.unzero_coe] at hl ⊢
  constructor
  · intro ho
    rw [hx, hl, show (ofLex (Multiplicative.toAdd x)).2 = 0 by omega]
    rfl
  · intro ho
    rw [hx, hl, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by simp only; omega⟩

theorem valuation_properties_u {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u a (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨⟨hlg, specialized_chart_implication⟩, h1⟩ := H.place a ha
  refine ⟨fun t ht => (gamma_order_properties ?_ (hlg _)).1 (specialized_chart_implication t),
    (gamma_order_properties ?_ (hlg _)).2 (by omega)⟩
  · rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht
  · intro h
    rw [h] at h1
    simp [valuation_int_part] at h1

theorem valuation_of_polynomial_eval_bound_padic_valuation_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) (R : (PadicAlgCl p)[X]) :
    H.u a (aeval z R) ≤ 1 ∧ (R.eval a = 0 → H.u a (aeval z R) < 1) ∧
      (R.eval a ≠ 0 → H.u a (aeval z R) = 1) := by
  obtain ⟨hc, hza⟩ := valuation_properties_u H ha
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ t, H.u a (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · exact (hc t ht).le
  have coordinate_satisfies_H : H.u a z ≤ 1 := by
    calc H.u a z = H.u a ((z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F a) := by
          rw [sub_add_cancel]
      _ ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hza.le (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat a))
  have hle : ∀ S : (PadicAlgCl p)[X], H.u a (aeval z S) ≤ 1 := fun S => by
    induction S using Polynomial.induction_on' with
    | add S T hS hT => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hS hT)
    | monomial n t =>
      rw [aeval_monomial, map_mul, map_pow]
      exact mul_le_one' (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat t) (pow_le_one' coordinate_satisfies_H n)
  have hlt : ∀ S : (PadicAlgCl p)[X],
      H.u a ((z - algebraMap (PadicAlgCl p) F a) * aeval z S) < 1 := fun S => by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hza (hle S)
  refine ⟨hle R, fun hr => ?_, fun hr => ?_⟩
  · have e := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr hr)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e
    rw [← e]
    exact hlt _
  · have hS : (R - C (R.eval a)).IsRoot a := by simp [IsRoot]
    have e0 := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr hS)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e0
    have e : aeval z R = algebraMap (PadicAlgCl p) F (R.eval a) +
        (z - algebraMap (PadicAlgCl p) F a) * aeval z ((R - C (R.eval a)) /ₘ (X - C a)) := by
      rw [e0]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hc _ hr]
    rw [hc _ hr]
    exact hlt _

theorem coprime_ratio_decomposition_transcendental {K F : Type} [Field K] [Field F] [Algebra K F] {z : F}
    (hz : Transcendental K z) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ P' Q' : K[X], IsCoprime P' Q' ∧ P' ≠ 0 ∧ Q' ≠ 0 ∧
      aeval z Q' / aeval z P' = aeval z Q / aeval z P := by
  have moller_character_formula : GCDMonoid.gcd P Q ≠ 0 := gcd_ne_zero_of_right hQ
  have delta_two_bound_valuation_quadratic_form_bounds_2 := EuclideanDomain.mul_div_cancel' moller_character_formula (gcd_dvd_left P Q)
  have ring_of_integers_equiv_primitive_recursive_computability := EuclideanDomain.mul_div_cancel' moller_character_formula (gcd_dvd_right P Q)
  have hP' : P / GCDMonoid.gcd P Q ≠ 0 := by
    intro h; rw [h, mul_zero] at delta_two_bound_valuation_quadratic_form_bounds_2; exact hP delta_two_bound_valuation_quadratic_form_bounds_2.symm
  have hQ' : Q / GCDMonoid.gcd P Q ≠ 0 := by
    intro h; rw [h, mul_zero] at ring_of_integers_equiv_primitive_recursive_computability; exact hQ ring_of_integers_equiv_primitive_recursive_computability.symm
  have ha : aeval z (GCDMonoid.gcd P Q) ≠ 0 := fun h => moller_character_formula (transcendental_iff.mp hz _ h)
  refine ⟨_, _, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
  have e1 := congrArg (aeval z) delta_two_bound_valuation_quadratic_form_bounds_2
  have e2 := congrArg (aeval z) ring_of_integers_equiv_primitive_recursive_computability
  rw [map_mul] at e1 e2
  rw [← e1, ← e2, mul_div_mul_left _ _ ha]

theorem power_belongs_to_good_family_loc {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (n : ℕ) : z ^ n ∈ implies_loc z c η := by
  refine ⟨MvPolynomial.X 0 ^ n, 1, fun m => ?_, fun m => ?_, by simp, by simp⟩
  · rw [MvPolynomial.coeff_X_pow]; split_ifs <;> simp
  · rw [MvPolynomial.coeff_one]; split_ifs <;> simp

theorem element_divisibility_by_coprime (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (hs : s ∈ implies_loc z c η) (h0 : s ≠ 0) (hu : ∀ a, stabilized_up_to_n c a → H.u a s = 1) :
    ∃ (ν : PadicAlgCl p) (k m : ℕ), ν ≠ 0 ∧
      s * z ^ k / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ implies_loc z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (s * z ^ k) ∈ implies_loc z c η := by
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have norm_nonneg_z : z ≠ 0 := by simpa using hz X X_ne_zero
  obtain ⟨ρ, hρ⟩ := padic_small_norm_factorization p c hE.thin
  obtain ⟨P0, vandermonde_and_nonvanishing, cons_le_sum_pairs, hu0⟩ := H.split s h0
  have h_log_height_nonneg_3 : s * aeval z vandermonde_and_nonvanishing / aeval z P0 ≠ 0 := by
    intro h
    have h1 := cons_le_sum_pairs 0 ρ hρ
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at h1
    exact lt_irrefl _ h1
  have hP0 : P0 ≠ 0 := by rintro rfl; simp at h_log_height_nonneg_3
  have h_log_height_nonneg_2 : vandermonde_and_nonvanishing ≠ 0 := by rintro rfl; simp at h_log_height_nonneg_3
  obtain ⟨P, Q, hPQ, hP, hQ, he⟩ := coprime_ratio_decomposition_transcendental hE.free hP0 h_log_height_nonneg_2
  have hX : s * aeval z Q / aeval z P = s * aeval z vandermonde_and_nonvanishing / aeval z P0 := by
    rw [mul_div_assoc, mul_div_assoc, he]
  rw [← hX] at cons_le_sum_pairs hu0
  have element_in_b := hz P hP
  have h_eventually_eq := hz Q hQ
  have h_eval_agrees : ∀ a, stabilized_up_to_n c a → H.u a (aeval z Q) = H.u a (aeval z P) := by
    intro a ha
    obtain ⟨t, ht, h1⟩ := hu0 a ha
    have height_eq_one_when_in_ring : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h
      have h2 : t = -1 := by linear_combination h
      rw [h2, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hX1 : H.u a (s * aeval z Q / aeval z P) = 1 := by
      have e : s * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (s * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_]
      · exact (valuation_properties_u H ha).1 _ height_eq_one_when_in_ring
      · rwa [(valuation_properties_u H ha).1 _ height_eq_one_when_in_ring]
    rw [map_div₀, map_mul, hu a ha, one_mul, div_eq_one_iff_eq] at hX1
    · exact hX1
    · rwa [Ne, Valuation.zero_iff]
  have bounded_integral_power_and_root : ∀ a, stabilized_up_to_n c a → P.eval a = 0 → Q.eval a = 0 → False := by
    intro a _ hPa hQa
    obtain ⟨A, B, hAB⟩ := hPQ
    have h2 := congrArg (eval a) hAB
    simp [hPa, hQa] at h2
  have h_aeval_in_p : ∀ a, stabilized_up_to_n c a → P.eval a ≠ 0 := by
    intro a ha hPa
    have h1 := (valuation_of_polynomial_eval_bound_padic_valuation_approximation H ha P).2.1 hPa
    rw [← h_eval_agrees a ha] at h1
    refine bounded_integral_power_and_root a ha hPa (by_contra fun hQa => ?_)
    rw [(valuation_of_polynomial_eval_bound_padic_valuation_approximation H ha Q).2.2 hQa] at h1
    exact lt_irrefl _ h1
  have h_con_seq : ∀ a, stabilized_up_to_n c a → Q.eval a ≠ 0 := by
    intro a ha hQa
    have h1 := (valuation_of_polynomial_eval_bound_padic_valuation_approximation H ha Q).2.1 hQa
    rw [h_eval_agrees a ha] at h1
    refine bounded_integral_power_and_root a ha (by_contra fun hPa => ?_) hQa
    rw [(valuation_of_polynomial_eval_bound_padic_valuation_approximation H ha P).2.2 hPa] at h1
    exact lt_irrefl _ h1
  obtain ⟨action_end_2, action_end, poly_eval_result, mul_le_mul_right_4, hP1, hP2⟩ := polynomial_eval_in_valuation_set p hE hP h_aeval_in_p
  obtain ⟨poly_eval_exists, mQ, eval_in_val_set, h_m_ne_zero_2, h_q_plus_one_bound, card_lower_bound⟩ := polynomial_eval_in_valuation_set p hE hQ h_con_seq
  have scalar_point_eq_zero : algebraMap (PadicAlgCl p) F action_end_2 * z ^ action_end ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr poly_eval_result) (pow_ne_zero _ norm_nonneg_z)
  have h_val_integrality : algebraMap (PadicAlgCl p) F poly_eval_exists * z ^ mQ ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr eval_in_val_set) (pow_ne_zero _ norm_nonneg_z)
  have hν : action_end_2 / poly_eval_exists ≠ 0 := div_ne_zero poly_eval_result eval_in_val_set
  have hN : algebraMap (PadicAlgCl p) F (action_end_2 / poly_eval_exists) * z ^ action_end ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hν) (pow_ne_zero _ norm_nonneg_z)
  have hv1 : ∀ g, g ≠ 0 → g ∈ implies_loc z c η → g⁻¹ ∈ implies_loc z c η → ∀ a ρ, good_sequence_properties c a ρ →
      H.v a ρ g = 1 := by
    intro g hg h1 h2 a ρ hA
    have a1 := (elements_in_set_have_bounded_valuation p hE H hF h1).1 a ρ hA
    have a2 := (elements_in_set_have_bounded_valuation p hE H hF h2).1 a ρ hA
    rw [map_inv₀] at a2
    exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg))).mp a2)
  have hY : s * z ^ mQ / (algebraMap (PadicAlgCl p) F (action_end_2 / poly_eval_exists) * z ^ action_end) =
      s * aeval z Q / aeval z P * (aeval z P / (algebraMap (PadicAlgCl p) F action_end_2 * z ^ action_end)) *
        (algebraMap (PadicAlgCl p) F poly_eval_exists * z ^ mQ / aeval z Q) := by
    have alg_map_ne_zero_3 : algebraMap (PadicAlgCl p) F poly_eval_exists ≠ 0 := (_root_.map_ne_zero _).mpr eval_in_val_set
    have alg_map_ne_zero : algebraMap (PadicAlgCl p) F action_end_2 ≠ 0 := (_root_.map_ne_zero _).mpr poly_eval_result
    rw [map_div₀]
    field_simp
  have h_r_bound_le_qy : ∀ a ρ, good_sequence_properties c a ρ →
      H.v a ρ (s * z ^ mQ / (algebraMap (PadicAlgCl p) F (action_end_2 / poly_eval_exists) * z ^ action_end)) = 1 := by
    intro a ρ hA
    have hX1 : H.v a ρ (s * aeval z Q / aeval z P) = 1 := by
      have e : s * aeval z Q / aeval z P = (s * aeval z Q / aeval z P - 1) + 1 := by ring
      rw [e, Valuation.map_add_eq_of_lt_right _ ?_, Valuation.map_one]
      rw [Valuation.map_one]
      exact cons_le_sum_pairs a ρ hA
    rw [hY, map_mul, map_mul, hX1,
      hv1 _ (div_ne_zero element_in_b scalar_point_eq_zero) hP1 (by rw [inv_div]; exact hP2) a ρ hA,
      hv1 _ (div_ne_zero h_val_integrality h_eventually_eq) card_lower_bound (by rw [inv_div]; exact h_q_plus_one_bound) a ρ hA, one_mul, one_mul]
  have hs' : s * z ^ mQ ∈ implies_loc z c η := set_closed_under_mul_padic_valuation_approximation p hs (power_belongs_to_good_family_loc z η c mQ)
  have opaque_X_property_from_group_data := padic_valuation_ring_construction p hE H hF hs' hν mul_le_mul_right_4 (fun a ρ hA => by
    rw [show s * z ^ mQ = s * z ^ mQ / (algebraMap (PadicAlgCl p) F (action_end_2 / poly_eval_exists) * z ^ action_end) *
        (algebraMap (PadicAlgCl p) F (action_end_2 / poly_eval_exists) * z ^ action_end) from (div_mul_cancel₀ _ hN).symm,
      map_mul, h_r_bound_le_qy a ρ hA, one_mul])
  refine ⟨action_end_2 / poly_eval_exists, mQ, action_end, hν, opaque_X_property_from_group_data, ?_⟩
  have hinv := inverse_in_set_when_valuation_one p hE H hF opaque_X_property_from_group_data hρ (h_r_bound_le_qy 0 ρ hρ)
  rwa [inv_div] at hinv

theorem valuation_mul_padic_valuation_approximation {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), (x : Γ) = γ := ⟨_, WithZero.coe_unzero hγ⟩
  obtain ⟨y, rfl⟩ : ∃ y : Multiplicative (ℝ ×ₗ ℤ), (y : Γ) = δ := ⟨_, WithZero.coe_unzero hδ⟩
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem valuation_div_padic_valuation_approximation {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : valuation_int_part (γ / δ) = valuation_int_part γ - valuation_int_part δ := by
  have h := valuation_mul_padic_valuation_approximation (div_ne_zero hγ hδ) hδ
  rw [div_mul_cancel₀ γ hδ] at h
  omega

theorem valuation_le_one_iff_padic_valuation_approximation {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) :
    (γ ≤ 1 ↔ 0 ≤ valuation_int_part γ) ∧ (γ = 1 ↔ valuation_int_part γ = 0) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), (x : Γ) = γ := ⟨_, WithZero.coe_unzero h0⟩
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, WithZero.coe_inj, ← Multiplicative.toAdd_le,
    toAdd_one, ← toAdd_eq_zero]
  generalize Multiplicative.toAdd x = q at hl ⊢
  rw [Prod.Lex.le_iff]
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ w : ℝ × ℤ, toLex w = q := ⟨ofLex q, rfl⟩
  simp only [ofLex_toLex] at hl ⊢
  subst hl
  constructor
  · simp
  · constructor
    · intro h
      have h2 := congrArg (fun q => (ofLex q).2) h
      simp only [ofLex_toLex, ofLex_zero, Prod.snd_zero] at h2
      simp [h2]
    · intro h
      have : n = 0 := by omega
      subst this; rfl

theorem valuation_of_linear_factor_padic_valuation_approximation (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    {b t : PadicAlgCl p} (hb : stabilized_up_to_n c b) (ht : t ≠ b) :
    H.u b (z - algebraMap (PadicAlgCl p) F t) = 1 := by
  have hP := H.place b hb
  have h1 : H.u b (algebraMap (PadicAlgCl p) F (b - t)) = 1 := by
    have kernel_nonzero_3 : algebraMap (PadicAlgCl p) F (b - t) ≠ 0 := by
      simpa [sub_eq_zero] using ht.symm
    exact (valuation_le_one_iff_padic_valuation_approximation ((Valuation.ne_zero_iff _).mpr kernel_nonzero_3) (hP.1.1 _)).2.mpr (hP.1.2 _)
  have h2 : H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 := by
    have specialized_chart_implication := hP.2
    have kernel_nonzero_3 : H.u b (z - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
      intro h; rw [h] at specialized_chart_implication; simp [valuation_int_part] at specialized_chart_implication
    have hl := valuation_le_one_iff_padic_valuation_approximation kernel_nonzero_3 (hP.1.1 _)
    refine lt_of_le_of_ne (hl.1.mpr (by omega)) ?_
    intro h; have := hl.2.mp h; omega
  have e : z - algebraMap (PadicAlgCl p) F t =
      (z - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F (b - t) := by
    rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact h2), h1]

theorem finite_support_polynomial_approximation (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (n : ℕ) : ∀ (s : F) (T : Finset (PadicAlgCl p)), s ∈ implies_loc z c η → s ≠ 0 → (∀ b ∈ T, stabilized_up_to_n c b) →
      (∀ b, stabilized_up_to_n c b → valuation_int_part (H.u b s) ≠ 0 → b ∈ T) → ∑ b ∈ T, (valuation_int_part (H.u b s)).toNat = n →
      ∃ (P : (PadicAlgCl p)[X]) (k : ℕ), P ≠ 0 ∧ s * z ^ k / aeval z P ∈ implies_loc z c η ∧
        aeval z P / (s * z ^ k) ∈ implies_loc z c η := by
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have norm_nonneg_z : z ≠ 0 := by simpa using hz X X_ne_zero
  induction n with
  | zero =>
    intro s T hs h0 _ hT hn
    have hu : ∀ a, stabilized_up_to_n c a → H.u a s = 1 := by
      intro a ha
      have hl := valuation_le_one_iff_padic_valuation_approximation ((Valuation.ne_zero_iff _).mpr h0) ((H.place a ha).1.1 s)
      have hle := hl.1.mp ((elements_in_set_have_bounded_valuation p hE H hF hs).2 a ha)
      refine hl.2.mpr ?_
      by_contra specialized_chart_implication
      have := (Finset.sum_eq_zero_iff.mp hn) a (hT a ha specialized_chart_implication)
      omega
    obtain ⟨ν, k, m, hν, h1, h2⟩ := element_divisibility_by_coprime p hE H hF hs h0 hu
    have e : aeval z (C ν * X ^ m) = algebraMap (PadicAlgCl p) F ν * z ^ m := by simp
    refine ⟨C ν * X ^ m, k, by simp [hν], ?_, ?_⟩
    · rw [e]; exact h1
    · rw [e]; exact h2
  | succ n ih =>
    intro s T hs h0 hTi hT hn
    obtain ⟨a, h_12, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hn]; omega : ∑ b ∈ T, (valuation_int_part (H.u b s)).toNat ≠ 0)
    have ha := hTi a h_12
    have hla := valuation_le_one_iff_padic_valuation_approximation ((Valuation.ne_zero_iff _).mpr h0) ((H.place a ha).1.1 s)
    have specialized_chart_implication : 0 < valuation_int_part (H.u a s) := by
      have := hla.1.mp ((elements_in_set_have_bounded_valuation p hE H hF hs).2 a ha); omega
    have hlt : H.u a s < 1 := lt_of_le_of_ne ((elements_in_set_have_bounded_valuation p hE H hF hs).2 a ha)
      (fun h => by have := hla.2.mp h; omega)
    have hza : z - algebraMap (PadicAlgCl p) F a ≠ 0 := by
      simpa using hz (X - C a) (X_sub_C_ne_zero a)
    set e : ℕ := if c = 0 then 0 else 1 with he
    have hwe : (if c = 0 then 1 else z) = z ^ e := by
      rw [he]; split_ifs <;> simp
    set s' := s * (if c = 0 then 1 else z) / (z - algebraMap (PadicAlgCl p) F a) with hs'
    have h_scaled_in_set : s' ∈ implies_loc z c η := scaled_element_in_set p hE H hF hs ha hlt
    have place_pos : s' ≠ 0 := by
      rw [hs', hwe]; exact div_ne_zero (mul_ne_zero h0 (pow_ne_zero _ norm_nonneg_z)) hza
    have hw : ∀ b, stabilized_up_to_n c b → H.u b (if c = 0 then 1 else z) = 1 := by
      intro b hb
      split_ifs with hc
      · exact map_one _
      · have corollary_Q : (0 : PadicAlgCl p) ≠ b := by
          rintro rfl; rcases hb.2 with h | h
          · exact hc h
          · rw [norm_zero] at h; linarith [norm_nonneg c]
        simpa using valuation_of_linear_factor_padic_valuation_approximation p H hb corollary_Q
    have hu' : ∀ b, stabilized_up_to_n c b → H.u b s' =
        H.u b s / H.u b (z - algebraMap (PadicAlgCl p) F a) := by
      intro b hb; rw [hs', map_div₀, map_mul, hw b hb, mul_one]
    have pointwise_eq_hyp : ∀ b, stabilized_up_to_n c b → b ≠ a → valuation_int_part (H.u b s') = valuation_int_part (H.u b s) := by
      intro b hb hba
      rw [hu' b hb, valuation_of_linear_factor_padic_valuation_approximation p H hb (Ne.symm hba), div_one]
    have hat : valuation_int_part (H.u a s') = valuation_int_part (H.u a s) - 1 := by
      rw [hu' a ha, valuation_div_padic_valuation_approximation ((Valuation.ne_zero_iff _).mpr h0)
        ((Valuation.ne_zero_iff _).mpr hza), (H.place a ha).2]
    obtain ⟨P', k', hP', h1, h2⟩ := ih s' T h_scaled_in_set place_pos hTi (by
      intro b hb corollary_Q
      by_cases hba : b = a
      · rw [hba]; exact h_12
      · exact hT b hb (by rwa [pointwise_eq_hyp b hb hba] at corollary_Q)) (by
      have hsum := Finset.add_sum_erase T (fun b => (valuation_int_part (H.u b s)).toNat) h_12
      have hsum' := Finset.add_sum_erase T (fun b => (valuation_int_part (H.u b s')).toNat) h_12
      have hcong : ∑ b ∈ T.erase a, (valuation_int_part (H.u b s')).toNat =
          ∑ b ∈ T.erase a, (valuation_int_part (H.u b s)).toNat := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [pointwise_eq_hyp b (hTi b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)]
      rw [hat] at hsum'
      omega)
    have h_partition_2 := hz P' hP'
    refine ⟨(X - C a) * P', k' + e, mul_ne_zero (X_sub_C_ne_zero a) hP', ?_, ?_⟩
    · convert h1 using 1
      rw [hs', hwe, map_mul, map_sub, aeval_X, aeval_C]
      field_simp
      ring
    · convert h2 using 1
      rw [hs', hwe, map_mul, map_sub, aeval_X, aeval_C]
      field_simp
      ring

theorem element_polynomial_mutual_divisibility (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (H : valuation_family_structure D z c) (hF : H.tendsto_cubic_bound η)
    (hs : s ∈ implies_loc z c η) (h0 : s ≠ 0) :
    ∃ (P : (PadicAlgCl p)[X]) (k : ℕ), P ≠ 0 ∧ s * z ^ k / aeval z P ∈ implies_loc z c η ∧
      aeval z P / (s * z ^ k) ∈ implies_loc z c η := by
  exact finite_support_polynomial_approximation p hE H hF _ s (finite_exceptional_set_padic_valuation_approximation p hE H hF h0).toFinset hs h0
    (fun b hb => ((Set.Finite.mem_toFinset _).mp hb).1)
    (fun b hb specialized_chart_implication => (Set.Finite.mem_toFinset _).mpr ⟨hb, specialized_chart_implication⟩) rfl

end padic_valuation_approximation

theorem derivation_element_implies_conclusion_instance : derivation_element_implies_conclusion := by
  unfold derivation_element_implies_conclusion Over
  intro p _ F _ _ D z c η Φ hE H hF
  unfold valuation_algebraic_dependence_2
  intro g hg
  obtain ⟨κ, s, t, hs, ht, height_of_finite_family_nonneg, rfl⟩ := padic_valuation_approximation.element_as_ratio_of_set_elements p hE g
  have hκ : κ ≠ 0 := by rintro rfl; simp at hg
  have hs0 : s ≠ 0 := by rintro rfl; simp at hg
  have comp_algebra_map : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using hκ
  obtain ⟨Ps, global_lift_condition, hPs, h1, h2⟩ := padic_valuation_approximation.element_polynomial_mutual_divisibility p hE H hF hs hs0
  obtain ⟨main_hypothesis_structure_valuation_geometric_conditions_2, kt, h_bound_28, h3, h4⟩ := padic_valuation_approximation.element_polynomial_mutual_divisibility p hE H hF ht height_of_finite_family_nonneg
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have norm_nonneg_z : z ≠ 0 := by simpa using hz X X_ne_zero
  have hzs : aeval z Ps ≠ 0 := hz Ps hPs
  have hzt : aeval z main_hypothesis_structure_valuation_geometric_conditions_2 ≠ 0 := hz main_hypothesis_structure_valuation_geometric_conditions_2 h_bound_28
  set P0 : (PadicAlgCl p)[X] := C κ * Ps * X ^ kt with hP0
  set vandermonde_and_nonvanishing : (PadicAlgCl p)[X] := main_hypothesis_structure_valuation_geometric_conditions_2 * X ^ global_lift_condition with h_log_height_nonneg_2
  have p0_ne_zero : P0 ≠ 0 := by simp [hP0, hκ, hPs]
  have h_nonneg_10 : vandermonde_and_nonvanishing ≠ 0 := by simp [h_log_height_nonneg_2, h_bound_28]
  have moller_character_formula : GCDMonoid.gcd P0 vandermonde_and_nonvanishing ≠ 0 := gcd_ne_zero_of_right h_nonneg_10
  have delta_two_bound_valuation_quadratic_form_bounds_2 := EuclideanDomain.mul_div_cancel' moller_character_formula (gcd_dvd_left P0 vandermonde_and_nonvanishing)
  have ring_of_integers_equiv_primitive_recursive_computability := EuclideanDomain.mul_div_cancel' moller_character_formula (gcd_dvd_right P0 vandermonde_and_nonvanishing)
  have hP : P0 / GCDMonoid.gcd P0 vandermonde_and_nonvanishing ≠ 0 := by
    intro h; rw [h, mul_zero] at delta_two_bound_valuation_quadratic_form_bounds_2; exact p0_ne_zero delta_two_bound_valuation_quadratic_form_bounds_2.symm
  have hQ : vandermonde_and_nonvanishing / GCDMonoid.gcd P0 vandermonde_and_nonvanishing ≠ 0 := by
    intro h; rw [h, mul_zero] at ring_of_integers_equiv_primitive_recursive_computability; exact h_nonneg_10 ring_of_integers_equiv_primitive_recursive_computability.symm
  have ha := hz _ moller_character_formula
  have e1 := congrArg (aeval z) delta_two_bound_valuation_quadratic_form_bounds_2
  have e2 := congrArg (aeval z) ring_of_integers_equiv_primitive_recursive_computability
  simp only [map_mul, hP0, h_log_height_nonneg_2, aeval_C, map_pow, aeval_X] at e1 e2
  have pair_sup : aeval z (P0 / GCDMonoid.gcd P0 vandermonde_and_nonvanishing) = algebraMap (PadicAlgCl p) F κ * aeval z Ps * z ^ kt /
      aeval z (GCDMonoid.gcd P0 vandermonde_and_nonvanishing) := by
    rw [eq_div_iff ha, mul_comm]; exact e1
  have eq : aeval z (vandermonde_and_nonvanishing / GCDMonoid.gcd P0 vandermonde_and_nonvanishing) = aeval z main_hypothesis_structure_valuation_geometric_conditions_2 * z ^ global_lift_condition / aeval z (GCDMonoid.gcd P0 vandermonde_and_nonvanishing) := by
    rw [eq_div_iff ha, mul_comm]; exact e2
  refine ⟨P0 / GCDMonoid.gcd P0 vandermonde_and_nonvanishing, vandermonde_and_nonvanishing / GCDMonoid.gcd P0 vandermonde_and_nonvanishing, isCoprime_div_gcd_div_gcd h_nonneg_10, hP, hQ,
    ?_, ?_⟩
  · convert padic_valuation_approximation.set_closed_under_mul_padic_valuation_approximation p h1 h4 using 1
    rw [pair_sup, eq]
    field_simp
  · convert padic_valuation_approximation.set_closed_under_mul_padic_valuation_approximation p h2 h3 using 1
    rw [pair_sup, eq]
    field_simp

end bounded_height_framework.valuation_derivation_framework
