module
public import Proofs.effective_height_bound_2
public import Proofs.cone_witt_existence
public import Proofs.gaussian_theta_height_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Height Module

def bound_g_n_formula (g n : ℕ) : ℕ := 2 * (g + 1) * ((n + 1) * g + 1) - 1

def bound_simplified_formula (g n : ℕ) : ℕ := 2 * ((n + 1) * g + 1) - 1

def product_bound_M1M2 (M₁ : ℕ → ℕ → ℕ) (M₂ m0_exists : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g (bound_g_n_formula g n) * M₂ g * m0_exists g

def composite_bound_C1C8 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  2 * (C₈ g (bound_simplified_formula g n) M d + g * C₁ g (bound_g_n_formula g n) M d)

def case_split_bound_gaussian_theta_transformations (M₁ : ℕ → ℕ → ℕ) (M₂ m0_exists : ℕ → ℕ) (g n : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then product_bound_M1M2 M₁ M₂ m0_exists 2 n
  else product_bound_M1M2 M₁ M₂ m0_exists g n

def adjusted_error_constant (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  if g = 0 then 0 else if g = 1 then composite_bound_C1C8 C₁ C₈ 2 n M d
  else composite_bound_C1C8 C₁ C₈ g n M d

private lemma plus_one_identity_gaussian_theta_transformations_2 (g n : ℕ) :
    ((bound_g_n_formula g n : ℕ) : ℝ) + 1 = 2 * (g + 1) * ((n + 1) * g + 1) := by
  unfold bound_g_n_formula
  have h : 1 ≤ 2 * (g + 1) * ((n + 1) * g + 1) := (by positivity : 0 < 2 * (g + 1) * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma plus_one_identity_gaussian_theta_transformations_3 (g n : ℕ) :
    ((bound_simplified_formula g n : ℕ) : ℝ) + 1 = 2 * ((n + 1) * g + 1) := by
  unfold bound_simplified_formula
  have h : 1 ≤ 2 * ((n + 1) * g + 1) := (by positivity : 0 < 2 * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem height_bound_main_gaussian_theta_transformations {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ m0_exists : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : uniform_height_bound_gte2 M₁ C₁) (h₂ : simplified_cone_property M₂)
    (h₈ : uniform_height_bound_fixed_g m0_exists C₈) (g : ℕ) (hg2 : 2 ≤ g) (n : ℕ) :
    0 < product_bound_M1M2 M₁ M₂ m0_exists g n ∧ ∀ M : ℕ, 0 < M → product_bound_M1M2 M₁ M₂ m0_exists g n ∣ M →
      ∀ d : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
        finrank ℚ L = d → proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
          2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
            composite_bound_C1C8 C₁ C₈ g n M d := by
  obtain ⟨hM₁, cl_plus_aj_bound⟩ := h₁ g hg2 (bound_g_n_formula g n)
  obtain ⟨hM₂, halg⟩ := h₂ g hg2
  obtain ⟨h_iterate_bound_4, cone_witt_cond⟩ := h₈ g hg2
  refine ⟨by unfold product_bound_M1M2; positivity, fun M m_pos_x hM d τ hτ L _ _ i y hd hy => ?_⟩
  unfold product_bound_M1M2 at hM
  have d₁ : M₁ g (bound_g_n_formula g n) ∣ M := Dvd.dvd.trans ⟨M₂ g * m0_exists g, by ring⟩ hM
  have d₂ : M₂ g ∣ M := Dvd.dvd.trans ⟨M₁ g (bound_g_n_formula g n) * m0_exists g, by ring⟩ hM
  have h_dvd_trans_4 : m0_exists g ∣ M := Dvd.dvd.trans ⟨M₁ g (bound_g_n_formula g n) * M₂ g, by ring⟩ hM
  set q : ℝ := ((n : ℝ) + 1) * g + 1 with hq
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have integral_valued_implies_bounded_denominator : 1 ≤ q := by rw [hq]; nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / ((n : ℝ) + 1) with set_eps
  set η : ℝ := 1 / q with eta_def_2
  have hε : 0 < ε := by positivity
  have h_nonneg_17 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by
    rw [eta_def_2, set_eps, hq]
    apply le_of_eq
    field_simp
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M m_pos_x d₂ τ hτ L i y hy
  have hy' : proportional_to_embedding i' (theta_series_zero_linear_term M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := cl_plus_aj_bound M m_pos_x d₁ τ hτ L L' i' y w hy' hw
  have a₈ := cone_witt_cond M m_pos_x h_dvd_trans_4 (bound_simplified_formula g n) τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have e₁ : 1 / ((bound_g_n_formula g n : ℕ) + 1 : ℝ) = η / (2 * (g + 1)) := by
    rw [plus_one_identity_gaussian_theta_transformations_2, eta_def_2, hq]
    field_simp
  have e₈ : 1 / ((bound_simplified_formula g n : ℕ) + 1 : ℝ) = η / 2 := by
    rw [plus_one_identity_gaussian_theta_transformations_3, eta_def_2, hq]
    field_simp
  rw [e₁] at a₁
  rw [e₈] at a₈
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set K : ℝ := (C₈ g (bound_simplified_formula g n) M d : ℝ) + g * (C₁ g (bound_g_n_formula g n) M d : ℝ)
    with hK
  have log_bound : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + K := by
    have h0 := logHeight_nonneg y
    nlinarith
  have key := height_inequality_lemma (discriminant_log_nonneg_valuation_height_bounds_5 L) hg hε h_nonneg_17 hη log_bound
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [abs_of_nonneg hK0] at key
  have : (composite_bound_C1C8 C₁ C₈ g n M d : ℝ) = 2 * K := by
    rw [hK]
    unfold composite_bound_C1C8
    push_cast
    ring
  rw [this]
  exact key

theorem main_result_assembly_gaussian_theta_transformations {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ m0_exists : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : uniform_height_bound_gte2 M₁ C₁) (h₂ : simplified_cone_property M₂)
    (h₈ : uniform_height_bound_fixed_g m0_exists C₈) (hd : genus2_frame_multiplicativity_gaussian_theta_transformations_3) :
    height_bound_with_constants (case_split_bound_gaussian_theta_transformations M₁ M₂ m0_exists) (adjusted_error_constant C₁ C₈) := by
  intro g n
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨by simp [case_split_bound_gaussian_theta_transformations], fun M _ _ d τ _ L _ _ i y _ _ => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := discriminant_log_nonneg_valuation_height_bounds_5 L
      simp only [adjusted_error_constant, ↓reduceIte]
      push_cast
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    · obtain ⟨hpos, h2⟩ := height_bound_main_gaussian_theta_transformations h₁ h₂ h₈ 2 le_rfl n
      simp only [case_split_bound_gaussian_theta_transformations, adjusted_error_constant, one_ne_zero, ↓reduceIte]
      refine ⟨hpos, fun M hM hdvd d τ hτ L _ _ i y total_coeff_degree hy => ?_⟩
      have hD := discriminant_log_nonneg_valuation_height_bounds_5 L
      have valuation_compat_3 : (0 : ℝ) ≤ (composite_bound_C1C8 C₁ C₈ 2 n M d : ℝ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        push_cast
        nlinarith
      obtain ⟨hs, H_product_rule⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : derivation_rank_kernel_structure 2 M → L :=
        (fun q : derivation_rank_kernel_structure 1 M × derivation_rank_kernel_structure 1 M => y q.1 * y q.2) ∘
          frame_split_equiv M with hY
      have hY' : proportional_to_embedding i (theta_series_zero_linear_term M (embed_1x1_to_2x2 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [H_product_rule c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := h2 M hM hdvd d (embed_1x1_to_2x2 τ) hs L i Y total_coeff_degree hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have hε0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      push_cast at hb ⊢
      nlinarith
  · have hg0 : g ≠ 0 := by omega
    have hg1 : g ≠ 1 := by omega
    simp only [case_split_bound_gaussian_theta_transformations,     adjusted_error_constant, hg0, hg1, ↓reduceIte]
    exact height_bound_main_gaussian_theta_transformations           h₁ h₂ h₈ g hg n

private lemma primrec_gaussian_theta_transformations_2 : Primrec₂ bound_g_n_formula := by
  have : Primrec fun p : ℕ × ℕ => 2 * (p.1 + 1) * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma primrec_gaussian_theta_transformations_3 : Primrec₂ bound_simplified_formula := by
  have : Primrec fun p : ℕ × ℕ => 2 * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma computable_gaussian_theta_transformations_2 {M₁ : ℕ → ℕ → ℕ} {M₂ m0_exists : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable m0_exists) : Computable₂ (product_bound_M1M2 M₁ M₂ m0_exists) := by
  have a : Computable fun p : ℕ × ℕ => M₁ p.1 (bound_g_n_formula p.1 p.2) :=
    h₁.comp Computable.fst (primrec_gaussian_theta_transformations_2.to_comp)
  have b : Computable fun p : ℕ × ℕ => M₂ p.1 := h₂.comp Computable.fst
  have c : Computable fun p : ℕ × ℕ => m0_exists p.1 := h₈.comp Computable.fst
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp a b) c).of_eq fun p => rfl

private lemma eq_dec_computable (k : ℕ) : Computable fun p : ℕ × ℕ => decide (p.1 = k) :=
  (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const k)).to_comp

theorem computable_gaussian_theta_transformations_3 {M₁ : ℕ → ℕ → ℕ} {M₂ m0_exists : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable m0_exists) : Computable₂ (case_split_bound_gaussian_theta_transformations M₁ M₂ m0_exists) := by
  have L := computable_gaussian_theta_transformations_2 h₁ h₂ h₈
  have L2 : Computable fun p : ℕ × ℕ => product_bound_M1M2 M₁ M₂ m0_exists 2 p.2 :=
    L.comp (Computable.const 2) Computable.snd
  have e := Computable.cond (eq_dec_computable 0) (Computable.const 1)
    (Computable.cond (eq_dec_computable 1) L2 L)
  refine e.of_eq fun p => ?_
  unfold case_split_bound_gaussian_theta_transformations
  by_cases h0 : p.1 = 0 <;> by_cases h1 : p.1 = 1 <;> simp_all

theorem adjusted_error_computable {C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₈ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => adjusted_error_constant C₁ C₈ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have two : ∀ {g : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable g →
      Computable fun x : ℕ × ℕ × ℕ × ℕ => composite_bound_C1C8 C₁ C₈ (g x) x.2.1 x.2.2.1 x.2.2.2 := by
    intro g hg
    have n := (Computable.fst.comp Computable.snd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1)
    have M := (Computable.fst.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1)
    have d := (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2)
    have h_computable_6 : Computable fun x : ℕ × ℕ × ℕ × ℕ => bound_simplified_formula (g x) x.2.1 :=
      primrec_gaussian_theta_transformations_3.to_comp.comp hg n
    have i₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => bound_g_n_formula (g x) x.2.1 :=
      primrec_gaussian_theta_transformations_2.to_comp.comp hg n
    have h_c_2 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ (g x) (bound_simplified_formula (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₈.comp (hg.pair (h_computable_6.pair (M.pair d)))
    have c₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ (g x) (bound_g_n_formula (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₁.comp (hg.pair (i₁.pair (M.pair d)))
    exact (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp h_c_2 (Primrec.nat_mul.to_comp.comp hg c₁))).of_eq fun x => rfl
  have g_at_base : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 0) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 0)).to_comp
  have g1 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 1) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 1)).to_comp
  have e := Computable.cond g_at_base (Computable.const 0)
    (Computable.cond g1 (two (Computable.const 2)) (two Computable.fst))
  refine e.of_eq fun x => ?_
  unfold adjusted_error_constant
  by_cases h0 : x.1 = 0 <;> by_cases h1 : x.1 = 1 <;> simp_all

theorem final_computability {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ m0_exists : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h_computable_15 : Computable₂ M₁)
    (c1_computable : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (computable_m2 : Computable M₂) (computable_m0_bound : Computable m0_exists)
    (computable_bound : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₁ : uniform_height_bound_gte2 M₁ C₁) (h₂ : simplified_cone_property M₂) (h₈ : uniform_height_bound_fixed_g m0_exists C₈)
    (hd : genus2_frame_multiplicativity_gaussian_theta_transformations_3) : effective_height_bound_exists_gaussian_theta_transformations :=
  ⟨_, _, computable_gaussian_theta_transformations_3 h_computable_15 computable_m2 computable_m0_bound, adjusted_error_computable c1_computable computable_bound,
    main_result_assembly_gaussian_theta_transformations h₁ h₂ h₈ hd⟩

end bounded_height_framework_2.gaussian_theta_transformations
