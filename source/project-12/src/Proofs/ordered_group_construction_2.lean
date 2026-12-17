import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace loc_implies_order_degree_sub_flat

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem gamma_mk_mul_gamma_ordered_group_construction (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem real_part_mk (x : ℝ) (k : ℤ) : log_cubed_bound (mk x k) = x := by
  simp [log_cubed_bound, mk]

theorem int_part_mk (x : ℝ) (k : ℤ) : valuation_int_part (mk x k) = -k := by
  simp [valuation_int_part, mk]

theorem gamma_surj_mk (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem gamma_mk_le_iff_gamma_ordered_group_construction (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem one_eq_mk_zero_zero_gamma_ordered_group_construction : (1 : Γ) = mk 0 0 := rfl

theorem valuation_one_eq_zero_gamma_ordered_group_construction : log_cubed_bound (1 : Γ) = 0 := by rw [one_eq_mk_zero_zero_gamma_ordered_group_construction, real_part_mk]

theorem first_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  rw [gamma_mk_mul_gamma_ordered_group_construction]; simp only [real_part_mk]

theorem valuation_pow_gamma_ordered_group_construction {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [valuation_one_eq_zero_gamma_ordered_group_construction]
  | succ n ih => rw [pow_succ, first_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_monotone_gamma_ordered_group_construction {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h; simp only [real_part_mk]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem companion_anti_monotone {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : log_cubed_bound a = log_cubed_bound b) :
    valuation_int_part b ≤ valuation_int_part a := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h; simp only [real_part_mk, int_part_mk] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem gamma_lt_via_norm {a b : Γ} (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  simp only [real_part_mk] at h
  refine not_le.mp fun h' => ?_
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem neg_valuation_below_one {a : Γ} (ha : a ≠ 0) (h : a < 1) (specialized_chart_implication : valuation_int_part a = 0) : log_cubed_bound a < 0 := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  simp only [real_part_mk]; simp only [int_part_mk] at specialized_chart_implication
  have hk : k = 0 := by omega
  subst hk
  rw [one_eq_mk_zero_zero_gamma_ordered_group_construction] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [gamma_mk_le_iff_gamma_ordered_group_construction] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem perm_preserves_eighth_power_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (σ : Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem second_derivative_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) : S.base_valuation 2 < 1 ∧ log_cubed_bound (S.base_valuation 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have kernel_nonzero_3 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, neg_valuation_below_one ((Valuation.ne_zero_iff _).mpr kernel_nonzero_3) h0 (S.valuation_int_zero 2)⟩

theorem derivative_component_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply gamma_lt_via_norm one_ne_zero
  rw [S.size, valuation_one_eq_zero_gamma_ordered_group_construction]; exact (second_derivative_bound S).2

theorem mk_mul_compat (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simp [one_eq_mk_zero_zero_gamma_ordered_group_construction]
  | succ n ih => rw [pow_succ, ih, gamma_mk_mul_gamma_ordered_group_construction]; congr 1 <;> push_cast <;> ring

theorem residue_pow (a : Γ) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, one_eq_mk_zero_zero_gamma_ordered_group_construction, int_part_mk]; simp [valuation_int_part]
    · rw [zero_pow hn.ne']; simp [valuation_int_part]
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  rw [mk_mul_compat, int_part_mk, int_part_mk]; ring

theorem sub_valuation_criterion {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : complex_structure_derivation_valuation_complex 2 K F D) (X : F) (r_nonneg : total_rank_sum D S.base_valuation S.δ0 u ≠ 0)
    (h_log_height_nonneg_3 : S.base_valuation X = total_rank_sum D S.base_valuation S.δ0 u)
    (hcont : ∀ d, log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u))
    (hdom : ∀ d, S.w d X ≤ total_rank_sum D (S.w d) (S.δ d) u) :
    Sub u S ∧ (Flat u S → ∀ d, valuation_int_part (S.w d X) = 0) := by
  have hX : X ≠ 0 := by rintro rfl; rw [map_zero] at h_log_height_nonneg_3; exact r_nonneg h_log_height_nonneg_3.symm
  have h_deriv_continuous : ∀ d, S.w d X ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hX
  have group_action_jet_smoothness : ∀ d, ratio_mod_p u S d ≤ valuation_int_part (S.w d X) := by
    intro d
    have h_has_fderiv_2 : total_rank_sum D (S.w d) (S.δ d) u ≠ 0 := fun h => h_deriv_continuous d (le_zero_iff.mp (h ▸ hdom d))
    exact companion_anti_monotone (h_deriv_continuous d) h_has_fderiv_2 (hdom d) (by rw [S.size, h_log_height_nonneg_3, hcont])
  refine ⟨⟨fun d => valuation_int_part (S.w d X), S.fin X, group_action_jet_smoothness, (S.sum X).le⟩, fun hfl d => ?_⟩
  have hnn : ∀ d, 0 ≤ valuation_int_part (S.w d X) := fun d => (hfl d) ▸ group_action_jet_smoothness d
  by_contra kernel_nonzero_3
  have hs := S.sum X
  rw [finsum_eq_sum _ (S.fin X)] at hs
  have hm : d ∈ (S.fin X).toFinset := by simpa using kernel_nonzero_3
  exact kernel_nonzero_3 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hm)

theorem valuation_strict_order_preserving {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (g h : F) (hgh : S.base_valuation g < S.base_valuation h) :
    S.w d g < S.w d h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero] at hgh; exact absurd hgh (not_lt_zero (a := S.base_valuation g))
  have h_div_case : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; exact zero_lt_iff.mpr h_div_case
  have hg0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hlt : log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
    obtain ⟨x, k, hx⟩ := gamma_surj_mk _ hg0
    obtain ⟨y, j, hy⟩ := gamma_surj_mk _ height_bound_with_discriminant_height_and_lattice_definitions
    have hk := S.valuation_int_zero g
    have hj := S.valuation_int_zero h
    rw [hx, int_part_mk] at hk
    rw [hy, int_part_mk] at hj
    rw [hx, hy] at hgh
    rw [hx, hy, real_part_mk, real_part_mk]
    by_contra hc
    rw [not_lt] at hc
    refine not_le.mpr hgh ((gamma_mk_le_iff_gamma_ordered_group_construction y x j k).mpr ?_)
    rcases hc.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  apply gamma_lt_via_norm h_div_case
  rw [S.size, S.size]; exact hlt

theorem div_lt_div_right_of_pos_x {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a / c < b / c := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  have h2 := mul_le_mul_left h' c
  rwa [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at h2

theorem lt_of_div_lt_div_right {a b c : Γ} (h : a / c < b / c) : a < b := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left h' c⁻¹

theorem valuation_of_witness_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (w : Valuation F Γ) :
    norm_sup w u ≠ 0 := by
  intro h0
  have h1 : w (u 0) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  rw [h0] at h1
  exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_zero_iff.mp h1)

theorem inductive_step_valuation_bounds (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (hnn : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) :
    ∀ d, total_rank_sum D (S.w d) (S.δ d) u = key_bound D (S.w d) (S.δ d) u ∧ cross_pair_norm D (S.w d) u < pair_sup D (S.w d) u ∧
      (witt_congruence_pair D S.base_valuation u → witt_congruence_pair D (S.w d) u) := by
  intro d
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2)
  have h_pow_pos_2 : bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u = bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2 := hc
  have homogeneous_component_preserved_under_move : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u i j < bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2 →
      bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u i j < bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u := by
    intro i j h
    unfold bounded_height_framework.valuation_dichotomy_main.pp at h
    have h1 := valuation_strict_order_preserving S d _ _ (lt_of_div_lt_div_right h)
    have h2 : bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u c.1 c.2 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ c)
    refine lt_of_lt_of_le ?_ h2
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    exact div_lt_div_right_of_pos_x (pow_ne_zero _ (valuation_of_witness_nonzero hu _)) h1
  have admissible_norm_eq : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (S.w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u := by
    have h0 := hnn
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm at h0 ⊢
    rw [h_pow_pos_2, max_lt_iff] at h0
    exact max_lt (homogeneous_component_preserved_under_move 0 1 h0.1) (homogeneous_component_preserved_under_move 2 3 h0.2)
  refine ⟨(hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) (derivative_component_bound S d) (S.ap d) (hF d)).2.2 admissible_norm_eq,
    admissible_norm_eq, fun hN => ⟨admissible_norm_eq, valuation_strict_order_preserving S d _ _ hN.2.1, valuation_strict_order_preserving S d _ _ hN.2.2⟩⟩

theorem valuation_max_split (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hnn : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (hN : ¬ witt_congruence_pair D S.base_valuation u) :
    max (S.base_valuation (u 0)) (S.base_valuation (u 1)) < norm_sup S.base_valuation u ∨ max (S.base_valuation (u 2)) (S.base_valuation (u 3)) < norm_sup S.base_valuation u := by
  have hT := hL.2.2.2.2.2 K F D u hu S.base_valuation S.δ0 q0 (second_derivative_bound S).1 S.alpha_idempotent_on_projection hF0 ideal_restriction_norm_bound hnn
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation u < 1 := (hT.2.1 hN).1
  have hA : 0 < norm_sup S.base_valuation u := by
    have h0 : 0 < S.base_valuation (u 0) := zero_lt_iff.mpr ((Valuation.ne_zero_iff S.base_valuation).mpr (hu.ne 0))
    exact lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ 0))
  unfold min_pair_ratio at eval2_homogeneous_scaling_compatible_embedding_lifting
  rw [div_lt_one₀ hA] at eval2_homogeneous_scaling_compatible_embedding_lifting
  exact min_lt_iff.mp eval2_homogeneous_scaling_compatible_embedding_lifting

theorem mk_inv_eq_mk_neg_value_group_construction_and_ordering (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [gamma_mk_mul_gamma_ordered_group_construction, one_eq_mk_zero_zero_gamma_ordered_group_construction]; congr 1 <;> ring

theorem zero_val_mul {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [valuation_int_part]
  rcases eq_or_ne b 0 with rfl | corollary_Q
  · simp [valuation_int_part]
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha0
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b corollary_Q
  rw [int_part_mk] at ha hb; rw [gamma_mk_mul_gamma_ordered_group_construction, int_part_mk]; omega

theorem zero_val_inv {a : Γ} (ha : valuation_int_part a = 0) : valuation_int_part a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [valuation_int_part]
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha0
  rw [int_part_mk] at ha; rw [mk_inv_eq_mk_neg_value_group_construction_and_ordering, int_part_mk]; omega

theorem zero_val_div {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact zero_val_mul ha (zero_val_inv hb)

theorem zero_val_pow {a : Γ} (ha : valuation_int_part a = 0) (n : ℕ) : valuation_int_part (a ^ n) = 0 := by
  rw [residue_pow, ha, mul_zero]

theorem zero_val_max {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem zero_val_min {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) : valuation_int_part (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem zero_val_finset_sup {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ s, valuation_int_part (f i) = 0) :
    valuation_int_part (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun a => valuation_int_part a = 0) ?_ ?_ hf
  · show valuation_int_part ⊥ = 0
    rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le]; simp [valuation_int_part]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h]; exact hb
    · rw [sup_eq_left.mpr h]; exact ha

theorem inv_value_group_construction_and_ordering {a : Γ} (ha : a ≠ 0) : log_cubed_bound a⁻¹ = -log_cubed_bound a := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  rw [mk_inv_eq_mk_neg_value_group_construction_and_ordering, real_part_mk, real_part_mk]

theorem div_value_group_construction_and_ordering {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a / b) = log_cubed_bound a - log_cubed_bound b := by
  rw [div_eq_mul_inv, first_component_multiplicative ha (inv_ne_zero hb), inv_value_group_construction_and_ordering hb]; ring

theorem strict_mono_same_val {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : valuation_int_part a = valuation_int_part b)
    (h : a < b) : log_cubed_bound a < log_cubed_bound b := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  rw [int_part_mk, int_part_mk] at ho; simp only [real_part_mk]
  have hkj : k = j := by omega
  subst hkj
  by_contra hc; replace hc := not_lt.mp hc
  refine absurd h (not_lt.mpr ((gamma_mk_le_iff_gamma_ordered_group_construction _ _ _ _).mpr ?_))
  rcases hc.lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_refl _⟩

theorem valuation_relations_under_special_conditions {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (hN : witt_congruence_pair D w u) :
    w (u 0) = w (u 1) ∧ w (u 2) = w (u 3) ∧ (norm_sup w u = w (u 1) ∨ norm_sup w u = w (u 3)) ∧
      w (u 1) ≤ norm_sup w u ∧ w (u 3) ≤ norm_sup w u ∧ min_pair_ratio w u = w (u 1) * w (u 3) / norm_sup w u ^ 2 := by
  have h1 := hN.2.1
  have h3 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have e0 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : w (u 2) = w (u 3) := by
    have : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hs
    rw [this, Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hA : norm_sup w u = w (u 1) ∨ norm_sup w u = w (u 3) := by
    unfold norm_sup; rw [hk]; fin_cases k
    · exact Or.inl e0
    · exact Or.inl rfl
    · exact Or.inr e2
    · exact Or.inr rfl
  refine ⟨e0, e2, hA, hle 1, hle 3, ?_⟩
  have t_pow_bound : w (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have eval_sum_result : w (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have l1 := hle 1
  have height_2_forces_zero := hle 3
  unfold min_pair_ratio; rw [e0, e2, max_self, max_self]
  rcases hA with hA | hA <;> rw [hA, pow_two] <;> rw [hA] at l1 height_2_forces_zero
  · rw [min_eq_right height_2_forces_zero, mul_comm (w (u 1)) (w (u 3)), mul_div_mul_right _ _ eval_sum_result]
  · rw [min_eq_left l1, mul_div_mul_right _ _ t_pow_bound]

theorem valuation_product_inequality_value_group_construction_and_ordering {F : Type} [Field F] (u : Fin 4 → F) (w : Valuation F Γ) :
    w (u 1) * w (u 3) / norm_sup w u ^ 2 ≤ min_pair_ratio w u := by
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  rcases eq_or_ne (norm_sup w u) 0 with h0 | h0
  · rw [h0]; simp
  have hp : 0 < norm_sup w u := zero_lt_iff.mpr h0
  unfold min_pair_ratio
  rw [pow_two, ← div_mul_div_comm]
  have h1 : w (u 1) / norm_sup w u ≤ 1 := (div_le_one₀ hp).mpr (hle 1)
  have h3 : w (u 3) / norm_sup w u ≤ 1 := (div_le_one₀ hp).mpr (hle 3)
  rcases le_total (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with h | h
  · rw [min_eq_left h]
    calc w (u 1) / norm_sup w u * (w (u 3) / norm_sup w u) ≤ w (u 1) / norm_sup w u := mul_le_of_le_one_right' h3
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le
  · rw [min_eq_right h]
    calc w (u 1) / norm_sup w u * (w (u 3) / norm_sup w u) ≤ w (u 3) / norm_sup w u := mul_le_of_le_one_left' h1
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le

theorem valuation_algebraic_identity {a b c n : Γ} (hn : n ≠ 0) :
    (a / n ^ 2 * (b / n ^ 2)) ^ 6 * (c * n ^ 3) ^ 8 = (a * b) ^ 6 * c ^ 8 := by
  have h : (n ^ 2 * n ^ 2) ^ 6 = n ^ 24 := by rw [← pow_add, ← pow_mul]
  have h' : (n ^ 3) ^ 8 = n ^ 24 := by rw [← pow_mul]
  rw [div_mul_div_comm, div_pow, h, mul_pow c, h', div_mul_eq_mul_div, ← mul_assoc,
    mul_div_assoc, div_self (pow_ne_zero _ hn), mul_one]

theorem valuation_difference_bound_value_group_construction_and_ordering {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ δ' : F → F)
    (φ : F) (h2 : (2 : F) ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) :
    w (sum_ratio_term D δ' u - sum_ratio_term D δ u) ≤ max (w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
      (w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))) := by
  obtain ⟨g, hgd⟩ : ∃ g, g = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨h, h_div_case⟩ : ∃ h, h = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (u 0 + u 1) / (u 1 * u 3) := ⟨_, rfl⟩
  have hg : g ≠ 0 := hgd ▸ div_ne_zero (hu.ne 1) (hu.ne 3)
  have hh : h ≠ 0 := h_div_case ▸ div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have e1 : ∀ δ₁ : F → F, sum_ratio_term D δ₁ u = c * ((δ₁ g * D h - δ₁ h * D g) / (g * h) / 2) := by
    intro δ₁; simp only [sum_ratio_term, delta_symbol_half, symbol]; rw [← hgd, ← h_div_case, hcd]; ring
  have key : sum_ratio_term D δ' u - sum_ratio_term D δ u =
      c * ((δ' g - δ g - φ * D g) / (2 * g)) * derivative_ratio_valuation_dichotomy_main D h -
        c * ((δ' h - δ h - φ * D h) / (2 * h)) * derivative_ratio_valuation_dichotomy_main D g := by
    rw [e1, e1]; unfold derivative_ratio_valuation_dichotomy_main; field_simp; ring
  have hq : ∀ z, z ≠ 0 → w ((δ' z - δ z - φ * D z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul]
    exact (div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2)
      ((Valuation.ne_zero_iff _).mpr hz)))).mpr (hc z)
  rw [key, ← hgd, ← h_div_case, ← hcd]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (le_max_right _ _)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq h hh)).trans (le_max_left _ _)

theorem valuation_strict_inequalities {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ : F → F)
    (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (hN : witt_congruence_pair D w u)
    (hT : (min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8 ≠ 0)
    (hjs : case_bound D w δ u < min_pair_ratio w u * pair_sup D w u)
    (hR : (pair_sup D w u * cross_pair_norm D w u) ^ 7 < (min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8)
    (height_eq_one_when_in_ring : ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 <
      (min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8) :
    w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) < w (sum_ratio_term D δ u) ∧
      w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) < w (sum_ratio_term D δ u) := by
  obtain ⟨e0, e2, hA, h_a_plus_two_ge_one, h_exp_le_pow, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := valuation_relations_under_special_conditions u hu w hN
  have hb1 := hN.2.1
  have h_growth_bound_5 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have nz : ∀ g : F, g ≠ 0 → w g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hx := nz _ (hu.ne 1)
  have hy := nz _ (hu.ne 3)
  have hb := nz _ (hu.off 0 1 (by decide))
  have theta_nonvanishing : norm_sup w u ≠ 0 := by rcases hA with h | h <;> rw [h] <;> assumption
  have h_coeff_times_val_eq_p : min_pair_ratio w u * pair_sup D w u ≠ 0 := ne_zero_pow (by norm_num) (left_ne_zero_of_mul hT)
  have h_sc_ne_zero : min_pair_ratio w u ≠ 0 := left_ne_zero_of_mul h_coeff_times_val_eq_p
  have h_pow_pos_2 : pair_sup D w u ≠ 0 := right_ne_zero_of_mul h_coeff_times_val_eq_p
  have h_case_nonzero : case_bound D w δ u ≠ 0 := ne_zero_pow (by norm_num) (right_ne_zero_of_mul hT)
  have h_case_bound_2 : case_bound D w δ u = w ((∏ i, u i) * sum_ratio_term D δ u ^ 7) * norm_sup w u ^ 3 := by
    simp only [bounded_height_framework.valuation_dichotomy_main.case_bound, hN, ↓reduceIte]
  have left_kernel_of_one_minus_eps : w (sum_ratio_term D δ u) ≠ 0 := by
    intro h0; apply h_case_nonzero; rw [h_case_bound_2, map_mul, map_pow, h0]; simp
  have H_product_rule : w (∏ i, u i) = w (u 1) ^ 2 * w (u 3) ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, e0, e2, pow_two, pow_two]; ac_rfl
  have rank_lower_semi_continuous : log_cubed_bound (min_pair_ratio w u) = log_cubed_bound (w (u 1)) + log_cubed_bound (w (u 3)) - 2 * log_cubed_bound (norm_sup w u) := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_value_group_construction_and_ordering (mul_ne_zero hx hy) (pow_ne_zero _ theta_nonvanishing), first_component_multiplicative hx hy,
      valuation_pow_gamma_ordered_group_construction theta_nonvanishing]; push_cast; ring
  have h_log_cubed_bound_5 : log_cubed_bound (case_bound D w δ u) = 2 * log_cubed_bound (w (u 1)) + 2 * log_cubed_bound (w (u 3)) +
      7 * log_cubed_bound (w (sum_ratio_term D δ u)) + 3 * log_cubed_bound (norm_sup w u) := by
    rw [h_case_bound_2, map_mul, H_product_rule, map_pow,
      first_component_multiplicative (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ left_kernel_of_one_minus_eps))
        (pow_ne_zero _ theta_nonvanishing),
      first_component_multiplicative (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ left_kernel_of_one_minus_eps),
      first_component_multiplicative (pow_ne_zero _ hx) (pow_ne_zero _ hy), valuation_pow_gamma_ordered_group_construction hx, valuation_pow_gamma_ordered_group_construction hy, valuation_pow_gamma_ordered_group_construction left_kernel_of_one_minus_eps, valuation_pow_gamma_ordered_group_construction theta_nonvanishing]
    push_cast; ring
  have h_lattice_le_t : log_cubed_bound ((min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8) =
      6 * log_cubed_bound (min_pair_ratio w u) + 6 * log_cubed_bound (pair_sup D w u) + 8 * log_cubed_bound (case_bound D w δ u) := by
    rw [first_component_multiplicative (pow_ne_zero _ h_coeff_times_val_eq_p) (pow_ne_zero _ h_case_nonzero), valuation_pow_gamma_ordered_group_construction h_coeff_times_val_eq_p, valuation_pow_gamma_ordered_group_construction h_case_nonzero,
      first_component_multiplicative h_sc_ne_zero h_pow_pos_2]; push_cast; ring
  have h_log_cubed_bound_4 : log_cubed_bound (case_bound D w δ u) ≤ log_cubed_bound (min_pair_ratio w u) + log_cubed_bound (pair_sup D w u) := by
    rw [← first_component_multiplicative h_sc_ne_zero h_pow_pos_2]; exact valuation_monotone_gamma_ordered_group_construction h_case_nonzero h_coeff_times_val_eq_p hjs.le
  have log_bound_result : log_cubed_bound (w (u 0 + u 1)) < log_cubed_bound (w (u 1)) :=
    strict_mono_same_val hb hx (by rw [specialized_chart_implication, specialized_chart_implication]) hb1
  have log_cubed_strict_lt : log_cubed_bound (w (u 0 + u 1)) < log_cubed_bound (w (u 3)) :=
    strict_mono_same_val hb hy (by rw [specialized_chart_implication, specialized_chart_implication]) h_growth_bound_5
  have inverse_in_a_prime : log_cubed_bound (norm_sup w u) = log_cubed_bound (w (u 1)) ∨ log_cubed_bound (norm_sup w u) = log_cubed_bound (w (u 3)) := by
    rcases hA with h | h <;> rw [h] <;> simp
  have h_log_cubed_mono : log_cubed_bound (w (u 1)) ≤ log_cubed_bound (norm_sup w u) := valuation_monotone_gamma_ordered_group_construction hx theta_nonvanishing h_a_plus_two_ge_one
  have h_log_bound_9 : log_cubed_bound (w (u 3)) ≤ log_cubed_bound (norm_sup w u) := valuation_monotone_gamma_ordered_group_construction hy theta_nonvanishing h_exp_le_pow
  have gen_frame_properties : w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) < w (sum_ratio_term D δ u) := by
    by_contra hc; replace hc := not_lt.mp hc
    have ho : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := by
      intro h0; apply left_kernel_of_one_minus_eps; rw [map_mul, h0, mul_zero] at hc; exact le_zero_iff.mp hc
    have hpp : pp D w u 1 3 ≤ pair_sup D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have h_kronecker_zero_2 : w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7) ≠ 0 := by
      rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero _ ho)
    have h_log_cubed_split_2 : log_cubed_bound (pp D w u 1 3) = log_cubed_bound (w (u 1)) + log_cubed_bound (w (u 3)) +
        7 * log_cubed_bound (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) - 2 * log_cubed_bound (norm_sup w u) := by
      unfold pp
      rw [div_value_group_construction_and_ordering h_kronecker_zero_2 (pow_ne_zero _ theta_nonvanishing), map_mul, map_mul, map_pow,
        first_component_multiplicative (mul_ne_zero hx hy) (pow_ne_zero _ ho), first_component_multiplicative hx hy, valuation_pow_gamma_ordered_group_construction ho, valuation_pow_gamma_ordered_group_construction theta_nonvanishing]
      push_cast; ring
    have l1 := valuation_monotone_gamma_ordered_group_construction (by unfold pp; exact div_ne_zero h_kronecker_zero_2 (pow_ne_zero _ theta_nonvanishing)) h_pow_pos_2 hpp
    have hM : w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := by
      rw [map_mul, Valuation.map_div, map_mul]
      exact mul_ne_zero (div_ne_zero hb (mul_ne_zero hx hy)) ho
    have iterated_schwartz_lemma_alg_closed : log_cubed_bound (w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) =
        log_cubed_bound (w (u 0 + u 1)) - log_cubed_bound (w (u 1)) - log_cubed_bound (w (u 3)) + log_cubed_bound (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
      rw [map_mul, Valuation.map_div, map_mul, first_component_multiplicative (div_ne_zero hb (mul_ne_zero hx hy)) ho,
        div_value_group_construction_and_ordering hb (mul_ne_zero hx hy), first_component_multiplicative hx hy]; ring
    have height_2_decomposition := valuation_monotone_gamma_ordered_group_construction left_kernel_of_one_minus_eps hM hc
    have height_of_finite_family_nonneg : (w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb theta_nonvanishing)) (pow_ne_zero _ h_pow_pos_2))
        (pow_ne_zero _ h_sc_ne_zero)
    have valuation_lt_one_preserved_valuation_transcendence_basis_3 : log_cubed_bound (((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7) =
        7 * (7 * (log_cubed_bound (w (u 0 + u 1)) - log_cubed_bound (norm_sup w u)) + 2 * log_cubed_bound (pair_sup D w u) - 5 * log_cubed_bound (min_pair_ratio w u)) := by
      rw [valuation_pow_gamma_ordered_group_construction height_of_finite_family_nonneg, div_value_group_construction_and_ordering (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb theta_nonvanishing))
        (pow_ne_zero _ h_pow_pos_2)) (pow_ne_zero _ h_sc_ne_zero),
        first_component_multiplicative (pow_ne_zero _ (div_ne_zero hb theta_nonvanishing)) (pow_ne_zero _ h_pow_pos_2),
        valuation_pow_gamma_ordered_group_construction (div_ne_zero hb theta_nonvanishing), valuation_pow_gamma_ordered_group_construction h_pow_pos_2, valuation_pow_gamma_ordered_group_construction h_sc_ne_zero, div_value_group_construction_and_ordering hb theta_nonvanishing]
      push_cast; ring
    have hlt : (min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8 <
        ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 := by
      apply gamma_lt_via_norm (pow_ne_zero _ height_of_finite_family_nonneg)
      rw [h_lattice_le_t, valuation_lt_one_preserved_valuation_transcendence_basis_3, h_log_cubed_bound_5, rank_lower_semi_continuous]
      rw [rank_lower_semi_continuous] at h_log_cubed_bound_4
      rcases inverse_in_a_prime with h | h <;> linarith
    exact absurd height_eq_one_when_in_ring (not_lt.mpr hlt.le)
  refine ⟨gen_frame_properties, ?_⟩
  by_contra hc; replace hc := not_lt.mp hc
  have h3 := hu.ne 3
  have h1 := hu.ne 1
  have height_zero_one_bound := hu.off 0 1 (by decide)
  have h_derivative_extension : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    rw [show (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 by field_simp; linear_combination hs]
    rw [map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_w_mul_lt_t : D ((u 0 + u 1) / u 3) =
      D (u 1 / u 3) * (u 0 / u 1 + 1) + u 1 / u 3 * D (u 0 / u 1) := by
    rw [show (u 0 + u 1) / u 3 = u 1 / u 3 * (u 0 / u 1 + 1) by field_simp]
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul]; ring
  have h_pow_eq : (u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) = -(D (u 2 / u 3) / u 1) := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [h_derivative_extension]; field_simp
  have h_coord_identity_2 : (u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + D (u 0 / u 1) / u 3 := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [h_w_mul_lt_t]; field_simp
  have hM3 : w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) ≤
      w (D (u 0 / u 1) / u 3) := by
    have hle := Valuation.map_add w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      (D (u 0 / u 1) / u 3)
    rw [← h_coord_identity_2] at hle
    rcases max_choice (w ((u 0 + u 1) / (u 1 * u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
      (w (D (u 0 / u 1) / u 3)) with h | h
    · rw [h] at hle; exact absurd (lt_of_lt_of_le gen_frame_properties (hc.trans hle)) (lt_irrefl _)
    · rwa [h] at hle
  have hc3 := hc.trans hM3
  rw [h_pow_eq, Valuation.map_neg, Valuation.map_div] at hc
  rw [Valuation.map_div] at hc3
  have divisibility_claim : w (D (u 2 / u 3)) ≠ 0 := by
    intro h0; apply left_kernel_of_one_minus_eps; rw [h0, zero_div] at hc; exact le_zero_iff.mp hc
  have pair_neq_f1 : w (D (u 0 / u 1)) ≠ 0 := by
    intro h0; apply left_kernel_of_one_minus_eps; rw [h0, zero_div] at hc3; exact le_zero_iff.mp hc3
  have w_coord_val : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) = w (D (u 0 / u 1)) := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [Valuation.map_div, Valuation.map_div, e0, div_self hx, div_one]
  have f_witness : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = w (D (u 2 / u 3)) := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [Valuation.map_div, Valuation.map_div, e2, div_self hy, div_one]
  have h_quadratic_identity : w (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7) = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, w_coord_val, e0, pow_two]
  have h_power_ineq : w (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7) = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, f_witness, e2, pow_two]
  have p_inverse_properties : pp D w u 0 1 = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 / norm_sup w u ^ 2 := by
    unfold pp; rw [h_quadratic_identity]
  have h_pp_eq_e2 : pp D w u 2 3 = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 / norm_sup w u ^ 2 := by
    unfold pp; rw [h_power_ineq]
  have h_pp_ne_zero : pp D w u 0 1 ≠ 0 := by
    rw [p_inverse_properties]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ pair_neq_f1))
      (pow_ne_zero _ theta_nonvanishing)
  have h_pp_nonzero : pp D w u 2 3 ≠ 0 := by
    rw [h_pp_eq_e2]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ divisibility_claim))
      (pow_ne_zero _ theta_nonvanishing)
  have log_cubed_eq : log_cubed_bound (pp D w u 0 1) =
      2 * log_cubed_bound (w (u 1)) + 7 * log_cubed_bound (w (D (u 0 / u 1))) - 2 * log_cubed_bound (norm_sup w u) := by
    rw [p_inverse_properties, div_value_group_construction_and_ordering (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ pair_neq_f1))
      (pow_ne_zero _ theta_nonvanishing), first_component_multiplicative (pow_ne_zero _ hx) (pow_ne_zero _ pair_neq_f1), valuation_pow_gamma_ordered_group_construction hx,
      valuation_pow_gamma_ordered_group_construction pair_neq_f1, valuation_pow_gamma_ordered_group_construction theta_nonvanishing]; push_cast; ring
  have h_log_cubed_bound_3 : log_cubed_bound (pp D w u 2 3) =
      2 * log_cubed_bound (w (u 3)) + 7 * log_cubed_bound (w (D (u 2 / u 3))) - 2 * log_cubed_bound (norm_sup w u) := by
    rw [h_pp_eq_e2, div_value_group_construction_and_ordering (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ divisibility_claim))
      (pow_ne_zero _ theta_nonvanishing), first_component_multiplicative (pow_ne_zero _ hy) (pow_ne_zero _ divisibility_claim), valuation_pow_gamma_ordered_group_construction hy,
      valuation_pow_gamma_ordered_group_construction divisibility_claim, valuation_pow_gamma_ordered_group_construction theta_nonvanishing]; push_cast; ring
  have linear_comb_bound : pp D w u 0 1 ≤ cross_pair_norm D w u := le_max_left _ _
  have pp_le_admissible : pp D w u 2 3 ≤ cross_pair_norm D w u := le_max_right _ _
  have n_small_m_ne_zero : cross_pair_norm D w u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_pp_ne_zero) linear_comb_bound)
  have valuation_mono := valuation_monotone_gamma_ordered_group_construction h_pp_ne_zero n_small_m_ne_zero linear_comb_bound
  have val_monotone := valuation_monotone_gamma_ordered_group_construction h_pp_nonzero n_small_m_ne_zero pp_le_admissible
  have lc := valuation_monotone_gamma_ordered_group_construction left_kernel_of_one_minus_eps (div_ne_zero divisibility_claim hx) hc
  have valuation_monotone := valuation_monotone_gamma_ordered_group_construction left_kernel_of_one_minus_eps (div_ne_zero pair_neq_f1 hy) hc3
  rw [div_value_group_construction_and_ordering divisibility_claim hx] at lc
  rw [div_value_group_construction_and_ordering pair_neq_f1 hy] at valuation_monotone
  have r_nonneg : pair_sup D w u * cross_pair_norm D w u ≠ 0 := mul_ne_zero h_pow_pos_2 n_small_m_ne_zero
  have lR : log_cubed_bound ((pair_sup D w u * cross_pair_norm D w u) ^ 7) = 7 * (log_cubed_bound (pair_sup D w u) + log_cubed_bound (cross_pair_norm D w u)) := by
    rw [valuation_pow_gamma_ordered_group_construction r_nonneg, first_component_multiplicative h_pow_pos_2 n_small_m_ne_zero]; push_cast; ring
  have val_sup_zero : valuation_int_part (norm_sup w u) = 0 := zero_val_finset_sup _ _ (fun i _ => specialized_chart_implication _)
  have val_int_zero_3 : ∀ i j, valuation_int_part (pp D w u i j) = 0 := fun i j =>
    zero_val_div (specialized_chart_implication _) (zero_val_pow val_sup_zero 2)
  have valuation_zero_2 : valuation_int_part (pair_sup D w u) = 0 := zero_val_finset_sup _ _ (fun c _ => val_int_zero_3 c.1 c.2)
  have h_val_int_zero : valuation_int_part (cross_pair_norm D w u) = 0 := zero_val_max (val_int_zero_3 0 1) (val_int_zero_3 2 3)
  have h_val_int_part_zero : valuation_int_part (min_pair_ratio w u) = 0 := zero_val_div (zero_val_min
    (zero_val_max (specialized_chart_implication _) (specialized_chart_implication _)) (zero_val_max (specialized_chart_implication _) (specialized_chart_implication _))) val_sup_zero
  have h_val_int_zero_3 : valuation_int_part (case_bound D w δ u) = 0 := by
    rw [h_case_bound_2]; exact zero_val_mul (specialized_chart_implication _) (zero_val_pow val_sup_zero 3)
  have hlt := strict_mono_same_val (pow_ne_zero _ r_nonneg) hT
    (by rw [zero_val_pow (zero_val_mul valuation_zero_2 h_val_int_zero),
      zero_val_mul (zero_val_pow (zero_val_mul h_val_int_part_zero valuation_zero_2) 6)
        (zero_val_pow h_val_int_zero_3 8)]) hR
  rw [lR, h_lattice_le_t] at hlt
  rw [rank_lower_semi_continuous] at h_log_cubed_bound_4
  have tensor_eval_eq_one : log_cubed_bound (w (u 1)) + log_cubed_bound (w (u 3)) - 2 * log_cubed_bound (norm_sup w u) ≤ 0 := by linarith
  have hjn : log_cubed_bound (case_bound D w δ u) ≤ log_cubed_bound (cross_pair_norm D w u) := by
    rw [h_log_cubed_bound_5]; rcases inverse_in_a_prime with h | h <;> linarith
  rw [rank_lower_semi_continuous] at hlt
  nlinarith

theorem existence_of_solution_with_valuation_bounds (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hnn : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (hN : witt_congruence_pair D S.base_valuation u) :
    ∃ X : F, S.base_valuation X = total_rank_sum D S.base_valuation S.δ0 u ∧ ∀ d, S.w d X ≤ total_rank_sum D (S.w d) (S.δ d) u := by
  have h_pair_right : S.base_valuation 2 < 1 := (second_derivative_bound S).1
  obtain ⟨h_matrix_eq, hjs, hR, height_eq_one_when_in_ring⟩ :=
    (hL.2.2.2.2.2 K F D u hu S.base_valuation S.δ0 q0 h_pair_right S.alpha_idempotent_on_projection hF0 ideal_restriction_norm_bound hnn).2.2 hN
  have r_nonneg : total_rank_sum D S.base_valuation S.δ0 u ≠ 0 := (hL.2.1 K F D u hu S.base_valuation S.δ0 q0 h_pair_right S.alpha_idempotent_on_projection hF0).1
  rw [h_matrix_eq] at r_nonneg hR height_eq_one_when_in_ring
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := valuation_strict_inequalities u hu S.base_valuation S.δ0 S.valuation_int_zero hN r_nonneg hjs hR height_eq_one_when_in_ring
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.base_valuation u c.1 c.2)
  have hep : pair_sup D S.base_valuation u = pp D S.base_valuation u c.1 c.2 := hc
  have theta_nonvanishing : ∀ w : Valuation F Γ, norm_sup w u ≠ 0 := fun w h0 =>
    (Valuation.ne_zero_iff w).mpr (hu.ne 0)
      (le_zero_iff.mp (h0 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  refine ⟨(u 1 * u 3 * (u c.1 * u c.2 * derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2) ^ 7)) ^ 6 *
    ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7) ^ 8, ?_, fun d => ?_⟩
  · rw [h_matrix_eq]
    obtain ⟨-, -, -, -, -, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := valuation_relations_under_special_conditions u hu S.base_valuation hN
    have h_case_bound_2 : case_bound D S.base_valuation S.δ0 u =
        S.base_valuation ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7) * norm_sup S.base_valuation u ^ 3 := by
      simp only [bounded_height_framework.valuation_dichotomy_main.case_bound, hN, ↓reduceIte]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hep, h_case_bound_2]
    unfold pp
    rw [valuation_algebraic_identity (theta_nonvanishing _)]
    simp only [map_mul, map_pow]
  · obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : (2 : F) ≠ 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    have h_applied_lemma_3 := valuation_difference_bound_value_group_construction_and_ordering u hu S.base_valuation S.δ0 (S.δ d) φ h2
      (fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this)
    have h_finite_family : S.base_valuation (sum_ratio_term D (S.δ d) u - sum_ratio_term D S.δ0 u) < S.base_valuation (sum_ratio_term D S.δ0 u) :=
      lt_of_le_of_lt h_applied_lemma_3 (max_lt hs1 pfaffian_as_determinant_of_submatrix)
    have j_squared_eq_neg_one : S.base_valuation (sum_ratio_term D S.δ0 u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_finite_family)
    have sum_ratio_nonzero : S.w d (sum_ratio_term D S.δ0 u) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((Valuation.ne_zero_iff _).mp j_squared_eq_neg_one)
    have h_delta_bound_3 : S.w d (sum_ratio_term D (S.δ d) u - sum_ratio_term D S.δ0 u) < S.w d (sum_ratio_term D S.δ0 u) := by
      rcases eq_or_ne (sum_ratio_term D (S.δ d) u - sum_ratio_term D S.δ0 u) 0 with h | h
      · rw [h, map_zero]; exact zero_lt_iff.mpr sum_ratio_nonzero
      apply gamma_lt_via_norm sum_ratio_nonzero
      rw [S.size, S.size]
      exact strict_mono_same_val ((Valuation.ne_zero_iff _).mpr h) j_squared_eq_neg_one
        (by rw [S.valuation_int_zero, S.valuation_int_zero]) h_finite_family
    have det_bounds_eq : S.w d (sum_ratio_term D (S.δ d) u) = S.w d (sum_ratio_term D S.δ0 u) := by
      have : sum_ratio_term D (S.δ d) u = sum_ratio_term D S.δ0 u + (sum_ratio_term D (S.δ d) u - sum_ratio_term D S.δ0 u) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h_delta_bound_3]
    obtain ⟨h_has_fderiv_2, -, h_det_nonzero⟩ := inductive_step_valuation_bounds hL u hu S q0 q hB hF0 hF hnn d
    have h_case_bound_2 : case_bound D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * sum_ratio_term D (S.δ d) u ^ 7) * norm_sup (S.w d) u ^ 3 := by
      simp only [bounded_height_framework.valuation_dichotomy_main.case_bound, h_det_nonzero hN, ↓reduceIte]
    rw [h_has_fderiv_2]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [h_case_bound_2]
    calc S.w d ((u 1 * u 3 * (u c.1 * u c.2 * derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2) ^ 7)) ^ 6 *
          ((∏ i, u i) * sum_ratio_term D S.δ0 u ^ 7) ^ 8)
        = (S.w d (u 1) * S.w d (u 3) / norm_sup (S.w d) u ^ 2 * pp D (S.w d) u c.1 c.2) ^ 6 *
          (S.w d ((∏ i, u i) * sum_ratio_term D (S.δ d) u ^ 7) * norm_sup (S.w d) u ^ 3) ^ 8 := by
          unfold pp
          rw [valuation_algebraic_identity (theta_nonvanishing _)]
          simp only [map_mul, map_pow, det_bounds_eq]
      _ ≤ (min_pair_ratio (S.w d) u * pair_sup D (S.w d) u) ^ 6 *
          (S.w d ((∏ i, u i) * sum_ratio_term D (S.δ d) u ^ 7) * norm_sup (S.w d) u ^ 3) ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (valuation_product_inequality_value_group_construction_and_ordering u (S.w d))
            (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
              (Finset.mem_univ c))) 6) le_rfl

theorem valuation_of_algebra_map_value_group_construction_and_ordering {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with h | h
  · rw [h, map_zero, map_zero]
  obtain ⟨x, k, hx⟩ := gamma_surj_mk _ ((Valuation.ne_zero_iff (S.w d)).mpr h)
  obtain ⟨y, j, hy⟩ := gamma_surj_mk _ ((Valuation.ne_zero_iff S.base_valuation).mpr h)
  have h1 := S.const d c
  have h2 := S.valuation_int_zero (algebraMap K F c)
  have h3 := S.size d (algebraMap K F c)
  rw [hx, int_part_mk] at h1
  rw [hy, int_part_mk] at h2
  rw [hx, hy, real_part_mk, real_part_mk] at h3
  rw [hx, hy, h3]
  congr 1
  omega

theorem valuation_relations_for_zero_sum {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (hs : ∑ i, u i = 0) (h0 : v (u 0) < norm_sup v u) (h1 : v (u 1) < norm_sup v u) :
    v (u 3) = norm_sup v u ∧ v (u 2) = norm_sup v u ∧ v (u 0 + u 1) < norm_sup v u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at hs; linear_combination hs
  have hm : v (u 0 + u 1) < norm_sup v u := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h0 h1)
  have hm' : v (u 2 + u 3) < norm_sup v u := by rw [h23, Valuation.map_neg]; exact hm
  have hle : ∀ i, v (u i) ≤ norm_sup v u := fun i =>
    Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
  have h3 : v (u 3) = norm_sup v u := by
    by_contra h3
    have h_g3_fixed : v (u 3) < norm_sup v u := lt_of_le_of_ne (hle 3) h3
    have h2' : v (u 2) < norm_sup v u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hm' h_g3_fixed)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (u i))
    have hlt : v (u k) < norm_sup v u := by
      fin_cases k
      exacts [h0, h1, h2', h_g3_fixed]
    exact hlt.ne hk.symm
  refine ⟨h3, ?_, hm⟩
  have e : u 2 = -u 3 + (u 2 + u 3) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h3]; exact hm'),
    Valuation.map_neg, h3]

theorem valuation_expression_simplification {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (h3 : v (u 3) = norm_sup v u) (height_zero_one_bound : max (v (u 0)) (v (u 1)) < norm_sup v u) :
    min_pair_ratio v u = max (v (u 0)) (v (u 1)) / norm_sup v u := by
  unfold min_pair_ratio
  rw [min_eq_left (height_zero_one_bound.le.trans ((le_of_eq h3.symm).trans (le_max_right _ _)))]

theorem valuation_power_relations {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (i j : Fin 4)
    (h3 : v (u 3) = norm_sup v u) (height_zero_one_bound : max (v (u 0)) (v (u 1)) < norm_sup v u)
    (hs : v (u 0 + u 1) = max (v (u 0)) (v (u 1))) :
    v (((u 0 + u 1) * (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7)) ^ 14 / u 3 ^ 42) =
      (min_pair_ratio v u * pp D v u i j) ^ 14 ∧
    ((v (u 0 + u 1) / norm_sup v u) ^ 7 * pair_sup D v u ^ 2 / min_pair_ratio v u ^ 5) ^ 7 =
      (min_pair_ratio v u * pair_sup D v u) ^ 14 := by
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio v u = v (u 0 + u 1) / norm_sup v u := by rw [valuation_expression_simplification v u h3 height_zero_one_bound, hs]
  have hN : norm_sup v u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have ha : v (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  have hx : v (u 0 + u 1) / norm_sup v u ≠ 0 := div_ne_zero ha hN
  constructor
  · rw [map_div₀, map_pow, map_pow, map_mul, h3, eval2_homogeneous_scaling_compatible_embedding_lifting]
    unfold pp
    rw [div_mul_div_comm, div_pow]
    have h42 : (norm_sup v u * norm_sup v u ^ 2) ^ 14 = norm_sup v u ^ 42 := by
      rw [← pow_succ', ← pow_mul]
    rw [h42]
  · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    have h7 : (v (u 0 + u 1) / norm_sup v u) ^ 7 =
        (v (u 0 + u 1) / norm_sup v u) ^ 2 * (v (u 0 + u 1) / norm_sup v u) ^ 5 := pow_add _ 2 5
    rw [h7, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx), ← mul_pow, ← pow_mul]

theorem valuation_max_equality {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (u : Fin 4 → F)
    (hu1 : u 1 ≠ 0) (c : K) (hc : S.base_valuation (u 0 / u 1 - algebraMap K F c) < 1)
    (height_zero_one_bound : S.base_valuation (u 0) = S.base_valuation (u 1)) (independent_on_Z : S.base_valuation (u 1) ≤ S.base_valuation (u 0 + u 1)) :
    S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = algebraMap K F c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = u 0 - a * u 1 := ⟨_, rfl⟩
  have imaginary_part_inequality : a + 1 = algebraMap K F (c + 1) := by rw [ha, map_add, map_one]
  have hp0 : 0 < S.base_valuation (u 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu1)
  have he0 : S.base_valuation e < S.base_valuation (u 1) := by
    have h : e = (u 0 / u 1 - a) * u 1 := by rw [he, sub_mul, div_mul_cancel₀ _ hu1]
    rw [h, map_mul, ha]; exact mul_lt_of_lt_one_left hp0 hc
  have hed : S.w d e < S.w d (u 1) := valuation_strict_order_preserving S d _ _ he0
  have ha0 : S.base_valuation a = 1 := by
    have h1 : a * u 1 = u 0 - e := by rw [he]; ring
    have h2 : S.base_valuation (a * u 1) = S.base_valuation (u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_eq height_zero_one_bound.symm), height_zero_one_bound]
    rw [map_mul] at h2
    exact mul_right_cancel₀ hp0.ne' (h2.trans (one_mul _).symm)
  have corollary_Q : 1 ≤ S.base_valuation (a + 1) := by
    have h1 : (a + 1) * u 1 = (u 0 + u 1) - e := by rw [he]; ring
    have h2 : S.base_valuation ((a + 1) * u 1) = S.base_valuation (u 0 + u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_le independent_on_Z)]
    rw [map_mul] at h2
    rw [← mul_le_mul_iff_left₀ hp0, one_mul, h2]; exact independent_on_Z
  have block_sign_matrix : S.w d a = 1 := by rw [ha, valuation_of_algebra_map_value_group_construction_and_ordering S d c, ← ha, ha0]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : 1 ≤ S.w d (a + 1) := by rw [imaginary_part_inequality, valuation_of_algebra_map_value_group_construction_and_ordering S d, ← imaginary_part_inequality]; exact corollary_Q
  have pair_neq_f1 : S.w d (u 0) = S.w d (u 1) := by
    have h1 : u 0 = a * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, block_sign_matrix, one_mul]; exact hed),
      map_mul, block_sign_matrix, one_mul]
  have hsum : S.w d (u 0 + u 1) = S.w d ((a + 1) * u 1) := by
    have h1 : u 0 + u 1 = (a + 1) * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by
      rw [map_mul]; exact hed.trans_le ((one_mul _).symm.le.trans (mul_le_mul_left homogeneous_poly_eval_bound_galois_valuation_analytic_structure _)))]
  apply le_antisymm (Valuation.map_add _ _ _)
  rw [pair_neq_f1, max_self, hsum, map_mul]
  exact (one_mul _).symm.le.trans (mul_le_mul_left homogeneous_poly_eval_bound_galois_valuation_analytic_structure _)

theorem existence_of_solution_with_valuation_bounds_alternate (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hnn : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (hN : ¬ witt_congruence_pair D S.base_valuation u)
    (h12 : max (S.base_valuation (u 0)) (S.base_valuation (u 1)) < norm_sup S.base_valuation u)
    (hnb : ¬ (S.base_valuation (u 0) = S.base_valuation (u 1) ∧ S.base_valuation (u 0) < norm_sup S.base_valuation u ∧
      ∀ c : K, ¬ S.base_valuation (u 0 / u 1 - algebraMap K F c) < 1)) :
    ∃ X : F, S.base_valuation X = total_rank_sum D S.base_valuation S.δ0 u ∧ ∀ d, S.w d X ≤ total_rank_sum D (S.w d) (S.δ d) u := by
  have h_bound_24 : S.base_valuation (u 0) < norm_sup S.base_valuation u := lt_of_le_of_lt (le_max_left _ _) h12
  have h_a_plus_two_ge_one : S.base_valuation (u 1) < norm_sup S.base_valuation u := lt_of_le_of_lt (le_max_right _ _) h12
  obtain ⟨h3, -, hm0⟩ := valuation_relations_for_zero_sum S.base_valuation u hu.eq h_bound_24 h_a_plus_two_ge_one
  have sum_ne_zero : S.base_valuation (u 0) < S.base_valuation (u 3) := h_bound_24.trans_eq h3.symm
  have h13 : S.base_valuation (u 1) < S.base_valuation (u 3) := h_a_plus_two_ge_one.trans_eq h3.symm
  have independent_on_Z : S.base_valuation (u 1) ≤ S.base_valuation (u 0 + u 1) :=
    not_lt.mp fun h => hN ⟨hnn, h, hm0.trans_eq h3.symm⟩
  have hs0 : S.base_valuation (u 0 + u 1) = max (S.base_valuation (u 0)) (S.base_valuation (u 1)) := by
    rcases lt_or_ge (S.base_valuation (u 1)) (S.base_valuation (u 0)) with h | h
    · rw [Valuation.map_add_eq_of_lt_left _ h, max_eq_left h.le]
    · rw [max_eq_right h]
      exact le_antisymm ((Valuation.map_add _ _ _).trans (max_eq_right h).le) independent_on_Z
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
  have hep : pair_sup D S.base_valuation u = pp D S.base_valuation u c.1 c.2 := hc
  have hT := (hL.2.2.2.2.2 K F D u hu S.base_valuation S.δ0 q0 (second_derivative_bound S).1 S.alpha_idempotent_on_projection hF0 ideal_restriction_norm_bound hnn).2.1 hN
  obtain ⟨cons_le_sum_pairs, -⟩ := valuation_power_relations D S.base_valuation u hu c.1 c.2 h3 h12 hs0
  refine ⟨((u 0 + u 1) * (u c.1 * u c.2 * derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2) ^ 7)) ^ 14 / u 3 ^ 42,
    ?_, fun d => ?_⟩
  · rw [cons_le_sum_pairs, hT.2, hep]
  have h_trdeg_mono : S.w d (u 3) ≤ norm_sup (S.w d) u :=
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have moller_character_formula := valuation_strict_order_preserving S d _ _ sum_ne_zero
  have moller_column_decomposition := valuation_strict_order_preserving S d _ _ h13
  obtain ⟨term_fmmkwo, -, -⟩ :=
    valuation_relations_for_zero_sum (S.w d) u hu.eq (moller_character_formula.trans_le h_trdeg_mono) (moller_column_decomposition.trans_le h_trdeg_mono)
  have max_weight_lt_norm : max (S.w d (u 0)) (S.w d (u 1)) < norm_sup (S.w d) u := (max_lt moller_character_formula moller_column_decomposition).trans_eq term_fmmkwo
  have theorem_aux : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.base_valuation (u 0)) (S.base_valuation (u 1)) with h | h | h
    · have h' := valuation_strict_order_preserving S d _ _ h
      rw [Valuation.map_add_eq_of_lt_right _ h', max_eq_right h'.le]
    · obtain ⟨c0, hc0⟩ : ∃ c : K, S.base_valuation (u 0 / u 1 - algebraMap K F c) < 1 := by
        by_contra kernel_nonzero_3
        push Not at kernel_nonzero_3
        exact hnb ⟨h, h_bound_24, fun c => not_lt.mpr (kernel_nonzero_3 c)⟩
      exact valuation_max_equality S d u (hu.ne 1) c0 hc0 h independent_on_Z
    · have h' := valuation_strict_order_preserving S d _ _ h
      rw [Valuation.map_add_eq_of_lt_left _ h', max_eq_left h'.le]
  obtain ⟨h_val_lt_one_12, height_eq_one_when_in_ring⟩ := valuation_power_relations D (S.w d) u hu c.1 c.2 term_fmmkwo max_weight_lt_norm theorem_aux
  obtain ⟨h_has_fderiv_2, -, -⟩ := inductive_step_valuation_bounds hL u hu S q0 q hB hF0 hF hnn d
  have hpp : pp D (S.w d) u c.1 c.2 ≤ pair_sup D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  rw [h_val_lt_one_12, h_has_fderiv_2]
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  refine le_max_of_le_left (le_max_of_le_right (le_of_le_of_eq ?_ height_eq_one_when_in_ring.symm))
  exact pow_le_pow_left' (mul_le_mul_right hpp _) 14

theorem sup_invariance_under_permutation {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Perm ι) :
    Finset.univ.sup (f ∘ σ) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := f ∘ σ) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem valuation_invariance_under_permutation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u :=
  sup_invariance_under_permutation (fun i => w (u i)) σ

theorem derivation_expression_permutation_covariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [valuation_invariance_under_permutation]; rfl

theorem derivation_expression_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u := by
  unfold pair_sup
  simp only [derivation_expression_permutation_covariance]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem invariant_under_swap_02_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) :
    cross_pair_norm D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = cross_pair_norm D w u := by
  unfold cross_pair_norm
  rw [derivation_expression_permutation_covariance, derivation_expression_permutation_covariance]
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have main_theorem_chain_2_main_implication_chains : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  rw [s0, s1, s2, main_theorem_chain_2_main_implication_chains]
  exact max_comm _ _

theorem iff_invariant_under_swap_02_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) :
    witt_congruence_pair D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ witt_congruence_pair D w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    linear_combination h
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have main_theorem_chain_2_main_implication_chains : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  unfold witt_congruence_pair
  rw [invariant_under_swap_02_13, derivation_expression_permutation_invariance]
  simp only [Function.comp_apply, s0, s1, main_theorem_chain_2_main_implication_chains]
  rw [hs, Valuation.map_neg]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩

theorem swap_02_13_preserves_all_quantities (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0) :
    (main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u → main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)))) ∧
    ∀ w : Valuation F Γ, norm_sup w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = norm_sup w u ∧
      cross_pair_norm D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = cross_pair_norm D w u ∧ pair_sup D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = pair_sup D w u ∧
      (witt_congruence_pair D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ witt_congruence_pair D w u) := by
  refine ⟨fun ideal_restriction_norm_bound => ?_, fun w => ⟨valuation_invariance_under_permutation w u _, invariant_under_swap_02_13 D w u,
    derivation_expression_permutation_invariance D w u _, iff_invariant_under_swap_02_13 u hu w⟩⟩
  have hR : total_rank_sum D S.base_valuation S.δ0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = total_rank_sum D S.base_valuation S.δ0 u :=
    (hL.2.1 K F D u hu S.base_valuation S.δ0 q0 (second_derivative_bound S).1 S.alpha_idempotent_on_projection hF0).2.1 _
  unfold main_arithmetic_geometry_results at ideal_restriction_norm_bound ⊢
  intro τ E hE
  have hc : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∘ ⇑τ = u ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) * τ) := by
    rw [Equiv.Perm.coe_mul]; rfl
  rw [hc] at hE ⊢
  rw [hR]
  exact ideal_restriction_norm_bound _ E hE

theorem quotient_rule_value_group_construction_and_ordering {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hh] at e
  simp only [smul_eq_mul] at e
  unfold derivative_ratio_valuation_dichotomy_main
  rw [e]
  field_simp
  ring

theorem main_valuation_bound_under_swap (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hnn : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u)
    (height_zero_one_bound : S.base_valuation (u 0) = S.base_valuation (u 1)) (h_bound_24 : S.base_valuation (u 0) < norm_sup S.base_valuation u)
    (hres : ∀ c : K, ¬ S.base_valuation (u 0 / u 1 - algebraMap K F c) < 1) :
    ¬ witt_congruence_pair D S.base_valuation u ∧ S.base_valuation (u 3) = norm_sup S.base_valuation u ∧ S.base_valuation (u 2) = norm_sup S.base_valuation u ∧
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ∧ pair_sup D S.base_valuation u = pp D S.base_valuation u 1 3 ∧
      S.base_valuation ((derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) = total_rank_sum D S.base_valuation S.δ0 u := by
  have kernel_nonzero_3 := hu.ne
  have h2 : S.base_valuation 2 < 1 := (second_derivative_bound S).1
  obtain ⟨analytic_approx, iterated_tower_bounds_2, -⟩ := hL.2.2.2.2.2 K F D u hu S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection hF0 ideal_restriction_norm_bound hnn
  have h_sum_bound_9 : S.base_valuation (u 0 + u 1) = S.base_valuation (u 1) := by
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have e : u 0 / u 1 + 1 = (u 0 + u 1) / u 1 := by field_simp [kernel_nonzero_3 1]
    rw [e, map_div₀] at hc
    refine le_antisymm ((S.base_valuation.map_add _ _).trans (by rw [height_zero_one_bound, max_self])) (not_lt.mp fun h => hc ?_)
    have h1 : S.base_valuation (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 1)
    calc S.base_valuation (u 0 + u 1) / S.base_valuation (u 1) < S.base_valuation (u 1) / S.base_valuation (u 1) :=
          div_lt_div_of_pos_right h (zero_lt_iff.mpr h1)
      _ = 1 := div_self h1
  have hN : ¬ witt_congruence_pair D S.base_valuation u := fun h => (lt_irrefl _ (h_sum_bound_9 ▸ h.2.1))
  obtain ⟨tensor_eval_eq_one, h_matrix_eq⟩ := iterated_tower_bounds_2 hN
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.base_valuation (u i))
  have h_a_plus_two_ge_one : S.base_valuation (u 1) < norm_sup S.base_valuation u := height_zero_one_bound ▸ h_bound_24
  have h23 : S.base_valuation (u 2 + u 3) < norm_sup S.base_valuation u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
    rw [e, Valuation.map_neg, h_sum_bound_9]; exact h_a_plus_two_ge_one
  have h_norm_convergence : (Finset.univ.sup fun i => S.base_valuation (u i)) = norm_sup S.base_valuation u := rfl
  rw [h_norm_convergence] at kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have u_sq_le_u_cube : S.base_valuation (u 2) = norm_sup S.base_valuation u ∧ S.base_valuation (u 3) = norm_sup S.base_valuation u := by
    fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    · exact absurd kernel_preservation_bounded_height_polynomials_and_eigenform_exi (ne_of_gt h_bound_24)
    · exact absurd kernel_preservation_bounded_height_polynomials_and_eigenform_exi (ne_of_gt h_a_plus_two_ge_one)
    · refine ⟨kernel_preservation_bounded_height_polynomials_and_eigenform_exi.symm, ?_⟩
      have e : u 3 = -u 2 + (u 2 + u 3) := by ring
      rw [e, S.base_valuation.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]; exact h23),
        Valuation.map_neg, ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
    · refine ⟨?_, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.symm⟩
      have e : u 2 = -u 3 + (u 2 + u 3) := by ring
      rw [e, S.base_valuation.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]; exact h23),
        Valuation.map_neg, ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  obtain ⟨hu2, hu3⟩ := u_sq_le_u_cube
  have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := by rw [← hu3]; exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 3)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation u = S.base_valuation (u 1) / norm_sup S.base_valuation u := by
    unfold min_pair_ratio; rw [height_zero_one_bound, max_self, hu2, hu3, max_self, min_eq_left h_a_plus_two_ge_one.le]
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j) := fun i j =>
    quotient_rule_value_group_construction_and_ordering D (kernel_nonzero_3 i) (kernel_nonzero_3 j)
  have hpp : ∀ i j, pp D S.base_valuation u i j =
      S.base_valuation (u i) * S.base_valuation (u j) * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7 / norm_sup S.base_valuation u ^ 2 := by
    intro i j; unfold pp; rw [hom, map_mul, map_mul, map_pow]
  set x := S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) with hx
  set y := S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3)) with hy
  set m := S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) with hm
  set Q := max m (max x y) with hQ
  have pade_approx_main : ∀ i, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) ≤ Q := by
    intro i
    fin_cases i
    · have e : derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 3) = (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) + (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) := by
        ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact S.base_valuation.map_add_le ((le_max_left x y).trans (le_max_right _ _)) (le_max_left _ _)
    · exact le_max_left _ _
    · exact (le_max_right x y).trans (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact zero_le
  have h_kdelta : ∀ i j, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ≤ Q := by
    intro i j
    have e : derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j) =
        (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) - (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u 3)) := by ring
    rw [e]; exact S.base_valuation.map_sub_le (pade_approx_main i) (pade_approx_main j)
  have h_shift_degree_eq : ∀ i j, S.base_valuation (u i) * S.base_valuation (u j) = S.base_valuation (u 1) * norm_sup S.base_valuation u →
      pp D S.base_valuation u i j = min_pair_ratio S.base_valuation u * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7 := by
    intro i j h
    rw [hpp, h, eval2_homogeneous_scaling_compatible_embedding_lifting, mul_div_right_comm, sq, mul_div_mul_right _ _ valuation_bound_submodule_2]
  have hdiag : ∀ i, pp D S.base_valuation u i i = 0 := by
    intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_div]
  have hswap : ∀ i j, pp D S.base_valuation u i j = pp D S.base_valuation u j i := by
    intro i j; rw [hpp, hpp, S.base_valuation.map_sub_swap, mul_comm (S.base_valuation (u i))]
  have hb01 : pp D S.base_valuation u 0 1 ≤ max (cross_pair_norm D S.base_valuation u) (min_pair_ratio S.base_valuation u * Q ^ 7) :=
    le_max_of_le_left (le_max_left _ _)
  have diff_lt_norm_pow : pp D S.base_valuation u 2 3 ≤ max (cross_pair_norm D S.base_valuation u) (min_pair_ratio S.base_valuation u * Q ^ 7) :=
    le_max_of_le_left (le_max_right _ _)
  have hbc : ∀ i j, S.base_valuation (u i) * S.base_valuation (u j) = S.base_valuation (u 1) * norm_sup S.base_valuation u →
      pp D S.base_valuation u i j ≤ max (cross_pair_norm D S.base_valuation u) (min_pair_ratio S.base_valuation u * Q ^ 7) := by
    intro i j h
    rw [h_shift_degree_eq i j h]
    exact le_max_of_le_right (mul_le_mul_right (pow_le_pow_left₀ zero_le (h_kdelta i j) 7) _)
  have hbound : ∀ i j, pp D S.base_valuation u i j ≤ max (cross_pair_norm D S.base_valuation u) (min_pair_ratio S.base_valuation u * Q ^ 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (rw [hdiag]; exact zero_le)
      | exact hb01
      | exact diff_lt_norm_pow
      | (rw [hswap]; exact hb01)
      | (rw [hswap]; exact diff_lt_norm_pow)
      | exact hbc _ _ (by simp only [height_zero_one_bound, hu2, hu3, mul_comm])
  have h_perm_invariant : pair_sup D S.base_valuation u ≤ min_pair_ratio S.base_valuation u * Q ^ 7 := by
    have h' : pair_sup D S.base_valuation u ≤ max (cross_pair_norm D S.base_valuation u) (min_pair_ratio S.base_valuation u * Q ^ 7) :=
      Finset.sup_le (s := Finset.univ) (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
        (fun c _ => hbound c.1 c.2)
    rcases le_max_iff.mp h' with h'' | h''
    · exact absurd h'' (not_le.mpr hnn)
    · exact h''
  have h_phi_bound : min_pair_ratio S.base_valuation u ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one' tensor_eval_eq_one.le tensor_eval_eq_one.le
  have key_lemma_result : x ^ 7 < pair_sup D S.base_valuation u := by
    by_contra h; rw [not_lt] at h
    have pp_kronecker_eq_pow : pp D S.base_valuation u 0 1 = min_pair_ratio S.base_valuation u ^ 2 * x ^ 7 := by
      rw [hx, hpp, height_zero_one_bound, eval2_homogeneous_scaling_compatible_embedding_lifting, div_pow, ← sq, mul_div_right_comm]
    have : min_pair_ratio S.base_valuation u ^ 2 * pair_sup D S.base_valuation u ≤ cross_pair_norm D S.base_valuation u :=
      (mul_le_mul_right h _).trans (pp_kronecker_eq_pow ▸ le_max_left _ _)
    exact absurd analytic_approx (not_lt.mpr this)
  have h_one_le_pow_5 : y ^ 7 < pair_sup D S.base_valuation u := by
    have h_pp_eq_pow_2 : pp D S.base_valuation u 2 3 = y ^ 7 := by
      rw [hy, hpp, hu2, hu3, ← sq, mul_div_right_comm, div_self (pow_ne_zero 2 valuation_bound_submodule_2), one_mul]
    calc y ^ 7 = pp D S.base_valuation u 2 3 := h_pp_eq_pow_2.symm
      _ ≤ cross_pair_norm D S.base_valuation u := le_max_right _ _
      _ < min_pair_ratio S.base_valuation u ^ 2 * pair_sup D S.base_valuation u := analytic_approx
      _ ≤ pair_sup D S.base_valuation u := mul_le_of_le_one_left' h_phi_bound
  have h_coeff_le : min_pair_ratio S.base_valuation u * Q ^ 7 ≤ Q ^ 7 := mul_le_of_le_one_left' tensor_eval_eq_one.le
  have max_lt_m : max x y < m := by
    by_contra h; rw [not_lt] at h
    have hQ' : Q ≤ max x y := max_le h le_rfl
    rcases le_max_iff.mp hQ' with h' | h'
    · exact absurd (h_perm_invariant.trans (h_coeff_le.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr key_lemma_result)
    · exact absurd (h_perm_invariant.trans (h_coeff_le.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr h_one_le_pow_5)
  have h_witness_exists : Q = m := max_eq_left max_lt_m.le
  have h_pp_rewrite : pp D S.base_valuation u 1 3 = min_pair_ratio S.base_valuation u * m ^ 7 := h_shift_degree_eq 1 3 (by rw [hu3])
  have hep : pair_sup D S.base_valuation u = pp D S.base_valuation u 1 3 := by
    refine le_antisymm ?_ ?_
    · rw [h_pp_rewrite, ← h_witness_exists]; exact h_perm_invariant
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
        (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  refine ⟨hN, hu3, hu2, ?_, hep, ?_⟩
  · rw [hom, hom, ← hx, ← hm]; exact (le_max_left x y).trans_lt max_lt_m
  · rw [h_matrix_eq, hep, h_pp_rewrite, map_pow, map_mul, map_pow, map_pow, map_div₀, h_sum_bound_9, hu3, ← eval2_homogeneous_scaling_compatible_embedding_lifting, hom,
      ← hm]
    congr 1
    rw [sq]
    ac_rfl

theorem gamma_mul_div_simplify (A m o : Γ) (hA : A ≠ 0) :
    m * A * o ^ 7 / A ^ 2 = m / A * o ^ 7 := by
  rw [div_eq_iff (pow_ne_zero 2 hA), eq_comm]
  have h : m / A * o ^ 7 * A ^ 2 = m * A * o ^ 7 * (A⁻¹ * A) := by
    rw [div_eq_mul_inv, pow_two]; ac_rfl
  rw [h, inv_mul_cancel₀ hA, mul_one]

theorem gamma_power_identity_value_group_construction_and_ordering (o r : Γ) : (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 = (r * o ^ 7) ^ 2 * r ^ 7 := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem gamma_power_inequality (o r e c : Γ) (hc : c ≠ 0) (he : r * o ^ 7 ≤ e) (h_basis_ext : c ≤ r) :
    (o ^ 7 * r ^ 2) ^ 14 ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := by
  have h : (o ^ 7 * r ^ 2) ^ 2 ≤ r ^ 7 * e ^ 2 / c ^ 5 := by
    rw [le_div_iff₀ (pow_pos (zero_lt_iff.mpr hc) 5)]
    calc (o ^ 7 * r ^ 2) ^ 2 * c ^ 5 ≤ (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 :=
          mul_le_mul_right (pow_le_pow_left' h_basis_ext 5) _
      _ = (r * o ^ 7) ^ 2 * r ^ 7 := gamma_power_identity_value_group_construction_and_ordering o r
      _ ≤ e ^ 2 * r ^ 7 := mul_le_mul_left (pow_le_pow_left' he 2) _
      _ = r ^ 7 * e ^ 2 := mul_comm _ _
  calc (o ^ 7 * r ^ 2) ^ 14 = ((o ^ 7 * r ^ 2) ^ 2) ^ 7 := by rw [← pow_mul]
    _ ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := pow_le_pow_left' h 7

theorem quotient_additivity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a / c) = derivative_ratio_valuation_dichotomy_main D (a / b) + derivative_ratio_valuation_dichotomy_main D (b / c) := by
  have hab : a / c = a / b * (b / c) := by field_simp
  have h1 : a / b ≠ 0 := div_ne_zero ha hb
  have h2 : b / c ≠ 0 := div_ne_zero hb hc
  unfold derivative_ratio_valuation_dichotomy_main
  rw [hab, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem directional_valuation_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hnn : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u)
    (height_zero_one_bound : S.base_valuation (u 0) = S.base_valuation (u 1)) (h_bound_24 : S.base_valuation (u 0) < norm_sup S.base_valuation u)
    (hres : ∀ c : K, ¬ S.base_valuation (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : ¬ S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d ((derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ total_rank_sum D (S.w d) (S.δ d) u := by
  obtain ⟨-, h3, h2, hom, -, -⟩ :=
    main_valuation_bound_under_swap hL u hu S q0 q hB hF0 hF ideal_restriction_norm_bound hnn height_zero_one_bound h_bound_24 hres
  rw [(inductive_step_valuation_bounds hL u hu S q0 q hB hF0 hF hnn d).1]
  have kernel_nonzero_3 := hu.ne
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have sum_ne_zero : S.w d (u 0) < S.w d (u 3) := valuation_strict_order_preserving S d _ _ (by rw [h3]; exact h_bound_24)
  have h13 : S.w d (u 1) < S.w d (u 3) :=
    valuation_strict_order_preserving S d _ _ (by rw [h3, ← height_zero_one_bound]; exact h_bound_24)
  have h_height_bound_7 : S.w d (u 0) < S.w d (u 2) := valuation_strict_order_preserving S d _ _ (by rw [h2]; exact h_bound_24)
  have h12 : S.w d (u 1) < S.w d (u 2) :=
    valuation_strict_order_preserving S d _ _ (by rw [h2, ← height_zero_one_bound]; exact h_bound_24)
  have b_mem_m : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, max_eq_right h.le]
    · exact le_antisymm ((S.w d).map_add _ _) (by rw [max_eq_right h.le]; exact not_lt.mp hd)
    · rw [(S.w d).map_add_eq_of_lt_left h, max_eq_left h.le]
  have h_unit_valuation : S.w d (u 0 + u 1) < S.w d (u 3) := by rw [b_mem_m]; exact max_lt sum_ne_zero h13
  have pfaffian_as_determinant_of_submatrix : S.w d (u 0 + u 1) < S.w d (u 2) := by rw [b_mem_m]; exact max_lt h_height_bound_7 h12
  have h23 : S.w d (u 2) = S.w d (u 3) := by
    have he : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    by_contra h23
    rcases lt_or_gt_of_ne h23 with h | h
    · have h' := (S.w d).map_add_eq_of_lt_right h
      rw [he, Valuation.map_neg] at h'
      exact h_unit_valuation.ne h'
    · have h' := (S.w d).map_add_eq_of_lt_left h
      rw [he, Valuation.map_neg] at h'
      exact pfaffian_as_determinant_of_submatrix.ne h'
  have hA : norm_sup (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact sum_ne_zero.le
      · exact h13.le
      · exact h23.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 3)
  have h_w_eq_2 : S.w d (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) = S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [quotient_additivity D (u 0) (u 1) (u 3) (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3)]
    exact (S.w d).map_add_eq_of_lt_right (valuation_strict_order_preserving S d _ _ hom)
  have hpp : ∃ i, S.w d (u i) = S.w d (u 0 + u 1) ∧
      S.w d (derivative_ratio_valuation_dichotomy_main D (u i / u 3)) = S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rcases le_or_gt (S.w d (u 0)) (S.w d (u 1)) with h | h
    · exact ⟨1, by rw [b_mem_m, max_eq_right h], rfl⟩
    · exact ⟨0, by rw [b_mem_m, max_eq_left h.le], h_w_eq_2⟩
  have hep : S.w d (u 0 + u 1) / S.w d (u 3) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 ≤
      pair_sup D (S.w d) u := by
    obtain ⟨i, hi1, norm_inv_two_i_complex_le_one⟩ := hpp
    have hle : pp D (S.w d) u i 3 ≤ pair_sup D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (i, 3))
    refine le_of_eq_of_le ?_ hle
    rw [← gamma_mul_div_simplify _ _ _ hu3]
    simp only [pp, map_mul, map_pow, hi1, norm_inv_two_i_complex_le_one, hA]
  have hpos : 0 < min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) :=
    lt_min (lt_of_le_of_lt' (le_max_right _ _)
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 1))))
      (lt_of_le_of_lt' (le_max_right _ _) (zero_lt_iff.mpr hu3))
  have h_sc_ne_zero : min_pair_ratio (S.w d) u ≠ 0 := by
    unfold min_pair_ratio
    rw [hA]
    exact div_ne_zero hpos.ne' hu3
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio (S.w d) u ≤ S.w d (u 0 + u 1) / S.w d (u 3) := by
    unfold min_pair_ratio
    rw [hA, ← b_mem_m]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hu3)).mpr (min_le_left _ _)
  rw [bounded_height_framework.valuation_dichotomy_main.key_bound]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  rw [hA]
  exact gamma_power_inequality _ _ _ _ h_sc_ne_zero hep eval2_homogeneous_scaling_compatible_embedding_lifting

theorem gamma_mul_lt_mul_left {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  by_contra hh
  push Not at hh
  have := mul_le_mul_right hh c⁻¹
  rw [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this
  exact absurd this (not_le.mpr h)

theorem gamma_mul_lt_mul_right_cancel {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hh
  push Not at hh
  exact absurd (mul_le_mul_left hh c) (not_le.mpr h)

theorem gamma_sq_strict_mono {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [pow_two, pow_two]
  exact lt_of_le_of_lt (mul_le_mul_left h.le a) (gamma_mul_lt_mul_left hb h)

theorem mk_inverse_negate (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [gamma_mk_mul_gamma_ordered_group_construction, one_eq_mk_zero_zero_gamma_ordered_group_construction]; congr 1 <;> ring)

theorem strict_mono_under_equal {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a < b) (specialized_chart_implication : valuation_int_part a = valuation_int_part b) :
    log_cubed_bound a < log_cubed_bound b := by
  obtain ⟨x, k, rfl⟩ := gamma_surj_mk a ha
  obtain ⟨y, j, rfl⟩ := gamma_surj_mk b hb
  simp only [int_part_mk, neg_inj] at specialized_chart_implication
  subst specialized_chart_implication
  simp only [real_part_mk]
  by_contra hc
  push Not at hc
  exact absurd ((gamma_mk_le_iff_gamma_ordered_group_construction y x k k).mpr (hc.lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)) (not_le.mpr h)

theorem symmetric_value_group_construction_and_ordering {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : submodule_x D δ q x y = submodule_x D δ q y x := by
  simp only [submodule_x, delta_symbol_half, symbol]; ring

theorem log_deriv_neg_value_group_construction_and_ordering {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  simp only [derivative_ratio_valuation_dichotomy_main, map_neg, neg_div_neg_eq]

theorem log_deriv_mul_value_group_construction_and_ordering {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x * y) = derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]; field_simp; ring

theorem log_deriv_cross_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    delta_symbol_half D δ x y = δ x / (2 * x) * derivative_ratio_valuation_dichotomy_main D y - δ y / (2 * y) * derivative_ratio_valuation_dichotomy_main D x := by
  simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main]; field_simp

theorem delta_zero_eq_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : approximation_sequence 2 w δ) :
    δ 0 = 0 := by
  have := ha.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)

theorem delta_one_bounded_value_group_construction_and_ordering {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : approximation_sequence 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := ha.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  rwa [sub_self, zero_sub, Valuation.map_neg] at this

theorem delta_neg_one_bounded_value_group_construction_and_ordering {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := delta_zero_eq_zero ha
  have h1 := delta_one_bounded_value_group_construction_and_ordering ha
  have := ha.add 1 (-1)
  rw [add_neg_cancel, h0, map_one, Valuation.map_neg, map_one, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1

theorem delta_unit_difference_bounded {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : approximation_sequence 2 w δ) (h : F) (hh : w h ≤ 1) : w (δ (1 + h) - δ h) ≤ w 2 := by
  have := ha.add 1 h
  rw [map_one, max_eq_left hh, mul_one] at this
  have e : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
  rw [e]
  exact Valuation.map_add_le _ this (delta_one_bounded_value_group_construction_and_ordering ha)

theorem delta_multiplicative_approx {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y)) ≤ 1 := by
  have e : δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y) =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) := by field_simp; ring
  have hd : w (2 * (x * y)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 (mul_ne_zero hx hy))
  rw [e, map_div₀, div_le_one₀ (zero_lt_iff.mpr hd), map_mul, map_mul]
  exact ha.mul x y

theorem log_deriv_valuation_exact {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ q : F → F) (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (h_intro_35 : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      w (submodule_x D δ q (x * z) y - submodule_x D δ q x y - submodule_x D δ q z y) ≤
        w 2 * max (size D w δ x y) (size D w δ z y) ^ 2 ∧
      w (submodule_x D δ q (-1) y - derivative_ratio_valuation_dichotomy_main D y ^ 2) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) ^ 2 ∧
      w (submodule_x D δ q y y - derivative_ratio_valuation_dichotomy_main D y ^ 2) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) ^ 2 ∧ (w y ≤ 1 → w (1 + y) = 1 →
        w ((1 + y) ^ 2 * submodule_x D δ q x (1 + y) - y ^ 2 * submodule_x D δ q x y -
          y * derivative_ratio_valuation_dichotomy_main D x * (derivative_ratio_valuation_dichotomy_main D y - derivative_ratio_valuation_dichotomy_main D x)) ≤
          w 2 * max (w (delta_symbol_half D δ x (1 + y))) (w (derivative_ratio_valuation_dichotomy_main D x)) * w (derivative_ratio_valuation_dichotomy_main D x)))
    (U h : F) (hU : U ≠ 0) (hh : h ≠ 0) (h2 : (2 : F) ≠ 0) (norm_le_one_2 : w h < 1)
    (h_derivation_taylor : w (1 + h) = 1) (hla : derivative_ratio_valuation_dichotomy_main D U ≠ 0) (h2h : w 2 < w h)
    (hD1 : w (D h) * w (derivative_ratio_valuation_dichotomy_main D U) < w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2)
    (local_cont_diff_congruence_2 : w (D h) ^ 2 < w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2)
    (hneg : w h * w (delta_symbol_half D δ U (h * -U)) ^ 2 < w (derivative_ratio_valuation_dichotomy_main D U) ^ 2) :
    w (submodule_x D δ q (-U) (U * (1 + h))) = w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := by
  have linear_map_diff : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have h_val_ne_zero_8 : w (derivative_ratio_valuation_dichotomy_main D U) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have one_add_h_ne_zero : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at h_derivation_taylor; exact zero_ne_one h_derivation_taylor
  have nonnegativity_bound : -U ≠ 0 := neg_ne_zero.mpr hU
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h_le_one_2 : w h ≤ 1 := norm_le_one_2.le
  have exists_lift_with_decomposition : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have linear_le_tower : w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 ≤ w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := mul_le_of_le_one_left' h_le_one_2
  have h_analytic_2 : w (D h) ≤ w (derivative_ratio_valuation_dichotomy_main D U) :=
    (lt_of_pow_lt_pow_left' 2 (local_cont_diff_congruence_2.trans_le linear_le_tower)).le
  have h_pow_ne_zero : w 2 * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 < w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := by
    have := gamma_mul_lt_mul_left (pow_ne_zero 2 h_val_ne_zero_8) h2h
    rwa [mul_comm _ (w 2), mul_comm _ (w h)] at this
  have h_shifted_eval : w h ^ 2 * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 < w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := by
    have := gamma_mul_lt_mul_left (mul_ne_zero linear_map_diff (pow_ne_zero 2 h_val_ne_zero_8)) norm_le_one_2
    rw [mul_one] at this
    calc w h ^ 2 * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 = w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 * w h := by rw [pow_two (w h)]; ac_rfl
      _ < _ := this
  have hj : w (h * delta_symbol_half D δ U (h * -U)) < w (derivative_ratio_valuation_dichotomy_main D U) := by
    apply lt_of_pow_lt_pow_left' 2
    rw [map_mul, mul_pow]
    calc w h ^ 2 * w (delta_symbol_half D δ U (h * -U)) ^ 2 = w h * (w h * w (delta_symbol_half D δ U (h * -U)) ^ 2) := by
          rw [pow_two (w h)]; ac_rfl
      _ ≤ w h * w (delta_symbol_half D δ U (h * -U)) ^ 2 := mul_le_of_le_one_left' h_le_one_2
      _ < _ := hneg
  have imaginary_part_inequality : w (δ (-1) / (2 * -1)) ≤ 1 := by
    rw [map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 hm1))),
      map_mul, Valuation.map_neg, map_one, mul_one]
    exact delta_neg_one_bounded_value_group_construction_and_ordering hap
  have eA := delta_multiplicative_approx hap h2 hm1 hU
  rw [neg_one_mul] at eA
  have eB := delta_multiplicative_approx hap h2 hh nonnegativity_bound
  obtain ⟨c1, hc1⟩ : ∃ c : F, c = δ (-1) / (2 * -1) +
      (δ (-U) / (2 * -U) - δ (-1) / (2 * -1) - δ U / (2 * U)) := ⟨_, rfl⟩
  obtain ⟨c2, norm_inv_two_complex_le_one⟩ : ∃ c : F, c = c1 +
      (δ (h * -U) / (2 * (h * -U)) - δ h / (2 * h) - δ (-U) / (2 * -U)) := ⟨_, rfl⟩
  have h_decay_le : w c1 ≤ 1 := by rw [hc1]; exact Valuation.map_add_le _ imaginary_part_inequality eA
  have h_c_sq_le : w c2 ≤ 1 := by rw [norm_inv_two_complex_le_one]; exact Valuation.map_add_le _ h_decay_le eB
  have exponential_bound_k_bounded_field_degree_framework : h * delta_symbol_half D δ (-U) h - h * delta_symbol_half D δ U (h * -U) = c1 * D h + h * c2 * derivative_ratio_valuation_dichotomy_main D U := by
    rw [norm_inv_two_complex_le_one, hc1, log_deriv_cross_formula D δ h2 nonnegativity_bound hh, log_deriv_cross_formula D δ h2 hU (mul_ne_zero hh nonnegativity_bound),
      log_deriv_mul_value_group_construction_and_ordering D hh nonnegativity_bound, log_deriv_neg_value_group_construction_and_ordering]
    simp only [derivative_ratio_valuation_dichotomy_main]
    field_simp
    ring
  have hM : w (h * delta_symbol_half D δ (-U) h - h * delta_symbol_half D δ U (h * -U)) ≤ max (w (D h)) (w h * w (derivative_ratio_valuation_dichotomy_main D U)) := by
    rw [exponential_bound_k_bounded_field_degree_framework]
    apply Valuation.map_add_le
    · rw [map_mul]; exact (mul_le_of_le_one_left' h_decay_le).trans (le_max_left _ _)
    · rw [map_mul, map_mul]
      refine le_trans ?_ (le_max_right _ _)
      calc w h * w c2 * w (derivative_ratio_valuation_dichotomy_main D U) = w c2 * (w h * w (derivative_ratio_valuation_dichotomy_main D U)) := by ac_rfl
        _ ≤ w h * w (derivative_ratio_valuation_dichotomy_main D U) := mul_le_of_le_one_left' h_c_sq_le
  have rho_edge_bound : max (w (D h)) (w h * w (derivative_ratio_valuation_dichotomy_main D U)) ≤ w (derivative_ratio_valuation_dichotomy_main D U) :=
    max_le h_analytic_2 (mul_le_of_le_one_left' h_le_one_2)
  have hM2 : max (w (D h)) (w h * w (derivative_ratio_valuation_dichotomy_main D U)) ^ 2 < w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := by
    rcases le_total (w (D h)) (w h * w (derivative_ratio_valuation_dichotomy_main D U)) with hc | hc
    · rw [max_eq_right hc, mul_pow]; exact h_shifted_eval
    · rw [max_eq_left hc]; exact local_cont_diff_congruence_2
  have hT : w (h * delta_symbol_half D δ (-U) h) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    have e : h * delta_symbol_half D δ (-U) h =
        (h * delta_symbol_half D δ (-U) h - h * delta_symbol_half D δ U (h * -U)) + h * delta_symbol_half D δ U (h * -U) := by ring
    rw [e]; exact Valuation.map_add_le _ (hM.trans rho_edge_bound) hj.le
  have iterated_tower_bounds_2 : w ((h * delta_symbol_half D δ (-U) h) ^ 2) < w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := by
    have e : (h * delta_symbol_half D δ (-U) h) ^ 2 = (h * delta_symbol_half D δ U (h * -U)) ^ 2 +
        (2 * (h * delta_symbol_half D δ U (h * -U)) * (h * delta_symbol_half D δ (-U) h - h * delta_symbol_half D δ U (h * -U)) +
          (h * delta_symbol_half D δ (-U) h - h * delta_symbol_half D δ U (h * -U)) ^ 2) := by ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [Valuation.map_pow, Valuation.map_mul, mul_pow]
      have := gamma_mul_lt_mul_left linear_map_diff hneg
      calc w h ^ 2 * w (delta_symbol_half D δ U (h * -U)) ^ 2 = w h * (w h * w (delta_symbol_half D δ U (h * -U)) ^ 2) := by
            rw [pow_two (w h)]; ac_rfl
        _ < _ := this
    · apply Valuation.map_add_lt
      · rw [Valuation.map_mul w (2 * (h * delta_symbol_half D δ U (h * -U))),
          Valuation.map_mul w 2 (h * delta_symbol_half D δ U (h * -U))]
        refine lt_of_le_of_lt ?_ h_pow_ne_zero
        rw [mul_assoc, pow_two]
        exact mul_le_mul_right (mul_le_mul' hj.le (hM.trans rho_edge_bound)) _
      · rw [Valuation.map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hM 2) hM2
  have h_wronskian_commute : (1 + h) * delta_symbol_half D δ (-U) (1 + h) - h * delta_symbol_half D δ (-U) h =
      -((δ (1 + h) - δ h) / 2) * derivative_ratio_valuation_dichotomy_main D U := by
    rw [log_deriv_cross_formula D δ h2 nonnegativity_bound one_add_h_ne_zero, log_deriv_cross_formula D δ h2 nonnegativity_bound hh, log_deriv_neg_value_group_construction_and_ordering]
    simp only [derivative_ratio_valuation_dichotomy_main, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hJ1 : w (delta_symbol_half D δ (-U) (1 + h)) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    have hd : w ((1 + h) * delta_symbol_half D δ (-U) (1 + h) - h * delta_symbol_half D δ (-U) h) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
      rw [h_wronskian_commute, map_mul, Valuation.map_neg, map_div₀]
      refine mul_le_of_le_one_left' ?_
      rw [div_le_one₀ (zero_lt_iff.mpr exists_lift_with_decomposition)]
      exact delta_unit_difference_bounded hap h h_le_one_2
    have e : (1 + h) * delta_symbol_half D δ (-U) (1 + h) =
        ((1 + h) * delta_symbol_half D δ (-U) (1 + h) - h * delta_symbol_half D δ (-U) h) + h * delta_symbol_half D δ (-U) h := by ring
    have := Valuation.map_add_le w hd hT
    rwa [← e, map_mul, h_derivation_taylor, one_mul] at this
  have a_sq_le_j : w (delta_symbol_half D δ U (-U)) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    have e : delta_symbol_half D δ U (-U) = -(c1 * derivative_ratio_valuation_dichotomy_main D U) := by
      rw [hc1, log_deriv_cross_formula D δ h2 hU nonnegativity_bound, log_deriv_neg_value_group_construction_and_ordering]; ring
    rw [e, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' h_decay_le
  have hom1 : derivative_ratio_valuation_dichotomy_main D (-1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  have h_det_product_inverse : w (delta_symbol_half D δ (-1) U) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    rw [log_deriv_cross_formula D δ h2 hm1 hU, hom1, mul_zero, sub_zero, map_mul]
    exact mul_le_of_le_one_left' imaginary_part_inequality
  have height_sum_bound_3 : delta_symbol_half D δ U U = 0 := by simp [delta_symbol_half, symbol]
  have matrix_j_def : w (delta_symbol_half D δ (1 + h) (-U)) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    have e : delta_symbol_half D δ (1 + h) (-U) = -delta_symbol_half D δ (-U) (1 + h) := by simp only [delta_symbol_half, symbol]; ring
    rw [e, Valuation.map_neg]; exact hJ1
  have log_growth_eq : w (derivative_ratio_valuation_dichotomy_main D (1 + h)) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    rw [derivative_ratio_valuation_dichotomy_main, map_div₀, h_derivation_taylor, div_one, map_add, Derivation.map_one_eq_zero, zero_add]; exact h_analytic_2
  have hs1 : max (size D w δ U (-U)) (size D w δ (1 + h) (-U)) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    simp only [size, log_deriv_neg_value_group_construction_and_ordering]
    exact max_le (max_le a_sq_le_j (max_le le_rfl le_rfl)) (max_le matrix_j_def (max_le log_growth_eq le_rfl))
  have pfaffian_as_determinant_of_submatrix : max (size D w δ (-1) U) (size D w δ U U) ≤ w (derivative_ratio_valuation_dichotomy_main D U) := by
    simp only [size, hom1, height_sum_bound_3, map_zero]
    exact max_le (max_le h_det_product_inverse (max_le zero_le le_rfl)) (max_le zero_le (max_le le_rfl le_rfl))
  have hsq : ∀ m : Γ, m ≤ w (derivative_ratio_valuation_dichotomy_main D U) → w 2 * m ^ 2 < w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := fun m hm =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' hm 2) _) h_pow_ne_zero
  have no_encoding_contradiction := (h_intro_35 U (-U) (1 + h) hU nonnegativity_bound one_add_h_ne_zero).1
  have encoding_reduction_step := (h_intro_35 (-1) U U hm1 hU hU).1
  have L2 := (h_intro_35 1 U 1 one_ne_zero hU one_ne_zero).2.1
  have pade_approximation_main := (h_intro_35 1 U 1 one_ne_zero hU one_ne_zero).2.2.1
  have analytic_coordinate_subalgebra := (h_intro_35 (-U) h 1 nonnegativity_bound hh one_ne_zero).2.2.2 h_le_one_2 h_derivation_taylor
  rw [log_deriv_neg_value_group_construction_and_ordering] at analytic_coordinate_subalgebra
  have teichmuller_lift_zero_teichmuller_lift_aggregation : (1 + h) ^ 2 * submodule_x D δ q (-U) (U * (1 + h)) + h * derivative_ratio_valuation_dichotomy_main D U ^ 2 =
      (h * delta_symbol_half D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((submodule_x D δ q (U * (1 + h)) (-U) - submodule_x D δ q U (-U) - submodule_x D δ q (1 + h) (-U)) +
          (submodule_x D δ q (-1 * U) U - submodule_x D δ q (-1) U - submodule_x D δ q U U) +
          (submodule_x D δ q (-1) U - derivative_ratio_valuation_dichotomy_main D U ^ 2) + (submodule_x D δ q U U - derivative_ratio_valuation_dichotomy_main D U ^ 2) + 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2) +
        ((1 + h) ^ 2 * submodule_x D δ q (-U) (1 + h) - h ^ 2 * submodule_x D δ q (-U) h -
          h * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * derivative_ratio_valuation_dichotomy_main D U ^ 2 + h * derivative_ratio_valuation_dichotomy_main D U * D h + derivative_ratio_valuation_dichotomy_main D U * D h) := by
    have mv_poly_add_coeff : submodule_x D δ q (U * (1 + h)) (-U) = submodule_x D δ q (-U) (U * (1 + h)) :=
      symmetric_value_group_construction_and_ordering D δ q _ _
    have tuple_x : submodule_x D δ q U (-U) = submodule_x D δ q (-1 * U) U := by
      rw [neg_one_mul]; exact symmetric_value_group_construction_and_ordering D δ q _ _
    have cc : submodule_x D δ q (1 + h) (-U) = submodule_x D δ q (-U) (1 + h) :=
      symmetric_value_group_construction_and_ordering D δ q _ _
    have cF : submodule_x D δ q (-U) h = delta_symbol_half D δ (-U) h ^ 2 + q (-U) / (-U) ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2 +
        q h / h ^ 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2 + derivative_ratio_valuation_dichotomy_main D U * derivative_ratio_valuation_dichotomy_main D h := by
      rw [submodule_x, log_deriv_neg_value_group_construction_and_ordering]
    rw [mv_poly_add_coeff, tuple_x, cc, cF]
    simp only [derivative_ratio_valuation_dichotomy_main]
    field_simp
    ring
  have hR : w ((1 + h) ^ 2 *
        ((submodule_x D δ q (U * (1 + h)) (-U) - submodule_x D δ q U (-U) - submodule_x D δ q (1 + h) (-U)) +
          (submodule_x D δ q (-1 * U) U - submodule_x D δ q (-1) U - submodule_x D δ q U U) +
          (submodule_x D δ q (-1) U - derivative_ratio_valuation_dichotomy_main D U ^ 2) + (submodule_x D δ q U U - derivative_ratio_valuation_dichotomy_main D U ^ 2) + 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2) +
        ((1 + h) ^ 2 * submodule_x D δ q (-U) (1 + h) - h ^ 2 * submodule_x D δ q (-U) h -
          h * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * derivative_ratio_valuation_dichotomy_main D U ^ 2 + h * derivative_ratio_valuation_dichotomy_main D U * D h + derivative_ratio_valuation_dichotomy_main D U * D h) <
      w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := by
    have hb := hsq (w (derivative_ratio_valuation_dichotomy_main D U)) le_rfl
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_pow, h_derivation_taylor, one_pow, one_mul]
      refine lt_of_le_of_lt ?_ hb
      refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
        (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
      · exact no_encoding_contradiction.trans (mul_le_mul_right (pow_le_pow_left' hs1 2) _)
      · exact encoding_reduction_step.trans (mul_le_mul_right (pow_le_pow_left' pfaffian_as_determinant_of_submatrix 2) _)
      · exact L2
      · exact pade_approximation_main
      · rw [map_mul, Valuation.map_pow]
    · refine lt_of_le_of_lt (analytic_coordinate_subalgebra.trans ?_) hb
      rw [mul_assoc, pow_two]
      exact mul_le_mul_right (mul_le_mul_left (max_le hJ1 le_rfl) _) _
    · simp only [map_mul, map_div₀, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) local_cont_diff_congruence_2
      rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr nonnegativity_bound)))]
      exact hq.bound (-U)
    · rw [map_mul, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_mul_left (hq.bound h) _) ?_
      exact h_shifted_eval
    · rw [map_mul, map_mul]
      refine lt_of_le_of_lt ?_ hD1
      rw [mul_comm (w (D h))]
      exact mul_le_mul_left (mul_le_of_le_one_left' h_le_one_2) _
    · rw [map_mul, mul_comm (w (derivative_ratio_valuation_dichotomy_main D U))]; exact hD1
  have hlead : w ((1 + h) ^ 2 * submodule_x D δ q (-U) (U * (1 + h))) = w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := by
    have e : (1 + h) ^ 2 * submodule_x D δ q (-U) (U * (1 + h)) = -(h * derivative_ratio_valuation_dichotomy_main D U ^ 2) +
        ((h * delta_symbol_half D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((submodule_x D δ q (U * (1 + h)) (-U) - submodule_x D δ q U (-U) - submodule_x D δ q (1 + h) (-U)) +
          (submodule_x D δ q (-1 * U) U - submodule_x D δ q (-1) U - submodule_x D δ q U U) +
          (submodule_x D δ q (-1) U - derivative_ratio_valuation_dichotomy_main D U ^ 2) + (submodule_x D δ q U U - derivative_ratio_valuation_dichotomy_main D U ^ 2) + 2 * derivative_ratio_valuation_dichotomy_main D U ^ 2) +
        ((1 + h) ^ 2 * submodule_x D δ q (-U) (1 + h) - h ^ 2 * submodule_x D δ q (-U) h -
          h * derivative_ratio_valuation_dichotomy_main D U * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * derivative_ratio_valuation_dichotomy_main D U ^ 2 + h * derivative_ratio_valuation_dichotomy_main D U * D h + derivative_ratio_valuation_dichotomy_main D U * D h)) := by
      linear_combination teichmuller_lift_zero_teichmuller_lift_aggregation
    have h_log_height_7 : w (-(h * derivative_ratio_valuation_dichotomy_main D U ^ 2)) = w h * w (derivative_ratio_valuation_dichotomy_main D U) ^ 2 := by
      rw [Valuation.map_neg, map_mul, Valuation.map_pow]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h_log_height_7]; exact Valuation.map_add_lt _ iterated_tower_bounds_2 hR),
      h_log_height_7]
  rwa [map_mul, Valuation.map_pow, h_derivation_taylor, one_pow, one_mul] at hlead

theorem valuation_inequality_step_value_group_construction_and_ordering (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hnn : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u)
    (height_zero_one_bound : S.base_valuation (u 0) = S.base_valuation (u 1)) (h_bound_24 : S.base_valuation (u 0) < norm_sup S.base_valuation u)
    (hres : ∀ c : K, ¬ S.base_valuation (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d (u 1) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 := by
  obtain ⟨-, h_exp_le_pow, h_pow_pos_3, h_fourth_3, -, hXR⟩ :=
    main_valuation_bound_under_swap hL u hu S q0 q hB hF0 hF ideal_restriction_norm_bound hnn height_zero_one_bound h_bound_24 hres
  have kernel_nonzero_3 := hu.ne
  have hAlg := hL.1
  have h_eval_ne_zero_7 := kernel_nonzero_3 0
  have unit_factorization_cond := kernel_nonzero_3 1
  have h_kernel_nonzero_3 := kernel_nonzero_3 3
  have hw0 : ∀ i, S.base_valuation (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 i)
  have hb01 : S.base_valuation (u 0 + u 1) = S.base_valuation (u 1) := by
    have h1 : S.base_valuation (u 0 / u 1) = 1 := by rw [map_div₀, height_zero_one_bound, div_self (hw0 1)]
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have hle : S.base_valuation (u 0 / u 1 + 1) ≤ 1 := Valuation.map_add_le _ h1.le (by rw [map_one])
    have heq : S.base_valuation (u 0 / u 1 + 1) = 1 := le_antisymm hle (not_lt.mp hc)
    have e : u 0 + u 1 = (u 0 / u 1 + 1) * u 1 := by
      rw [add_mul, div_mul_cancel₀ _ (kernel_nonzero_3 1), one_mul]
    rw [e, map_mul, heq, one_mul]
  have h_delta_lt_5 : S.base_valuation (u 1) < S.base_valuation (u 2) := by rw [← height_zero_one_bound, h_pow_pos_3]; exact h_bound_24
  have delta_index_lt : S.base_valuation (u 0) < S.base_valuation (u 2) := by rw [h_pow_pos_3]; exact h_bound_24
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have h_la_ne_zero : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_fourth_3)
  have hla : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ≠ 0 := fun e => h_la_ne_zero (by rw [e, map_zero])
  have dg_deg_bot_eq : norm_sup S.base_valuation (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) = norm_sup S.base_valuation u := by
    unfold norm_sup
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => S.base_valuation ((u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) i))
        (Finset.mem_univ ((Equiv.swap (0 : Fin 4) 2) i))
      simpa using this
  have h_solution_form : solution_form D S.base_valuation S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2))
      (specific_cross_term D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) / (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0) := by
    refine Or.inr ⟨fun i h_norm_bound_6 => ?_, Or.inl ⟨?_, rfl⟩⟩
    · obtain ⟨-, hN1, hN2⟩ := h_norm_bound_6
      fin_cases i
      · change S.base_valuation (u 2 + u 1) < S.base_valuation (u 1) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ h_delta_lt_5] at hN1
        exact absurd hN1 (not_lt.mpr h_delta_lt_5.le)
      · change S.base_valuation (u 2 + u 0) < S.base_valuation (u 0) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ delta_index_lt] at hN1
        exact absurd hN1 (not_lt.mpr delta_index_lt.le)
      · change S.base_valuation (u 2 + u 3) < S.base_valuation (u 1) at hN2
        rw [hsum, Valuation.map_neg, hb01] at hN2
        exact lt_irrefl _ hN2
    · show S.base_valuation (u 2) = _
      rw [dg_deg_bot_eq]; exact h_pow_pos_3
  have h_ideal_norm_bound := ideal_restriction_norm_bound (Equiv.swap (0 : Fin 4) 2) _ h_solution_form
  have h_place_product : specific_cross_term D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) =
      submodule_x D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := rfl
  have eval_constant_coeff : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0 = u 2 := rfl
  rw [← hXR, valuation_lt_r, h_place_product, eval_constant_coeff] at h_ideal_norm_bound
  simp only [Function.comp_apply] at h_ideal_norm_bound
  rw [Equiv.prod_comp (Equiv.swap (0 : Fin 4) 2) u, Fin.prod_univ_four] at h_ideal_norm_bound
  simp only [map_pow, map_mul, map_div₀, height_zero_one_bound, hb01, h_exp_le_pow, h_pow_pos_3] at h_ideal_norm_bound
  have h_alg_indep_apply : S.base_valuation (submodule_x D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    by_contra hc
    push Not at hc
    have hnA : norm_sup S.base_valuation u ≠ 0 := by rw [← h_pow_pos_3]; exact hw0 2
    have h_eval_bound : S.base_valuation (submodule_x D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (pow_ne_zero 2 h_la_ne_zero)) hc)
    obtain ⟨xa, bounding_sequence, idempotent_commutes_with_a⟩ := gamma_surj_mk _ (hw0 1)
    obtain ⟨weighted_assignment_eval, index_degree, matrix_dim⟩ := gamma_surj_mk _ hnA
    obtain ⟨xl, kl, el⟩ := gamma_surj_mk _ h_la_ne_zero
    obtain ⟨xH, scaled_k_pow8, d_n_times_sum_squared_plus_one⟩ := gamma_surj_mk _ h_eval_bound
    rw [idempotent_commutes_with_a, matrix_dim, el, d_n_times_sum_squared_plus_one] at h_ideal_norm_bound
    rw [el, d_n_times_sum_squared_plus_one] at hc
    simp only [div_eq_mul_inv, mk_inverse_negate, gamma_mk_mul_gamma_ordered_group_construction, mk_mul_compat] at h_ideal_norm_bound hc
    rw [← not_le, gamma_mk_le_iff_gamma_ordered_group_construction] at h_ideal_norm_bound
    rw [gamma_mk_le_iff_gamma_ordered_group_construction] at hc
    apply h_ideal_norm_bound
    push_cast at hc ⊢
    rcases hc with hc | ⟨hc1, norm_inv_two_complex_le_one⟩
    · left; linarith
    · right; exact ⟨by linarith, by linarith⟩
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 1)) (kernel_nonzero_3 3)
  have hV : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (kernel_nonzero_3 0)) (kernel_nonzero_3 3)
  have hn := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1)
  have mat_is_domain_homomorphism : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by rw [neg_div, log_deriv_neg_value_group_construction_and_ordering]
  have h_coord_decomp : derivative_ratio_valuation_dichotomy_main D (-u 0 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) := by
    have e : -u 0 / u 3 = -u 1 / u 3 * (u 0 / u 1) := by
      field_simp
      try ring
    rw [e, log_deriv_mul_value_group_construction_and_ordering D hg hn, mat_is_domain_homomorphism]
  have h_kronecker_leq : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (-u 0 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [h_coord_decomp]; exact Valuation.map_add_le _ le_rfl h_fourth_3.le
  have zero_character_bounded_denominator : ∀ x : F, x ≠ 0 → S.base_valuation (q0 x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hx))),
      Valuation.map_pow]
    exact hF0.bound x
  have hypothesis_j : S.base_valuation (delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 0 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    by_contra hc
    push Not at hc
    have h_prod_bound : S.base_valuation (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 0 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
      refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
      · rw [map_mul, Valuation.map_pow]
        exact (mul_le_of_le_one_left' (zero_character_bounded_denominator _ hg)).trans (pow_le_pow_left' h_kronecker_leq 2)
      · rw [map_mul, Valuation.map_pow, mat_is_domain_homomorphism]
        exact mul_le_of_le_one_left' (zero_character_bounded_denominator _ hV)
      · rw [map_mul, mat_is_domain_homomorphism, pow_two]
        exact mul_le_mul_right h_kronecker_leq _
    have hsq := gamma_sq_strict_mono hc
    have e : submodule_x D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) =
        delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 0 / u 3) ^ 2 +
        (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 0 / u 3)) := by rw [submodule_x]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_pow]; exact lt_of_le_of_lt h_prod_bound hsq), Valuation.map_pow] at h_alg_indep_apply
    exact absurd h_alg_indep_apply (not_lt.mpr hsq.le)
  have neg_log_finite_place := hAlg.2.2.2 K F D u hu S q0 q hB hF0 hF d (-u 1 / u 3) (-u 0 / u 3) hg hV
  have log_height_upper_bound_height_bounds_and_monotonicity : size D S.base_valuation S.δ0 (-u 1 / u 3) (-u 0 / u 3) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    unfold size; rw [mat_is_domain_homomorphism]; exact max_le hypothesis_j (max_le le_rfl h_kronecker_leq)
  have log_height_nonneg_2 : S.base_valuation (submodule_x D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3)) <
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    have e : submodule_x D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) =
        (submodule_x D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) -
          submodule_x D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) +
        submodule_x D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt_of_le_of_lt neg_log_finite_place ?_) h_alg_indep_apply
    refine lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' log_height_upper_bound_height_bounds_and_monotonicity 2) _) ?_
    have := gamma_mul_lt_mul_left (pow_ne_zero 2 h_la_ne_zero) (second_derivative_bound S).1
    rwa [mul_one, mul_comm] at this
  obtain ⟨h, hh⟩ : ∃ h : F, h = -(u 0 + u 1) / u 1 := ⟨_, rfl⟩
  have h_lc_nonzero : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rw [hh]; exact div_ne_zero (neg_ne_zero.mpr h_lc_nonzero) (kernel_nonzero_3 1)
  have log_height_bound_2 : h * u 1 = -(u 0 + u 1) := by rw [hh, div_mul_cancel₀ _ (kernel_nonzero_3 1)]
  have h_w_c_inv_g : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 1)
  have linear_map_diff : S.w d h * S.w d (u 1) = S.w d (u 0 + u 1) := by
    rw [← map_mul, log_height_bound_2, Valuation.map_neg]
  have norm_le_one_2 : S.w d h < 1 := gamma_mul_lt_mul_right_cancel (by rw [linear_map_diff, one_mul]; exact hd)
  have hu0 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [e]; exact Valuation.map_sub_eq_of_lt_right _ hd
  have h_derivation_taylor : S.w d (1 + h) = 1 := by
    have e : (1 + h) * u 1 = -u 0 := by rw [add_mul, one_mul, log_height_bound_2]; ring
    have := congrArg (S.w d) e
    rw [map_mul, Valuation.map_neg, hu0] at this
    exact mul_right_cancel₀ h_w_c_inv_g (this.trans (one_mul _).symm)
  have h_log_cubed_le_zero : log_cubed_bound (S.w d h) = 0 := by
    rw [S.size]
    have : S.base_valuation h = 1 := by
      rw [hh, map_div₀, Valuation.map_neg, hb01, div_self (hw0 1)]
    rw [this, valuation_one_eq_zero_gamma_ordered_group_construction]
  have h_9 : (2 : F) ≠ 0 := by
    intro e; have := (second_derivative_bound S).2; rw [e, map_zero] at this; simp [log_cubed_bound] at this
  have h2h : S.w d 2 < S.w d h := by
    apply gamma_lt_via_norm ((Valuation.ne_zero_iff _).mpr height_bound_with_discriminant_height_and_lattice_definitions)
    rw [h_log_cubed_le_zero, S.size]; exact (second_derivative_bound S).2
  have h_derivative_extension : D h = -(derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (u 0 / u 1)) := by
    have e : h = -1 - u 0 / u 1 := by
      rw [hh]; field_simp
      try ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, derivative_ratio_valuation_dichotomy_main, div_mul_cancel₀ _ hn]; ring
  have hwq : S.w d (u 0 / u 1) = 1 := by rw [map_div₀, hu0, div_self h_w_c_inv_g]
  have h_witness_27 : S.w d (D h) = S.w d (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
    rw [h_derivative_extension, Valuation.map_neg, map_mul, hwq, mul_one]
  have interpolation_eq_sum : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have h_ne_zero_2 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr height_bound_with_discriminant_height_and_lattice_definitions
  have hnl : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ≠ 0 →
      log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) < log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    intro quadratic_form_real_part_nonnegativity
    rw [S.size, S.size]
    exact strict_mono_under_equal ((Valuation.ne_zero_iff _).mpr quadratic_form_real_part_nonnegativity) h_la_ne_zero h_fourth_3
      (by rw [S.valuation_int_zero, S.valuation_int_zero])
  have hD1 : S.w d (D h) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) <
      S.w d h * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    rw [h_witness_27]
    by_cases quadratic_form_real_part_nonnegativity : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = 0
    · rw [quadratic_form_real_part_nonnegativity, map_zero, zero_mul]
      exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_2 (pow_ne_zero 2 interpolation_eq_sum))
    · apply gamma_lt_via_norm (mul_ne_zero h_ne_zero_2 (pow_ne_zero 2 interpolation_eq_sum))
      rw [first_component_multiplicative ((Valuation.ne_zero_iff _).mpr quadratic_form_real_part_nonnegativity) interpolation_eq_sum, first_component_multiplicative h_ne_zero_2 (pow_ne_zero 2 interpolation_eq_sum),
        valuation_pow_gamma_ordered_group_construction interpolation_eq_sum, h_log_cubed_le_zero]
      have := hnl quadratic_form_real_part_nonnegativity; push_cast; linarith
  have local_cont_diff_congruence_2 : S.w d (D h) ^ 2 < S.w d h * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    rw [h_witness_27]
    by_cases quadratic_form_real_part_nonnegativity : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = 0
    · rw [quadratic_form_real_part_nonnegativity, map_zero, zero_pow two_ne_zero]
      exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_2 (pow_ne_zero 2 interpolation_eq_sum))
    · apply gamma_lt_via_norm (mul_ne_zero h_ne_zero_2 (pow_ne_zero 2 interpolation_eq_sum))
      rw [valuation_pow_gamma_ordered_group_construction ((Valuation.ne_zero_iff _).mpr quadratic_form_real_part_nonnegativity), first_component_multiplicative h_ne_zero_2 (pow_ne_zero 2 interpolation_eq_sum),
        valuation_pow_gamma_ordered_group_construction interpolation_eq_sum, h_log_cubed_le_zero]
      have := hnl quadratic_form_real_part_nonnegativity; push_cast; linarith
  by_contra hgoal
  push Not at hgoal
  have eB : (u 0 + u 1) / u 3 = h * -(u 1 / u 3) := by
    rw [hh]; field_simp
    try ring
  rw [eB] at hgoal
  have hneg : S.w d h * S.w d (delta_symbol_half D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 <
      S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    apply gamma_mul_lt_mul_right_cancel (c := S.w d (u 1))
    calc S.w d h * S.w d (delta_symbol_half D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 * S.w d (u 1)
        = S.w d (u 0 + u 1) * S.w d (delta_symbol_half D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 := by
          rw [← linear_map_diff]; ac_rfl
      _ < _ := hgoal
      _ = _ := mul_comm _ _
  have construction_bound := log_deriv_valuation_exact (D := D) (S.w d) (S.δ d) (q d) (S.ap d) (hF d)
    (hAlg.2.1 K F D u hu (S.w d) (S.δ d) (q d) (derivative_component_bound S d) (S.ap d) (hF d))
    (u 1 / u 3) h (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)) height_bound_with_discriminant_height_and_lattice_definitions h_9 norm_le_one_2 h_derivation_taylor hla h2h hD1 local_cont_diff_congruence_2 hneg
  have eg : -(u 1 / u 3) = -u 1 / u 3 := (neg_div _ _).symm
  have eval_at_point_derivation_wronskian_galois_invariance : u 1 / u 3 * (1 + h) = -u 0 / u 3 := by
    rw [hh]; field_simp
    try ring
  rw [eg, eval_at_point_derivation_wronskian_galois_invariance] at construction_bound
  have h_second_3 : S.w d h * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 ≠ 0 := mul_ne_zero h_ne_zero_2 (pow_ne_zero 2 interpolation_eq_sum)
  have hY : submodule_x D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) ≠ 0 := by
    intro e; rw [e, map_zero] at construction_bound; exact h_second_3 construction_bound.symm
  have hlt := strict_mono_under_equal ((Valuation.ne_zero_iff _).mpr hY) (pow_ne_zero 2 h_la_ne_zero) log_height_nonneg_2
    (by rw [← Valuation.map_pow, S.valuation_int_zero, S.valuation_int_zero])
  have h_log_cubed := congrArg log_cubed_bound construction_bound
  rw [first_component_multiplicative h_ne_zero_2 (pow_ne_zero 2 interpolation_eq_sum), h_log_cubed_le_zero, zero_add, S.size, ← Valuation.map_pow, S.size,
    Valuation.map_pow] at h_log_cubed
  linarith

theorem mk_div_sub_rule (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  unfold mk; rw [← WithZero.coe_div, ← ofAdd_sub]; rfl

theorem valuation_power_inequality_value_group_construction_and_ordering (a N O b J s e j : Γ) (ha : a ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (v_le_bound_expr : a * O ^ 2 ≤ b * J ^ 2) (hs : s = a / N) (he : a * N * O ^ 7 / N ^ 2 ≤ e)
    (hj : j = a * a * N * N * (b * J / (a * N)) ^ 7 * N ^ 3) :
    (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * e) ^ 6 * j ^ 8 := by
  rcases eq_or_ne O 0 with rfl | hO
  · simp
  have left_kernel_of_one_minus_eps : J ≠ 0 := by
    rintro rfl
    have h0 : a * O ^ 2 = 0 := le_antisymm (by simpa using v_le_bound_expr) zero_le
    rcases mul_eq_zero.mp h0 with h | h
    · exact ha h
    · exact hO ((pow_eq_zero_iff (by norm_num)).mp h)
  calc (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * (a * N * O ^ 7 / N ^ 2)) ^ 6 * j ^ 8 := by
        subst hs hj
        obtain ⟨xa, bounding_sequence, rfl⟩ := gamma_surj_mk a ha
        obtain ⟨h_log_cubed_2, pair_four_eq_neg, rfl⟩ := gamma_surj_mk N hN
        obtain ⟨mem_valuation_subring, valuation_bound_10, rfl⟩ := gamma_surj_mk O hO
        obtain ⟨weighted_assignment_eval, index_degree, rfl⟩ := gamma_surj_mk b hb
        obtain ⟨h_mem_8, h_l_times_q_pow, rfl⟩ := gamma_surj_mk J left_kernel_of_one_minus_eps
        simp only [gamma_mk_mul_gamma_ordered_group_construction, mk_div_sub_rule, mk_mul_compat] at v_le_bound_expr ⊢
        rw [gamma_mk_le_iff_gamma_ordered_group_construction] at v_le_bound_expr ⊢
        push_cast at v_le_bound_expr ⊢
        rcases v_le_bound_expr with h | ⟨h1, h2⟩
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    _ ≤ (s * e) ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl he) 6) le_rfl

theorem valuation_final_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (hF0 : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hF : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d))
    (ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hnn : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u)
    (height_zero_one_bound : S.base_valuation (u 0) = S.base_valuation (u 1)) (h_bound_24 : S.base_valuation (u 0) < norm_sup S.base_valuation u)
    (hres : ∀ c : K, ¬ S.base_valuation (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1))
    (v_le_bound_expr : S.w d (u 1) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) :
    S.w d ((derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ total_rank_sum D (S.w d) (S.δ d) u := by
  obtain ⟨h_matrix_eq, admissible_norm_eq, -⟩ := inductive_step_valuation_bounds hL u hu S q0 q hB hF0 hF hnn d
  obtain ⟨-, h3, -, -, -, -⟩ := main_valuation_bound_under_swap hL u hu S q0 q hB hF0 hF ideal_restriction_norm_bound hnn height_zero_one_bound h_bound_24 hres
  have h_weight_bound_28 : S.w d (u 1) < S.w d (u 3) :=
    valuation_strict_order_preserving S d _ _ (by rw [← height_zero_one_bound, h3]; exact h_bound_24)
  have h_weight_decrease : S.w d (u 0) = S.w d (u 1) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hd; exact absurd hd (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hd; exact absurd (hd.trans h) (lt_irrefl _)
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq; rw [Fin.sum_univ_four] at h; linear_combination h
  have h_w_sum_lt_norm : S.w d (u 2) = S.w d (u 3) := by
    have hlt : S.w d (u 2 + u 3) < S.w d (u 3) := by
      rw [hsum, Valuation.map_neg]; exact hd.trans h_weight_bound_28
    rcases lt_trichotomy (S.w d (u 2)) (S.w d (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hlt; exact absurd (hlt.trans h) (lt_irrefl _)
  have hnA : norm_sup (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · unfold norm_sup; apply Finset.sup_le; intro i _
      fin_cases i <;> simp [h_weight_decrease, h_w_sum_lt_norm, h_weight_bound_28.le]
    · unfold norm_sup; exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio (S.w d) u = S.w d (u 1) / S.w d (u 3) := by
    unfold min_pair_ratio; rw [hnA, h_weight_decrease, h_w_sum_lt_norm, max_self, max_self, min_eq_left h_weight_bound_28.le]
  have hep : pp D (S.w d) u 1 3 ≤ pair_sup D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (1, 3))
  have hpp : S.w d (u 1) * S.w d (u 3) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 / S.w d (u 3) ^ 2 ≤
      pair_sup D (S.w d) u := by
    refine le_trans (le_of_eq ?_) hep
    unfold pp; rw [hnA]; simp only [map_mul, map_pow]
  have h_last_intro_2 : witt_congruence_pair D (S.w d) u := ⟨admissible_norm_eq, hd, hd.trans h_weight_bound_28⟩
  have hjs : case_bound D (S.w d) (S.δ d) u = S.w d (u 1) * S.w d (u 1) * S.w d (u 3) * S.w d (u 3) *
      (S.w d (u 0 + u 1) * S.w d (delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) /
        (S.w d (u 1) * S.w d (u 3))) ^ 7 * S.w d (u 3) ^ 3 := by
    unfold case_bound; rw [ite_cond_eq_true _ _ (eq_true h_last_intro_2), sum_ratio_term, Fin.prod_univ_four, hnA]
    simp only [map_mul, map_div₀, map_pow, h_weight_decrease, h_w_sum_lt_norm]
  have ha : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hb : S.w d (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  rw [h_matrix_eq]; unfold key_bound
  refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  exact valuation_power_inequality_value_group_construction_and_ordering (S.w d (u 1)) (S.w d (u 3)) (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
    (S.w d (u 0 + u 1)) (S.w d (delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3))) _ _ _
    ha hN hb v_le_bound_expr eval2_homogeneous_scaling_compatible_embedding_lifting hpp hjs

end loc_implies_order_degree_sub_flat

theorem loc_implies_order_degree_sub_flat : loc_implies_order_degree_sub_flat_consequence := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF ideal_restriction_norm_bound hnn
  have h_axioms_conj := hL.2.1
  have h0 : S.base_valuation 2 < 1 := (loc_implies_order_degree_sub_flat.second_derivative_bound S).1
  have hS0 := h_axioms_conj K F D u hu S.base_valuation S.δ0 q0 h0 S.alpha_idempotent_on_projection hF0
  have hcont : ∀ d, log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) :=
    hL.2.2.1 K F D u hu S q0 q hB hF0 hF
  have hfin : (∃ X : F, S.base_valuation X = total_rank_sum D S.base_valuation S.δ0 u ∧ ∀ d, S.w d X ≤ total_rank_sum D (S.w d) (S.δ d) u) →
      Sub u S := by
    rintro ⟨X, h_log_height_nonneg_3, h_deriv_continuous⟩
    exact (loc_implies_order_degree_sub_flat.sub_valuation_criterion u S X hS0.1 h_log_height_nonneg_3 hcont h_deriv_continuous).1
  have h_nonneg_admissible : ∀ v : Fin 4 → F, sub_equiv_inductive D v → main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 v → cross_pair_norm D S.base_valuation v < pair_sup D S.base_valuation v →
      S.base_valuation (v 0) = S.base_valuation (v 1) → S.base_valuation (v 0) < norm_sup S.base_valuation v →
      (∀ c : K, ¬ S.base_valuation (v 0 / v 1 - algebraMap K F c) < 1) →
      S.base_valuation ((derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) = total_rank_sum D S.base_valuation S.δ0 v ∧
      ∀ d, S.w d ((derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) ≤
        total_rank_sum D (S.w d) (S.δ d) v := by
    intro v boolean_component_weight hlv norm_sq_le_bound height_zero_one_bound h_bound_24 hres
    refine ⟨(loc_implies_order_degree_sub_flat.main_valuation_bound_under_swap hL v boolean_component_weight S q0 q hB hF0 hF hlv norm_sq_le_bound height_zero_one_bound h_bound_24 hres).2.2.2.2.2,
      fun d => ?_⟩
    by_cases hd : S.w d (v 0 + v 1) < S.w d (v 1)
    · exact loc_implies_order_degree_sub_flat.valuation_final_bound hL v boolean_component_weight S q0 q hB hF0 hF hlv norm_sq_le_bound height_zero_one_bound h_bound_24 hres d hd
        (loc_implies_order_degree_sub_flat.valuation_inequality_step_value_group_construction_and_ordering hL v boolean_component_weight S q0 q hB hF0 hF hlv norm_sq_le_bound height_zero_one_bound h_bound_24 hres d hd)
    · exact loc_implies_order_degree_sub_flat.directional_valuation_bound hL v boolean_component_weight S q0 q hB hF0 hF hlv norm_sq_le_bound height_zero_one_bound h_bound_24 hres d hd
  have h_smul_in_poly : ∀ v : Fin 4 → F, sub_equiv_inductive D v → main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 v → cross_pair_norm D S.base_valuation v < pair_sup D S.base_valuation v →
      ¬ witt_congruence_pair D S.base_valuation v → max (S.base_valuation (v 0)) (S.base_valuation (v 1)) < norm_sup S.base_valuation v →
      ∃ X : F, S.base_valuation X = total_rank_sum D S.base_valuation S.δ0 v ∧ ∀ d, S.w d X ≤ total_rank_sum D (S.w d) (S.δ d) v := by
    intro v boolean_component_weight hlv norm_sq_le_bound hN h12
    by_cases hb : S.base_valuation (v 0) = S.base_valuation (v 1) ∧ S.base_valuation (v 0) < norm_sup S.base_valuation v ∧
        ∀ c : K, ¬ S.base_valuation (v 0 / v 1 - algebraMap K F c) < 1
    · exact ⟨_, h_nonneg_admissible v boolean_component_weight hlv norm_sq_le_bound hb.1 hb.2.1 hb.2.2⟩
    · exact loc_implies_order_degree_sub_flat.existence_of_solution_with_valuation_bounds_alternate hL v boolean_component_weight S q0 q hB hF0 hF hlv norm_sq_le_bound hN h12 hb
  refine ⟨?_, fun hfl height_zero_one_bound h_bound_24 hres d => ?_⟩
  · by_cases hN : witt_congruence_pair D S.base_valuation u
    · exact hfin (loc_implies_order_degree_sub_flat.existence_of_solution_with_valuation_bounds hL u hu S q0 q hB hF0 hF ideal_restriction_norm_bound hnn hN)
    rcases loc_implies_order_degree_sub_flat.valuation_max_split hL u hu S q0 q hB hF0 hF ideal_restriction_norm_bound hnn hN with h12 | im_lower_bound_relaxation
    · exact hfin (h_smul_in_poly u hu ideal_restriction_norm_bound hnn hN h12)
    obtain ⟨h_main_agr_result, h_w_sigma_zero⟩ := loc_implies_order_degree_sub_flat.swap_02_13_preserves_all_quantities hL u hu S q0 hF0
    have h_perm_eighth := loc_implies_order_degree_sub_flat.perm_preserves_eighth_power_condition hu (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
    obtain ⟨hnA, hnn', hep, hNe⟩ := h_w_sigma_zero S.base_valuation
    obtain ⟨X, h_log_height_nonneg_3, h_deriv_continuous⟩ := h_smul_in_poly _ h_perm_eighth (h_main_agr_result ideal_restriction_norm_bound) (by rw [hnn', hep]; exact hnn)
      (by rw [hNe]; exact hN) (by simp only [Function.comp_apply, s0, s1, hnA]; exact im_lower_bound_relaxation)
    refine hfin ⟨X, ?_, fun d => ?_⟩
    · rw [h_log_height_nonneg_3]; exact hS0.2.1 _
    · have hd := (h_axioms_conj K F D u hu (S.w d) (S.δ d) (q d) (loc_implies_order_degree_sub_flat.derivative_component_bound S d) (S.ap d)
        (hF d)).2.1 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
      rw [← hd]; exact h_deriv_continuous d
  · obtain ⟨h_log_height_nonneg_3, h_deriv_continuous⟩ := h_nonneg_admissible u hu ideal_restriction_norm_bound hnn height_zero_one_bound h_bound_24 hres
    have h := (loc_implies_order_degree_sub_flat.sub_valuation_criterion u S _ hS0.1 h_log_height_nonneg_3 hcont h_deriv_continuous).2 hfl d
    rw [map_pow, loc_implies_order_degree_sub_flat.residue_pow] at h
    push_cast at h
    omega

end bounded_height_framework.valuation_dichotomy_main
