import Proofs.sieve_bilinear_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open NumberField height_bound_monomial_system

private theorem card_subsets_bounded_by_j_le_pow (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_subsets_bounded_by_j_le_pow r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem small_finset_cardinality_bound (m r : ℕ) : Fintype.card (small_finset m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (small_finset m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_subsets_bounded_by_j_le_pow r m

private theorem sum_update_swap {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sum_subtype_le_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem coprime_weight_inl_inl {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜) : sum_elim_weight w w' (.inl α) (.inl l) = w α l := rfl

private theorem coprime_weight_inl_inr {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜') : sum_elim_weight w w' (.inl α) (.inr l) = 0 := rfl

private theorem coprime_weight_inr_inl {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜) : sum_elim_weight w w' (.inr α) (.inl l) = 0 := rfl

private theorem coprime_weight_inr_inr {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜') : sum_elim_weight w w' (.inr α) (.inr l) = w' α l := rfl

private theorem sum_weight_times_integer_equals_integer_times_weight {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {ℓ H T : ℝ} (Φ : adapted_matrix_structure s m ℓ H T) (I : high_rank_index_type Φ) (N : ℤ) (c : Finset (Fin r) → ℤ) :
    ∑ J, filtered_sum_element Φ I J * ((N * c J : ℤ) : 𝓞 F) = N * matrix_coefficient_sum s Φ.g I.1 c := by
  simp only [filtered_sum_element, matrix_coefficient_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1000000 in
theorem prop_implication_a_main_estimates_and_descent_2 : prop_implication_a_main_estimates_and_descent_3 := by
  intro h_intro_var_20 h_main_14 A n L hL H T G c₀ hF j hj C iC h_alg_c ω z o c D h_n_ne_zero_2 hz ho hD hc hS
  have lower_bound_u : 100 ≤ L.U := hL.U_at_least_100.1
  have hn : 0 < n := hL.U_at_least_100.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have l_le_l_plus_kq : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have h_encard_le : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have h_height_nonneg_4 : 4 * H ≤ L.J := hF.size.1
  have nonneg_l : 0 ≤ G.ℓ := G.weight.1
  have ell_r_le_ell_r : G.ℓ * G.r ≤ H := G.weight.2
  have fiber_count_indexed : 100 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) ≤ L.U :=
    le_trans (le_of_eq (by ring)) hF.count.2
  have hc' : c ≤ 40 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) := le_trans hc (le_of_eq (by ring))
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast lower_bound_u
  have extension_defect : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have h_alg_indep_apply : 0 ≤ H := le_trans (mul_nonneg nonneg_l (Nat.cast_nonneg _)) ell_r_le_ell_r
  have hP0 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h_aeval_in_p_2 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have h_remaining_assumption : (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ hn
  have bound_on_l : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by omega)
  have hQ : n * (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by
    have h1 : n * (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n * (n * (c₀ + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (le_of_eq (by ring))
  have eval_sum_result_2 : 10 * n * (G.r + 1) ^ n = 10 * (n * (G.r + 1) ^ n) := by ring
  have hK : Fintype.card (small_finset (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (small_finset_cardinality_bound (j + 1) G.r).trans (Nat.pow_le_pow_right (by omega) hj)
  have h_rank_plus_one : G.r + 1 ≤ L.U := by omega
  have ball_subset_x : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast h_rank_plus_one
  have h_hundred_le_pow : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ extension_defect (by norm_num)
  have power_inequality_2 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ extension_defect (by norm_num)
  have h_pow_cubic_bound : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ extension_defect (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hx1 : L.x ≤ L.U * L.x := by nlinarith
  have hundred_ux_bound : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right h_hundred_le_pow hx0; linarith
  have h_ineq_3 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right power_inequality_2 hx0; linarith
  have h_cubic_le_sextic : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right h_pow_cubic_bound hx0; linarith
  have j_squared_eq_neg_one : 0 ≤ L.J := by linarith
  set Φ := G.flag j hj with hΦ
  set full_step_window_sub : Finset (Fin G.r) → ℝ := adjusted_value L.J (G.ℓ + 4 * L.x) with h_step_window
  have hgr : ∀ I : Finset (Fin G.r), 5 * L.x + (L.U : ℝ) ^ 15 * L.x ≤ full_step_window_sub I ∧ full_step_window_sub I ≤ L.J := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI nonneg_l) ell_r_le_ell_r
    have h2 : L.x * I.card ≤ L.x * L.U :=
      mul_le_mul_of_nonneg_left (by linarith) hx0
    have h3 : 0 ≤ G.ℓ * I.card := mul_nonneg nonneg_l (Nat.cast_nonneg _)
    have h4 : 0 ≤ L.x * I.card := mul_nonneg hx0 (Nat.cast_nonneg _)
    have he : full_step_window_sub I = L.J - G.ℓ * I.card - 4 * (L.x * I.card) := by
      simp only [h_step_window, adjusted_value]; ring
    rw [he]
    constructor <;> nlinarith
  have h_x_le_cubic : 5 * L.x ≤ L.J := by
    have := (hgr ∅).1; have := (hgr ∅).2; nlinarith
  set W : high_rank_index_type Φ ⊕ Unit → Finset (Fin G.r) ⊕ C → A.computable_with_exp_bound := sum_elim_weight (filtered_sum_element Φ) fun _ : Unit => ω
    with hW
  set off_diagonal_block : Finset (Fin G.r) ⊕ C → ℝ := Sum.elim full_step_window_sub z with z_decomposition
  have h_det_norm_lower_bound : ∀ l, L.x ≤ off_diagonal_block l := by
    rintro (I | b)
    · have := (hgr I).1
      have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
      show L.x ≤ full_step_window_sub I
      linarith
    · exact hz b
  have h_tsum_change : Fintype.card (Finset (Fin G.r) ⊕ C) + 2 ≤ L.N := by
    rw [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]; omega
  let M : ℕ := Finset.univ.sup (fun I : high_rank_index_type Φ => Φ.rank I.1) + 1
  have hM : ∀ I : high_rank_index_type Φ, Φ.rank I.1 < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun I : high_rank_index_type Φ => Φ.rank I.1) (Finset.mem_univ I))
  let rk : high_rank_index_type Φ ⊕ Unit → ℕ := Sum.elim (fun I => Φ.rank I.1) fun _ => M
  let ord : (high_rank_index_type Φ → ℕ) → high_rank_index_type Φ ⊕ Unit → ℕ := fun p => Sum.elim p fun _ => o
  let S₀ : ℕ := ∑ I : high_rank_index_type Φ, complement_cardinality Φ I
  have h_regulator_bound : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : high_rank_index_type Φ, n := Finset.sum_le_sum fun I _ =>
          (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj)
      _ = Fintype.card (high_rank_index_type Φ) * n := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hK) le_rfl
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  let f_small_finset : (high_rank_index_type Φ → ℕ) → ℝ := fun p =>
    D + ∑ I, (p I : ℝ) * (full_step_window_sub I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ)
  let target_value_selector : (high_rank_index_type Φ → ℕ) → ℕ := fun p => c + 7 * (S₀ - ∑ I, p I)
  have h_vanishing_implies : ∀ (a : ℕ) (p : high_rank_index_type Φ → ℕ), ∑ I, p I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord p β.1 ≤ S₀ + o := by
    intro a p hp
    refine (sum_subtype_le_sum (fun β => a ≤ rk β) (ord p)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have h_sum_bound_13 : ∀ p : high_rank_index_type Φ → ℕ, ∑ I, p I ≤ S₀ → 4 * |f_small_finset p| ≤ L.U * L.J := by
    intro p hp
    have valuation_subring_integral_2 : 0 ≤ ∑ I, (p I : ℝ) * (full_step_window_sub I.1.1 - 5 * L.x) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        have := (hgr I.1.1).1
        have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
        linarith)
    have analytic_approx : ∑ I, (p I : ℝ) * (full_step_window_sub I.1.1 - 5 * L.x) ≤ (S₀ : ℝ) * L.J := by
      calc ∑ I, (p I : ℝ) * (full_step_window_sub I.1.1 - 5 * L.x) ≤ ∑ I, (p I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(hgr I.1.1).2]) (Nat.cast_nonneg _)
        _ = ((∑ I, p I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ (S₀ : ℝ) * L.J := by gcongr
    have iterated_tower_bounds_2 : 5 * L.x * (S₀ : ℝ) ≤ L.J * S₀ := mul_le_mul_of_nonneg_right h_x_le_cubic (Nat.cast_nonneg _)
    have hnum : ((4 * n + 8 * S₀ : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * n + 8 * S₀ ≤ L.U)) j_squared_eq_neg_one
    push_cast at hnum
    have algebra_map_prod := abs_le.1 hD
    have bound_monotone_exponent : f_small_finset p ≤ L.U * L.J / 4 := by simp only [f_small_finset]; nlinarith
    have hlo : -(L.U * L.J / 4) ≤ f_small_finset p := by simp only [f_small_finset]; nlinarith
    have := abs_le.2 ⟨hlo, bound_monotone_exponent⟩
    linarith
  have sieve_card_bound : ∀ (a : ℕ) (p : high_rank_index_type Φ → ℕ), (∀ I, p I ≤ n) → ∑ I, p I ≤ S₀ →
      L.parameter_constraints_main_result_estimates off_diagonal_block (fun β : {β // a ≤ rk β} => ord p β.1) (f_small_finset p) (target_value_selector p) := by
    intro a p hle hp
    refine ⟨by omega, h_det_norm_lower_bound, ?_, ?_, h_sum_bound_13 p hp, ?_⟩
    · rintro ⟨I | ⟨⟩, _⟩
      · exact hle I
      · exact ho
    · have := h_vanishing_implies a p hp
      omega
    · have : target_value_selector p ≤ c + 7 * S₀ := by simp only [target_value_selector]; omega
      omega
  have house_one_le_one_house_function_and_theta_polynomials : log_house (1 : A.computable_with_exp_bound) ≤ L.J := by
    have h : log_house (1 : 𝓞 A.F) = 0 := by
      unfold height_bound_monomial_system.log_house
      have h1 : ((1 : 𝓞 A.F) : A.F) = ((1 : ℤ) : A.F) := by simp
      rw [h1, house_intCast]
      simp
    rw [h]; exact j_squared_eq_neg_one
  have reduce_polynomial_identity_to_S : ∀ (a : ℕ) (I : high_rank_index_type Φ) (p : high_rank_index_type Φ → ℕ), Φ.rank I.1 = a → p I ≠ 0 →
      (∀ I', Φ.rank I'.1 < a → p I' = 0) → (∀ I', p I' ≤ n) → ∑ I', p I' ≤ S₀ →
      L.adelic_transcendence_setup off_diagonal_block (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (f_small_finset p) (target_value_selector p) →
      L.adelic_transcendence_setup off_diagonal_block (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update p I (p I - 1)) β.1)
        (f_small_finset (Function.update p I (p I - 1))) (target_value_selector (Function.update p I (p I - 1))) := by
    intro a I p h_deriv_intbl hI0 ideal_restriction_norm_bound hle hsum hSp
    let α : {β // a ≤ rk β} := ⟨Sum.inl I, show a ≤ Φ.rank I.1 by omega⟩
    have h_r_bound_le_qy : (L.U : ℝ) ^ 15 * L.x ≤ full_step_window_sub I.1.1 - 5 * L.x := by linarith [(hgr I.1.1).1]
    have h_bound_plus_kappa : full_step_window_sub I.1.1 - 5 * L.x ≤ 2 * L.J := by linarith [(hgr I.1.1).2]
    have norm_bound_exp : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (full_step_window_sub I.1.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) ⊕ C → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (off_diagonal_block l)) ∧
          ∀ β : {β // a ≤ rk β}, submodule_2 (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.computable_with_exp_bound) * 1 else 0 := by
      intro N hN
      obtain ⟨color_branch_selection, -, h_bounded_height_12, h_pow_bound_8, h_s_c_ne_zero⟩ := Φ.shift I.1
      refine ⟨Sum.elim (fun J => N * color_branch_selection J) fun _ => 0, ?_, ?_⟩
      · rintro (J | b)
        · show |((N * color_branch_selection J : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (full_step_window_sub J)
          have h_applied_16 := h_s_c_ne_zero J
          push_cast
          rw [abs_mul]
          by_cases left_kernel_of_one_minus_eps : J.card = I.1.1.card
          · rw [if_pos left_kernel_of_one_minus_eps] at h_applied_16
            have h1 : |(color_branch_selection J : ℝ)| ≤ 1 := by exact_mod_cast h_applied_16
            have h_window_eq : full_step_window_sub J = full_step_window_sub I.1.1 := by simp only [h_step_window, adjusted_value, left_kernel_of_one_minus_eps]
            calc |(N : ℝ)| * |(color_branch_selection J : ℝ)| * Real.exp (5 * L.x)
                ≤ Real.exp (full_step_window_sub I.1.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
              _ = Real.exp (full_step_window_sub J) := by
                rw [h_window_eq, mul_one, ← Real.exp_add]
                congr 1
                ring
          · rw [if_neg left_kernel_of_one_minus_eps] at h_applied_16
            have h0 : color_branch_selection J = 0 := abs_nonpos_iff.1 h_applied_16
            simp only [h0, Int.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
        · show |((0 : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z b)
          simp only [Int.cast_zero, abs_zero, zero_mul]
          positivity
      · have height_bound_bilinear : ∀ I' : high_rank_index_type Φ, submodule_2 W (Sum.inl I') (Sum.elim (fun J => N * color_branch_selection J) fun _ => 0) =
            N * matrix_coefficient_sum G.s Φ.g I'.1 color_branch_selection := by
          intro I'
          simp only [submodule_2, Fintype.sum_sum_type, hW, coprime_weight_inl_inl, coprime_weight_inl_inr,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact sum_weight_times_integer_equals_integer_times_weight Φ I' N color_branch_selection
        rintro ⟨I' | ⟨⟩, hβ⟩
        · change submodule_2 W (Sum.inl I') _ = _
          rw [height_bound_bilinear]
          by_cases complex_structure_sq : I' = I
          · subst complex_structure_sq
            rw [if_pos rfl, h_bounded_height_12]
          · have kernel_nonzero : α ≠ ⟨Sum.inl I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inl.injEq] at this
              exact complex_structure_sq this.symm
            rw [if_neg kernel_nonzero]
            have hlt : Φ.rank I.1 < Φ.rank I'.1 := by
              have h1 : a ≤ Φ.rank I'.1 := hβ
              have h2 : Φ.rank I'.1 ≠ Φ.rank I.1 := fun h =>
                complex_structure_sq (Subtype.ext (Φ.rank_inj h))
              omega
            rw [h_pow_bound_8 I'.1 hlt, mul_zero]
        · have kernel_nonzero : α ≠ ⟨Sum.inr (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          rw [if_neg kernel_nonzero]
          change submodule_2 W (Sum.inr ()) _ = 0
          simp only [submodule_2, Fintype.sum_sum_type, hW, coprime_weight_inr_inl, coprime_weight_inr_inr,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
    have h_ideal_restriction_norm := h_intro_var_20 L hL hF.base.1 off_diagonal_block (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord p β.1) α 1 (full_step_window_sub I.1.1 - 5 * L.x) (f_small_finset p) (target_value_selector p)
      (sieve_card_bound a p hle hsum) h_tsum_change (by have := h_vanishing_implies a p hsum; omega) hI0 one_ne_zero house_one_le_one_house_function_and_theta_polynomials h_r_bound_le_qy h_bound_plus_kappa
      norm_bound_exp hSp
    have add_order_eq_n : Function.update (fun β : {β // a ≤ rk β} => ord p β.1) α
        ((fun β : {β // a ≤ rk β} => ord p β.1) α - 1) =
        fun β => ord (Function.update p I (p I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with I' | ⟨⟩
      · by_cases complex_structure_sq : I' = I
        · subst complex_structure_sq
          simp [α, ord]
        · have kernel_nonzero : (⟨Sum.inl I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inl.injEq] at this
            exact complex_structure_sq this
          rw [Function.update_of_ne kernel_nonzero]
          simp [ord, Function.update_of_ne complex_structure_sq]
      · have kernel_nonzero : (⟨Sum.inr (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne kernel_nonzero]
        rfl
    rw [add_order_eq_n] at h_ideal_restriction_norm
    have hs1 := sum_update_swap p I (p I - 1) (fun k _ => k)
    have pfaffian_as_determinant_of_submatrix := sum_update_swap p I (p I - 1) (fun k I' => (k : ℝ) * (full_step_window_sub I'.1.1 - 5 * L.x))
    have hcast : ((p I - 1 : ℕ) : ℝ) = (p I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at pfaffian_as_determinant_of_submatrix
    refine ((h_main_14 L hL _ _ _ _ _).2 h_ideal_restriction_norm).1 _ _ ?_ ?_
    · simp only [f_small_finset]
      linarith
    · simp only [target_value_selector]
      omega
  let Inv : ℕ → (high_rank_index_type Φ → ℕ) → Prop := fun a p =>
    (∀ I', Φ.rank I'.1 < a → p I' = 0) ∧ (∀ I', p I' ≤ n) ∧ ∑ I', p I' ≤ S₀ ∧
      L.adelic_transcendence_setup off_diagonal_block (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (f_small_finset p) (target_value_selector p)
  have h_rank_inv_prop : ∀ a I p, Φ.rank I.1 = a → p I ≠ 0 → Inv a p →
      Inv a (Function.update p I (p I - 1)) := by
    rintro a I p h_deriv_intbl hI0 ⟨ideal_restriction_norm_bound, hle, hsum, hSp⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, reduce_polynomial_identity_to_S a I p h_deriv_intbl hI0 ideal_restriction_norm_bound hle hsum hSp⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact ideal_restriction_norm_bound I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_update_swap p I (p I - 1) (fun k _ => k)
      omega
  have tower_growth_result : ∀ a I (k : ℕ) p, Φ.rank I.1 = a → p I = k → Inv a p →
      Inv a (Function.update p I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro p _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro p h_deriv_intbl hk h
      have h1 := h_rank_inv_prop a I p h_deriv_intbl (by omega) h
      have h2 := ih _ h_deriv_intbl (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  have init : Inv 0 (complement_cardinality Φ) := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I =>
      (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj), le_rfl, ?_⟩
    have h0 := ((h_main_14 L hL _ _ _ _ _).2 hS).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hD0 : D + weighted_index_sum Φ full_step_window_sub ≤ f_small_finset (complement_cardinality Φ) := by
      have h1 : ∑ I : high_rank_index_type Φ, (complement_cardinality Φ I : ℝ) * full_step_window_sub I.1.1 =
          ∑ I : high_rank_index_type Φ, (complement_cardinality Φ I : ℝ) * (full_step_window_sub I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ) := by
        simp only [S₀]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [f_small_finset, weighted_index_sum]
      linarith
    exact ((h_main_14 L hL _ _ _ _ _).2 h0).1 _ _ hD0 (Nat.le_add_right _ _)
  have hout : ∀ a, a ≤ M → ∃ p, Inv a p := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨complement_cardinality Φ, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨p', hp', hzero'⟩ : ∃ p', Inv a p' ∧ ∀ I, Φ.rank I.1 = a → p' I = 0 := by
        by_cases hex : ∃ I : high_rank_index_type Φ, Φ.rank I.1 = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, tower_growth_result a I _ p hI rfl hp, fun I' hI' => ?_⟩
          have : I' = I := Subtype.ext (Φ.rank_inj (hI'.trans hI.symm))
          subst this
          simp
        · exact ⟨p, hp, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨ideal_restriction_norm_bound, hle, hsum, hSp⟩ := hp'
      refine ⟨p', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact ideal_restriction_norm_bound I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((h_main_14 L hL _ _ _ _ _).2 hSp).2.2.2.1 f hf ?_
        rintro ⟨I | ⟨⟩, hβ⟩ hnr
        · by_cases h : a + 1 ≤ Φ.rank I.1
          · exact absurd ⟨⟨Sum.inl I, h⟩, rfl⟩ hnr
          · have : a ≤ Φ.rank I.1 := hβ
            exact hzero' I (by omega)
        · exact absurd ⟨⟨Sum.inr (), show a + 1 ≤ M by omega⟩, rfl⟩ hnr
  obtain ⟨p, ideal_restriction_norm_bound, hle, hsum, hSp⟩ := hout M le_rfl
  have hp0 : ∀ I, p I = 0 := fun I => ideal_restriction_norm_bound I (hM I)
  let lift_to_zmod_p_pow : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inr (), le_rfl⟩
  have hfin := ((h_main_14 L hL _ _ _ _ _).2 hSp).2.2.2.1 lift_to_zmod_p_pow (fun _ _ _ => rfl) (by
    rintro ⟨I | ⟨⟩, hβ⟩ hnr
    · exact hp0 I
    · exact absurd ⟨(), rfl⟩ hnr)
  have cl_plus_aj_bound := ((h_main_14 L hL _ _ _ _ _).2 hfin).2.1
  have h_sum_le_l : ∑ _α : Unit, o ≤ L.U := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_homogeneous_4 := ((h_main_14 L hL _ _ _ _ _).2 cl_plus_aj_bound).2.2.2.2.1 (Sum.inr : C → Finset (Fin G.r) ⊕ C)
    (fun _ : Unit => ω) Sum.inr_injective (fun _ v => by
      simp only [Function.comp, lift_to_zmod_p_pow, submodule_2, Fintype.sum_sum_type, hW, coprime_weight_inr_inl,
        coprime_weight_inr_inr, zero_mul, Finset.sum_const_zero, zero_add])
    h_det_norm_lower_bound (by omega) (fun _ => ho) h_sum_le_l
  refine ((h_main_14 L hL _ _ _ _ _).2 h_homogeneous_4).1 _ _ ?_ ?_
  · have ring_hom_row_transfer_2 : ((5 * S₀ : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 5 * S₀ ≤ L.U)
    push_cast at ring_hom_row_transfer_2
    have h1 : 5 * L.x * (S₀ : ℝ) ≤ L.U * L.x :=    by nlinarith
    simp only [f_small_finset, hp0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · have h1 : target_value_selector p ≤ c + 7 * S₀ := by simp only [target_value_selector]; omega
    omega

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
