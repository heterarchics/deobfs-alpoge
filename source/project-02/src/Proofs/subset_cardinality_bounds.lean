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

set_option maxHeartbeats 1000000 in
theorem condition_g_holds_main_estimates_and_descent_3 : condition_g := by
  intro h_intro_54 h_intro_var_20 h_main_14 A n L hL H T G c₀ hF j hj
  have lower_bound_u : 100 ≤ L.U := hL.U_at_least_100.1
  have hn : 0 < n := hL.U_at_least_100.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have l_le_l_plus_kq : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have h_encard_le : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have h_height_nonneg_4 : 4 * H ≤ L.J := hF.size.1
  have nonneg_l : 0 ≤ G.ℓ := G.weight.1
  have ell_r_le_ell_r : G.ℓ * G.r ≤ H := G.weight.2
  have fiber_count_indexed : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hj1 : j + 1 ≤ n := hj
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast lower_bound_u
  have extension_defect : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have h_alg_indep_apply : 0 ≤ H := le_trans (mul_nonneg nonneg_l (Nat.cast_nonneg _)) ell_r_le_ell_r
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h_aeval_in_p_2 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have h_mem_p : (G.r + 1) ^ (j + 1) ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj1
  have hK : Fintype.card (small_finset (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (small_finset_cardinality_bound (j + 1) G.r).trans h_mem_p
  have h_rank_plus_one : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := h_aeval_in_p_2
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := fiber_count_indexed
  have ball_subset_x : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast h_rank_plus_one
  have h_remaining_assumption : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ fiber_count_indexed
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have bound_on_l : 24 * (n * (G.r + 1) ^ n) ≤ L.U := by rw [← mul_assoc]; exact h_remaining_assumption
  have hnn : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by positivity)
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
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have lx_le : L.x ≤ L.U * L.x := by nlinarith
  have hundred_ux_bound : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right h_hundred_le_pow hx0; linarith
  have h_ineq_3 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right power_inequality_2 hx0; linarith
  have h_cubic_le_sextic : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right h_pow_cubic_bound hx0; linarith
  have j_squared_eq_neg_one : 0 ≤ L.J := by nlinarith
  have h_continuous_4 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := h_intro_54 L hL G c₀ hF Finset.univ 0 (j + 1) (by rw [h_continuous_4]; omega) hj1
  rw [h_continuous_4] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let row_at_label : Unit ⊕ small_finset (j + 1) G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective row_at_label := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [row_at_label, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [row_at_label, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range row_at_label →
      j + 1 - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [row_at_label, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have height_bound_bilinear := ((h_main_14 L hL _ _ _ _ _).2 tree).2.2.2.1 row_at_label hrows house_zero_eq_zero_house_function_and_theta_polynomials
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let between_points_inequality : Unit ⊕ small_finset (j + 1) G.r → Finset (Fin G.r) → A.computable_with_exp_bound :=
    fun β J => subset_product_2 G.s (row_at_label β).1 J
  let S₀ : ℕ := ∑ I : small_finset (j + 1) G.r, (j + 1 - I.1.card)
  have h_regulator_bound : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : small_finset (j + 1) G.r, (j + 1) := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (small_finset (j + 1) G.r) * (j + 1) := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj1
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have upper_bound_le : j + 1 + S₀ + 2 * n ≤ L.U := by omega
  have h_sum_eq_4 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ row_at_label) β
      = j + 1 + S₀ := by
    simp [Fintype.sum_sum_type, row_at_label, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have h_submodule_lower_bound : ∀ I : Finset (Fin G.r), L.J - H - 4 * (L.U * L.x) ≤ adjusted_value L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI nonneg_l) ell_r_le_ell_r
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold adjusted_value
    nlinarith
  have submodule_pi_bound_2 : ∀ I : Finset (Fin G.r), adjusted_value L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have : 0 ≤ (G.ℓ + 4 * L.x) * (I.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    unfold adjusted_value
    linarith
  have h_det_norm_lower_bound : ∀ I : Finset (Fin G.r), L.x ≤ adjusted_value L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have := h_submodule_lower_bound I
    linarith
  have h_homogeneous_4 := ((h_main_14 L hL _ _ _ _ _).2 height_bound_bilinear).2.2.2.2.1 vars between_points_inequality
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold submodule_2
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => h_det_norm_lower_bound I.1) hcard (fun β => (Nat.sub_le _ _).trans hj1)
    (by rw [h_sum_eq_4]; omega)

  let fl := G.flag j hj
  let type_g : Matrix (Unit ⊕ small_finset (j + 1) G.r) (Unit ⊕ small_finset (j + 1) G.r) A.computable_with_exp_bound :=
    Matrix.fromBlocks 1 0 0 fl.g
  have det_bound_divisibility : type_g.det = fl.g.det := by
    simp [type_g, Matrix.det_fromBlocks_zero₂₁]
  have h_scalar_det_zero : type_g.det ≠ 0 := by rw [det_bound_divisibility]; exact fl.unit.ne_zero
  have h_det_bound_3 : cone_height type_g.det ≤ L.J := by
    rw [det_bound_divisibility]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : negation_vector (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [negation_vector, h]
    simp only [cone_height, h1, zero_div]
    exact j_squared_eq_neg_one
  have affine_map_nonzero : ∀ β β', type_g β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ row_at_label) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ row_at_label) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [type_g] at h
    · simp [type_g] at h
    · have := fl.adapted I I' (by simpa [type_g] using h)
      simp only [Function.comp, row_at_label, Sum.elim_inr]
      omega
  have h_affine_intertwine := ((h_main_14 L hL _ _ _ _ _).2 h_homogeneous_4).2.2.1 type_g (fun β => (Nat.sub_le _ _).trans hj1)
    h_scalar_det_zero h_det_bound_3 affine_map_nonzero h_det_norm_lower_bound (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := type_g * Matrix.of between_points_inequality
  let off_diagonal_block : Finset (Fin G.r) → ℝ := adjusted_value L.J (G.ℓ + 4 * L.x)
  have h_w_nonneg : ∀ J, W (Sum.inl ()) J = subset_product_2 G.s ∅ J := by
    intro J
    simp [W, type_g, between_points_inequality, row_at_label, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, submodule_2 W (Sum.inl ()) v = gen_element_of_index_schanuel_main_existence G.s v := by
    intro v
    simp only [submodule_2, gen_element_of_index_schanuel_main_existence, h_w_nonneg]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, submodule_2 W (Sum.inr I) v = matrix_coefficient_sum G.s fl.g I v := by
    intro I v
    simp only [submodule_2, matrix_coefficient_sum, W, type_g, between_points_inequality, row_at_label, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_unique : ∀ (I : high_rank_index_type fl) J, W (Sum.inr I.1) J = filtered_sum_element fl I J := by
    intro I J
    simp [W, type_g, between_points_inequality, row_at_label, filtered_sum_element, Matrix.mul_apply, Fintype.sum_sum_type]

  let rk : Unit ⊕ small_finset (j + 1) G.r → ℕ := Sum.elim (fun _ => fl.cut) fl.rank
  let ord : (small_finset (j + 1) G.r → ℕ) → Unit ⊕ small_finset (j + 1) G.r → ℕ :=
    fun o => Sum.elim (fun _ => j + 1) o
  let f_small_finset : (small_finset (j + 1) G.r → ℕ) → ℝ := fun o => (j + 1) * L.J + ∑ I, (o I : ℝ) * off_diagonal_block I.1
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ (j + 1) - 3 + 1 + 1
  let target_value_selector : (small_finset (j + 1) G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have n_gr_pow_le_u : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast bound_on_l
  have j_plus_one_le : (j : ℝ) + 1 ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hj1.trans hnn
  have h_sum_bound_13 : ∀ o : small_finset (j + 1) G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |f_small_finset o| ≤ L.U * L.J := by
    intro o ho
    have h_log_height_nonneg_2 : 0 ≤ ∑ I, (o I : ℝ) * off_diagonal_block I.1 := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (hx0.trans (h_det_norm_lower_bound _))
    have h_q_plus_one_bound : ∑ I, (o I : ℝ) * off_diagonal_block I.1 ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := by
      calc ∑ I, (o I : ℝ) * off_diagonal_block I.1 ≤ ∑ I, (o I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (submodule_pi_bound_2 _) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := by
            gcongr
            exact_mod_cast ho.trans h_regulator_bound
    have hD0 : 0 ≤ f_small_finset o := by
      simp only [f_small_finset]
      have : 0 ≤ ((j : ℝ) + 1) * L.J := mul_nonneg (by positivity) j_squared_eq_neg_one
      linarith
    have from_membership : ((j : ℝ) + 1) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right j_plus_one_le j_squared_eq_neg_one
    have k_at_least_three : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right n_gr_pow_le_u j_squared_eq_neg_one
    have bound_monotone_exponent : f_small_finset o ≤ 2 * (((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J) := by simp only [f_small_finset]; linarith
    rw [abs_of_nonneg hD0]
    linarith
  have h_vanishing_implies : ∀ (a : ℕ) (o : small_finset (j + 1) G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + 1 + S₀ := by
    intro a o ho
    refine (sum_subtype_le_sum (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have integral_valued_implies_bounded_denominator : (c₀ + 3) * (G.r + 1) ^ (j + 1) ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) :=
    calc (c₀ + 3) * (G.r + 1) ^ (j + 1) ≤ (c₀ + 3) * (G.r + 1) ^ n := Nat.mul_le_mul_left _ h_mem_p
      _ ≤ (3 * (c₀ + 1)) * (G.r + 1) ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by ring
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have six_fifths_q_le_pow5 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h_six_q_pow_pos : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
    refine le_trans (le_of_eq ?_) fiber_count_indexed; ring
  have coeff_le_scaled : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
    Nat.le_mul_of_pos_left _ hn
  have hc₁ : c₁ ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by simp only [c₁]; omega
  have h_upper_bound_8 : c₁ + 8 * S₀ + 10 ≤ L.U := by omega
  have sieve_card_bound : ∀ (a : ℕ) (o : small_finset (j + 1) G.r → ℕ), (∀ I, o I ≤ j + 1) → ∑ I, o I ≤ S₀ →
      L.parameter_constraints_main_result_estimates off_diagonal_block (fun β : {β // a ≤ rk β} => ord o β.1) (f_small_finset o) (target_value_selector o) := by
    intro a o hle ho
    refine ⟨?_, h_det_norm_lower_bound, ?_, ?_, h_sum_bound_13 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj1
      · exact (hle I).trans hj1
    · have := h_vanishing_implies a o ho
      omega
    · have : target_value_selector o ≤ c₁ + 8 * S₀ := by simp only [target_value_selector]; omega
      omega
  have hlh : log_house (1 : A.computable_with_exp_bound) ≤ L.J := by
    have h : house (1 : A.F) = 1 := by simpa using house_pow (1 : A.F) 0
    have h1 : log_house (1 : A.computable_with_exp_bound) = 0 := by simp [height_bound_monomial_system.log_house, h]
    rw [h1]
    exact j_squared_eq_neg_one
  have h_x_le_cubic : 5 * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by linarith

  have reduce_polynomial_identity_to_S : ∀ (a : ℕ) (I : small_finset (j + 1) G.r) (o : small_finset (j + 1) G.r → ℕ), a < fl.cut →
      fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j + 1) → ∑ I', o I' ≤ S₀ →
      L.adelic_transcendence_setup off_diagonal_block (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (f_small_finset o) (target_value_selector o) →
      L.adelic_transcendence_setup off_diagonal_block (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (f_small_finset (Function.update o I (o I - 1))) (target_value_selector (Function.update o I (o I - 1))) := by
    intro a I o h_ideal_restriction h_deriv_intbl hI0 ideal_restriction_norm_bound hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have h_r_bound_le_qy : (L.U : ℝ) ^ 15 * L.x ≤ off_diagonal_block I.1 - 5 * L.x := by
      have := h_submodule_lower_bound I.1
      simp only [off_diagonal_block]
      linarith
    have h_bound_plus_kappa : off_diagonal_block I.1 - 5 * L.x ≤ 2 * L.J := by
      have := submodule_pi_bound_2 I.1
      simp only [off_diagonal_block]
      linarith
    have norm_bound_exp : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (off_diagonal_block I.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (off_diagonal_block l)) ∧
          ∀ β : {β // a ≤ rk β}, submodule_2 (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.computable_with_exp_bound) * 1 else 0 := by
      intro N hN
      obtain ⟨c, complex_sign_to_zmod2, group_convolution_form, h_pow_bound_8, hc⟩ := fl.shift I
      have submodule_witness : ∀ β : {β // a ≤ rk β}, submodule_2 (fun β : {β // a ≤ rk β} => W β.1) β
          (fun l => N * c l) = (N : A.computable_with_exp_bound) * submodule_2 W β.1 c := by
        intro β
        simp only [submodule_2, Int.cast_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      refine ⟨fun l => N * c l, fun l => ?_, fun β => ?_⟩
      · show |((N * c l : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (off_diagonal_block l)
        by_cases hl : l.card = I.1.card
        · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : |c l| ≤ 1 := by simpa [hl] using hc l
          have h_psi_prop_3 : |(c l : ℝ)| ≤ 1  := by exact_mod_cast nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
          have h_eval_vanishes : off_diagonal_block l = off_diagonal_block I.1 := by simp only [off_diagonal_block, adjusted_value, hl]
          calc |((N * c l : ℤ) : ℝ)| *    Real.exp (5 * L.x)
              = |(N : ℝ)| * |(c l : ℝ)|   * Real.exp (5 * L.x) := by push_cast; rw [abs_mul]
            _ ≤ Real.exp (off_diagonal_block I.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
            _ = Real.exp (off_diagonal_block l) := by rw [h_eval_vanishes, mul_one, ← Real.exp_add, sub_add_cancel]
        · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c l = 0 := by simpa [hl] using hc l
          simp only [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, mul_zero, Int.cast_zero, abs_zero, zero_mul]
          positivity
      · rw [submodule_witness]
        rcases β with ⟨⟨⟩ | I', hβ⟩
        · have kernel_nonzero : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [kernel_nonzero, ↓reduceIte]
          change (N : A.computable_with_exp_bound) * submodule_2 W (Sum.inl ()) c = 0
          rw [hWl, complex_sign_to_zmod2 (by omega), mul_zero]
        · change (N : A.computable_with_exp_bound) * submodule_2 W (Sum.inr I') c = _
          rw [hWr]
          by_cases complex_structure_sq : I' = I
          · subst complex_structure_sq
            simp [α, group_convolution_form]
          · have kernel_nonzero : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact complex_structure_sq this.symm
            simp only [kernel_nonzero, ↓reduceIte]
            rw [h_pow_bound_8 I' (lt_of_le_of_ne ?_ fun h => complex_structure_sq (fl.rank_inj h).symm), mul_zero]
            have : a ≤ fl.rank I' := hβ
            omega
    have h_ideal_restriction_norm := h_intro_var_20 L hL hF.base.1 off_diagonal_block (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α 1 (off_diagonal_block I.1 - 5 * L.x) (f_small_finset o) (target_value_selector o)
      (sieve_card_bound a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := h_vanishing_implies a o hsum; omega) hI0 one_ne_zero hlh h_r_bound_le_qy h_bound_plus_kappa norm_bound_exp hS
    have h_approx_cond_2 := ((h_main_14 L hL _ _ _ _ _).2 h_ideal_restriction_norm).2.1
    have add_order_eq_n : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have kernel_nonzero : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne kernel_nonzero]
        rfl
      · by_cases complex_structure_sq : I' = I
        · subst complex_structure_sq
          simp [α, ord]
        · have kernel_nonzero : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact complex_structure_sq this
          rw [Function.update_of_ne kernel_nonzero]
          simp [ord, Function.update_of_ne complex_structure_sq]
    rw [add_order_eq_n] at h_approx_cond_2
    have hs1 := sum_update_swap o I (o I - 1) (fun k _ => k)
    have pfaffian_as_determinant_of_submatrix := sum_update_swap o I (o I - 1) (fun k I' => (k : ℝ) * off_diagonal_block I'.1)
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at pfaffian_as_determinant_of_submatrix
    refine ((h_main_14 L hL _ _ _ _ _).2 h_approx_cond_2).1 _ _ ?_ ?_
    · simp only [f_small_finset]
      linarith
    · simp only [target_value_selector]
      omega
  let Inv : ℕ → (small_finset (j + 1) G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j + 1) ∧ ∑ I', o I' ≤ S₀ ∧
      L.adelic_transcendence_setup off_diagonal_block (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (f_small_finset o) (target_value_selector o)
  have h_rank_inv_prop : ∀ a I o, a < fl.cut → fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o h_ideal_restriction h_deriv_intbl hI0 ⟨ideal_restriction_norm_bound, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, reduce_polynomial_identity_to_S a I o h_ideal_restriction h_deriv_intbl hI0 ideal_restriction_norm_bound hle hsum hS⟩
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
    · have := sum_update_swap o I (o I - 1) (fun k _ => k)
      omega
  have tower_growth_result : ∀ a I (k : ℕ) o, a < fl.cut → fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o h_ideal_restriction h_deriv_intbl hk h
      have h1 := h_rank_inv_prop a I o h_ideal_restriction h_deriv_intbl (by omega) h
      have h2 := ih _ h_ideal_restriction h_deriv_intbl (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let card_complement : small_finset (j + 1) G.r → ℕ := fun I => j + 1 - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j + 1 - x.1.card : ℕ) : ℝ) * adjusted_value L.J (G.ℓ + 4 * L.x) x.1 ≤ f_small_finset card_complement := by
    rw [← Fintype.sum_of_injective row_at_label hrows
      (fun β => ((j + 1 - (row_at_label β).1.card : ℕ) : ℝ) * adjusted_value L.J (G.ℓ + 4 * L.x) (row_at_label β).1) _
      (fun x hx => by simp [house_zero_eq_zero_house_function_and_theta_polynomials x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j + 1 - (row_at_label (Sum.inl u)).1.card : ℕ) : ℝ) *
        adjusted_value L.J (G.ℓ + 4 * L.x) (row_at_label (Sum.inl u)).1 = (j + 1) * L.J := by
      simp [row_at_label, adjusted_value]
    rw [Fintype.sum_sum_type, hinl]
    exact le_rfl
  have init : Inv 0 card_complement := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((h_main_14 L hL _ _ _ _ _).2 h_affine_intertwine).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have add_order_eq_n : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ row_at_label) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord card_complement β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [row_at_label, ord, card_complement]
    rw [add_order_eq_n] at h0
    refine ((h_main_14 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ fl.cut → ∃ o, Inv a o ∧ ∀ I', a ≤ fl.rank I' → o I' = card_complement I' := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨card_complement, init, fun _ _ => rfl⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho, bound_monotone_exponent⟩ := ih (by omega)
      obtain ⟨o', ho', hzero', h_upper_bound_13⟩ : ∃ o', Inv a o' ∧ (∀ I, fl.rank I = a → o' I = 0) ∧
          ∀ I', a + 1 ≤ fl.rank I' → o' I' = card_complement I' := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, tower_growth_result a I _ o (by omega) hI rfl ho, fun I' hI' => ?_, fun I' hI' => ?_⟩
          · have : I' = I := fl.rank_inj (hI'.trans hI.symm)
            subst this
            simp
          · have kernel_nonzero : I' ≠ I := fun h => by subst h; omega
            rw [Function.update_of_ne kernel_nonzero]
            exact bound_monotone_exponent I' (by omega)
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex, fun I' hI' => bound_monotone_exponent I' (by omega)⟩
      obtain ⟨ideal_restriction_norm_bound, hle, hsum, hS⟩ := ho'
      refine ⟨o', ⟨fun I hI => ?_, hle, hsum, ?_⟩, h_upper_bound_13⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact ideal_restriction_norm_bound I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((h_main_14 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ fl.cut by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, ⟨ideal_restriction_norm_bound, hle, hsum, hS⟩, bound_monotone_exponent⟩ := hout fl.cut le_rfl
  let e : Unit ⊕ high_rank_index_type fl → {β // fl.cut ≤ rk β} :=
    Sum.elim (fun _ => ⟨Sum.inl (), le_rfl⟩) fun I => ⟨Sum.inr I.1, I.2⟩
  have he : Function.Injective e := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · rfl
    · have := congrArg Subtype.val h
      simp [e] at this
    · have := congrArg Subtype.val h
      simp [e] at this
    · have h' : I.1 = I'.1 := by
        have := congrArg Subtype.val h
        simpa [e] using this
      exact congrArg Sum.inr (Subtype.ext h')
  have hfin := ((h_main_14 L hL _ _ _ _ _).2 hS).2.2.2.1 e he (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨Sum.inl (), rfl⟩ hn
    · exact absurd ⟨Sum.inr ⟨I, hβ⟩, rfl⟩ hn)
  have hwe : (fun β : {β // fl.cut ≤ rk β} => W β.1) ∘ e =
      Sum.elim (fun _ : Unit => subset_product_2 G.s ∅) (filtered_sum_element fl) := by
    funext β J
    rcases β with ⟨⟩ | I
    · exact h_w_nonneg J
    · exact h_unique I J
  have h_map_injective : (fun β : {β // fl.cut ≤ rk β} => ord o β.1) ∘ e =
      Sum.elim (fun _ => j + 1) (complement_cardinality fl) := by
    funext β
    rcases β with ⟨⟩ | I
    · rfl
    · exact bound_monotone_exponent I.1 I.2
  rw [hwe, h_map_injective] at hfin
  have hH : ∑ I, (o I : ℝ) * off_diagonal_block I.1 = weighted_index_sum fl off_diagonal_block := by
    calc ∑ I, (o I : ℝ) * off_diagonal_block I.1
        = ∑ I ∈ Finset.univ.filter (fun I => fl.cut ≤ fl.rank I),
            ((j + 1 - I.1.card : ℕ) : ℝ) * off_diagonal_block I.1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun I _ => ?_
          split_ifs with h
          · rw [bound_monotone_exponent I h]
          · rw [ideal_restriction_norm_bound I (by omega)]
            simp
      _ = weighted_index_sum fl off_diagonal_block := Finset.sum_subtype _ (fun I => by simp) _
  refine ((h_main_14 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · show (j + 1) * L.J + ∑ I, (o I : ℝ) * off_diagonal_block I.1 ≤ _
    rw [hH]
  · have h1 : target_value_selector o ≤ c₁ + 8 * S₀ := by simp only [target_value_selector]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    omega

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
