import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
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
theorem condition_g_holds_main_estimates_and_descent_2 : condition_g := by
  intro h_intro_49 h_intro_var_19 h_main_11 A n L hL H T G c₀ hF j hj
  have lower_bound_u : 100 ≤ L.U := hL.U_at_least_100.1
  have hn : 0 < n := hL.U_at_least_100.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have l_le_l_plus_kq : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have h_encard_le : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have h_height_nonneg_5 : 4 * H ≤ L.J := hF.size.1
  have nonneg_l : 0 ≤ G.ℓ := G.weight.1
  have ell_r_le_ell_r : G.ℓ * G.r ≤ H := G.weight.2
  have fiber_count_indexed : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast lower_bound_u
  have extension_defect : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have h_alg_indep_apply : 0 ≤ H := le_trans (mul_nonneg nonneg_l (Nat.cast_nonneg _)) ell_r_le_ell_r
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h_aeval_in_p : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have h_mem_p : (G.r + 1) ^ j ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj
  have hK : Fintype.card (small_finset j G.r) ≤ (G.r + 1) ^ n :=
    (small_finset_cardinality_bound j G.r).trans h_mem_p
  have h_rank_plus_one : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := h_aeval_in_p
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := fiber_count_indexed
  have ball_subset_3 : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast h_rank_plus_one
  have h_remaining_assumption : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ fiber_count_indexed
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have h_hundred_le_pow : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ extension_defect (by norm_num)
  have power_inequality : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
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
  have hundred_ux_bound : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right h_hundred_le_pow hx0; linarith
  have h_ineq_3 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right power_inequality hx0; linarith
  have h_cubic_le_sextic : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right h_pow_cubic_bound hx0; linarith
  have hrx : (4 * (G.r : ℝ) + 6) * L.x ≤ 5 * (L.U * L.x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (G.r : ℝ) + 6 ≤ 5 * L.U) hx0
    linarith
  have h_continuous_4 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := h_intro_49 L hL G c₀ hF Finset.univ 0 j (by rw [h_continuous_4]; omega) hj
  rw [h_continuous_4] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let row_at_label : Unit ⊕ small_finset j G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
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
      j - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [row_at_label, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have height_bound_bilinear := ((h_main_11 L hL _ _ _ _ _).2 tree).2.2.2.1 row_at_label hrows house_zero_eq_zero_house_function_and_theta_polynomials
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let w_of_WEx_identity : Unit ⊕ small_finset j G.r → Finset (Fin G.r) → A.main_hypotheses_bundle_automorphic_transfer_framework_2 := fun β J => subset_product_x G.s (row_at_label β).1 J
  let S₀ : ℕ := ∑ I : small_finset j G.r, (j - I.1.card)
  have h_regulator_bound : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : small_finset j G.r, j := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (small_finset j G.r) * j := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have h_sum_eq_2 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ row_at_label) β
      = j + S₀ := by
    simp [Fintype.sum_sum_type, row_at_label, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have h_det_norm_lower_bound : ∀ I : Finset (Fin G.r), L.x ≤ adjusted_value L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI nonneg_l) ell_r_le_ell_r
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold adjusted_value
    nlinarith
  have h_homogeneous := ((h_main_11 L hL _ _ _ _ _).2 height_bound_bilinear).2.2.2.2.1 vars w_of_WEx_identity
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold four_point_cayley_matrix
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => h_det_norm_lower_bound I.1) hcard (fun β => (Nat.sub_le _ _).trans hj)
    (by rw [h_sum_eq_2]; nlinarith)

  let fl := G.flag j hj
  let isomorphism_data_affine_map_intertwining : Matrix (Unit ⊕ small_finset j G.r) (Unit ⊕ small_finset j G.r) A.main_hypotheses_bundle_automorphic_transfer_framework_2 :=
    Matrix.fromBlocks 1 0 0 fl.g
  have differentiability_of_matrix_determinant : isomorphism_data_affine_map_intertwining.det = fl.g.det := by
    simp [isomorphism_data_affine_map_intertwining, Matrix.det_fromBlocks_zero₂₁]
  have h_scalar_det_zero : isomorphism_data_affine_map_intertwining.det ≠ 0 := by rw [differentiability_of_matrix_determinant]; exact fl.unit.ne_zero
  have j_squared_eq_neg_one : 0 ≤ L.J := by linarith
  have h_det_bound_2 : local_height_weight isomorphism_data_affine_map_intertwining.det ≤ L.J := by
    rw [differentiability_of_matrix_determinant]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : one_le_pow_2 (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [one_le_pow_2, h]
    simp only [local_height_weight, h1, zero_div]
    exact j_squared_eq_neg_one
  have affine_map_nonzero : ∀ β β', isomorphism_data_affine_map_intertwining β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ row_at_label) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ row_at_label) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [isomorphism_data_affine_map_intertwining] at h
    · simp [isomorphism_data_affine_map_intertwining] at h
    · have := fl.adapted I I' (by simpa [isomorphism_data_affine_map_intertwining] using h)
      simp only [Function.comp, row_at_label, Sum.elim_inr]
      omega
  have h_affine_intertwine := ((h_main_11 L hL _ _ _ _ _).2 h_homogeneous).2.2.1 isomorphism_data_affine_map_intertwining (fun β => (Nat.sub_le _ _).trans hj)
    h_scalar_det_zero h_det_bound_2 affine_map_nonzero h_det_norm_lower_bound (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := isomorphism_data_affine_map_intertwining * Matrix.of w_of_WEx_identity
  let twist_unit : Finset (Fin G.r) → ℝ := adjusted_value L.J (G.ℓ + 4 * L.x)
  have h_w_nonneg : ∀ J, W (Sum.inl ()) J = subset_product_x G.s ∅ J := by
    intro J
    simp [W, isomorphism_data_affine_map_intertwining, w_of_WEx_identity, row_at_label, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, four_point_cayley_matrix W (Sum.inl ()) v = tensor_table_evaluate G.s v := by
    intro v
    simp only [four_point_cayley_matrix, tensor_table_evaluate, h_w_nonneg]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, four_point_cayley_matrix W (Sum.inr I) v = matrix_coefficient_sum G.s fl.g I v := by
    intro I v
    simp only [four_point_cayley_matrix, matrix_coefficient_sum, W, isomorphism_data_affine_map_intertwining, w_of_WEx_identity, row_at_label, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

  let M : ℕ := Finset.univ.sup fl.rank + 1
  have hM : ∀ I, fl.rank I < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fl.rank) (Finset.mem_univ I))
  let rk : Unit ⊕ small_finset j G.r → ℕ := Sum.elim (fun _ => M) fl.rank
  let ord : (small_finset j G.r → ℕ) → Unit ⊕ small_finset j G.r → ℕ := fun o => Sum.elim (fun _ => j) o
  let E₀ : ℝ := ∑ I : small_finset j G.r, ((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)
  let f_small_finset : (small_finset j G.r → ℕ) → ℝ :=
    fun o => j * L.J + E₀ + ∑ I, (o I : ℝ) * (L.J - fl.wt I)
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ j - 3 + 1 + 1
  let target_value_selector : (small_finset j G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hcard0 : ∀ I : small_finset j G.r, (I.1.card : ℝ) ≤ G.r := by
    intro I
    have := Finset.card_le_univ I.1
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have n_gr_pow_le_u : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by
    exact_mod_cast (by nlinarith : 24 * (n * (G.r + 1) ^ n) ≤ L.U)
  have h_n_le_product : (n : ℝ) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h_disjoint_surj_3 : |E₀| ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by
    calc |E₀| ≤ ∑ I : small_finset j G.r, |((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : small_finset j G.r, (n : ℝ) * (2 * H) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hI : (I.1.card : ℝ) < j := by exact_mod_cast I.2.2
          have h1 : |(j : ℝ) - I.1.card| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
          have hw := abs_le.1 (fl.power_bounds I)
          have h3 : G.ℓ * I.1.card ≤ H := le_trans (mul_le_mul_of_nonneg_left (hcard0 I) nonneg_l) ell_r_le_ell_r
          have h4 : 0 ≤ G.ℓ * I.1.card := mul_nonneg nonneg_l (Nat.cast_nonneg _)
          have h2 : |fl.wt I - G.ℓ * I.1.card| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card (small_finset j G.r) : ℝ) * ((n : ℝ) * (2 * H)) := by simp
      _ ≤ ((G.r + 1) ^ n : ℕ) * ((n : ℝ) * (2 * H)) := by gcongr
      _ = ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by push_cast; ring
  have h_sum_bound_15 : ∀ o : small_finset j G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |f_small_finset o| ≤ L.U * L.J := by
    intro o ho
    have h_log_height_nonneg_2 : 0 ≤ ∑ I, (o I : ℝ) * (L.J - fl.wt I) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.1 (fl.power_bounds I)).2])
    have h_q_plus_one_bound : ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
      calc ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ∑ I, (o I : ℝ) * (L.J + H) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (fl.power_bounds I)).1]) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * (L.J + H) := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
            gcongr
            exact_mod_cast ho.trans h_regulator_bound
    have hE := abs_le.1 h_disjoint_surj_3
    have hJ1 : (j : ℝ) * L.J ≤ n * L.J := mul_le_mul_of_nonneg_right hjn j_squared_eq_neg_one
    have hj0 : 0 ≤ (j : ℝ) * L.J := mul_nonneg (Nat.cast_nonneg _) j_squared_eq_neg_one
    have hk : ((n * (G.r + 1) ^ n : ℕ) : ℝ) * H ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have transfer_prop_a : (n : ℝ) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right h_n_le_product j_squared_eq_neg_one
    have k_at_least_three : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right n_gr_pow_le_u j_squared_eq_neg_one
    have bound_monotone_exponent : f_small_finset o ≤ L.U * L.J / 4 := by simp only [f_small_finset]; linarith
    have hlo : -(L.U * L.J / 4) ≤ f_small_finset o := by simp only [f_small_finset]; linarith
    have := abs_le.2 ⟨hlo, bound_monotone_exponent⟩
    linarith

  have h_vanishing_implies : ∀ (a : ℕ) (o : small_finset j G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + S₀ := by
    intro a o ho
    refine (sum_subtype_le_sum (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have integral_valued_implies_bounded_denominator : (c₀ + 3) * (G.r + 1) ^ j ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by nlinarith
  have norm_inv_two_rat_le_one : 3 ≤ (c₀ + 3) * (G.r + 1) ^ j := by
    have : 1 ≤ (G.r + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have h_upper_bound_9 : c₁ + 8 * S₀ + 10 ≤ L.U := by
    have h2 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
      refine le_trans (le_of_eq ?_) fiber_count_indexed; ring
    have reduction_coordinate_height_dichotomy : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
      Nat.le_mul_of_pos_left _ hn
    simp only [c₁]
    omega
  have sieve_card_bound : ∀ (a : ℕ) (o : small_finset j G.r → ℕ), (∀ I, o I ≤ j) → ∑ I, o I ≤ S₀ →
      L.parameter_constraints_main_result_estimates twist_unit (fun β : {β // a ≤ rk β} => ord o β.1) (f_small_finset o) (target_value_selector o) := by
    intro a o hle ho
    refine ⟨?_, h_det_norm_lower_bound, ?_, ?_, h_sum_bound_15 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj
      · exact (hle I).trans hj
    · have := h_vanishing_implies a o ho
      nlinarith
    · have : target_value_selector o ≤ c₁ + 8 * S₀ := by simp only [target_value_selector]; omega
      omega

  have reduce_polynomial_identity_to_S : ∀ (a : ℕ) (I : small_finset j G.r) (o : small_finset j G.r → ℕ), fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j) → ∑ I', o I' ≤ S₀ →
      L.adelic_transcendence_setup twist_unit (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (f_small_finset o) (target_value_selector o) →
      L.adelic_transcendence_setup twist_unit (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (f_small_finset (Function.update o I (o I - 1))) (target_value_selector (Function.update o I (o I - 1))) := by
    intro a I o h_deriv_intbl hI0 diag_conjugator_low_eigenvalue hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hw := abs_le.1 (fl.power_bounds I)
    have h_r_bound_le_qy : (L.U : ℝ) ^ 15 * L.x ≤ L.J - fl.wt I - (4 * G.r + 6) * L.x := by linarith
    have h_nonneg_product_25 : 0 ≤ (4 * (G.r : ℝ) + 6) * L.x := by positivity
    have h_bound_plus_kappa : L.J - fl.wt I - (4 * G.r + 6) * L.x ≤ 2 * L.J := by linarith
    have hlh : log_house (fl.step I) ≤ L.J := by
      have h1 : log_house (fl.step I) ≤ H := by
        unfold height_bound_monomial_system.log_house
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact max_le (Real.one_le_exp h_alg_indep_apply) (fl.frame_rank_distinctness I).2
      linarith
    have norm_bound_exp : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (twist_unit l)) ∧
          ∀ β : {β // a ≤ rk β}, four_point_cayley_matrix (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then N * fl.step I else 0 := by
      intro N hN
      obtain ⟨c, complex_sign_to_zmod2, group_convolution_form, h_pow_bound_14, shift_result_3⟩ := fl.shift I N
      refine ⟨c, fun l => ?_, fun β => ?_⟩
      · have hB : |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H ≤
            Real.exp (L.J - (4 * G.r + 5) * L.x) := by
          have h1 : |(N : ℝ)| * Real.exp (fl.wt I) ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) := by
            calc |(N : ℝ)| * Real.exp (fl.wt I)
                ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) * Real.exp (fl.wt I) := by
                  gcongr
              _ = Real.exp (L.J - (4 * G.r + 6) * L.x) := by rw [← Real.exp_add]; ring_nf
          have h2 : Real.exp H ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (2 : ℝ) ≤ Real.exp L.x := by linarith [Real.add_one_le_exp L.x]
          calc |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H
              ≤ 2 * Real.exp (L.J - (4 * G.r + 6) * L.x) := by linarith
            _ ≤ Real.exp L.x * Real.exp (L.J - (4 * G.r + 6) * L.x) := by gcongr
            _ = Real.exp (L.J - (4 * G.r + 5) * L.x) := by rw [← Real.exp_add]; ring_nf
        have hl : (l.card : ℝ) ≤ G.r := by
          have := Finset.card_le_univ l
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have rank_subset_le : L.x * l.card ≤ L.x * G.r := mul_le_mul_of_nonneg_left hl hx0
        calc |(c l : ℝ)| * Real.exp (5 * L.x)
            = |(c l : ℝ)| * Real.exp (G.ℓ * l.card) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L.J - (4 * G.r + 5) * L.x) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              gcongr
              exact (shift_result_3 l).trans hB
          _ = Real.exp (L.J - (4 * G.r + 5) * L.x + (5 * L.x - G.ℓ * l.card)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (twist_unit l) := by
              refine Real.exp_le_exp.2 ?_
              simp only [twist_unit, adjusted_value]
              nlinarith
      · rcases β with ⟨⟨⟩ | I', hβ⟩
        · have kernel_nonzero : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [kernel_nonzero, ↓reduceIte]
          change four_point_cayley_matrix W (Sum.inl ()) c = 0
          rw [hWl, complex_sign_to_zmod2]
        · change four_point_cayley_matrix W (Sum.inr I') c = _
          rw [hWr]
          by_cases complex_structure_sq : I' = I
          · subst complex_structure_sq
            simp [α, group_convolution_form]
          · have kernel_nonzero : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact complex_structure_sq this.symm
            simp only [kernel_nonzero, ↓reduceIte]
            refine h_pow_bound_14 I' (lt_of_le_of_ne ?_ fun h => complex_structure_sq (fl.rank_inj h).symm)
            have : a ≤ fl.rank I' := hβ
            omega
    have h_ideal_restriction_norm := h_intro_var_19 L hL hF.base.1 twist_unit (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α (fl.step I) (L.J - fl.wt I - (4 * G.r + 6) * L.x) (f_small_finset o) (target_value_selector o)
      (sieve_card_bound a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := h_vanishing_implies a o hsum; nlinarith) hI0 (fl.frame_rank_distinctness I).1 hlh h_r_bound_le_qy h_bound_plus_kappa norm_bound_exp hS
    have h_approx_cond_3 := ((h_main_11 L hL _ _ _ _ _).2 h_ideal_restriction_norm).2.1
    have add_order_eq_n_2 : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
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
    rw [add_order_eq_n_2] at h_approx_cond_3
    have hs1 := sum_update_swap o I (o I - 1) (fun k _ => k)
    have pfaffian_as_determinant_of_submatrix := sum_update_swap o I (o I - 1) (fun k I' => (k : ℝ) * (L.J - fl.wt I'))
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at pfaffian_as_determinant_of_submatrix
    refine ((h_main_11 L hL _ _ _ _ _).2 h_approx_cond_3).1 _ _ ?_ ?_
    · simp only [f_small_finset]
      linarith
    · simp only [target_value_selector]
      omega
  let Inv : ℕ → (small_finset j G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j) ∧ ∑ I', o I' ≤ S₀ ∧
      L.adelic_transcendence_setup twist_unit (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (f_small_finset o) (target_value_selector o)
  have h_rank_inv_prop : ∀ a I o, fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o h_deriv_intbl hI0 ⟨diag_conjugator_low_eigenvalue, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, reduce_polynomial_identity_to_S a I o h_deriv_intbl hI0 diag_conjugator_low_eigenvalue hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact diag_conjugator_low_eigenvalue I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_update_swap o I (o I - 1) (fun k _ => k)
      omega
  have tower_growth_result : ∀ a I (k : ℕ) o, fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o h_deriv_intbl hk h
      have h1 := h_rank_inv_prop a I o h_deriv_intbl (by omega) h
      have h2 := ih _ h_deriv_intbl (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let card_complement : small_finset j G.r → ℕ := fun I => j - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j - x.1.card : ℕ) : ℝ) * adjusted_value L.J (G.ℓ + 4 * L.x) x.1 ≤ f_small_finset card_complement := by
    rw [← Fintype.sum_of_injective row_at_label hrows
      (fun β => ((j - (row_at_label β).1.card : ℕ) : ℝ) * adjusted_value L.J (G.ℓ + 4 * L.x) (row_at_label β).1) _
      (fun x hx => by simp [house_zero_eq_zero_house_function_and_theta_polynomials x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j - (row_at_label (Sum.inl u)).1.card : ℕ) : ℝ) *
        adjusted_value L.J (G.ℓ + 4 * L.x) (row_at_label (Sum.inl u)).1 = j * L.J := by
      simp [row_at_label, adjusted_value]
    rw [Fintype.sum_sum_type, hinl]
    simp only [f_small_finset, E₀, card_complement]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun I _ => ?_)
    have hI : I.1.card ≤ j := I.2.2.le
    have hI' : (I.1.card : ℝ) ≤ j := by exact_mod_cast hI
    have h0 : 0 ≤ ((j : ℝ) - I.1.card) * (L.x * I.1.card) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (Nat.cast_nonneg _))
    simp only [row_at_label, Sum.elim_inr, adjusted_value]
    rw [Nat.cast_sub hI]
    nlinarith
  have init : Inv 0 card_complement := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((h_main_11 L hL _ _ _ _ _).2 h_affine_intertwine).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have add_order_eq_n_2 : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ row_at_label) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord card_complement β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [row_at_label, ord, card_complement]
    rw [add_order_eq_n_2] at h0
    refine ((h_main_11 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ M → ∃ o, Inv a o := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨card_complement, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho⟩ := ih (by omega)
      obtain ⟨o', ho', hzero'⟩ : ∃ o', Inv a o' ∧ ∀ I, fl.rank I = a → o' I = 0 := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, tower_growth_result a I _ o hI rfl ho, fun I' hI' => ?_⟩
          have : I' = I := fl.rank_inj (hI'.trans hI.symm)
          subst this
          simp
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨diag_conjugator_low_eigenvalue, hle, hsum, hS⟩ := ho'
      refine ⟨o', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact diag_conjugator_low_eigenvalue I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((h_main_11 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ M by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, diag_conjugator_low_eigenvalue, hle, hsum, hS⟩ := hout M le_rfl
  have h_o_nonneg : ∀ I, o I = 0 := fun I => diag_conjugator_low_eigenvalue I (hM I)
  let f : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inl (), le_rfl⟩
  have hfin := ((h_main_11 L hL _ _ _ _ _).2 hS).2.2.2.1 f (fun _ _ _ => rfl) (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨(), rfl⟩ hn
    · exact h_o_nonneg I)
  have h_comp_eq_empty : (fun β : {β // M ≤ rk β} => W β.1) ∘ f = fun _ : Unit => subset_product_x G.s ∅ := by
    funext _ J
    exact h_w_nonneg J
  rw [h_comp_eq_empty] at hfin
  refine ((h_main_11 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · simp only [f_small_finset, h_o_nonneg, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [fl.total]
  · have h1 : target_value_selector o ≤ c₁ + 8 * S₀ := by simp only [target_value_selector]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    simp only [c₁] at h1
    omega

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
