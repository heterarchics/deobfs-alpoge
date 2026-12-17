import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Matrix

namespace X

variable {L : Type} [Field L]

noncomputable def nonunit_iff_has_zero {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L)
    (i : ι) : ℝ :=
  ⨆ l, v (M i l)

noncomputable def is_constructible_predicate {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) : ℝ :=
  ∑ i, Real.log (nonunit_iff_has_zero v M i) - Real.log (v M.det)

noncomputable def bounding_sequence (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (r.factorial : ℝ) * (r : ℝ) ^ r

noncomputable def const_nat_is_pred (v : AbsoluteValue L ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (n : ℝ)

lemma nonarchimedean_abs_val_nat_eq_one {v : AbsoluteValue L ℝ} (ratio_le_sum_cross : IsNonarchimedean ⇑v) (n : ℕ) :
    const_nat_is_pred v n = 1 := by
  simp [const_nat_is_pred, ratio_le_sum_cross]

lemma archimedean_abs_val_nat_eq_n {v : AbsoluteValue L ℝ} (ratio_le_sum_cross : ¬ IsNonarchimedean ⇑v) (n : ℕ) :
    const_nat_is_pred v n = n := by
  simp [const_nat_is_pred, ratio_le_sum_cross]

lemma abs_val_nat_ge_one (v : AbsoluteValue L ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ const_nat_is_pred v n := by
  by_cases ratio_le_sum_cross : IsNonarchimedean ⇑v
  · rw [nonarchimedean_abs_val_nat_eq_one ratio_le_sum_cross]
  · rw [archimedean_abs_val_nat_eq_n ratio_le_sum_cross]
    exact_mod_cast hn

lemma factorial_power_identity (v : AbsoluteValue L ℝ) (r : ℕ) : bounding_sequence v r = const_nat_is_pred v r.factorial * const_nat_is_pred v r ^ r := by
  by_cases ratio_le_sum_cross : IsNonarchimedean ⇑v
  · simp [bounding_sequence, const_nat_is_pred, ratio_le_sum_cross]
  · simp [bounding_sequence, const_nat_is_pred, ratio_le_sum_cross]

lemma factorial_power_positive (v : AbsoluteValue L ℝ) {r : ℕ} (hr : 1 ≤ r) : 0 < bounding_sequence v r := by
  rw [factorial_power_identity]
  have h1 := abs_val_nat_ge_one v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
  have h2 := abs_val_nat_ge_one v hr
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma row_max_norm_nonneg {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι) :
    0 ≤ nonunit_iff_has_zero v M i :=
  Real.iSup_nonneg_of_nonnegHomClass v (M i)

lemma row_max_norm_bounds_entries {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι)
    (l : κ) : v (M i l) ≤ nonunit_iff_has_zero v M i :=
  Finite.le_ciSup_of_le l le_rfl

lemma row_max_norm_pos_nonsingular {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) (i : ι) : 0 < nonunit_iff_has_zero v M i := by
  by_contra h
  apply hM
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  by_contra hl
  exact h (lt_of_lt_of_le (v.pos hl) (row_max_norm_bounds_entries v M i l))

lemma abs_val_sum_bound_matrix_determinant_height_bounds {β : Type} (v : AbsoluteValue L ℝ) (s : Finset β) (f : β → L) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ x ∈ s, v (f x) ≤ B) :
    v (∑ x ∈ s, f x) ≤ const_nat_is_pred v s.card * B := by
  by_cases ratio_le_sum_cross : IsNonarchimedean ⇑v
  · rw [nonarchimedean_abs_val_nat_eq_one ratio_le_sum_cross, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    · exact (IsNonarchimedean.apply_sum_le_sup ratio_le_sum_cross hs).trans (Finset.sup'_le hs _ h)
  · rw [archimedean_abs_val_nat_eq_n ratio_le_sum_cross]
    calc v (∑ x ∈ s, f x) ≤ ∑ x ∈ s, v (f x) := v.sum_le s f
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma det_bound_by_perm_products {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (N : Matrix ι ι L) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ σ : Equiv.Perm ι, ∏ i, v (N i (σ i)) ≤ B) :
    v N.det ≤ const_nat_is_pred v (Fintype.card ι).factorial * B := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have key := abs_val_sum_bound_matrix_determinant_height_bounds v Finset.univ
    (fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) B hB (by
      intro σ _
      have hs : v (Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) = v (∏ i, Nᵀ (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hs, map_prod]
      simpa [Matrix.transpose_apply] using h σ)
  simpa [Finset.card_univ, Fintype.card_perm] using key

lemma exists_nonsingular_eval_matrix {α κ : Type} [Fintype κ] [DecidableEq κ] (u : α → κ → L)
    (hu : ∀ c : κ → L, (∀ x, ∑ b, u x b * c b = 0) → c = 0) :
    ∃ g : κ → α, Function.Injective g ∧ (Matrix.of fun a b => u (g a) b).det ≠ 0 := by
  classical
  have h_deformation : Submodule.span L (Set.range u) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨φ, hφ, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr kernel_nonzero) inferInstance
    apply hφ
    have hc : (fun b : κ => φ (fun j => if b = j then 1 else 0)) = 0 := by
      apply hu
      intro x
      have hx : φ (u x) = 0 := by
        have hmem : φ (u x) ∈ (Submodule.span L (Set.range u)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at hmem
        exact (Submodule.mem_bot L).mp hmem
      rw [LinearMap.pi_apply_eq_sum_univ φ (u x)] at hx
      simpa [smul_eq_mul] using hx
    apply LinearMap.ext
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [fun b => congrFun hc b]
  obtain ⟨κ', a, ha, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' L u
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, homogeneous_submodule_as_span, h_deformation, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have h_ring_extension : LinearIndependent L (Matrix.of fun i b => u ((a ∘ e) i) b).row :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h_ring_extension
  exact h_ring_extension.ne_zero

end X

variable {L : Type} [Field L]

theorem torsion_bound_explicit {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (S : Matrix ι κ L)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a)) :
    ∃ g : κ → ι, Function.Injective g ∧ (S.submatrix g id).det ≠ 0 ∧
      ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1 := by
  classical
  obtain ⟨g_at_base, hg0, h_scalar_det_zero⟩ := X.exists_nonsingular_eval_matrix (fun l : ι => S l) (by
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hS) c (by
      funext l
      simpa [Finset.sum_apply, mul_comm] using hc l)
    funext b
    exact h0 b)
  let F : (κ ↪ ι) → ℝ := fun e => v (S.submatrix e id).det
  have : Nonempty (κ ↪ ι) := ⟨⟨g_at_base, hg0⟩⟩
  obtain ⟨e0, he0⟩ := Finite.exists_max F
  have hpos : 0 < F e0 := lt_of_lt_of_le (v.pos h_scalar_det_zero) (he0 ⟨g_at_base, hg0⟩)
  have hA : (S.submatrix e0 id).det ≠ 0 := fun h => by simp [F, h] at hpos
  refine ⟨e0, e0.injective, hA, ?_⟩
  intro l a
  set A := S.submatrix e0 id with ha_def_2
  set X := S * A⁻¹ with h_ratio_quantity_eq
  have h_analytic_2 : X * A = S := by
    rw [h_ratio_quantity_eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_one]
  have height_bound_bilinear : S l = ∑ b, X l b • A b := by
    funext k
    rw [← h_analytic_2]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h_update_col : (A.updateRow a (S l)).det = X l a * A.det := by
    rw [height_bound_bilinear, Matrix.det_updateRow_sum, smul_eq_mul]
  have hsub : A.updateRow a (S l) = S.submatrix (Function.update (⇑e0) a l) id := by
    ext i k
    by_cases h : i = a
    · subst h
      simp
    · simp [ha_def_2, Matrix.updateRow_apply, h]
  have hle : v (A.updateRow a (S l)).det ≤ v A.det := by
    rw [hsub]
    by_cases hinj : Function.Injective (Function.update (⇑e0) a l)
    · exact he0 ⟨_, hinj⟩
    · obtain ⟨i, i', hii, kernel_nonzero⟩ := Function.not_injective_iff.mp hinj
      rw [Matrix.det_zero_of_row_eq kernel_nonzero (by funext k; simp [hii])]
      simp
  rw [h_update_col, map_mul] at hle
  have h_exists_poly_2 : 0 < v A.det := v.pos hA
  by_contra hgt
  have h_val_gt_one := lt_of_not_ge hgt
  nlinarith

namespace X

lemma pair_of_fin2 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M' : Matrix ι ι L) (S T T1 : Matrix ι κ L) (A' : Matrix κ κ L)
    (la' : ι → L) (a' : ℝ) (g : κ → ι) (hg : Function.Injective g) (hι : 1 ≤ Fintype.card ι)
    (analytic_approx_2 : ∀ l b, v (T1 l b) ≤ 1) (hT : T = T1 * A')
    (hm_intro_var : M' * S = diagonal la' * M' * T)
    (h_le_result : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    v M'.det * v (S.submatrix g id).det ≤
      bounding_sequence v (Fintype.card ι) * a' * (∏ i, nonunit_iff_has_zero v M' i) * v A'.det := by
  classical
  subst hT
  let C := {j : ι // j ∉ Set.range g}
  have hinj : Function.Injective (Sum.elim g (Subtype.val : C → ι)) :=
    Function.Injective.sumElim hg Subtype.val_injective (fun a j h => j.2 ⟨a, h⟩)
  have hsurj : Function.Surjective (Sum.elim g (Subtype.val : C → ι)) := by
    intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨a, rfl⟩ := h
      exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
  let e : κ ⊕ C ≃ ι := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have h_e_inl_eq_g : ∀ b, e (Sum.inl b) = g b := fun b => rfl
  have h_inr_proj : ∀ j : C, e (Sum.inr j) = j.1 := fun j => rfl
  have h_symm_inl : ∀ b, e.symm (g b) = Sum.inl b := fun b => by
    rw [Equiv.symm_apply_eq]; rfl
  have h_symm_inr : ∀ j : C, e.symm j.1 = Sum.inr j := fun j => by
    rw [Equiv.symm_apply_eq]; rfl
  let E : Matrix ι C L := Matrix.of fun l j => if l = j.1 then 1 else 0
  let P : Matrix ι (κ ⊕ C) L := fromCols S E
  have hP : (P.submatrix id e.symm).det = (S.submatrix g id).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have h_reindex : (P.submatrix id e.symm).submatrix e e =
        fromBlocks (S.submatrix g id) 0 (S.submatrix Subtype.val id) (1 : Matrix C C L) := by
      ext (b | j) (b' | k)
      · simp [P, h_e_inl_eq_g, h_symm_inl]
      · have kernel_nonzero : g b ≠ k.1 := fun h => k.2 ⟨b, h⟩
        simp [P, E, h_e_inl_eq_g, kernel_nonzero]
      · simp [P, h_inr_proj]
      · simp [P, E, h_inr_proj, h_symm_inr, Matrix.one_apply]
        exact if_congr Subtype.ext_iff.symm rfl rfl
    rw [h_reindex, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let theta_nonvanishing_bound : Matrix ι (κ ⊕ C) L := fromCols (diagonal la' * M' * T1) (M' * E)
  let B : Matrix (κ ⊕ C) (κ ⊕ C) L := fromBlocks A' 0 0 1
  have hm_applied : M' * P = theta_nonvanishing_bound * B := by
    simp only [P, theta_nonvanishing_bound, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, hm_intro_var]
    simp [Matrix.mul_assoc]
  have det_bound_divisibility : M'.det * (S.submatrix g id).det = (theta_nonvanishing_bound.submatrix id e.symm).det * A'.det := by
    have h1 : M' * P.submatrix id e.symm = (M' * P).submatrix id e.symm := by
      ext i c
      simp [Matrix.mul_apply]
    have h2 : (theta_nonvanishing_bound * B).submatrix id e.symm =
        theta_nonvanishing_bound.submatrix id e.symm * B.submatrix e.symm e.symm :=
      Matrix.submatrix_mul theta_nonvanishing_bound B id e.symm e.symm e.symm.bijective
    have h3 : (B.submatrix e.symm e.symm).det = A'.det := by
      rw [Matrix.det_submatrix_equiv_self e.symm B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
        mul_one]
    rw [← hP, ← Matrix.det_mul, h1, hm_applied, h2, Matrix.det_mul, h3]
  have hentry : ∀ i c, v (theta_nonvanishing_bound.submatrix id e.symm i c) ≤
      (if c ∈ Set.range g then v (la' i) * const_nat_is_pred v (Fintype.card ι) else 1) * nonunit_iff_has_zero v M' i := by
    intro i c
    by_cases hc : c ∈ Set.range g
    · rw [if_pos hc]
      obtain ⟨b, rfl⟩ := hc
      have complex_sign_to_zmod2 : theta_nonvanishing_bound.submatrix id e.symm i (g b) = la' i * (M' * T1) i b := by
        simp [theta_nonvanishing_bound, h_symm_inl, Matrix.mul_assoc, Matrix.diagonal_mul]
      rw [complex_sign_to_zmod2, map_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
      have hs := abs_val_sum_bound_matrix_determinant_height_bounds v Finset.univ (fun l => M' i l * T1 l b) (nonunit_iff_has_zero v M' i)
        (row_max_norm_nonneg v M' i) (by
          intro l _
          rw [map_mul]
          calc v (M' i l) * v (T1 l b) ≤ nonunit_iff_has_zero v M' i * 1 :=
                mul_le_mul (row_max_norm_bounds_entries v M' i l) (analytic_approx_2 l b) (v.nonneg _) (row_max_norm_nonneg v M' i)
            _ = nonunit_iff_has_zero v M' i := mul_one _)
      simpa [Matrix.mul_apply, Finset.card_univ] using hs
    · rw [if_neg hc, one_mul]
      have complex_sign_to_zmod2 : theta_nonvanishing_bound.submatrix id e.symm i c = M' i c := by
        have h' := h_symm_inr ⟨c, hc⟩
        simp [theta_nonvanishing_bound, E, h', Matrix.mul_apply]
      rw [complex_sign_to_zmod2]
      exact row_max_norm_bounds_entries v M' i c
  have h_card_bound_19 : ∀ σ : Equiv.Perm ι,
      (Finset.univ.filter (fun i => σ i ∈ Set.range g)).card = Fintype.card κ := by
    intro σ
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Finset.univ.filter (fun i => σ i ∈ Set.range g) =
        (Finset.univ.map ⟨g, hg⟩).map σ.symm.toEmbedding := by
      ext i
      simp
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Finset.card_map, Finset.card_map, Finset.card_univ]
  have h_a_ne_zero : 0 ≤ a' :=
    le_trans (Finset.prod_nonneg fun i _ => v.nonneg _) (h_le_result _ (h_card_bound_19 1))
  have hc1 := abs_val_nat_ge_one v hι
  have h_p_nonneg : 0 ≤ ∏ i, nonunit_iff_has_zero v M' i := Finset.prod_nonneg fun i _ => row_max_norm_nonneg v M' i
  have h_pow_nonneg_3 : 0 ≤ const_nat_is_pred v (Fintype.card ι) ^ Fintype.card κ := pow_nonneg (by linarith) _
  have H_product_rule : ∀ σ : Equiv.Perm ι, ∏ i, v (theta_nonvanishing_bound.submatrix id e.symm i (σ i)) ≤
      a' * const_nat_is_pred v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nonunit_iff_has_zero v M' i := by
    intro σ
    calc ∏ i, v (theta_nonvanishing_bound.submatrix id e.symm i (σ i))
        ≤ ∏ i, (if σ i ∈ Set.range g then v (la' i) * const_nat_is_pred v (Fintype.card ι) else 1) *
            nonunit_iff_has_zero v M' i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hentry i (σ i))
      _ = (∏ i ∈ Finset.univ.filter (fun i => σ i ∈ Set.range g), v (la' i)) *
            const_nat_is_pred v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nonunit_iff_has_zero v M' i := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_mul_distrib,
            Finset.prod_const, h_card_bound_19 σ]
      _ ≤ a' * const_nat_is_pred v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nonunit_iff_has_zero v M' i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (h_le_result _ (h_card_bound_19 σ)) h_pow_nonneg_3) h_p_nonneg
  have hB0 : 0 ≤ a' * const_nat_is_pred v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nonunit_iff_has_zero v M' i :=
    mul_nonneg (mul_nonneg h_a_ne_zero h_pow_nonneg_3) h_p_nonneg
  have h_det_bound_hadamard := det_bound_by_perm_products v (theta_nonvanishing_bound.submatrix id e.symm) _ hB0 H_product_rule
  have hk : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have house_pow_le_pow_house : const_nat_is_pred v (Fintype.card ι) ^ Fintype.card κ ≤
      const_nat_is_pred v (Fintype.card ι) ^ Fintype.card ι := pow_le_pow_right₀ hc1 hk
  have hf1 := abs_val_nat_ge_one v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card ι)))
  have hbound : v (theta_nonvanishing_bound.submatrix id e.symm).det ≤ bounding_sequence v (Fintype.card ι) * a' * ∏ i, nonunit_iff_has_zero v M' i := by
    rw [factorial_power_identity]
    calc v (theta_nonvanishing_bound.submatrix id e.symm).det
        ≤ const_nat_is_pred v (Fintype.card ι).factorial *
            (a' * const_nat_is_pred v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nonunit_iff_has_zero v M' i) := h_det_bound_hadamard
      _ ≤ const_nat_is_pred v (Fintype.card ι).factorial *
            (a' * const_nat_is_pred v (Fintype.card ι) ^ Fintype.card ι * ∏ i, nonunit_iff_has_zero v M' i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left house_pow_le_pow_house h_a_ne_zero) h_p_nonneg
      _ = _ := by ring
  calc v M'.det * v (S.submatrix g id).det = v (theta_nonvanishing_bound.submatrix id e.symm).det * v A'.det := by
        rw [← map_mul, ← map_mul, det_bound_divisibility]
    _ ≤ bounding_sequence v (Fintype.card ι) * a' * (∏ i, nonunit_iff_has_zero v M' i) * v A'.det :=
        mul_le_mul_of_nonneg_right hbound (v.nonneg _)

end X

theorem valuation_shifted_count {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M M' : Matrix ι ι L) (S T : Matrix ι κ L)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a))
    (hT : LinearIndependent L (fun a : κ => fun l : ι => T l a))
    (la la' : ι → L) (bounded_lie_approx : M * S = diagonal la * M * T)
    (hm_intro_var : M' * S = diagonal la' * M' * T) (a a' : ℝ) (ha : 0 < a)
    (hk : 1 ≤ Fintype.card κ)
    (hla : ∀ I : Finset ι, I.card = Fintype.card κ → a ≤ ∏ i ∈ I, v (la i))
    (h_le_result : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤
      X.is_constructible_predicate v M + X.is_constructible_predicate v M' + 2 * Real.log (X.bounding_sequence v (Fintype.card ι)) := by
  classical
  obtain ⟨g, hg, hA, hS1⟩ := torsion_bound_explicit v S hS
  obtain ⟨g', hg', hA', analytic_approx_2⟩ := torsion_bound_explicit v T hT
  have h_card_le_2 : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hι : 1 ≤ Fintype.card ι := le_trans hk h_card_le_2
  have h_set_eq : S = (S * (S.submatrix g id)⁻¹) * S.submatrix g id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  have h_t_filter_eq : T = (T * (T.submatrix g' id)⁻¹) * T.submatrix g' id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA'), Matrix.mul_one]
  have h_la_ne_zero : ∀ i, la i ≠ 0 := by
    intro i hi
    obtain ⟨J, left_kernel_of_one_minus_eps, height_sum_bound_4⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
      (n := Fintype.card κ - 1) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    have h_not_mem : i ∉ J := fun h => by simpa using left_kernel_of_one_minus_eps h
    have hc : (insert i J).card = Fintype.card κ := by
      rw [Finset.card_insert_of_notMem h_not_mem, height_sum_bound_4]; omega
    have h := hla _ hc
    rw [Finset.prod_insert h_not_mem, hi, map_zero, zero_mul] at h
    linarith
  have H1 := X.pair_of_fin2 v M' S T (T * (T.submatrix g' id)⁻¹) (T.submatrix g' id) la' a' g hg hι
    analytic_approx_2 h_t_filter_eq hm_intro_var h_le_result
  have h_le_submodule : M * T = diagonal la⁻¹ * M * S := by
    have hd : diagonal la⁻¹ * diagonal la = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [h_la_ne_zero i]
    rw [Matrix.mul_assoc, bounded_lie_approx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  have h_prod_bound_4 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la⁻¹ i) ≤ a⁻¹ := by
    intro I hI
    have hinv : ∏ i ∈ I, v (la⁻¹ i) = (∏ i ∈ I, v (la i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp [map_inv₀]
    rw [hinv]
    exact inv_anti₀ ha (hla I hI)
  have H2 := X.pair_of_fin2 v M T S (S * (S.submatrix g id)⁻¹) (S.submatrix g id) la⁻¹ a⁻¹ g' hg' hι
    hS1 h_set_eq h_le_submodule h_prod_bound_4
  have h_exists_poly_2 := v.pos hA
  have positivity_result := v.pos hA'
  have norm_bound_4 := v.pos hM
  have h_pos := v.pos hM'
  have hP : 0 < ∏ i, X.nonunit_iff_has_zero v M i := Finset.prod_pos fun i _ => X.row_max_norm_pos_nonsingular v M hM i
  have hP' : 0 < ∏ i, X.nonunit_iff_has_zero v M' i :=
    Finset.prod_pos fun i _ => X.row_max_norm_pos_nonsingular v M' hM' i
  have hka := X.factorial_power_positive v hι
  have hK2 : 0 < X.bounding_sequence v (Fintype.card ι) ^ 2 := pow_pos hka 2
  have h_q_plus_one_bound : 0 < X.bounding_sequence v (Fintype.card ι) ^ 2 * a⁻¹ := mul_pos hK2 (inv_pos.mpr ha)
  have card_lower_bound_3 : 0 < X.bounding_sequence v (Fintype.card ι) ^ 2 * a⁻¹ * ∏ i, X.nonunit_iff_has_zero v M i := mul_pos h_q_plus_one_bound hP
  have hQ : 0 < X.bounding_sequence v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.nonunit_iff_has_zero v M i) * ∏ i, X.nonunit_iff_has_zero v M' i :=
    mul_pos card_lower_bound_3 hP'
  have key : (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det) ≤
      (a' * (X.bounding_sequence v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.nonunit_iff_has_zero v M i) * ∏ i, X.nonunit_iff_has_zero v M' i)) *
        (v (S.submatrix g id).det * v (T.submatrix g' id).det) := by
    have h := mul_le_mul H1 H2 (mul_nonneg (v.nonneg _) (v.nonneg _))
      (le_trans (mul_nonneg (v.nonneg _) (v.nonneg _)) H1)
    calc (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det)
        = (v M'.det * v (S.submatrix g id).det) * (v M.det * v (T.submatrix g' id).det) := by
          ring
      _ ≤ _ := h
      _ = _ := by ring
  have graded_eigenvector_fixed := le_of_mul_le_mul_right key (mul_pos h_exists_poly_2 positivity_result)
  have hlhs : 0 < v M.det * v M'.det := mul_pos norm_bound_4 h_pos
  have ha' : 0 < a' := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hQ.le
    linarith
  have nonvanishing_log_representation := Real.log_le_log hlhs graded_eigenvector_fixed
  rw [Real.log_mul norm_bound_4.ne' h_pos.ne', Real.log_mul ha'.ne' hQ.ne', Real.log_mul card_lower_bound_3.ne' hP'.ne',
    Real.log_mul h_q_plus_one_bound.ne' hP.ne', Real.log_mul hK2.ne' (inv_pos.mpr ha).ne', Real.log_pow,
    Real.log_inv, Real.log_prod (fun i _ => (X.row_max_norm_pos_nonsingular v M hM i).ne'),
    Real.log_prod (fun i _ => (X.row_max_norm_pos_nonsingular v M' hM' i).ne')] at nonvanishing_log_representation
  unfold X.is_constructible_predicate
  push_cast at nonvanishing_log_representation
  linarith

end height_comparison_framework
