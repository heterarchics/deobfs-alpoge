module
public import Proofs.empty_module_33

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.matrix_filtration_data
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem injective_rename_preserves_degree {α β : Type} {g : ℕ} {f : α → β} (hf : Function.Injective f)
    {P : MvPolynomial α ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem pderiv_rename_outside_range_zero {α β : Type} {f : α → β} {l : β} (hl : l ∉ Set.range f)
    (P : MvPolynomial α ℤ) : pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    have ha : f a ≠ l := fun h => hl ⟨a, h⟩
    classical
    simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_zero, add_zero]
    rw [pderiv_X, Pi.single_eq_of_ne ha, smul_zero]

private theorem pderiv_rename_injective_approximation_algebraic_properties {α β F : Type} [Fintype α] [Fintype β] [Field F] {f : α → β}
    (hf : Function.Injective f) (x V : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, V l * aeval x (pderiv l (rename f P)) = ∑ a, V (f a) * aeval (x ∘ f) (pderiv a P) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) fun a => ?_).symm
  · rw [pderiv_rename_outside_range_zero hl, map_zero, mul_zero]
  · rw [pderiv_rename hf, aeval_rename]

private theorem nonsingular_matrix_surjective_implicit_height_bound_framework {n F : Type} [Fintype n] [DecidableEq n] [Field F]
    {M : Matrix n n F} (h : M.det ≠ 0) (b : n → F) : ∃ y, M.mulVec y = b :=
  Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)) b

private theorem jacobian_complement_nonsingular {Z F : Type} [Fintype Z] [DecidableEq Z] [Field F] {U : Finset Z}
    {H : Z → MvPolynomial Z ℤ} {z : Z → F} (h : jacobian_nondegeneracy_algebraic_independence_bounding U H z) :
    (Matrix.of fun j k : {j // j ∉ U} => aeval z (pderiv k.1 (H j.1))).det ≠ 0 := by
  intro det_bound_divisibility
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 det_bound_divisibility
  let v : Z → F := fun l => if hl : l ∈ U then 0 else w ⟨l, hl⟩
  have boolean_component_weight : v = 0 := h.2 v (fun l hl => by simp [v, hl]) fun i hi => by
    have hn : ∀ x : {x // x ∉ U}, (x.1 ∈ U) = False := fun x => eq_false x.2
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
    simp [v, hn]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw ⟨i, hi⟩
  exact hw0 (funext fun k => by simpa [v, k.2] using congrFun boolean_component_weight k.1)

private theorem complement_orthogonal_vector_exists {Z F : Type} [Fintype Z] [DecidableEq Z] [Field F] {U : Finset Z}
    {H : Z → MvPolynomial Z ℤ} {z : Z → F} (h : jacobian_nondegeneracy_algebraic_independence_bounding U H z) {u : Z} (hu : u ∈ U) :
    ∃ c : Z → F, (∀ l ∈ U, c l = if l = u then 1 else 0) ∧
      ∀ j ∉ U, ∑ l, c l * aeval z (pderiv l (H j)) = 0 := by
  obtain ⟨w, hw⟩ := nonsingular_matrix_surjective_implicit_height_bound_framework (jacobian_complement_nonsingular h)
    fun j => -aeval z (pderiv u (H j.1))
  refine ⟨fun l => if hl : l ∈ U then (if l = u then 1 else 0) else w ⟨l, hl⟩, fun l hl => by simp [hl],
    fun j hj => ?_⟩
  have hn : ∀ x : {x // x ∉ U}, (x.1 ∈ U) = False := fun x => eq_false x.2
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  have hp : ∀ x : {x // x ∈ U}, (x.1 ∈ U) = True := fun x => eq_true x.2
  simp only [hn, hp, dite_true, dite_false, Subtype.coe_eta]
  rw [Finset.sum_eq_single ⟨u, hu⟩ (fun b _ hb => by
    simp [show b.1 ≠ u from fun e => hb (Subtype.ext e)]) (by simp)]
  have := congrFun hw ⟨j, hj⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
  have hw' : ∑ i, w i * aeval z (pderiv i.1 (H j)) = -aeval z (pderiv u (H j)) := by
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [↓reduceIte, one_mul]
  linear_combination hw'

private theorem block_diagonal_matrix_det_product_implicit_height_bound_framework {ι α F : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [CommRing F] (M : Matrix (ι × α) (ι × α) F) (h : ∀ i i' a a', i ≠ i' → M (i, a) (i', a') = 0) :
    M.det = ∏ i, (Matrix.of fun a a' => M (i, a) (i, a')).det := by
  have hM : M = (Matrix.blockDiagonal fun i => Matrix.of fun a a' => M (i, a) (i, a')).submatrix
      (Equiv.prodComm ι α) (Equiv.prodComm ι α) := by
    ext ⟨i, a⟩ ⟨i', a'⟩
    by_cases hi : i = i'
    · subst hi; simp [Matrix.blockDiagonal_apply_eq]
    · simp [Matrix.blockDiagonal_apply_ne _ _ _ hi, h _ _ _ _ hi]
  conv_lhs => rw [hM]
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

theorem main_theorem_product_formula_combination : product_formula_combination := by
  intro g r Z σ ν F _ _ _ _ _ _ _ ρ U H z x v hρ hH hE hV
  choose c hcU h_card_mul_le using fun u : U => complement_orthogonal_vector_exists hE u.2
  have hy : ∀ (u : U) (i : Fin r), ∃ y : ν → F, ∀ n, ∑ m, y m * aeval (Sum.elim z (x i))
      (pderiv (.inr (.inr m)) (ρ n)) = -∑ l, c u l * aeval (Sum.elim z (x i)) (pderiv (.inl l) (ρ n)) := by
    intro u i
    obtain ⟨y, hy⟩ := nonsingular_matrix_surjective_implicit_height_bound_framework (hV i).2.1
      fun n => -∑ l, c u l * aeval (Sum.elim z (x i)) (pderiv (.inl l) (ρ n))
    refine ⟨y, fun n => ?_⟩
    rw [← congrFun hy n]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  choose y hy using hy
  let eZ : Z → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun j =>
    if h : j ∈ U then .inl (.inl ⟨j, h⟩) else .inr (.inl ⟨j, h⟩)
  let inverse_twelve_k_sq : Fin r → σ ⊕ ν → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun i =>
    Sum.elim (fun s => .inl (.inr (i, s))) fun n => .inr (.inr (i, n))
  let nonvanishing_product_lambda_action_and_filtration : Fin r → Z ⊕ σ ⊕ ν → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun i => Sum.elim eZ (inverse_twelve_k_sq i)
  have e_z_nonneg : Function.Injective eZ := by
    intro a b hab
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [eZ, ha, hb] at hab <;> exact hab
  have heC : ∀ i, Function.Injective (inverse_twelve_k_sq i) := by
    intro i a b hab
    cases a <;> cases b <;> simp_all [inverse_twelve_k_sq]
  have ez_ne_inv_twelve : ∀ i a b, eZ a ≠ inverse_twelve_k_sq i b := by
    intro i a b
    by_cases ha : a ∈ U <;> cases b <;> simp [eZ, inverse_twelve_k_sq, ha]
  have h_ramification_bound : ∀ i, Function.Injective (nonvanishing_product_lambda_action_and_filtration i) := by
    intro i a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg _ (e_z_nonneg hab)
    · exact absurd hab (ez_ne_inv_twelve i a b)
    · exact absurd hab.symm (ez_ne_inv_twelve i b a)
    · exact congrArg _ (heC i hab)
  let R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ :=
    Sum.elim (fun j => rename eZ (H j.1)) fun p => rename (nonvanishing_product_lambda_action_and_filtration p.1) (ρ p.2)
  let V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F := Sum.elim
    (fun u => Sum.elim (Sum.elim (fun u' => c u u'.1) 0) (Sum.elim (fun k => c u k.1) fun p => y u p.1 p.2))
    fun q => Sum.elim (Sum.elim 0 fun p => if p.1 = q.1 then v q.1 q.2 (.inl p.2) else 0)
      (Sum.elim 0 fun p => if p.1 = q.1 then v q.1 q.2 (.inr p.2) else 0)
  refine ⟨R, V, ?_, ?_⟩
  · rintro (j | p)
    · exact injective_rename_preserves_degree e_z_nonneg (hH _)
    · exact injective_rename_preserves_degree (h_ramification_bound _) (hρ _)
  intro X
  have hXZ : X ∘ eZ = z := by
    funext j
    by_cases h : j ∈ U
    · simp only [Function.comp_apply, eZ, h, dite_true]; rfl
    · simp only [Function.comp_apply, eZ, h, dite_false]; rfl
  have hXC : ∀ i a, X (inverse_twelve_k_sq i a) = x i a := by intro i a; cases a <;> rfl
  have norm_map_le_x : ∀ i, X ∘ nonvanishing_product_lambda_action_and_filtration i = Sum.elim z (x i) := by
    intro i; funext a
    rcases a with a | a
    · exact congrFun hXZ a
    · exact hXC i a
  have h_v_inl_eq_c : ∀ u l, V (.inl u) (eZ l) = c u l := by
    intro u l
    by_cases h : l ∈ U
    · simp only [eZ, h, dite_true]; rfl
    · simp only [eZ, h, dite_false]; rfl
  have h_vanishes_3 : ∀ q l, V (.inr q) (eZ l) = 0 := by
    intro q l
    by_cases h : l ∈ U
    · simp only [eZ, h, dite_true]; rfl
    · simp only [eZ, h, dite_false]; rfl
  have h_v_inr_eval : ∀ q i a, V (.inr q) (inverse_twelve_k_sq i a) = if i = q.1 then v q.1 q.2 a else 0 := by
    intro q i a; cases a <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun I => ?_⟩
  ·
    rintro (j | p)
    · show aeval X (rename eZ (H j.1)) = 0
      rw [aeval_rename, hXZ]; exact hE.1 j.1 j.2
    · show aeval X (rename (nonvanishing_product_lambda_action_and_filtration p.1) (ρ p.2)) = 0
      rw [aeval_rename, norm_map_le_x]; exact (hV p.1).1 p.2
  ·
    set M := Matrix.of fun (i j : {j // j ∉ U} ⊕ Fin r × ν) => aeval X (pderiv (.inr j) (R i)) with hM
    have h12 : M.toBlocks₁₂ = 0 := by
      ext j p
      show aeval X (pderiv (.inr (.inr p)) (rename eZ (H j.1))) = 0
      rw [pderiv_rename_outside_range_zero, map_zero]
      rintro ⟨l, hl⟩
      by_cases h : l ∈ U <;> simp [eZ, h] at hl
    rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂]
    refine mul_ne_zero ?_ ?_
    · convert jacobian_complement_nonsingular hE using 2
      ext j k
      show aeval X (pderiv (.inr (.inl k)) (rename eZ (H j.1))) = _
      rw [show (Sum.inr (Sum.inl k) : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) = eZ k.1 by
        simp [eZ, k.2], pderiv_rename e_z_nonneg, aeval_rename, hXZ]
      rfl
    · rw [block_diagonal_matrix_det_product_implicit_height_bound_framework]
      · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        convert (hV i).2.1 using 2
        ext n m
        show aeval X (pderiv (nonvanishing_product_lambda_action_and_filtration i (.inr (.inr m))) (rename (nonvanishing_product_lambda_action_and_filtration i) (ρ n))) = _
        rw [pderiv_rename (h_ramification_bound i), aeval_rename, norm_map_le_x]
        rfl
      · intro i i' n m hii'
        show aeval X (pderiv (.inr (.inr (i', m))) (rename (nonvanishing_product_lambda_action_and_filtration i) (ρ n))) = 0
        rw [pderiv_rename_outside_range_zero, map_zero]
        rintro ⟨a, ha⟩
        rcases a with a | a | a
        · by_cases h : a ∈ U <;> simp [nonvanishing_product_lambda_action_and_filtration, eZ, h] at ha
        · simp [nonvanishing_product_lambda_action_and_filtration, inverse_twelve_k_sq] at ha
        · simp [nonvanishing_product_lambda_action_and_filtration, inverse_twelve_k_sq] at ha; exact hii' ha.1
  ·
    rintro (u | ⟨i, s⟩) (u' | ⟨i', s'⟩)
    · show c u u'.1 = _
      rw [hcU u u'.1 u'.2]
      by_cases h : u = u'
      · subst h; simp
      · simp [h, show u'.1 ≠ u.1 from fun e => h (Subtype.ext e.symm)]
    · simp [V]
    · simp [V]
    · show (if i' = i then v i s (.inl s') else 0) = _
      by_cases h : i' = i
      · subst h; simp [(hV i').2.2.1]
      · simp [h, Ne.symm h]
  ·
    rintro (u | ⟨i', s⟩) (j | ⟨i, n⟩)
    · show ∑ l, V (.inl u) l * aeval X (pderiv l (rename eZ (H j.1))) = 0
      rw [pderiv_rename_injective_approximation_algebraic_properties e_z_nonneg, hXZ]
      simp only [h_v_inl_eq_c]
      exact h_card_mul_le u j.1 j.2
    · show ∑ l, V (.inl u) l * aeval X (pderiv l (rename (nonvanishing_product_lambda_action_and_filtration i) (ρ n))) = 0
      rw [pderiv_rename_injective_approximation_algebraic_properties (h_ramification_bound _), norm_map_le_x, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∀ l, V (.inl u) (nonvanishing_product_lambda_action_and_filtration i (.inl l)) = c u l := h_v_inl_eq_c u
      have h2 : ∀ s, V (.inl u) (nonvanishing_product_lambda_action_and_filtration i (.inr (.inl s))) = 0 := fun _ => rfl
      have h3 : ∀ m, V (.inl u) (nonvanishing_product_lambda_action_and_filtration i (.inr (.inr m))) = y u i m := fun _ => rfl
      simp only [h1, h2, h3, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hy u i n, add_neg_cancel]
    · show ∑ l, V (.inr (i', s)) l * aeval X (pderiv l (rename eZ (H j.1))) = 0
      rw [pderiv_rename_injective_approximation_algebraic_properties e_z_nonneg]
      simp [h_vanishes_3]
    · show ∑ l, V (.inr (i', s)) l * aeval X (pderiv l (rename (nonvanishing_product_lambda_action_and_filtration i) (ρ n))) = 0
      rw [pderiv_rename_injective_approximation_algebraic_properties (h_ramification_bound _), norm_map_le_x, Fintype.sum_sum_type]
      have h1 : ∀ l, V (.inr (i', s)) (nonvanishing_product_lambda_action_and_filtration i (.inl l)) = 0 := h_vanishes_3 _
      have h2 : ∀ b, V (.inr (i', s)) (nonvanishing_product_lambda_action_and_filtration i (.inr b)) = if i = i' then v i' s b else 0 := h_v_inr_eval _ i
      simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
      by_cases h : i = i'
      · subst h; simpa only [↓reduceIte] using (hV i).2.2.2 s n
      · simp [h]
  ·
    have key : ∀ M : Matrix (U ⊕ Fin r × σ) (U ⊕ Fin r × σ) F, M.toBlocks₂₁ = 0 →
        M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := fun M h => by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h]
      rw [Matrix.det_fromBlocks_zero₂₁]
    simp only [cauchy_determinant]
    rw [key _ ?_]
    · congr 1
      · trans (Matrix.diagonal fun u : U => (z u.1)⁻¹).det
        · congr 1
          ext u u'
          show c u u'.1 / z u'.1 = _
          rw [hcU u u'.1 u'.2, Matrix.diagonal_apply]
          by_cases h : u = u'
          · subst h; simp
          · simp [h, show u'.1 ≠ u.1 from fun e => h (Subtype.ext e.symm)]
        · rw [Matrix.det_diagonal]
      · rw [block_diagonal_matrix_det_product_implicit_height_bound_framework]
        · refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          ext s s'
          show V (.inr (i, s)) (inverse_twelve_k_sq i (I i s')) / X (inverse_twelve_k_sq i (I i s')) = v i s (I i s') / x i (I i s')
          rw [h_v_inr_eval, hXC]; simp
        · intro i i' s s' h
          show V (.inr (i, s)) (inverse_twelve_k_sq i' (I i' s')) / X (inverse_twelve_k_sq i' (I i' s')) = 0
          rw [h_v_inr_eval]; simp [Ne.symm h]
    · ext q u
      show V (.inr q) (.inl (.inl u)) / X (.inl (.inl u)) = 0
      simp [V]

end valuation_height_bounds_4.matrix_filtration_data
