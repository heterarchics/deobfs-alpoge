import Proofs.height_bound_quadratic_forms

namespace schmidt_evertse_ferretti_toolkit.One

open elimination_height_bounds MvPolynomial NumberField Height Module Function Set

abbrev rank_function_type := ℕ → ∀ (F : Type) [Field F] [NumberField F], ℝ

def parametric_subspace_theorem_hypothesis (e : ℕ → ℕ) (C : rank_function_type) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, choice_admissibility β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ choice_admissibility (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, log_height_by_label β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, log_height_by_label β x b +
            C n F

section
variable {e : ℕ → ℕ} {C : rank_function_type} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem Schhmidt_Evertse_Ferretti_dichotomy (h : parametric_subspace_theorem_hypothesis e C) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι → MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, choice_admissibility β n (ρ l)) {x : ι → F} (hx : finite_dg_structure f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ choice_admissibility (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => tangent_determinant v I.1) ≤ ∑ s, log_height_by_label β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b, log_height_by_label β x b + C n F := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      sc_bound_coefficient x (w ∘ E.symm) (ρ l) := fun w l => (derivative_commutes_with_rename E.symm (x ∘ E) w (ρ l)).trans (by rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have differentiability_of_matrix_determinant : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, h_mul_vec_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ => F) (⟨l, hl⟩ : {l // l ∉ range f}), ← h_mul_vec_zero]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 differentiability_of_matrix_determinant.isUnit) fun i => -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m, Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, log_height_by_label (β ∘ E) (x ∘ E) b ≤ log_height_by_label β x b := fun b =>
    logHeight_monotone_under_surjection fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => derivative_preserved_under_reindexing id (fun l => by simp) E.symm.injective (hρ i i.2)) F (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) differentiability_of_matrix_determinant (fun _ _ => rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩, le_trans ?_ (hI.trans ?_)⟩
  · refine logHeight_monotone_under_surjection fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

end

section
variable {e : ℕ → ℕ} {C : rank_function_type} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

section System
variable {α : Type} {a : α → Z} {G : Z → MvPolynomial Z ℤ} {x : Fin r → ι → F}

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem inl_in_range_iff {i : Z} :
    Sum.inl i ∈ range (Sum.map a (Prod.map (id : Fin r → Fin r) f)) ↔ i ∈ range a := by simp

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem inr_in_range_iff {j : Fin r} {b : ι} : Sum.inr (j, b) ∈ range (Sum.map a (Prod.map id f)) ↔ b ∈ range f := by
  simp

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem evaluation_vanishing_on_complement (hz : finite_dg_structure a G z) {w : Z ⊕ Fin r × ι → F} (h0 : ∀ s, w (.inl (a s)) = 0)
    (hw : ∀ l ∉ range (Sum.map a (Prod.map id f)), sc_bound_coefficient (Sum.elim z fun v => x v.1 v.2) w (rho_def r G R l) = 0) :
    w ∘ .inl = 0 ∧ ∀ j, ∀ b ∉ range f, sc_bound_coefficient (x j) (fun l => w (.inr (j, l))) (lead_from_matrix z (R b)) = 0 := by
  have h1 : w ∘ .inl = 0 := hz.unique _ h0 fun i hi => by
    have := hw (.inl i) (mt inl_in_range_iff.1 hi)
    rwa [rho_def, Sum.elim_inl, derivative_commutes_with_rename, Sum.elim_comp_inl] at this
  refine ⟨h1, fun j b hb => ?_⟩
  have h2 : Sum.elim z (x j) = (Sum.elim z fun v => x v.1 v.2) ∘ Sum.map id (Prod.mk j) := by ext (i | l) <;> rfl
  have h3 : (Sum.elim (0 : Z → F) fun l => w (.inr (j, l))) = w ∘ Sum.map id (Prod.mk j) := by
    ext (i | l)
    exacts [(congrFun h1 i).symm, rfl]
  rw [derivative_of_substitution_map, h2, h3, ← derivative_commutes_with_rename, ← hw (.inr (j, b)) (mt inr_in_range_iff.1 hb), rho_def, Sum.elim_inr]

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem auxiliary_polynomial_construction_schmidt_evertse_ferretti_toolkit (hz : finite_dg_structure a G z) (hx : ∀ j, finite_dg_structure f (fun b => lead_from_matrix z (R b)) (x j)) :
    finite_dg_structure (Sum.map a (Prod.map id f)) (rho_def r G R) (Sum.elim z fun v => x v.1 v.2) where
  zero := by
    rintro (i | ⟨j, b⟩) hl
    · exact (aeval_rename _ _ _).trans (hz.zero i (mt inl_in_range_iff.2 hl))
    · rw [← (hx j).zero b (mt inr_in_range_iff.2 hl), aeval_of_substitution_map, rho_def, Sum.elim_inr, aeval_rename]
      congr 2
      ext (i | l) <;> rfl
  unique w h0 hw := by
    obtain ⟨h1, h2⟩ := evaluation_vanishing_on_complement hz (fun s => h0 (.inl s)) hw
    ext (i | ⟨j, l⟩)
    · exact congrFun h1 i
    · exact congrFun ((hx j).unique _ (fun s => h0 (.inr (j, s))) (h2 j)) l

omit [NumberField F] in
private theorem determinant_factorization_for_auxiliary [Fintype α] [DecidableEq α] (hz : finite_dg_structure a G z)
    (hx : ∀ j, finite_dg_structure f (fun b => lead_from_matrix z (R b)) (x j)) {v : α ⊕ Fin r × σ → Z ⊕ Fin r × ι → F}
    (boolean_component_weight : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (Sum.map a (Prod.map id f)) (rho_def r G R) (Sum.elim z fun v => x v.1 v.2) v) :
    (∀ j, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) (x j) fun s l => v (.inr (j, s)) (.inr (j, l))) ∧
      ∀ I : Fin r → σ → ι, ∏ j, tangent_determinant (fun s l => v (.inr (j, s)) (.inr (j, l))) (I j) =
        tangent_determinant v (Sum.map a fun t => (t.1, I t.1 t.2)) := by
  have h0 : ∀ q s, v (.inr q) (.inl (a s)) = 0 := fun q s => (boolean_component_weight.dual _ (.inl s)).trans (by simp)
  have h1 := fun q => (evaluation_vanishing_on_complement hz (h0 q) (boolean_component_weight.tangent _)).2
  refine ⟨fun j => ⟨fun s t => (boolean_component_weight.dual _ (.inr (j, t))).trans (by simp), fun s => h1 _ j⟩, fun I => ?_⟩
  have h2 : (Matrix.of fun s t => v s (Sum.map a (fun t => (t.1, I t.1 t.2)) t)) = Matrix.fromBlocks 1
      (.of fun s t => v (.inl s) (.inr (t.1, I t.1 t.2))) 0
      ((Matrix.blockDiagonal fun j => .of fun s t => v (.inr (j, s)) (.inr (j, I j t))).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext (s | ⟨j, s⟩) (t | ⟨j', t⟩)
    · exact (boolean_component_weight.dual _ (.inl t)).trans (by simp [Matrix.one_apply])
    · rfl
    · exact h0 _ t
    · change v (.inr (j, s)) (.inr (j', I j' t)) = if j = j' then v (.inr (j, s)) (.inr (j, I j t)) else 0
      split_ifs with hj
      · rw [hj]
      · exact congrFun ((hx j').unique _ (fun t => (boolean_component_weight.dual _ (.inr (j', t))).trans (by simp [hj])) (h1 _ j')) _
  rw [tangent_determinant, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  rfl

end System

theorem parametric_subspace_iterated (h : parametric_subspace_theorem_hypothesis e C) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, choice_admissibility (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b))
    (hz : finite_dg_structure a G z) {x : Fin r → ι → F} (hx : ∀ j, finite_dg_structure f (fun b => lead_from_matrix z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ choice_admissibility extract_fin_option (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (lead_from_matrix (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (tangent_determinant (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) +
          C n F := by
  classical
  have hβ : (extract_fin_option : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = extract_fin_option := by ext1 (s | s) <;> rfl
  refine (Schhmidt_Evertse_Ferretti_dichotomy (n := n) h extract_fin_option (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (auxiliary_polynomial_construction_schmidt_evertse_ferretti_toolkit hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact derivative_preserved_under_reindexing (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt inl_in_range_iff.2 hl))
    · exact derivative_preserved_under_reindexing (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt inr_in_range_iff.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, aeval_of_substitution_map, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, boolean_component_weight, hI⟩
    obtain ⟨h1, h2⟩ := determinant_factorization_for_auxiliary hz hx boolean_component_weight
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact logHeight_monotone_under_surjection fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [tangent_determinant, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have index_three : log_height_by_label extract_fin_option (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        logHeight_monotone_under_surjection (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have bound_iterated : ∀ j, log_height_by_label extract_fin_option (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        logHeight_monotone_under_surjection (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => index_three).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => bound_iterated j).trans_eq (by simp)
      · exact bound_iterated j

end

section
variable {e : ℕ → ℕ} {C : rank_function_type} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem hilbert_irreducibility_update [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : finite_dg_structure (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ} (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    finite_dg_structure (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, derivative_commutes_with_rename, sc_bound_coefficient, Finset.sum_eq_single s (fun t _ ht => by simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have inverse_in_a_prime : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => inverse_in_a_prime (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [inverse_in_a_prime])

private theorem auxiliary_height_bound_iteration (h : parametric_subspace_theorem_hypothesis e C) (valuation_compat_2 : ∀ m, 0 ≤ C m F) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, finite_dg_structure f (fun b => lead_from_matrix z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) x v → η ≤ logHeight (tangent_determinant v)) {T : ℕ} (hd : nonvanishing_existence r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b)) → (∀ i ∉ A, choice_admissibility (fun _ => ()) n (G i)) →
      finite_dg_structure (Subtype.val : A → Z) G z → (approximate_function e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + (r * Fintype.card σ + 1) * μ +
        ∑ m ∈ Finset.range T, C m F := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : approximate_function e n ≤ T := (iterate_bound_le_self e t _).trans hT
  have hs : n ≤ approximate_function e n := iterate_bound_le_self e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ choice_admissibility extract_fin_option (e n) H ∧ lead_from_matrix (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, norm_nonneg_z⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := exists_nonzero_poly_with_coeff_bound h0
      (by simpa using derivative_preserved_under_reindexing (β' := fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) norm_nonneg_z
    obtain ⟨G', h4, h5, s, reduction_coordinate_height_dichotomy⟩ := exists_poly_with_nonzero_deriv_coeff_bound h1 h2 h3
    refine ih (approximate_function e n) _ _ (by have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => monotone_in_Y_bound (hR b hb) hs) (fun i hi => ?_) (hilbert_irreducibility_update hz h5 reduction_coordinate_height_dichotomy) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact derivative_preserved_under_reindexing (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (monotone_in_Y_bound h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact monotone_in_Y_bound (hG i (by simpa [his] using hi)) hs
  have h_free_eval : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := bounded_coefficient_polynomial_finiteness (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_free_eval (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn) (e n)
  obtain ⟨x, hx, kernel_nonzero⟩ := hd ((S.filter fun H => H ≠ 0 ∧ choice_admissibility extract_fin_option (e n) H).image (lead_from_matrix (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (substitution_does_not_increase_total_degree _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, weighted_homogeneous_schmidt_evertse_ferretti_toolkit.lead_from_matrix _ this.2.1⟩)
  obtain ⟨H, h0, hH, norm_nonneg_z⟩ | ⟨v, boolean_component_weight, hI⟩ := parametric_subspace_iterated h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd norm_nonneg_z (kernel_nonzero _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2, h0, hH⟩)))
  have h1 : r * η ≤ ∑ j, logHeight (tangent_determinant (v j)) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ _ η fun j _ => (hP _ (hx j)).2.2 _ (boolean_component_weight j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have reduction_coordinate_height_dichotomy : C n F ≤ ∑ m ∈ Finset.range T, C m F :=
    Finset.single_le_sum (f := fun m => C m F) (fun m _ => valuation_compat_2 m)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold approximate_function; omega) hT'))
  nlinarith [reduction_coordinate_height_dichotomy,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_free_eval) h3,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))]

theorem schmidt_subspace_bound_at_limit (h : parametric_subspace_theorem_hypothesis e C) (valuation_compat_2 : ∀ m, 0 ≤ C m F) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, finite_dg_structure f (fun b => lead_from_matrix z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) x v → η ≤ logHeight (tangent_determinant v)) (hd : nonvanishing_existence r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + (r * Fintype.card σ + 1) * μ +
      ∑ m ∈ Finset.range (bound e n), C m F :=
  auxiliary_height_bound_iteration h valuation_compat_2 hf hμ hP hd (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end

end schmidt_evertse_ferretti_toolkit.One

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K schmidt_evertse_ferretti_toolkit elimination_height_bounds MvPolynomial NumberField Height Module Function Set

theorem combined_norm_upper_bound {g N M c : ℕ} {e : ℕ → ℕ} {k : ℕ → ℕ → ℕ} {C : One.rank_function_type} (hC : One.parametric_subspace_theorem_hypothesis e C)
    (hK : homogeneous_derivative_vanishing)
    (hT : height_bounded_proportional_point) (hD : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) (hE : spec_map_vanishing k) (h2 : Even N) (hI : theta_determinant_nonvanishing g N)
    (hM : M ≠ 0) (hd : N * (adjoin_finite_rank e (k g N) g N).factorial ∣ M) (hH : height_comparison_bound_matrix_quadratic_forms_2 g N M c)
    (L : Type) [Field L] [NumberField L] (valuation_compat_2 : ∀ m, 0 ≤ C m L) (z : theta_data_structure g M L) :
    logHeight z.y ≤ bound e (size (k g N) g N) * (c + 1) * finrank ℚ L +
      ∑ n ∈ Finset.range (bound e (size (k g N) g N)), C n L := by
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have one_point_weighted_sum_probabilistic_independence_bounds : Fintype.card (separating_model_data (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ base_count_bound k g N := by
    rw [Fintype.card_prod, card_equals_ncard, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := One.schmidt_subspace_bound_at_limit (n := size k g N) (r := nsmul_2 k g N) (R := auxiliary_multivariate_polynomial_construction d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC valuation_compat_2 inj (by rw [card_equals_ncard, size]; omega) (by rw [size]; omega)
    (fun b _ => is_left_of_degree_bound (by rw [size]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [eval_map_eq_apply]
      exact height_lower_bound_for_solutions hK hI hH (fun b hb => by rw [ring_hom_map_construction]; exact (hρ b hb).1) hx)
    (solution_set_cardinality_bound_matrix_quadratic_forms hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (nsmul_2 k g N * N ^ (2 * g)) hk
      rw [adjoin_finite_rank]
      omega) hf fun b hb => by rw [ring_hom_map_construction]; exact (hρ b hb).2)
  have hr : (nsmul_2 k g N : ℝ) ≤ bound e (size k g N) :=
    Nat.cast_le.2 (le_trans (by rw [size]; omega) (bound_le_self e _))
  have hc : (nsmul_2 k g N : ℝ) = (base_count_bound k g N + 1) * k + 2 := by rw [nsmul_2]; push_cast; rfl
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 one_point_weighted_sum_probabilistic_independence_bounds) 1) hz (logHeight_nonneg _) (by positivity)
  have h4 : (nsmul_2 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (size k g N) * (c + 1) * finrank ℚ L := by gcongr
  rw [Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

end matrix_quadratic_forms
