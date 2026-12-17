import Proofs.schmidt_subspace_bound

namespace schmidt_evertse_ferretti_toolkit

open elimination_height_bounds MvPolynomial NumberField Height Module Function Set

open private inl_in_range_iff inr_in_range_iff auxiliary_polynomial_construction_schmidt_evertse_ferretti_toolkit determinant_factorization_for_auxiliary from Proofs.schmidt_subspace_toolkit
open private hilbert_irreducibility_update from Proofs.schmidt_subspace_bound

def schh_method_hypothesis (F : Type) [Field F] [NumberField F] (e : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, choice_admissibility β n (ρ i)) →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ choice_admissibility (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, log_height_by_label β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, log_height_by_label β x b + t n

variable {e : ℕ → ℕ} {t : ℕ → ℝ} {τ : ℝ} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem schh_method_single_step (h : schh_method_hypothesis F e t) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι → MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, choice_admissibility β n (ρ l)) {x : ι → F} (hx : finite_dg_structure f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ choice_admissibility (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => tangent_determinant v I.1) ≤ ∑ s, log_height_by_label β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b, log_height_by_label β x b + t n := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      ratio_mod_p x (w ∘ E.symm) (ρ l) := fun w l => (derivative_commutes_with_rename E.symm (x ∘ E) w (ρ l)).trans (by rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have det_bound_divisibility : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, h_mul_vec_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ => F) (⟨l, hl⟩ : {l // l ∉ range f}), ← h_mul_vec_zero]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 det_bound_divisibility.isUnit) fun i => -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m, Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, log_height_by_label (β ∘ E) (x ∘ E) b ≤ log_height_by_label β x b := fun b =>
    logHeight_monotone_under_surjection fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => rename_injective_height_transfer_and_size_bounds id (fun l => by simp) E.symm.injective (hρ i i.2)) (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) det_bound_divisibility (fun _ _ => rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩, le_trans ?_ (hI.trans ?_)⟩
  · refine logHeight_monotone_under_surjection fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

variable {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι}
  {R : ι → MvPolynomial (Z ⊕ ι) ℤ} {z : Z → F}

theorem schh_method_iterated_step (h : schh_method_hypothesis F e t) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, choice_admissibility (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b))
    (hz : finite_dg_structure a G z) {x : Fin r → ι → F} (hx : ∀ j, finite_dg_structure f (fun b => lead_from_matrix z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ choice_admissibility transport_object (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (lead_from_matrix (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (tangent_determinant (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) + t n := by
  classical
  have hβ : (transport_object : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = transport_object := by ext1 (s | s) <;> rfl
  refine (schh_method_single_step (n := n) h transport_object (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (auxiliary_polynomial_construction_schmidt_evertse_ferretti_toolkit hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact rename_injective_height_transfer_and_size_bounds (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt inl_in_range_iff.2 hl))
    · exact rename_injective_height_transfer_and_size_bounds (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt inr_in_range_iff.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, aeval_of_substitution_map, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, ratio_le_sum_cross, hI⟩
    obtain ⟨h1, h2⟩ := determinant_factorization_for_auxiliary hz hx ratio_le_sum_cross
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact logHeight_monotone_under_surjection fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [tangent_determinant, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have index_three : log_height_by_label transport_object (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        logHeight_monotone_under_surjection (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have box_power : ∀ j, log_height_by_label transport_object (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        logHeight_monotone_under_surjection (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => index_three).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => box_power j).trans_eq (by simp)
      · exact box_power j

private theorem schh_method_counting_bound (h : schh_method_hypothesis F e t) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, finite_dg_structure f (fun b => lead_from_matrix z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (tangent_determinant v))
    {T : ℕ} (hd : strong_nondegeneracy r T f P) (hτ : ∀ m < T, t m ≤ τ) (k : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < k → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b)) → (∀ i ∉ A, choice_admissibility (fun _ => ()) n (G i)) →
      finite_dg_structure (Subtype.val : A → Z) G z → (hensel_derivative_val_one_factorization e)^[k] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ + τ := by
  classical
  induction k with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ k ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : hensel_derivative_val_one_factorization e n ≤ T := (iterate_bound_le_self e k _).trans hT
  have hs : n ≤ hensel_derivative_val_one_factorization e n := iterate_bound_le_self e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ choice_admissibility transport_object (e n) H ∧ lead_from_matrix (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, norm_nonneg_z⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := exists_nonzero_poly_with_coeff_bound h0
      (by simpa using rename_injective_height_transfer_and_size_bounds (β' := fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) norm_nonneg_z
    obtain ⟨G', h4, h5, s, reduction_coordinate_height_dichotomy⟩ := exists_poly_with_nonzero_deriv_coeff_bound h1 h2 h3
    refine ih (hensel_derivative_val_one_factorization e n) _ _ (by have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => monotone_in_Y_bound (hR b hb) hs) (fun i hi => ?_) (hilbert_irreducibility_update hz h5 reduction_coordinate_height_dichotomy) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact rename_injective_height_transfer_and_size_bounds (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (monotone_in_Y_bound h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact monotone_in_Y_bound (hG i (by simpa [his] using hi)) hs
  have h_free_eval : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := bounded_coefficient_polynomial_finiteness (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_free_eval (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn) (e n)
  obtain ⟨x, hx, kernel_nonzero⟩ := hd ((S.filter fun H => H ≠ 0 ∧ choice_admissibility transport_object (e n) H).image (lead_from_matrix (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (substitution_does_not_increase_total_degree _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, weighted_homogeneous_schmidt_evertse_ferretti_toolkit.lead_from_matrix _ this.2.1⟩)
  obtain ⟨H, h0, hH, norm_nonneg_z⟩ | ⟨v, ratio_le_sum_cross, hI⟩ := schh_method_iterated_step h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd norm_nonneg_z (kernel_nonzero _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2, h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (tangent_determinant (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (ratio_le_sum_cross j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  nlinarith [hτ n (lt_of_lt_of_le (by unfold hensel_derivative_val_one_factorization; omega) hT'),
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_free_eval) h3]

theorem schh_method_main_bound (h : schh_method_hypothesis F e t) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, finite_dg_structure f (fun b => lead_from_matrix z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (tangent_determinant v))
    (hd : strong_nondegeneracy r (bound e n) f P) (hτ : ∀ m < bound e n, t m ≤ τ) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ + τ :=
  schh_method_counting_bound h hf hμ hP hd hτ (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end schmidt_evertse_ferretti_toolkit
