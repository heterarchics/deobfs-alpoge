import Proofs.schmidt_subspace_toolkit
import Proofs.split_eval_coeff_bound
import Proofs.bounded_coefficient_finiteness

namespace schmidt_evertse_ferretti_toolkit

open elimination_height_bounds MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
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
    rw [update_self, derivative_commutes_with_rename, ratio_mod_p, Finset.sum_eq_single s (fun t _ ht => by simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have inverse_in_a_prime : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => inverse_in_a_prime (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [inverse_in_a_prime])

private theorem schmidt_subspace_bound_schmidt_evertse_ferretti_toolkit_3 (h : determinant_height_bound_statement e C) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, finite_dg_structure f (fun b => lead_from_matrix z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (tangent_determinant v))
    {T : ℕ} (hd : strong_nondegeneracy r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b)) → (∀ i ∉ A, choice_admissibility (fun _ => ()) n (G i)) →
      finite_dg_structure (Subtype.val : A → Z) G z → (hensel_derivative_val_one_factorization e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : hensel_derivative_val_one_factorization e n ≤ T := (iterate_bound_le_self e t _).trans hT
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
  obtain ⟨H, h0, hH, norm_nonneg_z⟩ | ⟨v, ratio_le_sum_cross, hI⟩ := schmidt_subspace_theorem_schmidt_evertse_ferretti_toolkit h hf Subtype.val_injective hn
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
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have reduction_coordinate_height_dichotomy : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold hensel_derivative_val_one_factorization; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 reduction_coordinate_height_dichotomy) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_free_eval) h3]

theorem schmidt_bound_corollary (h : determinant_height_bound_statement e C) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, finite_dg_structure f (fun b => lead_from_matrix z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 f (fun b => lead_from_matrix z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (tangent_determinant v))
    (hd : strong_nondegeneracy r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  schmidt_subspace_bound_schmidt_evertse_ferretti_toolkit_3 h hf hμ hP hd (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end schmidt_evertse_ferretti_toolkit
