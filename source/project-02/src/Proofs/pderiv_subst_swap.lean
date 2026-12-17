module
public import Proofs.alg_indep_transfer

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

namespace pderiv_substitution

private theorem pderiv_rename_injective_approximation_algebraic_properties {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem subst_aeval_eq {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem pderiv_subst_eq {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem pderiv_subst_swap {π ι F : Type} [Fintype π] [Fintype ι] [Field F] (p : π → F) (v x : ι → F)
    (q : MvPolynomial (π ⊕ ι) ℤ) :
    ∑ l, v l * aeval x (pderiv l (subst p q)) =
      ∑ l, Sum.elim (fun _ => (0 : F)) v l * aeval (Sum.elim p x) (pderiv l q) := by
  simp [Fintype.sum_sum_type, pderiv_subst_eq, subst_aeval_eq]

end pderiv_substitution

open pderiv_substitution in
theorem pderiv_subst_swap_statement : pderiv_substitution := by
  intro X τ _ ω S c a h_extra_46 hT ha
  classical
  set p : Fin X.m ⊕ Fin X.s → ℚ := X.z.val ∘ X.y
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have memU : ∀ j, (Sum.inl j : S.γ ⊕ τ) ∈ free_variable_finset X S a ↔ j ∈ S.U ∧ ∀ k, a k ≠ j := by
    intro j; simp [free_variable_finset]
  have all_transform_zero_implies_in_T : ∀ t, (Sum.inr t : S.γ ⊕ τ) ∈ free_variable_finset X S a ↔ (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T := by
    intro t; simp [free_variable_finset]
  have hpc : ∀ k, p (.inl k) = c (a k) := fun k => ((ha k).2).symm
  have hpT : Sum.elim p (Sum.elim c ω) ∘ (Sum.elim (fun l => Sum.inr (Sum.inl l))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')) :
        S.γ ⊕ (Fin X.s ⊕ τ) → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) = Sum.elim c t₀ := by
    ext (j | i | t) <;> rfl
  have h_injective_13 : Function.Injective (Sum.elim (fun l => Sum.inr (Sum.inl l))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')) :
        S.γ ⊕ (Fin X.s ⊕ τ) → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) := by
    rintro (a | a | a) (b | b | b) h <;> simp_all
  have sum_inr_inl_injective : Function.Injective (fun l => Sum.inr (Sum.inl l) : S.γ → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) := by
    intro a b h; simpa using h
  have hH : ∀ j, j ∉ S.U → constraint_polynomial_algebraic_independence_transfer_2 X S a (.inl j) = rename (fun l => Sum.inr (Sum.inl l)) (S.H j) := by
    intro j hj
    have hk : ¬ ∃ k, a k = j := by rintro ⟨k, rfl⟩; exact hj (ha k).1
    simp [constraint_polynomial_algebraic_independence_transfer_2, hk, hj]
  have hR : ∀ t, (Sum.inr t : Fin X.s ⊕ τ) ∉ S.T → constraint_polynomial_algebraic_independence_transfer_2 X S a (.inr t) =
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l))
        (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t'))) (S.R (.inr t)) := by
    intro t ht
    simp [constraint_polynomial_algebraic_independence_transfer_2, ht]
  have hA : ∀ j (h : ∃ k, a k = j), constraint_polynomial_algebraic_independence_transfer_2 X S a (.inl j) =
      MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose)) := by
    intro j h
    simp [constraint_polynomial_algebraic_independence_transfer_2, h]
  refine ⟨fun l hl => ?_, fun v frame_derivative_formula hsum => ?_⟩
  · beta_reduce
    rcases l with j | t
    · by_cases h : ∃ k, a k = j
      · rw [hA j h, subst_aeval_eq]
        simp [hpc, h.choose_spec]
      · have hj : j ∉ S.U := fun hj => hl ((memU j).2 ⟨hj, fun k hk => h ⟨k, hk⟩⟩)
        rw [hH j hj, subst_aeval_eq, aeval_rename]
        exact h_extra_46.1.1 j hj
    · have ht : (Sum.inr t : Fin X.s ⊕ τ) ∉ S.T := fun h => hl ((all_transform_zero_implies_in_T t).2 h)
      rw [hR t ht, subst_aeval_eq, aeval_rename, hpT]
      have h₂ : aeval t₀ (subst c (S.R (.inr t))) = 0 := h_extra_46.2.1 (.inr t) ht
      rwa [subst_aeval_eq] at h₂
  have hc : (fun j => v (.inl j)) = 0 := by
    refine h_extra_46.1.2 _ (fun j hj => ?_) (fun j hj => ?_)
    · by_cases h : ∃ k, a k = j
      · have := hsum (.inl j) (fun hm => ((memU j).1 hm).2 _ h.choose_spec)
        beta_reduce at this
        rw [hA j h, pderiv_subst_swap] at this
        simpa [Fintype.sum_sum_type, pderiv_X, Pi.single_apply] using this
      · exact frame_derivative_formula _ ((memU j).2 ⟨hj, fun k hk => h ⟨k, hk⟩⟩)
    · have := hsum (.inl j) (fun hm => hj ((memU j).1 hm).1)
      beta_reduce at this
      rw [hH j hj, pderiv_subst_swap, pderiv_rename_injective_approximation_algebraic_properties sum_inr_inl_injective] at this
      exact this
  have hc' : ∀ j, v (.inl j) = 0 := fun j => congrFun hc j
  have hτ : (Sum.elim (fun _ => (0 : ℚ)) (fun t => v (.inr t)) : Fin X.s ⊕ τ → ℚ) = 0 := by
    refine h_extra_46.2.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · rcases l with i | t
      · rfl
      · exact frame_derivative_formula _ ((all_transform_zero_implies_in_T t).2 hl)
    · rcases i with i | t
      · exact absurd (hT i) hi
      · have := hsum (.inr t) (fun hm => hi ((all_transform_zero_implies_in_T t).1 hm))
        beta_reduce at this
        rw [hR t hi, pderiv_subst_swap, pderiv_rename_injective_approximation_algebraic_properties h_injective_13, hpT, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun j _ => by simp [hc']), zero_add] at this
        change ∑ l, _ * aeval t₀ (pderiv l (subst c (S.R (.inr t)))) = 0
        simp only [pderiv_subst_eq, subst_aeval_eq]
        refine (Finset.sum_congr rfl fun l _ => ?_).trans this
        rcases l with i | t <;> rfl
  funext l
  rcases l with j | t
  · exact hc' j
  · exact congrFun hτ (.inr t)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
