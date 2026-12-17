module

public import Proofs.signed_nat_list_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties.cone_extension

open MvPolynomial Encodable bounded_height_framework.V.algebraic_independence_bounding

section Extend

variable {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}

abbrev fin_sum_inclusion_succ (s : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → Fin a ⊕ Fin n ⊕ Fin (s + 1) :=
  Sum.map id (Sum.map id Fin.castSucc)

omit [CharZero K] in
lemma fin_sum_inclusion_injective_cone_extension (s : ℕ) : Function.Injective (fin_sum_inclusion_succ (a := a) (n := n) s) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2
    ⟨Function.injective_id, Fin.castSucc_injective s⟩⟩

lemma extend_cone_containing_nonzero_eval (C : tale_chart_data y n) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ)
    (hf : aeval (Sum.elim y C.x) f ≠ 0) :
    ∃ C' : tale_chart_data y n, (∀ i, ∃ i', C'.x i' = C.x i) ∧
      (∃ i', C'.x i' = aeval (Sum.elim y C.x) f) ∧
      ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, C.x i ∈ O) → ∀ i, C'.x i ∈ O := by
  classical
  set e := fin_sum_inclusion_succ (a := a) (n := n) C.s
  set v := aeval (Sum.elim y C.x) f
  let x' : Fin n ⊕ Fin (C.s + 1) → K :=
    Sum.elim (C.x ∘ Sum.inl) (Fin.lastCases v (C.x ∘ Sum.inr))
  have hx' : Sum.elim y x' ∘ e = Sum.elim y C.x := by
    funext i
    rcases i with i | i | i <;> simp [e, x']
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval (Sum.elim y x') (rename e p) = aeval (Sum.elim y C.x) p := fun p => by
    rw [aeval_rename, hx']
  let ρ' : Fin (C.s + 1) → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (C.s + 1)) ℤ :=
    Fin.lastCases (X (Sum.inr (Sum.inr (Fin.last C.s))) - rename e f) fun i => rename e (C.ρ i)
  have h_mv_poly_prop_2 : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      pderiv (Sum.inr (Sum.inr (Fin.last C.s))) (rename e p) = 0 := by
    intro p
    refine pderiv_eq_zero_of_notMem_vars fun h => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename e p h)
    rcases i with i | i | i <;> simp [e] at hi
  have det_bound_divisibility : (Matrix.of fun i j : Fin (C.s + 1) => pderiv (Sum.inr (Sum.inr j)) (ρ' i)).det =
      rename e (Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).det := by
    rw [Matrix.det_succ_column _ (Fin.last C.s), Fin.sum_univ_castSucc]
    simp only [Matrix.of_apply, ρ', Fin.lastCases_castSucc, Fin.lastCases_last, h_mv_poly_prop_2,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, map_sub, pderiv_X, Pi.single_eq_same,
      sub_zero, mul_one, Fin.succAbove_last]
    rw [show ((Fin.last C.s : ℕ) + (Fin.last C.s : ℕ)) = 2 * C.s by simp; ring, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      AlgHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_rename (R := ℤ) (fin_sum_inclusion_injective_cone_extension (a := a) (n := n) C.s)
      (Sum.inr (Sum.inr j)) (C.ρ i)
  refine ⟨⟨C.s + 1, x', ρ', rename e C.inv, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rcases i with i | i
    · exact C.ne (Sum.inl i)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [x'] using hf
      · simpa [x'] using C.ne (Sum.inr i)
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ρ', Fin.lastCases_last, map_sub, aeval_X, homogeneous_form_eval_diophantine_approximation_main_2]
      simp [x', v]
    · simp only [ρ', Fin.lastCases_castSucc, homogeneous_form_eval_diophantine_approximation_main_2]
      exact C.root i
  · rw [det_bound_divisibility, ← map_mul, homogeneous_form_eval_diophantine_approximation_main_2]
    exact C.unit
  · rw [eq_top_iff, ← C.top]
    refine IntermediateField.adjoin.mono ℚ _ _ ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨e i, congrFun hx' i⟩
  · intro i
    rcases i with i | i
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i.castSucc, by simp [x']⟩
  · exact ⟨Sum.inr (Fin.last C.s), by simp [x', v]⟩
  · intro O hO hC i
    rcases i with i | i
    · exact hC (Sum.inl i)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · have cubic_diophantine_bound_for_helper_fn : ∀ i, Sum.elim y C.x i ∈ O := by
          rintro (i | i)
          · exact hO _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
          · exact hC i
        have key : ∀ p : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
            aeval (Sum.elim y C.x) p ∈ O := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C z => simp [intCast_mem]
          | add p q hp hq => rw [map_add]; exact add_mem hp hq
          | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (cubic_diophantine_bound_for_helper_fn i)
        simpa [x', v] using key f
      · simpa [x'] using hC (Sum.inr i)

end Extend

section section_name_18

variable {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}

def cone_extension_relation (C C' : tale_chart_data y n) : Prop :=
  (∀ i, ∃ i', C'.x i' = C.x i) ∧
    ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, C.x i ∈ O) → ∀ i, C'.x i ∈ O

lemma cone_extension_refl (C : tale_chart_data y n) : cone_extension_relation C C :=
  ⟨fun i => ⟨i, rfl⟩, fun _ _ h => h⟩

lemma cone_extension_relation.trans {C₁ C₂ C₃ : tale_chart_data y n} (h₁ : cone_extension_relation C₁ C₂)
    (h₂ : cone_extension_relation C₂ C₃) : cone_extension_relation C₁ C₃ := by
  refine ⟨fun i => ?_, fun O hO h => h₂.2 O hO (h₁.2 O hO h)⟩
  obtain ⟨i', hi'⟩ := h₁.1 i
  obtain ⟨i'', hi''⟩ := h₂.1 i'
  exact ⟨i'', hi''.trans hi'⟩

lemma cone_extension_relation.ghost_is_polynomial_aeval {C C' : tale_chart_data y n} (h : cone_extension_relation C C')
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ) :
    ∃ f' : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C'.s) ℤ,
      aeval (Sum.elim y C'.x) f' = aeval (Sum.elim y C.x) f := by
  choose σ hσ using h.1
  refine ⟨rename (Sum.map id σ) f, ?_⟩
  have : Sum.elim y C'.x ∘ Sum.map id σ = Sum.elim y C.x := by
    funext i
    rcases i with i | i
    · rfl
    · exact hσ i
  rw [aeval_rename, this]

lemma extend_cone_with_nonzero_value (C : tale_chart_data y n) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ)
    (hf : aeval (Sum.elim y C.x) f ≠ 0) :
    ∃ C' : tale_chart_data y n, cone_extension_relation C C' ∧ ∃ i', C'.x i' = aeval (Sum.elim y C.x) f := by
  obtain ⟨C', h1, h2, h3⟩ := extend_cone_containing_nonzero_eval C f hf
  exact ⟨C', ⟨h1, h3⟩, h2⟩

lemma extend_cone_for_single_element (C : tale_chart_data y n) (ω : K) :
    ∃ C' : tale_chart_data y n, cone_extension_relation C C' ∧ ∃ i j k, C'.x j * ω = C'.x i - C'.x k := by
  have hω : ω ∈ gen (Sum.elim y C.x) := C.top ▸ IntermediateField.mem_top
  obtain ⟨s, r, hs, hsr⟩ := gen_element_cleared_by_denominator (Sum.elim y C.x) hω
  obtain ⟨c, hc, r_c_one_le_a⟩ : ∃ c : ℤ, (c : K) ≠ 0 ∧ aeval (Sum.elim y C.x) r + c ≠ 0 := by
    by_cases h : aeval (Sum.elim y C.x) r + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => ?_⟩
      have : (2 : K) = 1 := by
        push_cast at h2
        linear_combination h2 - h
      norm_num at this
    · exact ⟨1, by norm_num, by push_cast; exact h⟩
  have hrc : aeval (Sum.elim y C.x) (r + MvPolynomial.C c) ≠ 0 := by simpa using r_c_one_le_a
  obtain ⟨C₁, h₁, i₁, hi₁⟩ := extend_cone_with_nonzero_value C s hs
  obtain ⟨f₂, hf₂⟩ := h₁.ghost_is_polynomial_aeval (r + MvPolynomial.C c)
  obtain ⟨C₂, h₂, i₂, hi₂⟩ := extend_cone_with_nonzero_value C₁ f₂ (by rw [hf₂]; exact hrc)
  obtain ⟨C₃, h₃, i₃, hi₃⟩ := extend_cone_with_nonzero_value C₂ (MvPolynomial.C c) (by simpa using hc)
  obtain ⟨j, hj⟩ := (h₂.trans h₃).1 i₁
  obtain ⟨i, hi⟩ := h₃.1 i₂
  refine ⟨C₃, h₁.trans (h₂.trans h₃), i, j, i₃, ?_⟩
  rw [hj, hi, hi₁, hi₂, hi₃, hf₂, hsr]
  simp

lemma extend_cone_for_finitely_many_elements (C : tale_chart_data y n) {T : ℕ} (w : Fin T → K) :
    ∃ C' : tale_chart_data y n, cone_extension_relation C C' ∧
      ∀ t, ∃ i j k, C'.x j * w t = C'.x i - C'.x k := by
  induction T with
  | zero => exact ⟨C, cone_extension_refl C, fun t => t.elim0⟩
  | succ T ih =>
    obtain ⟨C₁, h₁, ht₁⟩ := ih (w ∘ Fin.castSucc)
    obtain ⟨C₂, h₂, i, j, k, h_witness_38⟩ := extend_cone_for_single_element C₁ (w (Fin.last T))
    refine ⟨C₂, h₁.trans h₂, fun t => ?_⟩
    refine Fin.lastCases ⟨i, j, k, h_witness_38⟩ (fun t => ?_) t
    obtain ⟨i₀, j₀, k₀, h₀⟩ := ht₁ t
    obtain ⟨i', hi'⟩ := h₂.1 i₀
    obtain ⟨j', hj'⟩ := h₂.1 j₀
    obtain ⟨k', hk'⟩ := h₂.1 k₀
    exact ⟨i', j', k', by rw [hi', hj', hk']; exact h₀⟩

end section_name_18

end bounded_height_framework.V.extended_scheme_height_properties.cone_extension
