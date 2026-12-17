import Proofs.nonnegative_congruence
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open scoped Classical

namespace nonnegative_congruence_sup
variable {P : Type} [has_nat_size P] {V : P → Type}

theorem iSup_of_sigma (ha : measurable_function_class) {I : P → Type} {F : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π → ℝ} (hI : uniform_measure_bound I)
    (hF : grid_index_type (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : grid_index_type V fun π τ => ⨆ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := nonnegative_decomposition hF
  have hc : solution_data_main_conjecture_and_valuation_frame (fun q : (Σ p : (Σ π, I π), I p.1) => V q.1.1)
      fun q τ => if q.1.2 = q.2 then a q.1 τ else b ⟨q.1.1, q.2⟩ τ := by
    refine solution_data_main_conjecture_and_valuation_frame.cases ha (fun q => q.1.2 = q.2) ?_ ?_
    · exact (solution_data_main_conjecture_and_valuation_frame.pull ha h₁ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // q.1.2 = q.2} => q.1.1)
        (size_nonincreasing_implies_well_founded fun _ => le_rfl)).congr fun q τ => if_pos q.2
    · exact (solution_data_main_conjecture_and_valuation_frame.pull ha h₂ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // ¬q.1.2 = q.2} =>
        (⟨q.1.1.1, q.1.2⟩ : Σ π, I π)) (size_nonincreasing_implies_well_founded fun _ => le_rfl)).congr fun q τ => if_neg q.2
  have hN := solution_data_main_conjecture_and_valuation_frame.finprod_2 ha (P := Σ π, I π) (I := fun p => I p.1)
    (F := fun p τ j => if p.2 = j then a p τ else b ⟨p.1, j⟩ τ) (hI.comp (admissible_growth.approx_pi .id')) hc
    fun _ => Finset.univ
  have hN' := solution_data_main_conjecture_and_valuation_frame.sup_2 ha (F := fun π τ i => ∏ j ∈ Finset.univ, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) hI hN
  have hD := solution_data_main_conjecture_and_valuation_frame.finprod_2 ha (F := fun π τ j => b ⟨π, j⟩ τ) hI h₂ fun _ => Finset.univ
  refine nonnegative_ratio_of_nonnegative hN' hD (fun π τ => (Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ).ne') fun π τ => ?_
  have hB : 0 < ∏ j, b ⟨π, j⟩ τ := Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ
  have key : ∀ i, (∏ j, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) = F π τ i * ∏ j, b ⟨π, j⟩ τ := fun i => by
    have block_index_injection : F π τ i = a ⟨π, i⟩ τ / b ⟨π, i⟩ τ := e ⟨π, i⟩ τ
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => b ⟨π, j⟩ τ) (Finset.mem_univ i), block_index_injection, if_pos rfl,
      Finset.prod_congr (f := fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) (g := fun j => b ⟨π, j⟩ τ) rfl
        fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm,
      ← mul_assoc, div_mul_cancel₀ _ (hb ⟨π, i⟩ τ).ne']
  simp only [key]
  rw [← Real.iSup_mul_of_nonneg hB.le, mul_div_cancel_right₀ _ hB.ne']

theorem iInf_of_sigma (ha : measurable_function_class) {I : P → Type} {F : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π → ℝ} (hI : uniform_measure_bound I)
    (hF : grid_index_type (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : grid_index_type V fun π τ => ⨅ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  have hP := product_of_integrable_functions ha hI hF fun _ => Finset.univ
  have hG : grid_index_type (fun p : Σ π, I π => V p.1) fun p τ => ∏ j ∈ Finset.univ.erase p.2, F p.1 τ j :=
    product_of_integrable_functions ha (P := Σ π, I π) (I := fun p => I p.1) (F := fun p τ j => F p.1 τ j) (hI.comp (admissible_growth.approx_pi .id'))
      (nonnegative_congruence_pullback ha hF (ρ := fun q : (Σ p : (Σ π, I π), I p.1) => (⟨q.1.1, q.2⟩ : Σ π, I π))
        (size_nonincreasing_implies_well_founded fun _ => le_rfl)) fun p => Finset.univ.erase p.2
  have hS := iSup_of_sigma ha (F := fun π τ i => ∏ j ∈ Finset.univ.erase i, F π τ j) hI hG
  exact nonnegative_congruence_congruent (ae_strongly_measurable_mul ha hP (ae_strongly_measurable_inv ha hS)) fun π τ =>
    infimum_equals_val_at_argmin (F π τ) fun i => nonnegative_congruence_implies_nonneg hF ⟨π, i⟩ τ

theorem split_by_predicate_nonnegative_congruence_sup (ha : measurable_function_class) {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (p : P → Prop)
    (h₁ : grid_index_type (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : grid_index_type (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : grid_index_type V f := by
  obtain ⟨a₁, b₁, n₁, d₁, hb₁, e₁⟩ := nonnegative_decomposition h₁
  obtain ⟨a₂, b₂, n₂, d₂, hb₂, e₂⟩ := nonnegative_decomposition h₂
  refine nonnegative_ratio_of_nonnegative (a := fun π τ => if h : p π then a₁ ⟨π, h⟩ τ else a₂ ⟨π, h⟩ τ)
    (b := fun π τ => if h : p π then b₁ ⟨π, h⟩ τ else b₂ ⟨π, h⟩ τ)
    (solution_data_main_conjecture_and_valuation_frame.cases ha p (n₁.congr fun π τ => dif_pos π.2) (n₂.congr fun π τ => dif_neg π.2))
    (solution_data_main_conjecture_and_valuation_frame.cases ha p (d₁.congr fun π τ => dif_pos π.2) (d₂.congr fun π τ => dif_neg π.2)) (fun π τ => ?_)
    fun π τ => ?_
  · by_cases h : p π
    · rw [dif_pos h]
      exact (hb₁ ⟨π, h⟩ τ).ne'
    · rw [dif_neg h]
      exact (hb₂ ⟨π, h⟩ τ).ne'
  · by_cases h : p π
    · rw [dif_pos h, dif_pos h]
      exact e₁ ⟨π, h⟩ τ
    · rw [dif_neg h, dif_neg h]
      exact e₂ ⟨π, h⟩ τ

end nonnegative_congruence_sup

open nonnegative_congruence_sup in
theorem finite_set_valuation_implies_multiplicative_all_subfields : statement_e_implies_f := by
  intro ha
  refine
    { pull := fun h t => nonnegative_congruence_pullback ha h t
      atom := fun hf => nonnegative_ratio_of_nonnegative (solution_data_main_conjecture_and_valuation_frame.residue_field_morphism ha hf) (solution_data_main_conjecture_and_valuation_frame.residue_field_morphism ha ha.one) (fun π τ => by simp) fun π τ => by simp
      zero := nonnegative_ratio_of_nonnegative (solution_data_main_conjecture_and_valuation_frame.residue_field_morphism ha ha.zero) (solution_data_main_conjecture_and_valuation_frame.residue_field_morphism ha ha.one) (fun π τ => by simp) fun π τ => by simp
      one := nonnegative_ratio_of_nonnegative (solution_data_main_conjecture_and_valuation_frame.residue_field_morphism ha ha.one) (solution_data_main_conjecture_and_valuation_frame.residue_field_morphism ha ha.one) (fun π τ => by simp) fun π τ => by simp
      mul := fun hf hg => ae_strongly_measurable_mul ha hf hg
      inv := fun hf => ae_strongly_measurable_inv ha hf
      pow := ?_
      max := fun hf hg => nonnegative_congruence_max ha hf hg
      elim := ?_
      many := ?_ }
  · intro P _ V f n hf hn
    refine nonnegative_congruence_congruent (product_of_integrable_functions ha (I := fun π => Fin (n π)) (F := fun π τ _ => f π τ) (uniform_measure_bound.fin hn)
      (nonnegative_congruence_pullback ha hf (admissible_growth.approx_pi .id')) fun _ => Finset.univ) fun π τ => ?_
    show _ = ∏ _i : Fin (n π), f π τ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro P _ V I J f j hI left_kernel_of_one_minus_eps
    refine split_by_predicate_nonnegative_congruence_sup ha (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine nonnegative_congruence_congruent (hI _ Subtype.val (admissible_growth.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine nonnegative_congruence_congruent (left_kernel_of_one_minus_eps _ Subtype.val (admissible_growth.val .id') fun π => Classical.choose (sum_not_inl_is_inr _ π.2))
        fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (sum_not_inl_is_inr _ π.2))
  · intro P _ V I f hI hf
    have hF := hf (Σ π, I π) Sigma.fst (admissible_growth.approx_pi .id') Sigma.snd
    exact ⟨iSup_of_sigma ha hI hF, iInf_of_sigma ha hI hF, fun s => product_of_integrable_functions ha hI hF s⟩

end bounded_height_framework.algebraic_independence_bounding
