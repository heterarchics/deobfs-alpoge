import Proofs.pair_matrix_determinant
import Proofs.valuation_orthogonal_bound

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}

theorem orthogonal_basis.growth_fn_self_le (hf : orthogonal_basis b ν f) (a : Fin r → Ω) (i : Fin r) : b (a i) ≤ ν (∑ l, a l • f l) := by
  rw [hf]
  exact Finset.le_sup (f := fun l => b (a l)) (Finset.mem_univ i)

theorem coefficient_decomposition_bound_orthogonal_family_matrix_transform (hf : orthogonal_basis b ν f) (hf' : orthogonal_basis b ν' f') {p : V × V'}
    (h1 : p.1 ∈ Submodule.span Ω (Set.range f)) (h2 : p.2 ∈ Submodule.span Ω (Set.range f')) {s : ℝ≥0}
    (hs : ν p.1 ⊔ ν' p.2 ≤ s) (hs1 : s ≤ 1) :
    ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧ ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ s := by
  obtain ⟨a, ha⟩ := orthogonal_basis.basis_image_in_span p.1 h1
  obtain ⟨x, hx⟩ := orthogonal_basis.basis_image_in_span p.2 h2
  refine ⟨a, x, Prod.ext ha hx, fun i => ?_⟩
  have hai : b (a i) ≤ s := by
    have := orthogonal_basis.growth_fn_self_le hf a i
    rw [← ha] at this
    exact this.trans (le_sup_left.trans hs)
  have hxi : b (x i) ≤ s := by
    have := orthogonal_basis.growth_fn_self_le hf' x i
    rw [← hx] at this
    exact this.trans (le_sup_right.trans hs)
  exact ⟨hxi.trans hs1, (b.map_sub _ _).trans (max_le hai hxi)⟩

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : finite_intermediate_fields L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : ring_hom_data L t → V → ℝ≥0} {ν' : ring_hom_data L t → V' → ℝ≥0} {e : Fin r → V}

theorem mem_set_characterization {b : ring_hom_data L t} {p : V × V'} :
    p ∈ pair_test_set N σ j ν ν' e b ↔ (p.1 ∈ lattice_span_set N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1) ∨
      (p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
        ((ν b p.1 ⊔ ν' b p.2 : ℝ≥0) : ℝ) ≤ Real.exp (-galois_invariant_weight N σ b)) :=
  Iff.rfl

theorem subset_span_2 : lattice_span_set N e ⊆ Submodule.span Ω (Set.range e) := by
  rintro _ ⟨g, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem map_preserves_span_orthogonal_family_matrix_transform (h_const_apply : admissible_pair_structure N σ j ν ν' e) {v : V} (frame_derivative_formula : v ∈ Submodule.span Ω (Set.range e)) :
    j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp frame_derivative_formula
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [h_const_apply.aeval_intertwining]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem subset_both (h_const_apply : admissible_pair_structure N σ j ν ν' e) (b : ring_hom_data L t) :
    pair_test_set N σ j ν ν' e b ⊆ both Ω j e := by
  intro p hp
  rcases mem_set_characterization.mp hp with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · have frame_derivative_formula := subset_span_2 h1
    exact Submodule.mem_prod.mpr ⟨frame_derivative_formula, h2 ▸ map_preserves_span_orthogonal_family_matrix_transform h_const_apply frame_derivative_formula⟩
  · exact Submodule.mem_prod.mpr ⟨h1, h2⟩

theorem span_and_drop_identification {b : ring_hom_data L t} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}
    (bilinear_form_sub_left : Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e))
    (h_span_eq_7 : Submodule.span Ω (Set.range f') = Submodule.span Ω (Set.range (j ∘ e)))
    (exp_nilpotent_intertiner : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-galois_invariant_weight N σ b)) (hlg : neg_log (b.1 w) = galois_invariant_weight N σ b)
    (key : Submodule.span Ω (pair_test_set N σ j ν ν' e b) =
        (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      has_orthogonal_basis b.1 (norm_closure b.1 (pair_test_set N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (norm_closure b.1 (pair_test_set N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * neg_log (b.1 w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν b p.1 ⊔ ν' b p.2 ≤ norm_closure b.1 (pair_test_set N σ j ν ν' e b) p ∧
          b.1 w * norm_closure b.1 (pair_test_set N σ j ν ν' e b) p ≤ ν b p.1 ⊔ ν' b p.2) :
    Submodule.span Ω (pair_test_set N σ j ν ν' e b) = both Ω j e ∧ has_orthogonal_basis b.1 (pair_norm_function N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pair_norm_function N σ j ν ν' e b) (both Ω j e) = r * galois_invariant_weight N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ pair_norm_function N σ j ν ν' e b p ∧
        Real.exp (-galois_invariant_weight N σ b) * pair_norm_function N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have h_witness_52 : both Ω j e = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
    rw [bilinear_form_sub_left, h_span_eq_7]
    rfl
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2⟩ := key
  rw [h_witness_52]
  unfold pair_norm_function
  refine ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, ?_, fun p hp => ⟨(pair_four_eq_neg_2 p hp).1, ?_⟩⟩
  · rw [← hlg]
    exact unit_shift_lemma
  · rw [← exp_nilpotent_intertiner]
    exact_mod_cast (pair_four_eq_neg_2 p hp).2

end bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform
