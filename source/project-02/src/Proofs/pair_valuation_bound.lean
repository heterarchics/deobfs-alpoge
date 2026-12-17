import Proofs.submodule_rank_pair_property
import Proofs.orthogonal_family_norm_bound

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : finite_intermediate_fields L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : ring_hom_data L t → V → ℝ≥0} {ν' : ring_hom_data L t → V' → ℝ≥0} {e : Fin r → V}

theorem pair_bound_colored_case (a_jl_decomposition : combined_axioms_bundle) (hG : subadditive_monotone_functional) (hbase : transcendental_extension_setup L t) (h_const_apply : admissible_pair_structure N σ j ν ν' e)
    (h_lin_indep_21 : LinearIndependent Ω (j ∘ e)) (b : ring_hom_data L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (pair_test_set N σ j ν ν' e b) = both Ω j e ∧ has_orthogonal_basis b.1 (pair_norm_function N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pair_norm_function N σ j ν ν' e b) (both Ω j e) = r * galois_invariant_weight N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ pair_norm_function N σ j ν ν' e b p ∧
        Real.exp (-galois_invariant_weight N σ b) * pair_norm_function N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have hM := a_jl_decomposition.mean L Ω t hbase
  obtain ⟨H, hH, h_witness_3⟩ := existence_of_unit_matrix_transform N (a_jl_decomposition.degree L Ω t hbase V V V) b h_const_apply.ind h_const_apply.analytic_clear_denominator
    (h_const_apply.combined_axioms.1 b) (h_const_apply.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have bilinear_form_sub_left := span_equality_from_orthogonal_family h_witness_3 h_const_apply.ind hfe
  have orthogonal_basis_2 := galois_equiv_preserves_relation hM h_const_apply hcol hH h_witness_3
  have h_span_eq_7 := span_equality_from_orthogonal_family orthogonal_basis_2 h_lin_indep_21 fun i => map_preserves_span_orthogonal_family_matrix_transform h_const_apply (hfe i)
  have injective_mod_p : galois_invariant_weight N σ b = b.stdBasis_x N := by
    unfold galois_invariant_weight
    split_ifs with h
    · rfl
    · exact absurd hcol h
  obtain ⟨-, ⟨w, -, hw⟩, -⟩ := hM.pair_AD_satisfies N b
  obtain ⟨h_ne_zero_8, hw1, exp_log_w⟩ := valuation_exponential_bound_orthogonal_family_matrix_transform hM hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at h_ne_zero_8
  have exp_nilpotent_intertiner : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-galois_invariant_weight N σ b) := by rw [injective_mod_p, exp_log_w]
  refine span_and_drop_identification bilinear_form_sub_left h_span_eq_7 exp_nilpotent_intertiner (by rw [injective_mod_p, hw])
    (span_and_valuation_bounds_on_product hG (a_jl_decomposition.norm Ω (V × V') (V × V') b.1) h_witness_3 orthogonal_basis_2 hw0 hw1.le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [pair_append_scaled, Fin.append_left]
      exact mem_set_characterization.mpr (Or.inl ⟨⟨H i, hH i, rfl⟩, rfl, (h_witness_3.apply i).le, (orthogonal_basis_2.apply i).le⟩)
    | right i =>
      simp only [pair_append_scaled, Fin.append_right]
      refine mem_set_characterization.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [orthogonal_basis.smul h_witness_3 w (Submodule.subset_span ⟨i, rfl⟩), h_witness_3.apply i, orthogonal_basis_2.witt_map_zero, mul_one,
        max_eq_left zero_le, exp_nilpotent_intertiner]
  · rw [bilinear_form_sub_left, h_span_eq_7]
    exact subset_both h_const_apply b
  · intro p hp
    rcases mem_set_characterization.mp hp with ⟨frame_derivative_formula, h2, h3, -⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, haN, ha⟩ := membership_in_span_via_matrix_coefficients N hH h_witness_3.linear_independent_preserved frame_derivative_formula
      refine ⟨a, fun i => σ (a i), Prod.ext ha ?_, fun i => ?_⟩
      · rw [h2, ha, map_sum]
        exact Finset.sum_congr rfl fun i _ => h_const_apply.aeval_intertwining _ _
      · have hai : b.1 (a i) ≤ 1 := by
          have := orthogonal_basis.growth_fn_self_le h_witness_3 a i
          rw [← ha] at this
          exact this.trans h3
        refine ⟨(hcol _ (haN i)).trans_le hai, ?_⟩
        rw [Valuation.map_sub_swap]
        exact valuation_difference_bound_orthogonal_family_matrix_transform hM hcol hw (haN i) hai
    · have hs : ν b p.1 ⊔ ν' b p.2 ≤ b.1 w := by
        rw [← exp_nilpotent_intertiner] at h3
        exact_mod_cast h3
      exact coefficient_decomposition_bound_orthogonal_family_matrix_transform h_witness_3 orthogonal_basis_2 (bilinear_form_sub_left ▸ h1) (h_span_eq_7 ▸ h2) hs hw1.le

theorem pair_bound_uncolored_case (a_jl_decomposition : combined_axioms_bundle) (hG : subadditive_monotone_functional) (hbase : transcendental_extension_setup L t) (h_const_apply : admissible_pair_structure N σ j ν ν' e)
    (h_lin_indep_21 : LinearIndependent Ω (j ∘ e)) (admissible_norm_applied : admissible_norm ν' (Submodule.span Ω (Set.range (j ∘ e))))
    (b : ring_hom_data L t) (hcol : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (pair_test_set N σ j ν ν' e b) = both Ω j e ∧ has_orthogonal_basis b.1 (pair_norm_function N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pair_norm_function N σ j ν ν' e b) (both Ω j e) = r * galois_invariant_weight N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ pair_norm_function N σ j ν ν' e b p ∧
        Real.exp (-galois_invariant_weight N σ b) * pair_norm_function N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  obtain ⟨H, -, h_witness_3⟩ := existence_of_unit_matrix_transform N (a_jl_decomposition.degree L Ω t hbase V V V) b h_const_apply.ind h_const_apply.analytic_clear_denominator
    (h_const_apply.combined_axioms.1 b) (h_const_apply.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have bilinear_form_sub_left := span_equality_from_orthogonal_family h_witness_3 h_const_apply.ind hfe
  obtain ⟨s, f', hs, orthogonal_basis_2⟩ := admissible_norm_applied.1 b
  have hr : s = r := by
    have h1 := has_orthogonal_basis.finrank_eq_span_dim orthogonal_basis_2 hs
    rw [finrank_span_eq_card h_lin_indep_21, Fintype.card_fin] at h1
    exact h1.symm
  subst hr
  have injective_mod_p : galois_invariant_weight N σ b = 0 := by
    unfold galois_invariant_weight
    split_ifs with h
    · exact absurd h hcol
    · rfl
  have exp_nilpotent_intertiner : ((b.1 1 : ℝ≥0) : ℝ) = Real.exp (-galois_invariant_weight N σ b) := by simp [injective_mod_p]
  refine span_and_drop_identification bilinear_form_sub_left hs exp_nilpotent_intertiner (by rw [injective_mod_p, map_one, valuation_one_eq_zero_reduced_basis_valuation])
    (span_and_valuation_bounds_on_product hG (a_jl_decomposition.norm Ω (V × V') (V × V') b.1) h_witness_3 orthogonal_basis_2 one_ne_zero (map_one b.1).le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [pair_append_scaled, Fin.append_left]
      refine mem_set_characterization.mpr (Or.inr ⟨hfe i, hs ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
      rw [h_witness_3.apply i, orthogonal_basis_2.apply i, injective_mod_p]
      simp
    | right i =>
      simp only [pair_append_scaled, Fin.append_right]
      refine mem_set_characterization.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [one_smul, h_witness_3.apply i, orthogonal_basis_2.witt_map_zero, injective_mod_p]
      simp
  · rw [bilinear_form_sub_left, hs]
    exact subset_both h_const_apply b
  · intro p hp
    have hmem := Submodule.mem_prod.mp (subset_both h_const_apply b hp)
    have hle : ν b p.1 ⊔ ν' b p.2 ≤ b.1 1 := by
      rw [map_one]
      rcases mem_set_characterization.mp hp with ⟨-, -, h3, h4⟩ | ⟨-, -, h3⟩
      · exact max_le h3 h4
      · rw [injective_mod_p, neg_zero, Real.exp_zero] at h3
        exact_mod_cast h3
    exact coefficient_decomposition_bound_orthogonal_family_matrix_transform h_witness_3 orthogonal_basis_2 (bilinear_form_sub_left ▸ hmem.1) (hs ▸ hmem.2) hle (map_one b.1).le

end bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform

namespace bounded_height_framework.reduced_basis_valuation.Pair

open orthogonal_family_matrix_transform

theorem main_theorem_65 : pair_implication_product_valuation_bound := by
  intro a_jl_decomposition hG twisted_period_equiv L Ω _ _ _ t hbase N σ V V' _ _ _ _ r j ν ν' e h_const_apply b
  obtain ⟨h_lin_indep_21, admissible_norm_applied, -⟩ := twisted_period_equiv L Ω t hbase N σ V V' r j ν ν' e h_const_apply
  by_cases hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · exact pair_bound_colored_case a_jl_decomposition hG hbase h_const_apply h_lin_indep_21 b hcol
  · exact pair_bound_uncolored_case a_jl_decomposition hG hbase h_const_apply h_lin_indep_21 admissible_norm_applied b hcol

end bounded_height_framework.reduced_basis_valuation.Pair
