module

public import Proofs.automorphic_independence

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {Γ Δ Θ : Type}

namespace independent_family_measure
theorem sup_over_depends_on_reindex {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (P : Γ → Prop) :
    probability_x (fun ω => P (Z ω)) = holomorphic_function.probability_x fun x : dependent_fin_family_type I => P (Z (embedding_difference_extension I x)) :=
  depends_on_measure_eq_finite_sum (depends_on_composition h (relation_composition_right Z P))

theorem entropy_eq_reindexed_entropy {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    H Z = holomorphic_function.H fun x : dependent_fin_family_type I => Z (embedding_difference_extension I x) := by
  classical
  rw [H, holomorphic_function.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : dependent_fin_family_type I => Z (embedding_difference_extension I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (sup_over_depends_on_reindex h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (measure_of_false fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨prime_homogeneity_conjecture I ω, Finset.mem_univ _, (depends_on_reindex_eq h ω).trans e⟩

theorem depends_on_pair_independent_family_measure_2 {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {S : Set pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (computable_pair_computable_function_closure_5_2 Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end independent_family_measure

theorem entropy_eq_quotient_card {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : H Z = zero_adjoined_range I (Setoid.ker Z) := by
  rw [independent_family_measure.entropy_eq_reindexed_entropy h, eq_quotient_sum]
  exact holomorphic_function.entropy_eq_of_bijection_on_fibers fun _ _ => Quotient.eq
theorem entropy_nonnegativity_finite_probability_entropy (Z : product_finite_type → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (independent_family_measure.density_nonneg_equidistribution_zeta_properties_2 _) (independent_family_measure.measure_le_one _)
theorem proper_analytic_action_data.H [Fintype Γ] {E : product_finite_type → Γ} (h : proper_analytic_action_data E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [independent_family_measure.entropy_eq_reindexed_entropy hI]
  exact holomorphic_function.entropy_of_uniform_equals_log_card fun c => (independent_family_measure.sup_over_depends_on_reindex hI (· = c)).symm.trans (h.2 c)
theorem entropy_monotone_deterministic_map {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : measurable_wrt Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [independent_family_measure.entropy_eq_reindexed_entropy hI, independent_family_measure.entropy_eq_reindexed_entropy (independent_family_measure.depends_on_composition hI h')]
  exact holomorphic_function.entropy_le_of_deterministic_map fun _ _ => h' _ _
theorem entropy_subadditivity_joint {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') : H (computable_pair_computable_function_closure_5_2 Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := independent_family_measure.loc_common_support h h'
  rw [independent_family_measure.entropy_eq_reindexed_entropy hI, independent_family_measure.entropy_eq_reindexed_entropy hI', independent_family_measure.entropy_eq_reindexed_entropy (independent_family_measure.depends_on_pair_independent_family_measure_2 hI hI')]
  exact holomorphic_function.entropy_subadditivity_joint _ _
theorem Indep.H {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') : H (computable_pair_computable_function_closure_5_2 Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := independent_family_measure.loc_common_support h.1 h.2.1
  rw [independent_family_measure.entropy_eq_reindexed_entropy hI, independent_family_measure.entropy_eq_reindexed_entropy hI', independent_family_measure.entropy_eq_reindexed_entropy (independent_family_measure.depends_on_pair_independent_family_measure_2 hI hI')]
  refine holomorphic_function.entropy_of_pair_additivity_independent fun a b => ?_
  rw [← independent_family_measure.sup_over_depends_on_reindex hI (· = a), ← independent_family_measure.sup_over_depends_on_reindex hI' (· = b), ← h.2.2]
  exact (independent_family_measure.sup_over_depends_on_reindex (independent_family_measure.depends_on_pair_independent_family_measure_2 hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem entropy_joint_bound_disagreement {Z Z' : product_finite_type → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (computable_pair_computable_function_closure_5_2 Z Z') - H Z' ≤ Real.binEntropy (probability_x fun ω => Z ω ≠ Z' ω) + (probability_x fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := independent_family_measure.loc_common_support h h'
  have entropy_bound_expression := holomorphic_function.fano_inequality (fun x : independent_family_measure.dependent_fin_family_type I => Z (embedding_difference_extension I x)) (fun x => Z' (embedding_difference_extension I x)) id h.delta_bounded_finite_range.toFinset
    fun x => by simp
  have log : Real.log h.delta_bounded_finite_range.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.delta_bounded_finite_range ▸ hN))
  rw [independent_family_measure.entropy_eq_reindexed_entropy hI', independent_family_measure.entropy_eq_reindexed_entropy (independent_family_measure.depends_on_pair_independent_family_measure_2 hI hI'),
    independent_family_measure.sup_over_depends_on_reindex (independent_family_measure.depends_on_pair_independent_family_measure_2 hI hI') fun x => x.1 ≠ x.2]
  exact entropy_bound_expression.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (holomorphic_function.density_nonneg_equidistribution_zeta_properties_2 _)))
theorem entropy_bound_by_disagreement [Fintype Γ] {Z : product_finite_type → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (probability_x fun ω => Z ω ≠ c₀) +
    (probability_x fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have entropy_bound_expression := holomorphic_function.entropy_bound_expression (fun x : independent_family_measure.dependent_fin_family_type I => Z (embedding_difference_extension I x)) (fun _ => ()) fun _ => c₀
  have unit : holomorphic_function.H (fun _ : independent_family_measure.dependent_fin_family_type I => ()) ≤ 0 := by simpa using holomorphic_function.entropy_bounded_by_log_card fun _ : independent_family_measure.dependent_fin_family_type I => ()
  have mono : holomorphic_function.H (fun x : independent_family_measure.dependent_fin_family_type I => Z (embedding_difference_extension I x)) ≤ holomorphic_function.H fun x : independent_family_measure.dependent_fin_family_type I => (Z (embedding_difference_extension I x), ()) :=
    holomorphic_function.entropy_le_of_deterministic_map fun _ _ => congrArg Prod.fst
  rw [independent_family_measure.entropy_eq_reindexed_entropy hI, independent_family_measure.sup_over_depends_on_reindex hI (· ≠ c₀)]
  rw [holomorphic_function.conditional_entropy_finite_probability_entropy] at entropy_bound_expression
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
