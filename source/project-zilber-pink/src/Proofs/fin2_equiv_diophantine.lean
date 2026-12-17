module
public import Proofs.lattice_counting_shear
public import Proofs.sieve_component_reduction
public import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace galois_sieve_regularity

def fin2_equiv_unit_sum_unit : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

theorem main_estimate_under_log_bound (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {n : ℕ} {V : Fin 2 → saturation_set → ℤ}
    {q lattice_reindexing_linear_maps : ℕ} [NeZero q] (hR : field_condition_prop ω S n V q lattice_reindexing_linear_maps) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    galois_twist_property w ω S G n V q := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_t_2⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_s_upper_bound, h_log_nonneg_28, hΛ⟩ := id hreg
  have kernel_nonzero : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := kernel_nonzero
  have h_sum_nonneg_8 : lattice_reindexing_linear_maps ≠ 0 := by
    rintro rfl
    exact (h_t_2 P₀ hP₀).1 (dvd_zero _)
  have h_loc_zero : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have loc_v_one : Loc (V 1) := by
    have hL := ((h_loc_zero.loc_action g).pair_height_add h_loc_zero).comp fun p : ℤ × ℤ => (p.1 - p.2) / (lattice_reindexing_linear_maps : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, pair_height_add] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast h_sum_nonneg_8)]
  have imag_lower_bound : ∀ m μ, ((c m μ : ℝ≥0) : ℝ) ≤ S := fun m μ => (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hab : ∀ α, decreasing_truncated_sequence_prop n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact imag_lower_bound m μ
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun _ => ![a, c]) :=
    ⟨fun P _ => ⟨hab, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩, by norm_num <;> linarith, hn⟩
  have hasFDeriv_re_of_hasDerivAt := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.indep_family_reindex hst h fin2_equiv_unit_sum_unit
  have weighted_monomial_function : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ fin2_equiv_unit_sum_unit.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have h_homogeneous : V ∘ fin2_equiv_unit_sum_unit.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [weighted_monomial_function, h_homogeneous] at hasFDeriv_re_of_hasDerivAt
  have h_lift_preserves_pair : ∀ P ∈ ω.S, ∃ E : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment (delta_i S) E V ∧ Indep (E 1) (pair_height_add (V 0) (E 0)) :=
    fun P hP => (h_t_2 P hP).2
  have hypothesis_name : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → saturation_set → ZMod m}, (proper_analytic_action_data fun o α => E α o) →
      proper_analytic_action_data (E 0) ∧ proper_analytic_action_data (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (equiv_is_measurable (piFinTwoEquiv fun _ => ZMod m))
    have h2 : proper_analytic_action_data (pair_height_add (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 h2).1, (indep_pair_iff_probabilistic_independence_bounds_3.1 h2).2.1⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ {m : ℕ} [NeZero m] {Z : saturation_set → ZMod m}, proper_analytic_action_data Z → proper_analytic_action_data fun o (_ : Unit) => Z o := by
    intro m _ Z one_point_weighted_sum_probabilistic_independence_bounds
    exact one_point_weighted_sum_probabilistic_independence_bounds.comp (equiv_is_measurable (Equiv.funUnique Unit (ZMod m)).symm)
  have h_sum_bound_12 : chain_and_tails_property ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [h_loc_zero, loc_v_one], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_lift_preserves_pair P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, imag_lower_bound m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (equiv_is_measurable (fin2_equiv_unit_sum_unit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : chain_and_tails_property ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => h_loc_zero, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_lift_preserves_pair P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, house_one_le_one_house_function_and_theta_polynomials (hypothesis_name hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → saturation_set → ZMod ((P : ℕ) ^ n)) (E' : Unit → saturation_set → ZMod ((P : ℕ) ^ n)),
      valid_modular_assignment (delta_i S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (pair_height_add (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := h_lift_preserves_pair P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (equiv_is_measurable (fin2_equiv_unit_sum_unit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (measurable_function_is_renaming (E 1) fun x _ => x)
        (measurable_function_is_renaming (pair_height_add (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → ℤ), (fun _ => p.2 : Unit → ZMod _)))
  have h_annulus_bound := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.drop hreg h_sum_bound_12 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) hasFDeriv_re_of_hasDerivAt
  have hX : proper_analytic_action_data fun o (_ : Unit) => U o := house_one_le_one_house_function_and_theta_polynomials hU
  have h_unit_lift_eq : (fun _ : Unit => V 0) = fun α : Unit => inv_apply_2 ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [h_unit_lift_eq] at h_annulus_bound
  have iterate_stabilized : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact main_construction_data_additive_combinatorics_sieve.from_field_galois_approximation iterate_stabilized hX h_annulus_bound

end galois_sieve_regularity
end additive_combinatorics_sieve
