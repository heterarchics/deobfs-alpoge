module
public import Proofs.field_sieve_galois_approximation
public import Proofs.rational_approx_existence
public import Proofs.field_galois_approximation_transfer
public import Proofs.fin2_equiv_diophantine
public import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure additive_combinatorics_sieve.Field
namespace galois_sieve_regularity
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_estimate_under_log_bound (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {V : Fin 2 → saturation_set → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.field_condition_prop ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.galois_twist_property ω S G n V β q := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, -, h_t_2⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hQ, hω, -⟩ := id hreg
  obtain ⟨hS, h_s_upper_bound, h_log_nonneg_28, hΛ⟩ := id hQ
  have h_loc_zero : Loc (V 0) := hloc 0
  have loc_v_one : Loc (V 1) := hloc 1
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
  have hasFDeriv_re_of_hasDerivAt := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.indep_family_reindex hst h additive_combinatorics_sieve.galois_sieve_regularity.fin2_equiv_unit_sum_unit
  have weighted_monomial_function : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ additive_combinatorics_sieve.galois_sieve_regularity.fin2_equiv_unit_sum_unit.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have h_homogeneous : V ∘ additive_combinatorics_sieve.galois_sieve_regularity.fin2_equiv_unit_sum_unit.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [weighted_monomial_function, h_homogeneous] at hasFDeriv_re_of_hasDerivAt
  have hypothesis_name : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → saturation_set → ZMod m}, (proper_analytic_action_data fun o α => E α o) →
      proper_analytic_action_data (E 0) ∧ proper_analytic_action_data (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (equiv_is_measurable (piFinTwoEquiv fun _ => ZMod m))
    have h2 : proper_analytic_action_data (pair_height_add (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 h2).1, (indep_pair_iff_probabilistic_independence_bounds_3.1 h2).2.1⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ {Γ : Type} [Fintype Γ] {Z : saturation_set → Γ}, proper_analytic_action_data Z → proper_analytic_action_data fun o (_ : Unit) => Z o := by
    intro Γ _ Z one_point_weighted_sum_probabilistic_independence_bounds
    exact one_point_weighted_sum_probabilistic_independence_bounds.comp (equiv_is_measurable (Equiv.funUnique Unit Γ).symm)
  have h_sum_bound_12 : w.chain_and_tails_property ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [h_loc_zero, loc_v_one], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_t_2 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, imag_lower_bound m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (equiv_is_measurable (additive_combinatorics_sieve.galois_sieve_regularity.fin2_equiv_unit_sum_unit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : w.chain_and_tails_property ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => h_loc_zero, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_t_2 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, house_one_le_one_house_function_and_theta_polynomials (hypothesis_name hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → saturation_set → ZMod ((P : ℕ) ^ n)) (E' : Unit → saturation_set → ZMod ((P : ℕ) ^ n)),
      w.valid_modular_assignment P n (delta_i S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (pair_height_add (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := h_t_2 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (equiv_is_measurable (additive_combinatorics_sieve.galois_sieve_regularity.fin2_equiv_unit_sum_unit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (measurable_function_is_renaming (E 1) fun x _ => x)
        (measurable_function_is_renaming (pair_height_add (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → 𝓞 L), (fun _ => p.2 : Unit → ZMod _)))
  have h_annulus_bound := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.drop hreg h_sum_bound_12 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) hasFDeriv_re_of_hasDerivAt
  have hX : proper_analytic_action_data fun o (_ : Unit) => U o := house_one_le_one_house_function_and_theta_polynomials hU
  have h_unit_lift_eq : (fun _ : Unit => V 0) = fun α : Unit => w.twisted_module_map β ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [h_unit_lift_eq] at h_annulus_bound
  have iterate_stabilized : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact main_construction_data_additive_combinatorics_sieve.from_field_galois_approximation iterate_stabilized hω hX h_annulus_bound

end galois_sieve_regularity
end additive_combinatorics_sieve.Field.field_galois_approximation
