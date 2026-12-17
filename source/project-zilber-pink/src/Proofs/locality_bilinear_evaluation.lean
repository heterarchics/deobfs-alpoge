module
public import Proofs.galois_twist_approximation
public import Proofs.bilinear_form_conjugation
public import Proofs.field_pair_relation
public import Proofs.weighted_sum_independence
public import Proofs.galois_approximation_isometry
public import Proofs.bilinear_form_support
public import Proofs.independence_disjoint_supports
public import Proofs.independence_divisibility
public import Proofs.equidistribution_independence
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.finset_sum_pair_ops
public import Proofs.kernel_equivariance_local
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition
public import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.locality_bilinear_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independence_via_disjoint_supports additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independence_via_divisibility

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem evaluation_well_defined_on_equivalence_locality_bilinear_evaluation (p : transcendental_witness L) {w : main_construction_data_additive_combinatorics_sieve L} {N : ℕ} (Z : saturation_set → uniform_ball w.D N) {o o' : saturation_set} (h : Z o = Z o') :
    compose_projection_inclusion p Z o = compose_projection_inclusion p Z o' := by
  have e : w.twisted_module_map 1 Z o = w.twisted_module_map 1 Z o' := by
    show inv_apply_2 _ (Z o) = inv_apply_2 _ (Z o')
    rw [h]
  unfold compose_projection_inclusion
  rw [e]

theorem loc_preserved_under_map_shear_matrix_equidistribution {Γ Δ : Type} {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (h : measurable_wrt Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  exact ⟨I, fun o o' h_support_finite_7 => h o o' (hI h_support_finite_7)⟩

theorem bilinear_form_inequality_with_update (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {sc : sieve_parameter_context} {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ}
    [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
    (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (h_deriv_approx : prime_ideal_degree p ∣ algebraic_closure_Q_in_C y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.W (Function.update (fun α => compose_projection_inclusion p (X (pos α))) α₀
        (fun o => compose_projection_inclusion p (X x) o - compose_projection_inclusion p (X y) o)) s)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ.scaled_y0 X) (eval_composed_map w p X (Function.update pos α₀ y) s) := by
  classical
  haveI : w.W.IsDense := additive_combinatorics_sieve.Field.Ext.is_dense_field_ext w.toExt
  obtain ⟨h_det_unit, -⟩ := indep_pi_iff.1 hX
  have hcg : ∀ γ γ' : ν, γ = γ' → compose_projection_inclusion p (X γ) = compose_projection_inclusion p (X γ') := by rintro γ _ rfl; rfl
  have hpx : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hpy : ∀ α, pos α ≠ y := fun α h => hy ⟨α, h⟩
  have hsub : ∀ (S : Finset ν) (γ : ν) (hγ : γ ∈ S) {o o' : saturation_set},
      (fun (δ : S) => X δ o) = (fun (δ : S) => X δ o') → X γ o = X γ o' :=
    fun S γ hγ o o' h => congrFun h ⟨γ, hγ⟩
  set D : saturation_set → algebraic_closure_zmod p.1.P := fun o => compose_projection_inclusion p (X x) o - compose_projection_inclusion p (X y) o with hD
  set Z₁ : κ → saturation_set → algebraic_closure_zmod p.1.P := Function.update (fun α => compose_projection_inclusion p (X (pos α))) α₀ D with finite_reindex_prop
  set Z₂ : κ → saturation_set → algebraic_closure_zmod p.1.P := Function.update (fun α => compose_projection_inclusion p (X (pos α))) α₀ (compose_projection_inclusion p (X y)) with h_decay
  set Z' : κ → saturation_set → Option (uniform_ball w.D (algebraic_closure_Q_in_C x)) := fun α o => if α = α₀ then some (X x o) else none with hZ'
  let S : κ → Finset ν := fun α => if α = α₀ then {x, y} else {pos α}
  have hS : Pairwise fun α β => Disjoint (S α) (S β) := by
    intro α β hαβ
    by_cases hα : α = α₀
    · have hβ : β ≠ α₀ := fun h => hαβ (hα.trans h.symm)
      simp only [S, if_pos hα, if_neg hβ, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hpx β hβ, hpy β⟩
    · by_cases hβ : β = α₀
      · simp only [S, if_neg hα, if_pos hβ, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hpx α hα, hpy α⟩
      · simp only [S, if_neg hα, if_neg hβ, Finset.disjoint_singleton_left, Finset.mem_singleton]
        exact hpos.ne hαβ
  have hxS : x ∈ S α₀ := by simp [S]
  have hyS : y ∈ S α₀ := by simp [S]
  have hpS : ∀ α, α ≠ α₀ → pos α ∈ S α := fun α hα => by simp [S, hα]
  have hf₁ : ∀ α, measurable_wrt (fun o => (Z₁ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [finite_reindex_prop, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, hD, evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p (X x) hx',
        evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [finite_reindex_prop, hZ', Function.update_of_ne hα, if_neg hα, evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p (X (pos α)) hp']
  have hf₂ : ∀ α, measurable_wrt (fun o => (Z₂ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [h_decay, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [h_decay, hZ', Function.update_of_ne hα, if_neg hα, evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p (X (pos α)) hp']
  have h_measurable_wrt_10 : ∀ α, measurable_wrt (Z₁ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₁ α o o' h)
  have h_measurable_z2 : ∀ α, measurable_wrt (Z₂ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₂ α o o' h)
  have hP₁ : mutually_independent fun α => pair_height_add (Z₁ α) (Z' α) := mutually_independent_via_disjoint_supports hX _ S hS hf₁
  have hP₂ : mutually_independent fun α => pair_height_add (Z₂ α) (Z' α) := mutually_independent_via_disjoint_supports hX _ S hS hf₂
  have hxy' : Indep (X x) (X y) :=
    indep_of_disjoint_supports_independence_via_disjoint_supports hX (S := {x}) (S' := {y}) (by simp [hxy]) (fun o o' h => hsub _ x (by simp) h)
      (fun o o' h => hsub _ y (by simp) h)
  have h_measurable_wrt_9 : measurable_wrt (Z' α₀) (X x) := fun o o' h => by simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, h]
  have hi₁ : ∀ α, Indep (Z₁ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      have h0 : Indep D (X x) := indep_diff_of_divisibility w p (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_det_unit x, h_det_unit y, hxy'⟩) h_deriv_approx
      refine h0.mono ?_ h_measurable_wrt_9
      intro o o' h
      simp only [finite_reindex_prop, Function.update_self]
      exact h
    · refine indep_of_disjoint_supports_independence_via_disjoint_supports hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [finite_reindex_prop, Function.update_of_ne hα]
        exact evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  have hi₂ : ∀ α, Indep (Z₂ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      refine (hxy'.symm.mono ?_ h_measurable_wrt_9)
      intro o o' h
      simp only [h_decay, Function.update_self]
      exact evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p _ h
    · refine indep_of_disjoint_supports_independence_via_disjoint_supports hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [h_decay, Function.update_of_ne hα]
        exact evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  obtain ⟨B, hB, h_field_membership_2⟩ := proper_analytic_action_data.dep_surjective_index (h_det_unit x)
    (indep_of_disjoint_supports_independence_via_disjoint_supports hX (S := {x}) (S' := Finset.univ.erase x)
      (Z' := fun o (γ : (Finset.univ.erase x : Finset ν)) => X γ o) (by simp)
      (fun o o' h => hsub _ x (by simp) h) (fun o o' h => h))
  have htop : B.top w.W = gamma_condition w.W (X x) := by
    show w.W.F (path_x.F B.projection_2) = w.W.F (path_x.F (Setoid.ker (X x)))
    rw [hB]
  have h_matrix_patch_eq : convex_combination_probabilistic_independence_bounds_3 w.W Z' s = s α₀ • B.top w.W := by
    rw [htop]
    unfold convex_combination_probabilistic_independence_bounds_3
    rw [finprod_single (Finset.mem_univ α₀) (fun i _ hi => by simp only [hZ', if_neg hi, W_const_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3])]
    simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte]
    congr 1
    exact W_eq_of_mutual_equiv (fun o o' h => congrArg some h) (fun o o' h => Option.some_injective _ h)
  have he : convex_combination_probabilistic_independence_bounds_3 w.W Z₁ s ⊞₂ s α₀ • B.top w.W = convex_combination_probabilistic_independence_bounds_3 w.W Z₂ s ⊞₂ s α₀ • B.top w.W := by
    rw [← h_matrix_patch_eq, ← additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_of_pair_decomposition (h := w.tomasking_structure) Z₁ Z' hP₁ hi₁ s,
      ← additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_of_pair_decomposition (h := w.tomasking_structure) Z₂ Z' hP₂ hi₂ s]
    unfold convex_combination_probabilistic_independence_bounds_3
    refine modular_pair_constructions.finite_sum_congruence_scaled_grid_lattice_3 fun j _ => ?_
    by_cases hj : j = α₀
    · subst hj
      congr 1
      refine W_eq_of_mutual_equiv ?_ ?_
      · intro o o' h
        simp only [finite_reindex_prop, h_decay, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p (X x) h2, h1]
      · intro o o' h
        simp only [finite_reindex_prop, h_decay, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p (X x) h2] at h1
        exact sub_right_inj.1 h1
    · simp only [finite_reindex_prop, h_decay, Function.update_of_ne hj]
  have hR : eval_composed_map w p X (Function.update pos α₀ y) s = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.W Z₂ s) := by
    unfold eval_composed_map
    congr 2
    funext α
    by_cases hα : α = α₀
    · subst hα
      rw [hcg _ _ (Function.update_self _ y pos)]
      simp only [h_decay, Function.update_self]
    · rw [hcg _ _ (Function.update_of_ne hα y pos)]
      simp only [h_decay, Function.update_of_ne hα]
  rw [hR]
  rcases eq_or_ne (s α₀) 0 with hs0 | hs0
  · have h12 : convex_combination_probabilistic_independence_bounds_3 w.W Z₁ s = convex_combination_probabilistic_independence_bounds_3 w.W Z₂ s := by
      unfold convex_combination_probabilistic_independence_bounds_3
      refine modular_pair_constructions.finite_sum_congruence_scaled_grid_lattice_3 fun j _ => ?_
      by_cases hj : j = α₀
      · subst hj
        rw [hs0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
      · simp only [finite_reindex_prop, h_decay, Function.update_of_ne hj]
    rw [h12]
  have compatibility_x : ∀ γ, γ ≠ x → B.is_compatible_with (X γ) := by
    intro γ hγ
    refine ⟨(h_det_unit γ).1, le_trans h_field_membership_2.2 (ker_le_of_equiv ?_)⟩
    exact fun o o' h => hsub _ γ (by simp [hγ]) h
  have twisted_complement : ∀ γ, γ ≠ x → B.bounded_prime_predicate w.W (gamma_condition w.W (compose_projection_inclusion p (X γ))) := by
    intro γ hγ
    have hf : measurable_wrt (compose_projection_inclusion p (X γ)) (X γ) := fun o o' h => evaluation_well_defined_on_equivalence_locality_bilinear_evaluation p _ h
    have hl : Loc (compose_projection_inclusion p (X γ)) := loc_preserved_under_map_shear_matrix_equidistribution (h_det_unit γ).1 hf
    exact stabilizer_of_coloring.identity_lift_in_equivalence_class (W_Z_satisfies_predicate hl) ⟨hl, le_trans (compatibility_x γ hγ).2 (ker_le_of_equiv hf)⟩
  have hcone : convex_cone_with_addition {u : w.W.M.F | B.bounded_prime_predicate w.W u} := (partition_block.set_properties B).1
  have hkx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (convex_combination_probabilistic_independence_bounds_3 w.W Z₂ s) := by
    refine partition_block.implies_block_move_decomposition ?_
    show span_of_finset_pairwise Finset.univ (fun j => s j • gamma_condition w.W (Z₂ j)) ∈ {u : w.W.M.F | B.bounded_prime_predicate w.W u}
    refine hcone.span_of_finset_pairwise fun j _ => hcone.smul _ _ ?_
    by_cases hj : j = α₀
    · subst hj
      simp only [h_decay, Function.update_self]
      exact twisted_complement y (Ne.symm hxy)
    · simp only [h_decay, Function.update_of_ne hj]
      exact twisted_complement (pos j) (hpx j hj)
  have hkp : ∀ γ, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ = x
    · subst hγ
      exact partition_block.predicate_implies_measure_equality (is_implies_measurable hB (Λ.fix _ _ (h_det_unit _)))
    · exact partition_block.implies_block_move_decomposition (stabilizer_of_coloring.identity_lift_in_equivalence_class (Λ.fix γ (X γ) (h_det_unit γ)) (compatibility_x γ hγ))
  have g_iterated_bound : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (Λ.scaled_y0 X) := by
    have kappa_injective : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (0 : w.W.M.F) := partition_block.implies_block_move_decomposition hcone.zero
    show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ (span_of_finset_pairwise Finset.univ fun γ => Λ.part γ (X γ))
    unfold span_of_finset_pairwise
    generalize (Finset.univ : Finset ν).toList = l
    induction l with
    | nil => exact kappa_injective
    | cons a l ih => exact field_pair_closed_under_addition w.tomasking_structure B (hkp a) ih
  have h_norm_nonzero : (Λ.scaled_y0 X).step_mean = 0 :=
    is_nonpositive_on_special_set.step_mean (val_zero_under_fold (h := w.tomasking_structure) (fun γ => Λ.part γ (X γ)) (fun γ => Λ.valid_implies_well_formed γ (X γ) (h_det_unit γ))
      (Finset.univ : Finset ν).toList)
  obtain ⟨h_le_two_s_minus_t, frobenius_preserved⟩ := field_pair_scaling_preservation w.tomasking_structure B hs0 hkx
  have h_scaling_preserved := (field_pair_scaling_preservation w.tomasking_structure B hs0 g_iterated_bound).2
  have hx : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto w.tomasking_structure (convex_combination_probabilistic_independence_bounds_3 w.W Z₁ s) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_property_preservation Z₁ (mutually_independent_via_disjoint_supports hX Z₁ S hS h_measurable_wrt_10) s
  have hx' : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto w.tomasking_structure (convex_combination_probabilistic_independence_bounds_3 w.W Z₂ s) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_property_preservation Z₂ (mutually_independent_via_disjoint_supports hX Z₂ S hS h_measurable_z2) s
  have hT : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto w.tomasking_structure (s α₀ • B.top w.W) := by
    rw [htop]
    exact (additive_combinatorics_sieve.Field.field_galois_approximation.loc_implies_property (h_det_unit x).1).smul _
  have hT' : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto w.tomasking_structure (s α₀ • B.neg_2 w.W) := (additive_combinatorics_sieve.Field.field_galois_approximation.element_of_type_B_satisfies_property B).smul _
  exact additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_inequality_under_conjugation p hx hx' hT hT' h_le_two_s_minus_t he frobenius_preserved h_scaling_preserved h_norm_nonzero

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.locality_bilinear_evaluation
