module

public import Proofs.field_structure_predicates
public import Proofs.galois_filtration_valuation_ext
public import Proofs.galois_orthogonality
public import Proofs.galois_covering_bound
public import Proofs.entropy_sum_bounds_2
public import Proofs.coordinate_map_expansion_surjective
public import Proofs.uniform_fiber_cardinality
public import Proofs.coboundary_entropy
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.weighted_sum_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem loc_construction_vanishes {K : Type} [Field K] (V : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, saturation_set → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (convex_combination_probabilistic_independence_bounds_3 V Z t).step_mean = 0 := by
  have key : ∀ l : List V.M.F, (∀ x ∈ l, x.step_mean = 0) → (l.foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold convex_combination_probabilistic_independence_bounds_3 span_of_finset_pairwise
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, additive_combinatorics_sieve.localized_coboundary_vanishes V (hL j), mul_zero]

theorem independence_and_rank_bound (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {κ : Type} [Fintype κ] [DecidableEq κ] {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (h_ratio_le : proper_analytic_action_data (fun o => ((fun γ => X γ o), (fun α => W α o))))
    (hP : prime_ideal_degree p ∣ ω) (s : (∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) → κ → 𝓞 L) :
    Indep (fun o α => p.1.ι (s (fun γ => X γ o) α) + compose_projection_inclusion p (W α) o) (fun o γ => X γ o) ∧
      mutually_independent (fun α o => p.1.ι (s (fun γ => X γ o) α) + compose_projection_inclusion p (W α) o) := by
  obtain ⟨R, _, e, he⟩ := additive_combinatorics_sieve.Field.coord_map_quotient.coord_map_finite_decomposition (w.ext_galois_basis 1) p.1.ι hP
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  obtain ⟨-, hW, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_ratio_le
  have hE : proper_analytic_action_data fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hW _
  have h_eval_ne_prob : Indep (fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) (fun o γ => X γ o) :=
    h_ae_linear.symm.mono (fun o o' h => by simp only [h]) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself _)
  have hS := Indep.apply_equiv_x hE h_eval_ne_prob fun x => Equiv.piCongrRight fun α =>
    Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (s x α))) (Equiv.refl R)
  have key : ∀ o α, p.1.ι (s (fun γ => X γ o) α) + compose_projection_inclusion p (W α) o = RingHom.kerLift p.1.ι
      ((Equiv.piCongrRight fun α => Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι)
        (s (fun γ => X γ o) α))) (Equiv.refl R)) ((Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) α).1 := by
    intro o α
    show _ = RingHom.kerLift p.1.ι (Ideal.Quotient.mk _ (s (fun γ => X γ o) α) + (e (W α o)).1)
    rw [he, map_add, RingHom.kerLift_mk, RingHom.kerLift_mk]
    first | rfl | simp [compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map]
  refine ⟨hS.2.mono (fun o o' h => funext fun α => by
    rw [key o α, key o' α]
    exact congrArg (fun v => RingHom.kerLift p.1.ι (v α).1) h)
    (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself _), ?_⟩
  have hF := (indep_pi_iff.1 hS.1).2
  have hc := composition_preserves_property_additive_combinatorics_sieve hF fun _ z => RingHom.kerLift p.1.ι z.1
  convert hc using 1
  funext α o
  exact key o α

theorem restriction_compatibility_variant {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) {fast_growth_property : partition_block} (hBX : fast_growth_property.Is (fun o α => X (pos α) o))
    (t : κ → ℝ≥0) (Y : κ → saturation_set → algebraic_closure_zmod p.1.P)
    (hY : Y = (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) ∨ Y = fun α => compose_projection_inclusion p (W α)) :
    w.tomasking_structure.field_map p (convex_combination_probabilistic_independence_bounds_3 w.W Y t ⊞₂ fast_growth_property.top w.W) = convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) Y t ⊞₂ fast_growth_property.top (w.A.res p.1.P) := by
  have h_finite_int_field : Indep (fun o α => Y α o) (fun o γ => X γ o) ∧ mutually_independent Y := by
    rcases hY with rfl | rfl
    · have := independence_and_rank_bound w p hG.proper_analytic_action_13 hG.dvd fun x α => inv_apply_2 (w.ext_galois_basis 1) (x (pos α))
      simpa only [compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map] using this
    · have := independence_and_rank_bound w p hG.proper_analytic_action_13 hG.dvd fun _ _ => 0
      simpa only [map_zero, zero_add] using this
  obtain ⟨hI, hF⟩ := h_finite_int_field
  have subfield_gen_canonical_le : ∀ α, Loc (Y α) := hF.1
  have fderiv_input : Indep (fun o α => Y α o) (fun o α => X (pos α) o) :=
    hI.mono (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself _) fun o o' h => funext fun α => by
      simp only [congrFun h (pos α)]
  have htop : fast_growth_property.top w.W = gamma_condition w.W (fun o α => X (pos α) o) := by
    unfold partition_block.top gamma_condition
    rw [hBX]
  have h_in_ideal_prod : fast_growth_property.top (w.A.res p.1.P) = gamma_condition (w.A.res p.1.P) (fun o α => X (pos α) o) := by
    unfold partition_block.top gamma_condition
    rw [hBX]
  rw [htop, h_in_ideal_prod, galois_orthogonality_approximation.map_preserves_independent_sum w p (additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form.entropy_sum_is_measurable w.tomasking_structure Y t subfield_gen_canonical_le)
    (loc_construction_vanishes w.W subfield_gen_canonical_le t) fderiv_input hBX.unit_avoidance_subset, additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_commutes_with_rescaling (w := w) p hF subfield_gen_canonical_le t]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.weighted_sum_independence

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.injective_map_convolution_restriction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem restriction_compatibility_variant {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) {fast_growth_property : partition_block} (hBX : fast_growth_property.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (Y : κ → saturation_set → algebraic_closure_zmod p.1.P)
    (hY : Y = (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) ∨ Y = fun α => compose_projection_inclusion p (W α)) :
    w.tomasking_structure.field_map p (convex_combination_probabilistic_independence_bounds_3 w.W Y t ⊞₂ fast_growth_property.top w.W) = convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) Y t ⊞₂ fast_growth_property.top (w.A.res p.1.P) :=
  weighted_sum_independence.restriction_compatibility_variant hG hBX t Y hY

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.injective_map_convolution_restriction
