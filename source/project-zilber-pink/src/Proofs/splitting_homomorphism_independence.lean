module

public import Proofs.lift_extension_structure_2

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (measurable_function_is_renaming Z_independent_of_itself)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (shift_associativity)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (projection_ignores_independent_summand)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem splitting_lemma_surjective_hom (φ : Γ →+ Δ) (hφ : Function.Surjective φ) :
    ∃ (s : Δ → Γ) (ψ : Γ → φ.ker), (∀ x, s (φ x) + ψ x = x) ∧
      (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨t, hs⟩ := hφ.hasRightInverse
  refine ⟨t, fun x => ⟨x - t (φ x), by simp [hs _]⟩,
    fun x => add_sub_cancel _ _, fun x k => Subtype.ext ?_, fun x y h => ?_, fun ⟨k, d⟩ => ?_⟩
  · change x + (k : Γ) - _ = k + (x - _)
    rw [map_add, AddMonoidHom.mem_ker.1 k.2, add_zero]
    abel
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [h.2] at h
    exact sub_left_injective h.1
  · have hd : φ (t d + k) = d := by
      rw [map_add, AddMonoidHom.mem_ker.1 k.2, hs, add_zero]
    exact ⟨_, Prod.ext (Subtype.ext (by simp only [hd]; abel)) hd⟩
variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : saturation_set → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem independence_preservation_under_bijection (hE : proper_analytic_action_data E) {ψ : Γ → Θ} {φ : Γ → Δ}
    (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : saturation_set → Λ} (h : Indep Z E) : proper_analytic_action_data (ψ ∘ E) ∧ Indep (ψ ∘ E) (pair_height_add Z (φ ∘ E)) := by
  have u : proper_analytic_action_data (pair_height_add (ψ ∘ E) (φ ∘ E)) := independent_family_measure.equiv_preserves_valid_config hE (Equiv.ofBijective _ bij)
  obtain ⟨u, -, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u
  exact ⟨u, (Indep.shift_associativity (h.mono (independent_family_measure.Z_independent_of_itself Z)
    (independent_family_measure.measurable_function_is_renaming E fun x => (ψ x, φ x))) i).2⟩
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]
theorem distributional_equality_under_map {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ}
    (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (surj_onto_image : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y)
    (hE : proper_analytic_action_data (pair_height_add E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : stabilizer_of_coloring (χ ∘ E') y) : preserves_truncation E (c • gamma_condition W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      preserves_truncation (φ ∘ E) (c • gamma_condition W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  open independent_family_measure in
  classical
  obtain ⟨sub_zero_one, h_indep_surj, residue_field_alg_instance⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  set Z := fun ω => E ω + μ (E' ω)
  obtain ⟨-, ψ, -, hψ, term_fspuax⟩ := splitting_lemma_surjective_hom φ hφ
  obtain ⟨s, ψ', hs, -, obtain_property⟩ := splitting_lemma_surjective_hom χ hχ
  obtain ⟨extended_dimension_count, iK⟩ := independence_preservation_under_bijection h_indep_surj obtain_property residue_field_alg_instance
  let μ' := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x =>
    AddMonoidHom.mem_ker.2 (maps x (AddMonoidHom.mem_ker.1 x.2))
  have h_surjective_5 : Function.Surjective μ' := fun k => by
    obtain ⟨x, hx, e⟩ := surj_onto_image k (AddMonoidHom.mem_ker.1 k.2)
    exact ⟨⟨x, AddMonoidHom.mem_ker.2 hx⟩, Subtype.ext e⟩
  have psi_fintype : Indep (ψ ∘ Z) (pair_height_add E (χ ∘ E')) := by
    convert (Indep.apply_equiv_x (extended_dimension_count.comp (surjective_add_hom_is_measurable μ' h_surjective_5)) (iK.mono (measurable_function_is_renaming _ μ') (Z_independent_of_itself _))
      fun t => Equiv.addRight (ψ (t.1 + μ (s t.2)))).2 using 1
    funext ω
    show ψ (E ω + μ (E' ω)) = _
    simp only [Equiv.coe_addRight, ← hψ]
    conv_lhs => rw [← hs (E' ω)]
    rw [map_add, add_assoc]
    rfl
  have chi_eq_implies_phi_eq : ∀ a b, χ a = χ b → φ (μ a) = φ (μ b) := fun a b h => by
    have := maps (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have h_injective : ∀ {Λ : Type} (f : Γ → Λ) (hf : ∀ a b, f a = f b → φ a = φ b),
      measurable_wrt (φ ∘ Z) (pair_height_add (f ∘ E) (χ ∘ E')) := fun f hf ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    change φ (E ω + μ (E' ω)) = φ (E ω' + μ (E' ω'))
    rw [map_add, map_add, hf _ _ e₁, chi_eq_implies_phi_eq _ _ e₂]
  have loc : Loc Z := hE.1.comp fun p => p.1 + μ p.2
  have fix : ∀ {Λ : Type} (f : Γ → Λ), stabilizer_of_coloring (f ∘ Z) (c • gamma_condition W (f ∘ Z)) :=
    fun f => (fixed_set_of_cocycle_nonempty_closed _).1.smul c _ (W_Z_satisfies_predicate (loc.comp f))
  have n := (loc_implies_of_construction (W := W) (loc.comp ψ)).smul c
  have f₀ := h_injective id fun _ _ => congrArg φ
  have param_power := (fix φ).mono f₀
  have hT := hy.mono (Z_satisfies_property_with_shift E (χ ∘ E'))
  rw [((W_eq_of_mutual_equiv (measurable_function_is_renaming Z fun x => (ψ x, φ x)) fun _ _ e => term_fspuax.1 e).symm.trans
    (indep_pair_map_add_and_orthogonal (psi_fintype.mono (Z_independent_of_itself _) f₀)).1), box_equivariant, ← (dist_add_indep_eq psi_fintype n (fix ψ) param_power hT).2,
    projection_ignores_independent_summand psi_fintype (array_satisfies_property_with_shift _ _) n (fix ψ)
      ((fixed_set_of_cocycle_nonempty_closed _).1.box _ param_power _ hT)]
  have key := projection_commutes_with_addition (independence_preservation_under_bijection sub_zero_one term_fspuax (residue_field_alg_instance.symm.mono (measurable_function_is_renaming _ χ) (Z_independent_of_itself E))).2
    (Z_satisfies_property_with_shift _ _) (fun q _ => (zero_cone_shift_subtraction_properties q).le)
    (fixed_set_of_cocycle_nonempty_closed _).1.zero (((fixed_set_of_cocycle_nonempty_closed _).1.box _ ((fix φ).mono (h_injective φ fun _ _ => id))
      _ (hy.mono (Z_satisfies_property_with_shift _ _))).mono (measurable_function_is_renaming _ Prod.swap))
  rw [midpoint_zero_left, midpoint_zero_left] at key
  rw [← barycenter_eq_of_equivalent (measurable_function_is_renaming E fun x => (ψ x, φ x)) fun _ _ e => term_fspuax.1 e]
  exact key
theorem equivalence_invariance_under_composition {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (saturation_set → Δ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) (hE : proper_analytic_action_data E) : meet_ladder W c (fun E => y (φ ∘ E)) E = meet_ladder W c y (φ ∘ E) := by
  obtain ⟨E', u', i⟩ := integer_module_rank_bound Γ hE.1
  have b := surjective_add_hom_is_measurable φ hφ
  have u := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, u', i.symm⟩
  have key := distributional_equality_under_map hφ hφ (μ := AddMonoidHom.id Γ) (fun _ h => h)
    (fun x hx => ⟨x, hx, rfl⟩) u c (hy.span_implies (u'.comp b))
  simp only [AddMonoidHom.id_apply, map_add] at key
  rw [equiv_map_expansion (hy.comp b) c u, equiv_map_expansion hy c (indep_pair_iff_probabilistic_independence_bounds_3.2
    ⟨hE.comp b, u'.comp b, i.symm.mono (independent_family_measure.measurable_function_is_renaming _ _)
      (independent_family_measure.measurable_function_is_renaming _ _)⟩), op_commutativity _ (c • _), op_commutativity _ (c • _)]
  exact key
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation
