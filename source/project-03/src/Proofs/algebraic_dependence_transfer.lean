module
public import Proofs.dual_height_implication
public import Proofs.algebraic_independence_transfer
public import Proofs.residue_map_valuation
public import Proofs.dual_property_symmetry_2
public import Mathlib.FieldTheory.AlgebraicClosure
public import Proofs.valuation_residue_lift
public import Proofs.algebraic_transfer_residue
public import Proofs.valuation_residue_map

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal

namespace residue_map_and_algebraic_transfer

theorem valuation_composition_transfer_residue_map_and_algebraic_transfer {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Φ]
    [Algebra dual_algebraic_closure_Q Ω] {g : ℕ} (i : F →ₐ[dual_algebraic_closure_Q] Φ) (l : Φ →ₐ[dual_algebraic_closure_Q] Ω) (w : Valuation Ω ℝ≥0) (x : Fin g → Φ)
    (h : approximation_property_comap i (edge_point w l) x) : approximation_property_comap (l.comp i) w (l ∘ x) := by
  intro P
  have hP := h P
  simp only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hP ⊢
  rw [show MvPolynomial.eval₂ ((l.comp i : F →+* Ω)) (l ∘ x) P = l (MvPolynomial.eval₂ (i : F →+* Φ) x P) from
    (MvPolynomial.eval₂_comp_left (l : Φ →+* Ω) (i : F →+* Φ) x P).symm]
  exact hP

theorem is_algebraic_subfield_extension_residue_map_valuation_subring_2 {κ : Type} [Field κ] (M P : Subfield κ) (N : IntermediateField P κ)
    (h : (M : Set κ) ⊆ N) {y : κ} (hy : IsAlgebraic M y) : IsAlgebraic N y := by
  letI : Algebra M N := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower M N κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap M N) := fun a b hab =>
    Subtype.ext (congrArg (fun z : N => (z : κ)) hab)
  exact IsAlgebraic.extendScalars (R := M) (S := N) hinj hy

end residue_map_and_algebraic_transfer

private theorem algebraic_dependence_conclusion_private (hC : residue_map_valuation_subring.residue_lift_subfield_preimage) (hX : residue_map_and_algebraic_transfer.algebraic_independence_transfer_residue_map_and_algebraic_transfer)
    (hR : residue_map_and_algebraic_transfer.valuation_integral_closure_property_residue_map_and_algebraic_transfer_3) : multi_hypothesis_to_valuation_composition_implication := by
  intro _ h_intro_assumption_6 h_norm_bound_4 h_ring F E Ω _ _ _ _ _ _ b e s w hw g Φ _ _ i₁ i₂ c l u H_product_rule l_ne_one linear_le_tower h_linear_le_tower h_remaining_12 h_generic h_remaining_16
  have h1 : ∀ z, l (i₁ z) = e (u z) := fun z => AlgHom.congr_fun l_ne_one z
  have h2 : ∀ z, l (i₂ z) = b z := fun z => AlgHom.congr_fun linear_le_tower z
  have hwl : valuation_extends_value_group s (edge_point w l) := ⟨fun c => (congrArg w (l.commutes c)).trans (hw.1 c), fun x => hw.2 (l x)⟩
  obtain ⟨full_partition_conditions, h_t_upper⟩ := h_linear_le_tower
  obtain ⟨theta_shifted_by_characteristic, h_continuous_4⟩ := h_remaining_12
  have approx_comap_prop : approximation_property_comap e w (b ∘ full_partition_conditions) := (h_norm_bound_4 F E Ω b e s w hw h_generic).2.1 g full_partition_conditions h_t_upper.gauss_norm
  have alg_indep_result := (residue_map_valuation_subring.algebraic_independence_residue_equiv_main E Ω (e : E →+* Ω) w g (b ∘ full_partition_conditions) fun j => h_t_upper.frame.mem j).1 approx_comap_prop
  have h_continuous_on_2 : approximation_property_comap i₁ (edge_point w l) (c ∘ theta_shifted_by_characteristic) :=
    (h_norm_bound_4 F F Φ c i₁ s (edge_point w l) hwl h_remaining_16).2.1 g theta_shifted_by_characteristic h_continuous_4.gauss_norm
  have h_approx_comap : approximation_property_comap (e.comp u) w ((l.comp c) ∘ theta_shifted_by_characteristic) := l_ne_one ▸ residue_map_and_algebraic_transfer.valuation_composition_transfer_residue_map_and_algebraic_transfer i₁ l w _ h_continuous_on_2
  have h_scaling_factor := (residue_map_valuation_subring.algebraic_independence_residue_equiv_main F Ω ((e.comp u) : F →+* Ω) w g ((l.comp c) ∘ theta_shifted_by_characteristic)
    fun j => h_continuous_4.frame.mem j).1 h_approx_comap
  have residue_le : residue_map_valuation_subring.residue_subfield_closure w (Set.range ((e.comp u) : F →+* Ω)) ≤ residue_map_valuation_subring.residue_subfield_closure w (Set.range (e : E →+* Ω)) := by
    refine Subfield.closure_mono (Set.image_mono ?_)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact ⟨⟨u z, rfl⟩, hz⟩
  have h_independent_pair_2 : independent_pair_structure s (edge_point w l) i₂ i₁ := by
    intro n x hx e'
    have hx' : ∀ cc : Fin n → dual_algebraic_closure_Q, w (b (∑ i, cc i • x i)) = Finset.univ.sup fun i => s.v (cc i) := fun cc => by
      rw [← h2]
      exact hx cc
    have h := h_generic n x hx' (u ∘ e')
    show w (l (∑ i, i₂ (x i) * i₁ (e' i))) = Finset.univ.sup fun i => w (l (i₁ (e' i)))
    simp only [map_sum, map_mul, h1, h2]
    exact h
  have h_dual_compatibility : dual_algebra_compatibility i₂ i₁ := Dual.dual_valuation_properties.dual_property_symmetry_consequence _ _ _ _ _ _ _ _ H_product_rule
  have h_trivializing_tuple_2 : exists_trivializing_tuple s g (edge_point (edge_point w l) i₂) := by
    have e2 : edge_point (edge_point w l) i₂ = edge_point w b := by
      rw [← linear_le_tower]
      rfl
    rw [e2]
    exact ⟨full_partition_conditions, h_t_upper⟩
  have fraction_surj := (h_ring F F Φ i₂ i₁ s (edge_point w l) hwl g h_dual_compatibility h_trivializing_tuple_2 h_independent_pair_2).1
  set S : Set Φ := i₂ '' {x | edge_point w l (i₂ x) ≤ 1} ∪ i₁ '' {x | edge_point w l (i₁ x) ≤ 1}
  have h_weight_bound : ∀ y ∈ S, w (l y) ≤ 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  set κ := IsLocalRing.ResidueField w.valuationSubring
  set residue_subfield_2 : Subfield κ := residue_map_valuation_subring.residue_subfield_closure w (Set.range ((e.comp u) : F →+* Ω))
  set M : IntermediateField residue_subfield_2 κ := IntermediateField.adjoin residue_subfield_2 (Set.range (residue_map_valuation_subring.residue_map_dual_number_valuation w ∘ b ∘ full_partition_conditions))
  have h_subfield_subset : (Subfield.closure (Set.range (residue_map_valuation_subring.residue_map_dual_number_valuation w ∘ b ∘ full_partition_conditions)) : Set κ) ⊆ M :=
    (Subfield.closure_le (t := M.toSubfield)).2 (IntermediateField.subset_adjoin residue_subfield_2 _)
  have hsub : Subfield.closure (residue_map_valuation_subring.residue_map_dual_number_valuation w '' (l '' S)) ≤ (algebraicClosure M κ).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show _ ∈ algebraicClosure M κ
    rw [mem_algebraicClosure_iff]
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h2]
      exact residue_map_and_algebraic_transfer.is_algebraic_subfield_extension_residue_map_valuation_subring_2 _ residue_subfield_2 M h_subfield_subset (hC F Ω b s w g full_partition_conditions h_t_upper x ((h2 x) ▸ hx))
    · rw [h1]
      have residue_map_in_set : residue_map_valuation_subring.residue_map_dual_number_valuation w (e (u x)) ∈ residue_subfield_2 :=
        Subfield.subset_closure ⟨_, ⟨⟨x, rfl⟩, (h1 x) ▸ hx⟩, rfl⟩
      have is_step_fn : residue_map_valuation_subring.residue_map_dual_number_valuation w (e (u x)) ∈ M := M.algebraMap_mem ⟨_, residue_map_in_set⟩
      exact isAlgebraic_algebraMap (⟨_, is_step_fn⟩ : M)
  have h_is_algebraic_3 : ∀ j, IsAlgebraic M ((residue_map_valuation_subring.residue_map_dual_number_valuation w ∘ (l.comp c) ∘ theta_shifted_by_characteristic) j) := fun j =>
    (mem_algebraicClosure_iff).1 (hsub (hR Φ Ω (l : Φ →+* Ω) w S h_weight_bound fraction_surj (c (theta_shifted_by_characteristic j)) (h_continuous_4.frame.mem j)))
  have h_residue_subfield_result := hX κ residue_subfield_2 (residue_map_valuation_subring.residue_subfield_closure w (Set.range (e : E →+* Ω))) g _ _ residue_le h_scaling_factor alg_indep_result h_is_algebraic_3
  have hG : approximation_property_comap e w ((l.comp c) ∘ theta_shifted_by_characteristic) :=
    (residue_map_valuation_subring.algebraic_independence_residue_equiv_main E Ω (e : E →+* Ω) w g ((l.comp c) ∘ theta_shifted_by_characteristic) fun j => h_continuous_4.frame.mem j).2 h_residue_subfield_result
  exact h_intro_assumption_6 F E Ω (l.comp c) e s w hw g theta_shifted_by_characteristic ⟨theta_shifted_by_characteristic, h_continuous_4⟩ hG

public theorem algebraic_dependence_conclusion_public : multi_hypothesis_to_valuation_composition_implication :=
  algebraic_dependence_conclusion_private residue_map_valuation_subring.algebraic_dependence_under_valuation_proof residue_map_and_algebraic_transfer.is_residue_map_and_algebraic_transfer residue_map_and_algebraic_transfer.valuation_integral_closure_property_residue_map_and_algebraic_transfer_2

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
