module
public import Proofs.differential_transcendence_construction
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace homogeneous_system_construction

def mk_homogeneous_system {F : Type} [Field F] [NumberField F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : aeval_scaling_coefficients ρ) (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data) (hs : ω.derivation_vanishing_property_good_points_derivations) (hc : ω.ring_like_structure_on_relation) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] : number_field_setup where
  k := F
  r := r
  ι := ι
  ρ := ρ
  homogeneous := hρ
  ω := ω
  G := G
  spanning := hs
  closed := hc
  E := E

theorem extend_polynomials_preserves_property {F : Type} [Field F] [NumberField F] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : aeval_scaling_coefficients ρ) (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data) (hs : ω.derivation_vanishing_property_good_points_derivations) (hc : ω.ring_like_structure_on_relation) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F) :
    (mk_homogeneous_system hρ ω G hs hc E).differential_jacobian_criterion (Sum.elim ρ σ) ω.c := by
  let S := mk_homogeneous_system hρ ω G hs hc E
  refine ⟨fun (a i : Fin S.ω.g) => if a = i then (1 : S.E) else 0, fun L _ _ _ _ o x ho hx h_x_decomposition => ?_⟩
  have opaque_X_property_from_group_data : S.ω.base_point_condition o x := ⟨ho, hx, fun i => h_x_decomposition (Sum.inl i)⟩
  refine ⟨opaque_X_property_from_group_data, fun D => ⟨fun a => ?_, fun i b hb => ?_⟩⟩
  · symm
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans ?_
    · have h : ¬ a = b := fun h => hb h.symm
      simp only [h, if_false, zero_smul]
    · simp only [if_true, one_smul]
      rfl
  · exact gluing_data_structure_derivation_height_main.derivation_explicit_sum_formula S.homogeneous opaque_X_property_from_group_data hb i (D.restrictScalars S.k)

end homogeneous_system_construction

open homogeneous_system_construction in
theorem height_function_bound_derivation_height_main_3 : homogeneous_system_construction := by
  intro G hG g F _ _ r ι ι' _ _ ρ hρ ω grothendieck_group hs hc σ hσ hcard h_rho_cond sigma_threshold E _ _ _ z P hP h_stabilizer_comap
  have hσ' : aeval_scaling_coefficients (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [hρ i, hσ i]
  have h_antidiag_card_bound : Fintype.card (ι ⊕ ι') + r + ω.g ≤ g := by
    rw [Fintype.card_sum]; omega
  have hd : ∀ i, (Sum.elim ρ σ i).totalDegree ≤ g := by
    rintro (i | i)
    exacts [h_rho_cond i, sigma_threshold i]
  have hcd : ∀ a b l, (ω.c a b l).totalDegree ≤ g := fun a b l =>
    ((ω.homogeneous a b l).totalDegree_le).trans (by omega)
  have hon : P.is_pull_family (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [P.2.1 i, h_stabilizer_comap i]
  rcases hG (mk_homogeneous_system hρ ω grothendieck_group hs hc E) g ω.g (ι ⊕ ι') (Sum.elim ρ σ) ω.c hσ' (extend_polynomials_preserves_property hρ ω grothendieck_group hs hc E σ) h_antidiag_card_bound
    hd hcd z P hP hon with ⟨H, hH, h_sum_bound_19⟩ | h
  · exact Or.inl ⟨H, hH, fun b hb i => h_sum_bound_19 b hb (Sum.inr i)⟩
  · refine Or.inr (h.trans (le_of_eq ?_))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, shifted_bound_function_algebraic_independence_bounding, add_assoc]
    rfl

end valuation_height_bounds_4.derivation_height_main
