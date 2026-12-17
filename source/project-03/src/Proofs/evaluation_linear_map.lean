module
public import Proofs.determinant_transfer_identity

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting Matrix

variable {k : Type} [Field k] {𝒮 : graded_ring_data k} {T : Type} [CommRing T] [Algebra k T] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T)

theorem determinant_formula_for_evaluation (l : rational_approximation_data 𝒮) (ω : M.polynomial_dual_number_geometry.triple_from_pair) :
    build_triple M l ω = (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.dual_number_component_extraction.form (l.2 i) (j.elim 0 fun b => M.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (M.dual_number_component_extraction.func (l.1 b)))) none
      fun i => M.dual_number_component_extraction.form (l.2 i) ω).det := by
  unfold build_triple
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply]

theorem additive_constant_substitution_determinant_identities (l : rational_approximation_data 𝒮) (ω ω' : M.polynomial_dual_number_geometry.triple_from_pair) : build_triple M l (ω + ω') = build_triple M l ω + build_triple M l ω' := by
  have h : (fun i => M.dual_number_component_extraction.form (l.2 i) (ω + ω')) =
      (fun i => M.dual_number_component_extraction.form (l.2 i) ω) + fun i => M.dual_number_component_extraction.form (l.2 i) ω' :=
    funext fun i => map_add _ _ _
  rw [determinant_formula_for_evaluation, determinant_formula_for_evaluation, determinant_formula_for_evaluation M l ω', h, det_updateCol_add]

theorem evaluation_smul_admissible_structure_main_existence (l : rational_approximation_data 𝒮) (t : T) (ω : M.polynomial_dual_number_geometry.triple_from_pair) : build_triple M l (t • ω) = t * build_triple M l ω := by
  have h : (fun i => M.dual_number_component_extraction.form (l.2 i) (t • ω)) = t • fun i => M.dual_number_component_extraction.form (l.2 i) ω :=
    funext fun i => map_smul _ _ _
  rw [determinant_formula_for_evaluation, determinant_formula_for_evaluation, h, det_updateCol_smul]

def evaluation_linear_map_admissible_structure_main_existence (l : rational_approximation_data 𝒮) : M.polynomial_dual_number_geometry.triple_from_pair →ₗ[T] T where
  toFun := build_triple M l
  map_add' := additive_constant_substitution_determinant_identities M l
  map_smul' := evaluation_smul_admissible_structure_main_existence M l

@[simp] theorem evaluation_linear_map_coeq (l : rational_approximation_data 𝒮) (ω : M.polynomial_dual_number_geometry.triple_from_pair) : evaluation_linear_map_admissible_structure_main_existence M l ω = build_triple M l ω := rfl

theorem vanishes_on_special_element (l : rational_approximation_data 𝒮) (z : M.polynomial_dual_number_geometry.degree_submodule 𝒮.order) :
    build_triple M l (M.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules z) = 0 := by
  have h := M.unit_valued_at_one (fun j => Option.elim (finSuccEquiv 𝒮.rank j) z fun b => M.dual_number_component_extraction.func (l.1 b))
    fun i => l.2 (finSuccEquiv 𝒮.rank i)
  rw [build_triple, ← det_submatrix_equiv_self (finSuccEquiv 𝒮.rank)]
  convert h using 2
  ext i j
  simp only [submatrix_apply, of_apply]
  cases finSuccEquiv 𝒮.rank j <;> rfl

theorem algebra_map_evaluation_scaling {T' : Type} [CommRing T'] [Algebra k T'] {M' : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T'}
    {φ : M.polynomial_dual_number_geometry.morphism_of_descent_data M'.polynomial_dual_number_geometry} {u v : T'} (hc : M.dual_number_component_extraction.scaling_condition_determinant_construction_bilinear_forms M'.dual_number_component_extraction φ u v) (l : rational_approximation_data 𝒮)
    (ω : M.polynomial_dual_number_geometry.triple_from_pair) : φ.map_coeff_addHom (build_triple M l ω) = u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * build_triple M' l (φ.push ω) := by
  have hdiff : ∀ γ j, φ.map_coeff_addHom (M.dual_number_component_extraction.form γ (M.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (M.dual_number_component_extraction.func j))) =
      v * u * M'.dual_number_component_extraction.form γ (M'.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (M'.dual_number_component_extraction.func j)) := by
    intro γ j
    have hz : (⟨φ.onFun (M.dual_number_component_extraction.func j), φ.morphism_preserves_pole_submodule (M.dual_number_component_extraction.func j).2⟩ :
        M'.polynomial_dual_number_geometry.degree_submodule 𝒮.order) = u • M'.dual_number_component_extraction.func j := Subtype.ext (hc.1 j)
    rw [hc.2, φ.push_of_embed, hz, map_smul, map_smul, smul_eq_mul, mul_assoc]
  have hM : φ.map_coeff_addHom.mapMatrix (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.dual_number_component_extraction.form (l.2 i) (j.elim ω fun b => M.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (M.dual_number_component_extraction.func (l.1 b)))) =
      Matrix.of fun i j => (Option.elim j v fun _ => v * u) *
        (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
          M'.dual_number_component_extraction.form (l.2 i) (j.elim (φ.push ω) fun b => M'.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (M'.dual_number_component_extraction.func (l.1 b)))) i j := by
    ext i (_ | b)
    · simp [hc.2]
    · simp [hdiff]
  rw [build_triple, RingHom.map_det, hM, det_mul_row, Fintype.prod_option]
  simp only [Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin, build_triple]
  ring

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
