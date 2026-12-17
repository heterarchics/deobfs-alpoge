module
public import Proofs.ramification_galois_descent
public import Proofs.derivation_lie_galois
public import Proofs.valuation_derivation_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace derivation_lie_algebra_galois
variable (S : number_field_setup) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem extended_derivation_expand (D : Derivation S.E L L) {P : S.G.pointed_stalk_hom L} {o x} (h : P.compatibility_condition_extension_data_boundedness x) (ho : S.ω.base_point_condition o x)
    (a : Fin S.ω.g) : S.derivation_component D P a = S.ω.gen_element_of_index_schanuel_main_existence a o x D :=
  gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a _ h ho

theorem extended_derivation_additive (D D' : Derivation S.E L L) (P : S.G.pointed_stalk_hom L) (a : Fin S.ω.g) :
    S.derivation_component (D + D') P a = S.derivation_component D P a + S.derivation_component D' P a := by
  obtain ⟨o, x, ho, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  simp only [extended_derivation_expand S _ hx ho, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem derivation_smul_eq_smul_map (f : L) (D : Derivation S.E L L) (P : S.G.pointed_stalk_hom L) (a : Fin S.ω.g) :
    S.derivation_component (f • D) P a = f * S.derivation_component D P a := by
  obtain ⟨o, x, ho, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  simp only [extended_derivation_expand S _ hx ho, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem derivation_coefficient_lie_bracket (t u : Derivation S.E L L) (P : S.G.pointed_stalk_hom L) (a : Fin S.ω.g) :
    t (S.derivation_component u P a) - u (S.derivation_component t P a) = S.derivation_component ⁅t, u⁆ P a := by
  obtain ⟨o, x, ho, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous P
  have hb : (⇑(⁅t.restrictScalars S.k, u.restrictScalars S.k⁆ : Derivation S.k L L)) =
      ⇑(⁅t, u⁆ : Derivation S.E L L) := by
    funext y
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have h := S.closed L o x ho a (t.restrictScalars S.k) (u.restrictScalars S.k)
  rw [hb] at h
  rw [extended_derivation_expand S _ hx ho, extended_derivation_expand S _ hx ho, extended_derivation_expand S _ hx ho]
  exact h

def derivation_to_matrix_linear_map (n p : ℕ) (η : Fin n → S.G.pointed_stalk_hom L) (lam : Fin p → Fin S.ω.g → S.E) :
    Derivation S.E L L →ₗ[L] (Fin (n * p) → L) where
  toFun D i := ∑ a, lam (finProdFinEquiv.symm i).2 a • S.derivation_component D (η (finProdFinEquiv.symm i).1) a
  map_add' D D' := by
    funext i
    simp only [extended_derivation_additive, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' f D := by
    funext i
    simp only [derivation_smul_eq_smul_map, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem matrix_map_preserves_lie_bracket (n p : ℕ) (η : Fin n → S.G.pointed_stalk_hom L) (lam : Fin p → Fin S.ω.g → S.E)
    (t u : Derivation S.E L L) (i : Fin (n * p)) :
    t (derivation_to_matrix_linear_map S n p η lam u i) - u (derivation_to_matrix_linear_map S n p η lam t i) = derivation_to_matrix_linear_map S n p η lam ⁅t, u⁆ i := by
  simp only [derivation_to_matrix_linear_map, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul, ← Finset.sum_sub_distrib,
    ← smul_sub, derivation_coefficient_lie_bracket]

theorem derivation_vanishes_on_intermediate_field (n p : ℕ) (η : Fin n → S.G.pointed_stalk_hom L) (lam : Fin p → Fin S.ω.g → S.E)
    (C : IntermediateField S.E L) (s : L) (μ : Fin (n * p) → C)
    (hs : ∀ v : Derivation C L L, v s = ∑ i, μ i • derivation_to_matrix_linear_map S n p η lam (v.restrictScalars S.E) i)
    (v : Derivation C L L) : v s = 0 := by
  classical
  haveI : IsScalarTower S.k C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose o x hx h_point_lift using fun j => gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (η j)
  refine derivation_vanishes_on_span_derivation_lie_algebra_galois S.homogeneous S.ω (E := C) o x hx s
    (fun j a => ∑ b, μ (finProdFinEquiv (j, b)) * algebraMap S.E C (lam b a)) (fun v' => ?_) v
  rw [hs v']
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [derivation_to_matrix_linear_map, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    extended_derivation_expand S _ (h_point_lift j) (hx j), Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply S.E C L, map_mul]
  rw [mul_assoc]
  rfl

end derivation_lie_algebra_galois

theorem derivations_linear_relation_holds : derivation_lie_algebra_galois := by
  intro S L _ _ _ _ n p η lam w
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨Y, h_r_bound_le_qy, h_bound_plus_kappa⟩ := derivation_lie_algebra_galois.galois_finite_generation_from_derivations (derivation_lie_algebra_galois.derivation_to_matrix_linear_map S n p η lam)
    (derivation_lie_algebra_galois.matrix_map_preserves_lie_bracket S n p η lam) (derivation_lie_algebra_galois.derivation_vanishes_on_intermediate_field S n p η lam)
  have hT : ∀ D i, derivation_lie_algebra_galois.derivation_to_matrix_linear_map S n p η lam D i = w D (finProdFinEquiv.symm i) := fun _ _ => rfl
  refine ⟨Y, fun s hs => h_r_bound_le_qy s fun D => ?_, fun μ hμ => ?_⟩
  · obtain ⟨D', hD'⟩ := hs D
    exact ⟨D', funext fun i => by rw [hT, hT]; exact congrFun hD' _⟩
  · obtain ⟨N, t, y, halg, hrep⟩ := h_bound_plus_kappa (fun i => μ (finProdFinEquiv.symm i)) fun v' ⟨D, hD⟩ => by
      have boolean_component_weight : w D = fun left_cancel_J_mul_Jprime => algebraMap S.E L (v' (finProdFinEquiv left_cancel_J_mul_Jprime)) := funext fun left_cancel_J_mul_Jprime => by
        have := congrFun hD (finProdFinEquiv left_cancel_J_mul_Jprime)
        rw [hT, Equiv.symm_apply_apply] at this
        exact this
      have h := hμ _ ⟨D, boolean_component_weight⟩
      rw [← h]
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by simp only [Equiv.apply_symm_apply]
    refine ⟨N, t, y, halg, fun D => ?_⟩
    rw [← hrep D]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun left_cancel_J_mul_Jprime => by simp only [hT, Equiv.symm_apply_apply]

end valuation_height_bounds_4.derivation_height_main
