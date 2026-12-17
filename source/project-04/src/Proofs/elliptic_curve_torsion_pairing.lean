module
public import Proofs.weierstrass_galois_data
import Proofs.torsion_matrix_equivalence
import Proofs.modular_construction_holds
import Proofs.algebraic_closure_automorphism_2

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private theorem affine_point_map_x_coord_j_invariant_torsion {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    (W : WeierstrassCurve F) (f : A →ₐ[F] B) (P : (W.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f P).xRep 0 = f (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_one f).symm
  · rfl

private theorem isogeny_matrix_relation {G : Type} [AddCommGroup G] {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ G) (he : Function.Injective e) (φ : G →+ G)
    (M J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : ∀ v, φ (e v) = e (M *ᵥ v)) (s : ℤˣ)
    (hs : ∀ a b, φ (e a) = e b → φ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)) :
    M * Jᵀ = ((s : ℤ) : ZMod p) • (Jᵀ * M) := by
  have key : ∀ a, (M * Jᵀ) *ᵥ a = (((s : ℤ) : ZMod p) • (Jᵀ * M)) *ᵥ a := by
    intro a
    have h1 := hs a (M *ᵥ a) (hM a)
    rw [hM, ← map_zsmul] at h1
    have h2 := he h1
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, h2, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Int.cast_smul_eq_zsmul]
  exact Matrix.toLin'.injective (LinearMap.ext fun a => by simpa only [Matrix.toLin'_apply] using key a)

private theorem nonsingular_matrix_kernel_trivial {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) {w : Fin 2 → ZMod p} (hw : A *ᵥ w = 0) : w = 0 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul A hu, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero]

open Classical in
theorem torsion_pairing_anti_commutation {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (hN : supersingular_reduction_condition W p) (σ₀ : F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ (W.map σ₀).toAffine.Point) (he : Function.Injective e)
    (cubic_diophantine_bound_for_helper_fn : ∀ T, p • T = 0 → T ∈ e.range)
    (hτ : ∀ k v, v ≠ 0 → scaled_weierstrass_triple k p v τ = modular_function_k_component k (σ₀ W.c₄) (σ₀ W.c₆) (σ₀ W.b₂) ((e v).xRep 0)) :
    ∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), trace_zero_nonsingular_det J ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (σ₀ x) = σ₀ x) →
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det ≠ 0 ∧ theta_transform_condition σ τ τ S ∧
        (S * J = J * S ∨ S * J = -(J * S)) := by
  obtain ⟨e₀, J₁, ⟨he₀, h_pred_trace_2⟩, ⟨pred_trace, det_bound_divisibility⟩, bounded_dep_constant⟩ := hN
  let _ : Algebra F ℂ := σ₀.toAlgebra
  let f : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : weierstrass_points_algebraic_closure W →+ (W.map σ₀).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f
  have hφ : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) f
  have h_phi_eval_eq : ∀ Q, (φ Q).xRep 0 = f (Q.xRep 0) := affine_point_map_x_coord_j_invariant_torsion W f
  obtain ⟨P, det_eq_one_x, hP⟩ := matrix_equivalence_of_injective_maps p (φ.comp e₀) e (hφ.comp he₀) he cubic_diophantine_bound_for_helper_fn
  have surj_witness : IsUnit P.det := isUnit_iff_ne_zero.mpr det_eq_one_x
  have h_product_bound_2 : IsUnit P := P.isUnit_iff_isUnit_det.mpr surj_witness
  have conj : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod p),
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
    intro A B
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left P _ surj_witness]
  refine ⟨P * J₁ᵀ * P⁻¹, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P surj_witness, Matrix.one_mul, Matrix.trace_transpose, pred_trace]
  · rw [Matrix.det_conj h_product_bound_2, Matrix.det_transpose]
    exact det_bound_divisibility
  have hσ' : (σ : ℂ →+* ℂ).comp σ₀ = σ₀ := RingHom.ext hσ
  obtain ⟨g, hg⟩ := extend_automorphism_to_algebraic_closure σ₀ (f : AlgebraicClosure F →+* ℂ) f.comp_algebraMap σ hσ'
  have hgi : Function.Injective (galois_action_morphism_group W g) := WeierstrassCurve.Affine.Point.map_injective _
  obtain ⟨M, hMdet, hM⟩ :=
    matrix_equivalence_of_injective_maps p ((galois_action_morphism_group W g).comp e₀) e₀ (hgi.comp he₀) he₀ h_pred_trace_2
  obtain ⟨s, hs⟩ := bounded_dep_constant g
  have h_main_3 := isogeny_matrix_relation e₀ he₀ (galois_action_morphism_group W g) M J₁ hM s hs
  refine ⟨P * M * P⁻¹, ?_, ?_, ?_⟩
  · rwa [Matrix.det_conj h_product_bound_2]
  · intro k v
    obtain ⟨w, rfl⟩ : ∃ w, P *ᵥ w = v :=
      ⟨P⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P surj_witness, Matrix.one_mulVec]⟩
    have h_span_eq_germ_submodule : (P * M * P⁻¹) *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right P _ surj_witness, Matrix.mulVec_mulVec]
    rw [h_span_eq_germ_submodule]
    by_cases hw : w = 0
    · subst hw
      simp only [Matrix.mulVec_zero, eisenstein_series_zero_index_vanishes, map_zero]
    have fatou_component : P *ᵥ w ≠ 0 := fun h => hw (nonsingular_matrix_kernel_trivial det_eq_one_x h)
    have h_mat_vec_ne_zero : P *ᵥ (M *ᵥ w) ≠ 0 := fun h =>
      hw (nonsingular_matrix_kernel_trivial hMdet (nonsingular_matrix_kernel_trivial det_eq_one_x h))
    rw [hτ k _ fatou_component, hτ k _ h_mat_vec_ne_zero, ← hP, ← hP, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h_phi_eval_eq,
      h_phi_eval_eq]
    have hgx : g ((e₀ w).xRep 0) = (e₀ (M *ᵥ w)).xRep 0 := by
      rw [← hM w, AddMonoidHom.comp_apply]
      exact (affine_point_map_x_coord_j_invariant_torsion W (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₀ w)).symm
    refine (modular_function_k_component_ring_hom (σ : ℂ →+* ℂ) k _ _ _ _).trans ?_
    have h4 : (σ : ℂ →+* ℂ) (σ₀ W.c₄) = σ₀ W.c₄ := hσ _
    have reduction_coordinate_height_dichotomy : (σ : ℂ →+* ℂ) (σ₀ W.c₆) = σ₀ W.c₆ := hσ _
    have h2 : (σ : ℂ →+* ℂ) (σ₀ W.b₂) = σ₀ W.b₂ := hσ _
    have hx : (σ : ℂ →+* ℂ) (f ((e₀ w).xRep 0)) = f ((e₀ (M *ᵥ w)).xRep 0) := by
      rw [← hgx]
      exact (hg _).symm
    rw [h4, reduction_coordinate_height_dichotomy, h2, hx]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · left
      rw [conj, conj, h_main_3, Units.val_one, Int.cast_one, one_smul]
    · right
      rw [conj, conj, h_main_3, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
        Matrix.mul_neg, Matrix.neg_mul]

end valuation_height_bounds_4.entropy_structure
