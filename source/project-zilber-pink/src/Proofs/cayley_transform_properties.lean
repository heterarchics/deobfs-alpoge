import Proofs.meromorphic_subalgebra
import Proofs.eigenvalue_polynomial_lie
import Proofs.orthogonality_matrix_construction
import Proofs.antisymmetric_lie_algebra
import Proofs.torus_norm_determinant

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_coordinate_subalgebra
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transcendence_degree Filter Topology
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {y₀ y : vec_2 D.n ℝ} (ch : N.arc_relation_property) (property_N : N.structural_axioms)
theorem pm_annihilates_vector : D.pm y *ᵥ unit_conjugate y = 0 := (zero_eigenvec_exists y).pm (by simp)
theorem co_diag_zero : D.co y y = 0 := by rw [data_bundle_almost_complex_lattice_automorphic.co, pm_annihilates_vector, mulVec_zero, smul_zero]
theorem co_image_is_convex (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (h : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  obtain ⟨a, b, -⟩ := hc _ _ y (cartan_element_in_center h)
  obtain ⟨e, -, c⟩ := co D y h
  rw [← e, ← a.image_eq, Set.image_image, Set.image_congr fun b m => (c b m).1]
  refine b.is_linear_image ⟨fun u v => funext fun i => ?_, fun t u => funext fun i => ?_⟩ <;>
    simp [Lie.evaluated_family_in_kernel, Lie.commutator_x, unit_conjugate, mulVec_add, mulVec_smul] <;> ring
include ch
theorem pm_co_fixed_point_eventually (h : y₀ ∈ D.X) (h' : y ∈ D.X) : D.pm y₀ *ᵥ D.co y₀ y = D.co y₀ y ∧
    ∀ᶠ ξ in 𝓝 (D.co y₀ y), D.pm y₀ *ᵥ ξ = ξ → ξ ∈ D.co y₀ '' D.X :=
  let k := ((ch D).1 y₀ h).2 y h'
  ⟨k.1, eventually_nhdsWithin_iff.1 (k.2.2.2 _ self_mem_nhdsWithin)⟩
include property_N
theorem inj_on_cayley_transform (h : y ∈ D.X) : D.X.InjOn (D.co y) := fun _ a u b e =>
  (((property_N D).2.2 y h).2.2.2 _ u (p_adic_lift_bound ch property_N h b).2.1 (p_adic_lift_bound ch property_N h b).2.2).1 _ (e ▸ (p_adic_lift_bound ch property_N h a).2.2)
theorem cayley_transform_composition_bound (h₀ : y₀ ∈ D.X) (h : y ∈ D.X) {A ι : Type} {S : Set A} {c : A → ι → ℂ} {p : A → vec_2 D.n ℝ} (m : ∀ z ∈ S, p z ∈ D.X)
    (r : weakly_in_subalgebra (proportional_entries_from S c) fun z => D.co y₀ (p z)) : weakly_in_subalgebra (proportional_entries_from S c) fun z => D.co y (p z) := by
  have r1 : weakly_in_subalgebra (proportional_entries_from S c) fun z => ad D.L ℂ (-D.co y₀ (p z)) := r.linear_combination_of_evaluations (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ (-LinearMap.id))
  have r2 : weakly_in_subalgebra (proportional_entries_from S c) fun z => D.e2 (-D.co y₀ (p z)) := by
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq]
    exact ((weakly_in_subalgebra.const 1).add r1).add ((r1.bilinear_deriv_lift r1 (LinearMap.mul ℂ _)).linear_combination_of_evaluations ((2 : ℂ)⁻¹ • LinearMap.id))
  refine .solve ((r2.linear_combination_of_evaluations (LinearMap.mulRight ℂ (D.pm y) ∘ₗ LinearMap.mulLeft ℂ (D.pm y₀))).add (.const ((1 - D.pm y₀) * (1 - D.pm y))))
    ((r2.bilinear_deriv_lift (.const (unit_conjugate y)) toLin'.toLinearMap).linear_combination_of_evaluations (I • (D.pm y₀).mulVecLin)) fun z a => ?_
  replace a := m z a
  generalize p z = u at a
  obtain ⟨w_of_EE_identity, a1, t1⟩ := p_adic_lift_bound ch property_N h₀ a
  obtain ⟨w_of_WEx_identity, -, t2⟩ := p_adic_lift_bound ch property_N h a
  obtain ⟨f1, f2⟩ := galois_equiv_iff h₀ w_of_EE_identity a1 t1
  have i0 := (L.idempotent_elements h₀).1
  have i := (L.idempotent_elements h).1
  have k := fun u a => (((ch D).1 y h).2 u a).2.2.1
  change (D.pm y₀ * _ * D.pm y + _).det ≠ 0 ∧ (D.pm y₀ * _ * D.pm y + _) *ᵥ _ = I • D.pm y₀ *ᵥ _ *ᵥ unit_conjugate y
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, z, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e1 := congrArg (D.pm y₀ *ᵥ ·) e
    simp only [mulVec_mulVec, mul_add, ← mul_assoc, mul_sub, i0, mul_one, sub_self, zero_mul, add_zero, mulVec_zero] at e1
    rw [← mulVec_mulVec, ← mulVec_mulVec] at e1
    have e2 : D.pm y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (k u a) (by
      rw [mulVec_mulVec, add_mul, mul_assoc, mul_assoc, sub_mul 1 (D.pm y), one_mul, i, sub_self, mul_zero, add_zero, ← mulVec_mulVec, f2 _ e1])
    refine z (eq_zero_of_mulVec_eq_zero (k y₀ h₀) ?_)
    rw [add_mulVec, ← mulVec_mulVec, e2, mulVec_zero] at e ⊢
    exact e
  · have e1 := (f1 _ (t1.2 ▸ shifts_eigenvalue a _)).pm rfl
    have e2 := (f1 _ (t2.2 ▸ shifts_eigenvalue a _)).pm rfl
    rw [mulVec_sub, mulVec_mulVec (unit_conjugate y₀), (e2_product_one h₀ w_of_EE_identity).1, one_mulVec, mulVec_sub, pm_annihilates_vector, sub_zero] at e1
    rw [e2_action_on_analytic_geometry_and_lie_algebra w_of_WEx_identity, mulVec_sub, mulVec_sub, e1, zero_sub, neg_eq_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at e2
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), (pm_co_fixed_point_eventually ch h a).1, one_mulVec, sub_self,
      mulVec_zero, add_zero, eq_neg_of_add_eq_zero_left e2, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
end

section
open matrix_quadratic_form_bounds (triplet_structure matrix_over symm_implies extract_row_from_torus conjugate_tau cast_to_complex toC)
open transfer_structure_congruence.def_family_of_subgroups
variable {g : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {b : Fin D.n → matrix_over g ℤ} {π : triplet_structure g → vec_2 D.n ℝ} (h : main_structure_graded_algebra_evaluation_complex D b π) {τ τ' Y : triplet_structure g} {a : vec_2 D.n ℂ} {c : ℂ}
include h
theorem toC_equals_scalar (t : τ ∈ symm_implies g) : toC (cast_to_complex τ) = (2 : ℂ) • threshold_count ℂ b (unit_conjugate (π τ)) := by
  rw [h.cast_to_complex τ t, ← map_smul, ← map_smul, toC]
  exact (coord_map_ring_hom ofRealHom _).trans (congrArg _ (funext fun i => by simp [unit_conjugate]))
theorem map_complement (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (t : τ ∈ symm_implies g) (w : p_adic_condition (π τ) c a) {B : Matrix (matrix_quadratic_form_bounds.fin_g_coproduct g) (Fin g) ℂ} (e : toC (cast_to_complex τ) * B = c • B)
    (c2 : c * c = -1) : threshold_count ℂ b a * B = 0 := by
  have j : toC (cast_to_complex τ) * toC (cast_to_complex τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ t).1
    rwa [map_mul, map_neg, map_one] at this
  have k : toC (cast_to_complex τ) * threshold_count ℂ b a = threshold_count ℂ b a * toC (cast_to_complex τ) + (2 * c) • threshold_count ℂ b a := by
    rw [mul_smul, ← map_smul _ c, ← w, data_bundle_almost_complex_lattice_automorphic.embed_right_real, h.tolie_algebra_basis_structure.commutator_x, toC_equals_scalar h t, smul_mul_assoc, mul_smul_comm, smul_sub, add_sub_cancel]
  have k' : toC (cast_to_complex τ) * (threshold_count ℂ b a * B) = (3 * c) • (threshold_count ℂ b a * B) := by
    rw [← Matrix.mul_assoc, k, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
    congr 1; ring
  have : toC (cast_to_complex τ) * (toC (cast_to_complex τ) * (threshold_count ℂ b a * B)) = (3 * c) • (3 * c) • (threshold_count ℂ b a * B) := by rw [k', Matrix.mul_smul, k']
  rw [← Matrix.mul_assoc, j, Matrix.neg_mul, Matrix.one_mul, smul_smul, ← neg_one_smul ℂ, ← sub_eq_zero, ← sub_smul,
    show -1 - 3 * c * (3 * c) = 8 by linear_combination -9 * c2] at this
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)
theorem exists_with_subfield_closure (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_H_plus_one_le_2_b : matrix_quadratic_form_bounds.block_matrix_decomposition_2) (ch : N.arc_relation_property) (property_N : N.structural_axioms) (t : τ ∈ symm_implies g) : ∃ Λ : triplet_structure g →ₗ[ℂ] vec_2 D.n ℂ,
    ∀ τ' ∈ symm_implies g, ∀ Y, τ' * (1 + Y) = τ + conjugate_tau τ * Y → D.co (π τ) (π τ') = Λ Y := by
  obtain ⟨e1, e2, -⟩ := automorphic_forms.integer_matrix_properties.eigenvalue_and_symmetry_properties t
  have c2 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  let V := Module.End.eigenspace (D.embed_right_real (π τ)).mulVecLin (-I)
  obtain ⟨l, hl⟩ := (mulRightLinearMap _ ℂ (extract_row_from_torus τ) ∘ₗ threshold_count ℂ b ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a e => Subtype.ext (h.tolie_algebra_basis_structure.coord_injective (by
      have e' := map_complement h l1 t (Module.End.mem_eigenspace_iff.1 a.2) e2 c2
      change threshold_count ℂ b a * extract_row_from_torus τ = 0 at e
      obtain ⟨d1, d2, d3, -⟩ := choice_H_plus_one_le_2_b g τ t
      have d := (d2 _ (d1 τ t).1).2.2
      rw [d3, add_zero, ← isUnit_iff_ne_zero, isUnit_nonsing_inv_det_iff] at d
      rw [← fromCols_toCols (threshold_count ℂ b a)] at e e' ⊢
      rw [extract_row_from_torus, fromCols_mul_fromRows, Matrix.mul_one] at e e'
      have z : (threshold_count ℂ b a).toCols₁ = 0 := by
        rw [← mul_nonsing_inv_cancel_right _ (toCols₁ _) d, Matrix.mul_sub, eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e',
          sub_self, Matrix.zero_mul]
      rw [z, Matrix.zero_mul, zero_add] at e
      rw [z, e, fromCols_zero]
      exact (map_zero _).symm)))
  refine ⟨V.subtype ∘ₗ l ∘ₗ mulLeftLinearMap _ ℂ (extract_row_from_torus (conjugate_tau τ)), fun τ' t' Y e => ?_⟩
  obtain ⟨w, -, s⟩ := p_adic_lift_bound ch property_N (h.bij.mapsTo t) (h.bij.mapsTo t')
  have k := map_complement h l1 t' (s.2 ▸ shifts_eigenvalue s.1 _) (automorphic_forms.integer_matrix_properties.eigenvalue_and_symmetry_properties t').1 I_mul_I
  have o : extract_row_from_torus τ' * (1 + Y) = extract_row_from_torus τ + extract_row_from_torus (conjugate_tau τ) * Y := by
    rw [extract_row_from_torus, extract_row_from_torus, extract_row_from_torus, fromRows_mul, fromRows_mul, e, Matrix.one_mul, Matrix.one_mul]
    ext (i | i) j <;> rfl
  refine (congrArg V.subtype (LinearMap.congr_fun hl ⟨_, Module.End.mem_eigenspace_iff.2 w⟩)).symm.trans (congrArg (V.subtype ∘ₗ l) ?_)
  replace k := congrArg (fun B : Matrix (matrix_quadratic_form_bounds.fin_g_coproduct g) (Fin g) ℂ => ((2 : ℂ) • B) * (1 + Y)) k
  simp only [e2_action_on_analytic_geometry_and_lie_algebra w, map_sub, map_add, map_smul, ← Matrix.smul_mul, smul_sub, smul_add, ← toC_equals_scalar h t, ← toC_equals_scalar h t'] at k
  rw [Matrix.sub_mul, (automorphic_forms.integer_matrix_properties.eigenvalue_and_symmetry_properties t').1, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, o] at k
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, e1, e2, map_complement h l1 t w e2 c2, Matrix.zero_mul] at k
  change threshold_count ℂ b (D.co (π τ) (π τ')) * extract_row_from_torus τ = extract_row_from_torus (conjugate_tau τ) * Y
  refine smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  beta_reduce
  linear_combination (norm := module) -k
end
end automorphic_transfer_framework.analytic_coordinate_subalgebra
