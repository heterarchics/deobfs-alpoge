import Proofs.representation_matrix_map
import Proofs.posdef_lyapunov_equation
import Proofs.projection_eigenvalue_shift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms Polynomial
open Lie (commutator_x)
open scoped ComplexOrder
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {m : ℕ} {ρ : vec_2 D.n ℚ →ₗ[ℚ] sq_matrix m ℚ}

open scoped MatrixOrder in
theorem posdef_preserved_by_transform {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} (p : H.PosDef) : (real_to_complex_matrix_algebra_map_integer_matrix_properties H).PosDef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have u := p.det_pos.ne'
  rw [det_mul] at u
  rw [map_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← hermitian_conjugate_equals_conjugate_transpose]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit
    (((isUnit_iff_isUnit_det B).2 (right_ne_zero_of_mul u).isUnit).map real_to_complex_matrix_algebra_map_integer_matrix_properties))
theorem pt_maps_omega_to_X (h : y ∈ D.X) : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
theorem ad_L_action_identity (x : vec_2 D.n ℝ) : left_mult_conjugation D.L y *ᵥ x = x + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x := by
  rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
theorem ad_L_preserves_subspace (h : D.compatible_tau_lie U y) : ∀ x ∈ real_span_lie U, left_mult_conjugation D.L y *ᵥ x ∈ real_span_lie U := fun x a => by
  rw [ad_L_action_identity]; exact add_mem a (Submodule.smul_mem _ _ (ad_real_span_closure h.2.2 _ (ad_real_span_closure h.2.2 x a)))
theorem negative_definiteness_on_X (h : y ∈ D.X) {x : vec_2 D.n ℝ} (n : x ≠ 0) : x ⬝ᵥ transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L y *ᵥ x < 0 := by
  have := (pt_maps_omega_to_X h).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, neg_pos] at this
theorem derived_set_subset_original (d : D.shift_deriv U = U) {K M : Type} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module ℝ M] [Module K M]
    [IsScalarTower ℝ K M] (f : vec_2 D.n ℝ →ₗ[ℝ] M) {W : Submodule K M}
    (h : ∀ x ∈ real_span_lie U, ∀ z ∈ real_span_lie U, f (ad D.L ℝ x *ᵥ z) ∈ W) : ∀ x ∈ real_span_lie U, f x ∈ W := by
  refine (real_span_le_iff (W := (W.restrictScalars ℝ).comap f)).2 fun x a => ?_
  rw [← d] at a
  refine Submodule.span_le (p := (((W.restrictScalars ℝ).comap f).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℝ).compLeft _)).2 ?_ a
  rintro _ ⟨x, a, z, b, rfl⟩
  have := h _ (coe_mem_real_span a) _ (coe_mem_real_span b)
  rwa [ad_real_mulVec_coe] at this
theorem lift_uniqueness_mod_p (h : D.compatible_tau_lie U y) (d : D.shift_deriv U = U) {z : vec_2 D.n ℝ} (a : z ∈ real_span_lie U)
    (o : ∀ x ∈ real_span_lie U, ∀ x' ∈ real_span_lie U, (ad D.L ℝ x *ᵥ x') ⬝ᵥ transpose_relation D.L ℝ *ᵥ z = 0) : z = 0 := by_contra fun n => (negative_definiteness_on_X h.1 n).ne (by
  rw [dot_product_symmetry]
  exact derived_set_subset_original d ((dotProductBilin ℝ ℝ).flip (transpose_relation D.L ℝ *ᵥ z)) (W := (⊥ : Submodule ℝ ℝ)) o _ (ad_L_preserves_subspace h z a))
theorem representation_complex_real_compat (x : vec_2 D.n ℝ) : block_embed ρ ℂ (unit_conjugate x) = real_to_complex_matrix_algebra_map_integer_matrix_properties (block_embed ρ ℝ x) := representation_to_matrix_complex ρ x
theorem representation_bracket_commutator (s : is_toric_image_set y U (block_embed ρ ℂ)) {x z : vec_2 D.n ℝ} (a : x ∈ real_span_lie U) (b : z ∈ real_span_lie U) :
    block_embed ρ ℝ (ad D.L ℝ x *ᵥ z) = block_embed ρ ℝ x * block_embed ρ ℝ z - block_embed ρ ℝ z * block_embed ρ ℝ x := real_to_complex_matrix_map_injective_integer_matrix_properties (by
  rw [← representation_complex_real_compat, adjoint_action_complex_compat, (s _ (maps_into.2 a)).1 _ (maps_into.2 b), map_sub, map_mul, map_mul, representation_complex_real_compat, representation_complex_real_compat])
variable (t : D.compatible_tau_lie U y) (d : D.shift_deriv U = U) (s : is_toric_image_set y U (block_embed ρ ℂ)) (i : Set.InjOn (block_embed ρ ℂ) (cons_bit U))
include t d s i
theorem four_point_cayley_matrix (w : killing_implies_complemented_lattice) {v₀ : Fin m → ℂ}
    (c : Set.BijOn (fun A : sq_matrix m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (block_embed ρ ℂ '' cons_bit U)) Set.univ) :
    ∃ H : sq_matrix m ℝ, H.PosDef ∧ ∀ x ∈ real_span_lie U, (block_embed ρ ℝ x)ᵀ * H = -(H * block_embed ρ ℝ (left_mult_conjugation D.L y *ᵥ x)) := by
  have h_zero_set_cover := (pt_maps_omega_to_X t.1).1
  have e : Algebra.adjoin ℂ (block_embed ρ ℂ '' cons_bit U) = Algebra.adjoin ℂ (Set.range fun x : real_span_lie U => real_to_complex_matrix_algebra_map_integer_matrix_properties (block_embed ρ ℝ x)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨x, a, rfl⟩
      refine span_le_iff (W := (Algebra.adjoin ℂ (Set.range fun x : real_span_lie U => real_to_complex_matrix_algebra_map_integer_matrix_properties (block_embed ρ ℝ x))).toSubmodule.comap (block_embed ρ ℂ))
        (fun x a => Algebra.subset_adjoin ?_) a
      exact ⟨⟨_, coe_mem_real_span a⟩, (representation_complex_real_compat _).symm⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨_, maps_into.2 x.2, representation_complex_real_compat _⟩
  rw [e] at c
  obtain ⟨β, hβ⟩ : ∃ β : real_span_lie U →ₗ[ℝ] real_span_lie U →ₗ[ℝ] real_span_lie U, ∀ x z, (β x z).1 = ad D.L ℝ x *ᵥ z :=
    ⟨LinearMap.mk₂ ℝ (fun x z => ⟨_, sub_implies_lie_sub t.2.1 x x.2 z z.2⟩)
      (fun x x' z => Subtype.ext (by simp only [commutator_x, Submodule.coe_add, ad_additive_adjoint_structure_constants, add_mulVec]))
      (fun c x z => Subtype.ext (by simp only [commutator_x, Submodule.coe_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]))
      (fun _ _ _ => Subtype.ext (by simp only [commutator_x, Submodule.coe_add, mulVec_add]))
      fun _ _ _ => Subtype.ext (by simp only [commutator_x, Submodule.coe_smul, mulVec_smul]), fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : real_span_lie U →ₗ[ℝ] real_span_lie U, ∀ x, (θ x).1 = left_mult_conjugation D.L y *ᵥ x :=
    ⟨(left_mult_conjugation D.L y).mulVecLin.restrict (ad_L_preserves_subspace t), fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm ℝ (real_span_lie U), ∀ x z, κ x z = x.1 ⬝ᵥ transpose_relation D.L ℝ *ᵥ z :=
    ⟨(Matrix.toBilin' (transpose_relation D.L ℝ)).restrict _, fun x z => Matrix.toBilin'_apply' _ x.1 z.1⟩
  obtain ⟨H, p, h⟩ := approximate_decomposition_existence w β θ κ (block_embed ρ ℝ ∘ₗ (real_span_lie U).subtype) (v₀ := v₀)
    (fun x z => Subtype.ext (by rw [Submodule.coe_neg, hβ, hβ, ad_antisymmetric_simultaneous_diagonalization_lie]))
    (fun x => Subtype.ext (by rw [hθ, hθ, mulVec_mulVec, left_mult_involution h_zero_set_cover, one_mulVec]))
    (fun x z => Subtype.ext (by rw [hθ, hβ, hβ, hθ, hθ, (left_mult_matrix_is_invertible h_zero_set_cover).commutator_x])) (fun x z => by rw [hκ, hκ, dot_product_symmetry])
    (fun x z u => by rw [hκ, hκ, hβ, hβ, ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie u.1, neg_dotProduct, dot_product_symmetry])
    (fun x z => by
      simp only [hκ, hθ, ad_L_action_identity, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        ad_skew_orthogonality, neg_neg])
    (fun x n => by rw [hκ, hθ]; exact negative_definiteness_on_X t.1 fun o => n (Subtype.ext o))
    (fun z o => Subtype.ext (lift_uniqueness_mod_p t d z.2 fun x a x' b => by rw [← o ⟨x, a⟩ ⟨x', b⟩, hκ, hβ]))
    (fun x z o => Subtype.ext (funext fun k => ofReal_injective (congrFun (i (maps_into.2 x.2) (maps_into.2 z.2) (by
      rw [representation_complex_real_compat, representation_complex_real_compat]; exact congrArg real_to_complex_matrix_algebra_map_integer_matrix_properties o)) k)))
    (fun x z => (congrArg _ (hβ x z)).trans (representation_bracket_commutator s x.2 z.2)) (fun v => c.2.2 trivial)
    fun a m o => c.2.1 m (zero_mem _) (o.trans (zero_mulVec _).symm)
  exact ⟨H, p, fun x a => (h ⟨x, a⟩).trans (by rw [← hθ ⟨x, a⟩]; rfl)⟩
theorem property_weighted_restriction {H : sq_matrix m ℝ} (p : H.PosDef) (h : ∀ x ∈ real_span_lie U, (block_embed ρ ℝ x)ᵀ * H = -(H * block_embed ρ ℝ (left_mult_conjugation D.L y *ᵥ x)))
    {a : vec_2 D.n ℝ} (a1 : a ∈ real_span_lie U) (a2 : ∀ x ∈ real_span_lie U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) :
    ∃ r : ℝ[X], ∀ J, J = block_embed ρ ℝ a * aeval (block_embed ρ ℝ a * block_embed ρ ℝ a) r → J * J * J = -J ∧
      ∀ x ∈ real_span_lie U ⊓ D.pp y, J * block_embed ρ ℝ x = block_embed ρ ℝ (ad D.L ℝ y *ᵥ x) ∧ block_embed ρ ℝ x * J = -block_embed ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  have action_preserves_C := maps_into.2 a1
  have a3 : ∀ z ∈ cons_bit U, commutator_x D.L ℂ (unit_conjugate a) z = D.embed_right_real y *ᵥ z := span_le_iff (W := LinearMap.eqLocus (ad D.L ℂ (unit_conjugate a)).mulVecLin
    (D.embed_right_real y).mulVecLin) fun x b => (adjoint_action_complex_compat _ _).symm.trans ((congrArg unit_conjugate (a2 _ (coe_mem_real_span b))).trans (adjoint_action_complex_compat _ _))
  have m : ∀ z ∈ cons_bit U, -I • D.embed_right_real y *ᵥ z ∈ cons_bit U := fun z b => Submodule.smul_mem _ _ (a3 z b ▸ lie_sub_of_sub t.2.1 _ action_preserves_C z b)
  have k : ∀ z ∈ cons_bit U, -I • block_embed ρ ℂ (unit_conjugate a) * block_embed ρ ℂ z - block_embed ρ ℂ z * -I • block_embed ρ ℂ (unit_conjugate a) = block_embed ρ ℂ (-I • D.embed_right_real y *ᵥ z) :=
    fun z b => by rw [map_smul, ← a3 z b, (s _ action_preserves_C).1 z b, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h' : ∀ x ∈ real_span_lie U, (block_embed ρ ℂ (unit_conjugate x))ᴴ * real_to_complex_matrix_algebra_map_integer_matrix_properties H = real_to_complex_matrix_algebra_map_integer_matrix_properties H * block_embed ρ ℂ (-unit_conjugate (left_mult_conjugation D.L y *ᵥ x)) := fun x b => by
    rw [map_neg, representation_complex_real_compat, representation_complex_real_compat, hermitian_conjugate_equals_conjugate_transpose, ← map_mul, h x b, map_neg, map_mul, mul_neg]
  obtain ⟨r, hr⟩ := prop_to_sign (μ := -I • block_embed ρ ℂ (unit_conjugate a)) (𝔘 := (cons_bit U).map (block_embed ρ ℂ)) (H := real_to_complex_matrix_algebra_map_integer_matrix_properties H) (by
      rintro _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩; exact ⟨_, lie_sub_of_sub t.2.1 x b z c, (s x b).1 z c⟩)
    (Submodule.smul_mem _ _ (by
      rw [representation_complex_real_compat]
      refine derived_set_subset_original d (real_to_complex_matrix_algebra_map_integer_matrix_properties.toLinearMap ∘ₗ block_embed ρ ℝ) (fun x b z c => Submodule.subset_span ?_) a a1
      exact ⟨_, ⟨_, maps_into.2 b, rfl⟩, _, ⟨_, maps_into.2 c, rfl⟩, by
        rw [← (s _ (maps_into.2 b)).1 _ (maps_into.2 c), ← adjoint_action_complex_compat]; exact representation_complex_real_compat _⟩))
    (by
      rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
      rw [k x b, k _ (m x b), k _ (m _ (m x b))]
      have : D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ x = -(D.embed_right_real y *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_left_cubed_is_neg_self (pt_maps_omega_to_X t.1), neg_mulVec]
      simp only [mulVec_smul, this]
      congr 1; match_scalars; linear_combination I * I_mul_I)
    (by
      rintro _ ⟨x, b, rfl⟩ c c1 e
      rw [k x b, ← map_smul] at e
      rw [← pow_two]
      refine (s x b).2 (eigenvector_involution_dichotomy c1 ?_) (.refl ℂ)
      rw [mul_smul, ← i (m x b) (Submodule.smul_mem _ _ b) e, smul_smul]; simp)
    (posdef_preserved_by_transform p)
    (by
      rw [conjTranspose_smul, smul_mul_assoc, h' a a1, ad_L_action_identity, ← a2 a a1, ad_self_zero, mulVec_zero, smul_zero, add_zero]
      simp)
    (by
      rintro _ ⟨x, b, rfl⟩
      induction b using Submodule.span_induction with
      | mem _ b =>
        obtain ⟨x, b, rfl⟩ := b
        exact ⟨_, ⟨_, neg_mem (maps_into.2 (ad_L_preserves_subspace t _ (coe_mem_real_span b))), rfl⟩, h' _ (coe_mem_real_span b)⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨Y, p, p'⟩ := p
        obtain ⟨Z, q, q'⟩ := q
        exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, add_mul, p', q', mul_add]⟩
      | smul c _ _ p =>
        obtain ⟨Y, p, p'⟩ := p
        exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, smul_mul_assoc, p', mul_smul_comm]⟩)
  refine ⟨r, fun J left_kernel_of_one_minus_eps => ?_⟩
  obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := hr (real_to_complex_matrix_algebra_map_integer_matrix_properties J) (by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, representation_complex_real_compat, left_kernel_of_one_minus_eps, map_mul, ← aeval_algHom_apply, map_mul])
  refine ⟨real_to_complex_matrix_map_injective_integer_matrix_properties (by simpa only [map_mul, map_neg] using delta_x_expansion_sum), fun x b => ?_⟩
  have h_main_implication := fun (c : ℝ) (c1 : c = 1 ∨ c = -1) => by
    have o := sub_mem (maps_into.2 b.1) (Submodule.smul_mem _ (I * c) (maps_into.2 (ad_real_span_closure t.2.2 x b.1)))
    exact delta_eq_difference _ ⟨_, o, rfl⟩ c c1 (by
      rw [k _ o, ← map_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, mulVec_sub, mulVec_smul, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, ad_y_squared_neg_one t.1 b.2,
        show unit_conjugate (-x) = -unit_conjugate x from funext fun _ => ofReal_neg _]
      congr 1
      rcases c1 with rfl | rfl <;> match_scalars <;> simp)
  obtain ⟨p1, p2⟩ := h_main_implication 1 (.inl rfl)
  obtain ⟨q_bracket_bound, pm_identity⟩ := h_main_implication (-1) (.inr rfl)
  simp only [map_sub, map_smul, representation_complex_real_compat, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ofReal_one, ofReal_neg, mul_one,
    mul_neg, smul_sub, smul_smul, neg_mul, I_mul_I, neg_neg] at p1 p2 q_bracket_bound pm_identity
  constructor <;> apply real_to_complex_matrix_map_injective_integer_matrix_properties <;> simp only [map_mul, map_neg]
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p1 + (2 : ℂ)⁻¹ • q_bracket_bound
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p2 + (2 : ℂ)⁻¹ • pm_identity

end almost_complex_lattice_automorphic.integer_matrix_properties
