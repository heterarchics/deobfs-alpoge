import Proofs.centralizer_embedding
import Proofs.exp_local_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A Filter Topology
open NormedSpace (exp)
open W (height_growth_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up proj_second_component image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (prod_X_sub_C E zero_mem_V)
open N (is_good_transform is_fixed_point_condition)

section
variable {R : Type} [Field R] {a b : ℕ} {φ : Matrix (Fin a) (Fin b) R} {A : sq_matrix a R} {B : sq_matrix b R}
def intertwiner_property (φ : Matrix (Fin a) (Fin b) R) : Subalgebra R (sq_matrix a R × sq_matrix b R) where
  carrier := {p | p.1 * φ = φ * p.2}
  mul_mem' {p q} h k := show p.1 * q.1 * φ = φ * (p.2 * q.2) by
    rw [Matrix.mul_assoc, show q.1 * φ = _ from k, ← Matrix.mul_assoc, show p.1 * φ = _ from h, Matrix.mul_assoc]
  add_mem' {p q} h k := show (p.1 + q.1) * φ = φ * (p.2 + q.2) by
    rw [Matrix.add_mul, Matrix.mul_add, show q.1 * φ = _ from k, show p.1 * φ = _ from h]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]
theorem intertwine_inverse (h : A * φ = φ * B) (p : IsUnit A.det) (q : IsUnit B.det) : A⁻¹ * φ = φ * B⁻¹ := by
  rw [← nonsing_inv_mul_cancel_left A (φ * B⁻¹) p, ← Matrix.mul_assoc A, h, mul_nonsing_inv_cancel_right _ _ q]
theorem intertwine_one : (1 : sq_matrix a R) * φ = φ * (1 : sq_matrix b R) := (intertwiner_property φ).one_mem
theorem intertwine_smul (c : R) (h : A * φ = φ * B) : (c • A) * φ = φ * (c • B) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
theorem intertwine_mul {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A * A') * φ = φ * (B * B') :=
  (intertwiner_property φ).mul_mem (x := (A, B)) (y := (A', B')) h k
theorem intertwine_add {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A + A') * φ = φ * (B + B') := by
  rw [Matrix.add_mul, h, k, Matrix.mul_add]
theorem intertwine_sub {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A - A') * φ = φ * (B - B') := by
  rw [Matrix.sub_mul, h, k, Matrix.mul_sub]
theorem intertwine_pow_two (h : A * φ = φ * B) : A ^ 2 * φ = φ * B ^ 2 := by rw [sq, sq]; exact intertwine_mul h h
theorem intertwine_mat_vec (h : A * φ = φ * B) (v : vec_2 b R) : A *ᵥ φ *ᵥ v = φ *ᵥ B *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem lift_uniqueness_mod_p [CharZero R] {D : data_bundle_almost_complex_lattice_automorphic} (l : vec_2 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : vec_2 D.n R) : l x = 0 := by
  obtain ⟨w, hw⟩ := (vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (M_nonsingular (R := R) D.mem).isUnit))
    fun i => l (Pi.single i 1)
  have e : ∀ v, l v = w ⬝ᵥ transpose_relation D.L R *ᵥ v := fun v => by
    rw [dotProduct_mulVec, show w ᵥ* _ = _ from hw, pi_eq_sum_univ' v, map_sum, ← pi_eq_sum_univ' v]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [e, ad_trivial_kernel D.mem (x := w) (mulVec_injective (funext fun u => ?_)), zero_dotProduct]
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, zero_mulVec, neg_eq_zero]
  refine eq_zero_of_vecMul_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero _ fun v => ?_)
  rw [← dotProduct_mulVec, ad_skew_orthogonality, ← e, h, neg_zero]
end
open scoped Matrix.Norms.Operator in
theorem exp_preserves_intertwining_subalgebra {a b : ℕ} {A : sq_matrix a ℝ} {B : sq_matrix b ℝ} (S : Subalgebra ℝ (sq_matrix a ℝ × sq_matrix b ℝ)) (h : (A, B) ∈ S) : (exp A, exp B) ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).prodMk
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)).tendsto_sum_nat (.of_forall fun _ => sum_mem fun k _ =>
      S.smul_mem (pow_mem h k) _)
theorem M_of {n : ℕ} (Z : vec_2 n ℂ) : ∃ u v, Z = unit_conjugate u + I • unit_conjugate v :=
  ⟨fun j => (Z j).re, fun j => (Z j).im, funext fun j => (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _))⟩
def p_adic_valuation_bound_spectral_decomposition_core {n : ℕ} (G : ℝ → sq_matrix n ℂ) (A : sq_matrix n ℂ) : Prop := G 0 = 1 ∧ (∀ s t, G (s + t) = G s * G t) ∧
  ∀ l : sq_matrix n ℂ →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (G t)) (l A) 0
theorem det_derivative_at_zero {n : ℕ} {M : ℝ → sq_matrix n ℂ} {A : sq_matrix n ℂ} (z : M 0 = 1) (h : ∀ i j, HasDerivAt (M · i j) (A i j) 0) :
    HasDerivAt (fun t => (M t).det) A.trace 0 := by
  simp only [det_apply']
  convert HasDerivAt.fun_sum fun (σ : Equiv.Perm (Fin n)) _ => (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ => h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  rw [Finset.sum_eq_single 1 (fun σ _ s => ?_) (by simp)]
  · simp [z, trace]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _)
  obtain ⟨j, m, k⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one s) i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k, Finset.mem_univ j⟩) (by rw [z, one_apply_ne (Equiv.Perm.mem_support.1 m)])
theorem det_derivative_projected_exponential {n : ℕ} {G : ℝ → sq_matrix n ℂ} {A P M : sq_matrix n ℂ} (d : p_adic_valuation_bound_spectral_decomposition_core G A) (e : P * M * P = P) :
    HasDerivAt (fun t => (prod_X_sub_C P (G t * M)).det) (P * (A * M) * P).trace 0 :=
  det_derivative_at_zero (by rw [d.1, one_mul, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.projector_transform_identity e]) fun i j => (d.2.2 ((entryLinearMap ℝ ℂ i j).comp
    ((LinearMap.mulRight ℝ P).comp ((LinearMap.mulLeft ℝ P).comp (LinearMap.mulRight ℝ M))))).add_const _
theorem ring_hom_agreement_on_vanishing_elements {ψ : ℝ → ℂ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ χ : ℝ → ℂ, HasDerivAt χ 0 0 ∧ ∀ s, ψ (s + t) = χ s * ψ t) : ψ 1 = ψ 0 := by
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t m => by
    obtain ⟨χ, p, q⟩ := h t m
    rw [← sub_self t] at p
    convert (p.comp_sub_const t t).mul_const (ψ t) using 1
    exacts [funext fun s => by rw [← q, sub_add_cancel], (zero_mul _).symm]
  exact constant_of_has_deriv_right_zero (fun t m => (d t m).continuousAt.continuousWithinAt)
    (fun t m => (d t (Set.Ico_subset_Icc_self m)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
open scoped Matrix.Norms.Operator in
theorem exp_matrix_map_ofReal {n : ℕ} (A : sq_matrix n ℝ) : p_adic_valuation_bound_spectral_decomposition_core (fun t => (exp (t • A)).map ofReal) (A.map ofReal) :=
  ⟨by simp, fun s t => by
    dsimp only
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]
    exact Matrix.map_mul (f := ofRealHom), fun l => galois_descent_framework.adjoint_action_invariant_subspace.mk_derivative_from_leibniz A (l.comp ofRealAm.toLinearMap.mapMatrix)⟩

variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : vec_2 D.n ℝ} {q : ℝ} {x y : vec_2 H.n ℝ}
theorem hasDerivAt_domain_shift {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {G : ℝ → sq_matrix D.n ℂ} {Z : vec_2 D.n ℂ} (d : p_adic_valuation_bound_spectral_decomposition_core G (ad D.L ℂ Z)) :
    HasDerivAt (fun t => D.twisted_determinant (G t) y) (-(I / 2) * (unit_conjugate D.y₀ ⬝ᵥ transpose_relation D.L ℂ *ᵥ (E D y)⁻¹ *ᵥ Z)) 0 := by
  obtain ⟨a, -, e⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound arc_relation_property_instance eventual_algebraicity_holds hy
  simp only [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.shift_identity_analytic_inverse_branch]
  convert det_derivative_projected_exponential d (by rw [e, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter zero_mem_V]) using 1
  have k := a.2 ((E D y)⁻¹ *ᵥ Z)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at k
  rw [← k, trace_mul_comm, ← mul_assoc, ← mul_assoc, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter zero_mem_V, e, ad_trace_bilinear_form]
  generalize (E D y)⁻¹ *ᵥ Z = W
  have t : (D.embed_right_real D.y₀ ^ 2 * ad D.L ℂ W).trace = 0 := by
    have := congrArg (fun M => ((transpose_relation D.L ℂ)⁻¹ * M).trace) (show (D.embed_right_real D.y₀ ^ 2 * ad D.L ℂ W)ᵀ * transpose_relation D.L ℂ =
      -(transpose_relation D.L ℂ * (ad D.L ℂ W * D.embed_right_real D.y₀ ^ 2)) by
        simp only [data_bundle_almost_complex_lattice_automorphic.embed_right_real, sq, transpose_mul, mul_assoc, ad_transpose_anti_commute, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.matrix_mul_right_cancel (ad_transpose_anti_commute _), mul_neg, neg_mul, neg_neg])
    simp only [mul_neg, trace_neg, nonsing_inv_mul_cancel_left _ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit] at this
    rw [trace_mul_comm, mul_nonsing_inv_cancel_right _ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit, trace_transpose, trace_mul_comm (ad _ _ _)] at this
    linear_combination this / 2
  simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, t, smul_eq_mul]
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real]; ring

structure intertwining_data_cone_pullback_descent (H D : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : vec_2 D.n ℝ) (q : ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  cast_vec_int_to_rat : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
  inj : Function.Injective φ.mulVec
  transpose_relation : φᵀ * transpose_relation D.L ℝ * φ = q • transpose_relation H.L ℝ
theorem mapMatrix_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
namespace intertwining_data_cone_pullback_descent
variable (h : intertwining_data_cone_pullback_descent H D φ z q)
include h
theorem integer_cast_bound_at_level (x : vec_2 H.n ℝ) : ad D.L ℝ (φ *ᵥ x) *ᵥ z = 0 := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, h.cast_vec_int_to_rat, zero_mulVec, neg_zero]
theorem intertwining_ad_shifted (y : vec_2 H.n ℝ) : ad D.L ℝ (φ *ᵥ y + z) * φ = φ * ad H.L ℝ y := by rw [ad_additive_adjoint_structure_constants, Matrix.add_mul, h.hom, h.cast_vec_int_to_rat, add_zero]
theorem intertwining_ad_complex (Z : vec_2 H.n ℂ) : ad D.L ℂ (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * ad H.L ℂ Z ∧
    ad D.L ℂ (φ.map ofReal *ᵥ Z) *ᵥ unit_conjugate z = 0 := by
  obtain ⟨u, v, rfl⟩ := M_of Z
  have r : ∀ x, ad D.L ℂ (unit_conjugate (φ *ᵥ x)) * φ.map ofReal = φ.map ofReal * ad H.L ℂ (unit_conjugate x) ∧ ad D.L ℂ (unit_conjugate (φ *ᵥ x)) *ᵥ unit_conjugate z = 0 :=
    fun x => ⟨by rw [ad_complex_lifts_real, ad_complex_lifts_real, ← mapMatrix_mul, ← mapMatrix_mul, h.hom], by rw [ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, h.integer_cast_bound_at_level, eq_real_to_complex, map_zero]⟩
  rw [mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, add_mulVec, smul_mulVec, (r _).2, (r _).2]
  exact ⟨intertwine_add (r u).1 (intertwine_smul I (r v).1), by simp⟩
theorem embed_right_real (y : vec_2 H.n ℝ) : D.embed_right_real (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.embed_right_real y := by
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ad_complex_lifts_real, ← mapMatrix_mul, ← mapMatrix_mul, h.intertwining_ad_shifted]
theorem intertwining_annihilates_z (y : vec_2 H.n ℝ) : D.embed_right_real (φ *ᵥ y + z) *ᵥ unit_conjugate z = (0 : ℂ) • unit_conjugate z := by
  rw [matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, ad_additive_adjoint_structure_constants, add_mulVec, h.integer_cast_bound_at_level, ad_self_zero, add_zero, eq_real_to_complex, map_zero, zero_smul]
theorem pm (y : vec_2 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  intertwine_smul _ (intertwine_sub (intertwine_smul I (h.embed_right_real y)) (intertwine_pow_two (h.embed_right_real y)))
theorem filter_add_step (y : vec_2 H.n ℝ) : D.filter_add_step (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.filter_add_step y := by
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.filter_add_step, ← neg_smul, ← neg_smul]
  exact intertwine_smul _ (intertwine_add (intertwine_smul I (h.embed_right_real y)) (intertwine_pow_two (h.embed_right_real y)))
theorem e2 (Z : vec_2 H.n ℂ) : D.e2 (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * H.e2 Z :=
  intertwine_add (intertwine_add intertwine_one (h.intertwining_ad_complex Z).1) (intertwine_smul _ (intertwine_pow_two (h.intertwining_ad_complex Z).1))
omit h in
theorem intertwining_affine (y : vec_2 H.n ℝ) : unit_conjugate (φ *ᵥ y + z) = φ.map ofReal *ᵥ unit_conjugate y + unit_conjugate z := by rw [← mat_vec_mul_commutes_real_embedding, eq_real_to_complex, map_add]; rfl
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := intertwine_inverse (intertwine_add (intertwine_mul (h.pm x) (h.pm y)) (intertwine_mul (intertwine_sub intertwine_one (h.pm x)) (intertwine_sub intertwine_one (h.pm y))))
    (((arc_relation_property_instance D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((arc_relation_property_instance H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.co, intertwining_affine, mulVec_add, (eigenvector_decomposition_complex (h.intertwining_annihilates_z x)).1, intertwine_mat_vec (h.pm x), mulVec_smul, ← intertwine_mat_vec k]
  simp
theorem injective_matrix_action : Function.Injective (φ.map ofReal).mulVec := (injective_iff_map_eq_zero (φ.map ofReal).mulVecLin).2 fun Z e => by
  have p : ∀ f : ℂ →ₗ[ℝ] ℝ, (fun i => f (Z i)) = 0 := fun f => h.inj (funext fun i => by
    simpa [mulVec, dotProduct, ← real_smul] using congrArg f (congrFun e i))
  exact funext fun i => Complex.ext (congrFun (p reLm) i) (congrFun (p imLm) i)
theorem transpose_2 {g : sq_matrix D.n ℂ} {g' : sq_matrix H.n ℂ} (e : g * φ.map ofReal = φ.map ofReal * g') (f : g *ᵥ unit_conjugate z = unit_conjugate z) (hy : y ∈ H.X) :
    is_fixed_point_condition D g (φ *ᵥ x + z) (φ *ᵥ y + z) ↔ is_fixed_point_condition H g' x y := by
  rw [is_fixed_point_condition, is_fixed_point_condition, intertwining_affine, intertwining_affine, mulVec_add, f, add_sub_add_right_eq_sub, intertwine_mat_vec e, ← mulVec_sub, intertwine_mat_vec (h.filter_add_step y), h.injective_matrix_action.eq_iff,
    and_iff_right hy, and_iff_right (h.mem y hy)]
theorem inner_product_scaling_identity (y : vec_2 H.n ℝ) (Z : vec_2 H.n ℂ) : unit_conjugate (φ *ᵥ y + z) ⬝ᵥ almost_complex_lattice_automorphic.transpose_relation D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = q * (unit_conjugate y ⬝ᵥ almost_complex_lattice_automorphic.transpose_relation H.L ℂ *ᵥ Z) := by
  have k : unit_conjugate z ⬝ᵥ almost_complex_lattice_automorphic.transpose_relation D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = 0 :=
    lift_uniqueness_mod_p ((dotProductBilin ℂ ℂ (unit_conjugate z)).comp ((almost_complex_lattice_automorphic.transpose_relation D.L ℂ).mulVecLin.comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change unit_conjugate z ⬝ᵥ _ *ᵥ _ *ᵥ _ = 0
      rw [← intertwine_mat_vec (h.intertwining_ad_complex u).1, ← neg_eq_zero, ← ad_skew_orthogonality, (h.intertwining_ad_complex u).2, zero_dotProduct]) Z
  rw [intertwining_affine, add_dotProduct, k, add_zero, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, complex_set_is_real_embedding, complex_set_is_real_embedding,
    ← transpose_map, ← mapMatrix_mul, ← mapMatrix_mul, h.transpose_relation, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
  congr 2
  exact Matrix.ext fun _ _ => ofReal_mul _ _
theorem jet_implies (k : domain_regular_axiom) {f : vec_2 D.n ℝ → ℂ} (a : D.smooth_decay_condition f) : H.smooth_decay_condition fun y => f (φ *ᵥ y + z) := by
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ zero_mem_V)).1 f).1 a
  exact ⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co zero_mem_V hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co zero_mem_V hx))⟩
theorem tempered_analytic_functions (k : domain_regular_axiom) {f : vec_2 D.n ℝ → ℂ} (a : f ∈ D.tempered_analytic_functions) : (fun y => f (φ *ᵥ y + z)) ∈ H.tempered_analytic_functions := by
  obtain ⟨a, C, c, b⟩ := a
  refine ⟨h.jet_implies k a, |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem bool_flag_fin4 : intertwining_data_cone_pullback_descent H (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)) φ z q := ⟨h.hom, h.cast_vec_int_to_rat, fun y hy => (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X _).ge (h.mem y hy), h.inj, h.transpose_relation⟩

variable (cn : image_density_property) (bs : D.y₀ = φ *ᵥ H.y₀ + z) {a b : ℕ} (ad_orthogonality : b * q = a)
include cn bs ad_orthogonality
theorem aeval_is_ad_invariant {G : ℝ → sq_matrix D.n ℂ} {G' : ℝ → sq_matrix H.n ℂ} {Z : vec_2 H.n ℂ} (d : p_adic_valuation_bound_spectral_decomposition_core G (ad D.L ℂ (φ.map ofReal *ᵥ Z))) (d' : p_adic_valuation_bound_spectral_decomposition_core G' (ad H.L ℂ Z))
    (hx : x ∈ H.X) (t : ∀ t ∈ Set.Icc (0 : ℝ) 1, is_good_transform D (G t) ∧ is_good_transform H (G' t) ∧ ∃ y, is_fixed_point_condition H (G' t) x y ∧
      is_fixed_point_condition D (G t) (φ *ᵥ x + z) (φ *ᵥ y + z)) : D.twisted_determinant (G 1) (φ *ᵥ x + z) ^ b = H.twisted_determinant (G' 1) x ^ a := by
  have := ring_hom_agreement_on_vanishing_elements (ψ := fun t => D.twisted_determinant (G t) (φ *ᵥ x + z) ^ b / H.twisted_determinant (G' t) x ^ a) fun s m => by
    obtain ⟨p, p', y, r', r⟩ := t s m
    refine ⟨fun t => D.twisted_determinant (G t) (φ *ᵥ y + z) ^ b / H.twisted_determinant (G' t) y ^ a, ?_, fun u => by
      rw [d.2.1, d'.2.1, ((cn D).1 _ p _ (h.mem x hx) _ r).2.1, ((cn H).1 _ p' _ hx _ r').2.1, mul_pow, mul_pow, mul_div_mul_comm]⟩
    have e := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn r'.1
    convert ((hasDerivAt_domain_shift r.1 d).fun_pow b).fun_div ((hasDerivAt_domain_shift r'.1 d').fun_pow a) (by simp [d'.1, e]) using 1
    have k : E D (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * E H y := by rw [E, bs, h.co zero_mem_V r'.1]; exact h.e2 _
    rw [intertwine_mat_vec (intertwine_inverse k (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound arc_relation_property_instance eventual_algebraicity_holds r.1).1.1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound arc_relation_property_instance eventual_algebraicity_holds r'.1).1.1), bs, h.inner_product_scaling_identity, d.1, d'.1, e,
      matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn r.1, show (a : ℂ) = b * q by exact_mod_cast ad_orthogonality.symm]
    ring
  obtain ⟨-, p', y, r', -⟩ := t 1 ⟨zero_le_one, le_rfl⟩
  simp only [d.1, d'.1, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn hx, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn (h.mem x hx), one_pow, div_one] at this
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((cn H).1 _ p' _ hx _ r').1)).1 this
end intertwining_data_cone_pullback_descent
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
