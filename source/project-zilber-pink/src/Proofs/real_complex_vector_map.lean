import Proofs.adjoint_bilinear_form
import Proofs.lie_algebra_ad_stability
import Proofs.lie_algebra_complexification
import Proofs.period_points_embedding

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.C
open Matrix Complex
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation unit_conjugate multiplicative_action_instance)
open almost_complex_lattice_automorphic.L (parabolic_automorphism_structure ad_transpose_anti_commute M_nonsingular ad_trace_form_symmetric ad_complex_lifts_real mat_vec_mul_commutes_real_embedding complex_set_is_real_embedding ad_smul_linear_bilinear_symplectic_bounds ad_zero_simultaneous_diagonalization_lie gl_int_to_matrix_R gl_int_to_matrix_R_inv ad_int_equivariance)
variable {n : ℕ} {L : structure_alt_jac n} {J₀ J : Fin n → ℝ}

def real_to_complex (J : Fin n → ℝ) : Fin n → ℂ := fun i => -I * J i
def embed_to_r_vector (μ : Fin n → ℂ) : Fin n → ℝ := fun i => -(μ i).im
theorem neg_imag_of_neg_i_mul_is_id (J : Fin n → ℝ) : embed_to_r_vector (real_to_complex J) = J := funext fun i => by simp [embed_to_r_vector, real_to_complex]
theorem real_to_complex_injective : Function.Injective (real_to_complex (n := n)) := Function.LeftInverse.injective neg_imag_of_neg_i_mul_is_id
theorem real_to_complex_eq_smul (J : Fin n → ℝ) : real_to_complex J = -I • unit_conjugate J := rfl
theorem real_to_complex_commutes_matvec (a : Matrix (Fin n) (Fin n) ℝ) (J : Fin n → ℝ) : a.map ofReal *ᵥ real_to_complex J = real_to_complex (a *ᵥ J) := by
  rw [real_to_complex_eq_smul, real_to_complex_eq_smul, mat_vec_mul_commutes_real_embedding, mulVec_smul]
theorem T_decomposition {R : Type} [Field R] [CharZero R] {k : ℕ} (hk : k ≠ 0) {x : Fin n → R} (h : x ∈ to_onnf_abbrev L 0 R k) : x = 0 :=
  (smul_eq_zero.1 ((kernel_membership_iff_scalar_zero L R k x).1 h)).resolve_left (Nat.cast_ne_zero.2 hk)

theorem complex_span_image_eq_image : automorphic_transfer_framework.special_mu_set (trivial_structure_from_L L) = real_to_complex '' almost_complex_lattice_automorphic.special_mu_set L := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨J, h, rfl⟩; exact imaginary_part_preserved L J h)
  rintro _ ⟨J, v, s, p, boolean_component_weight, hs, rfl⟩
  obtain rfl := T_decomposition one_ne_zero boolean_component_weight
  obtain rfl := T_decomposition two_ne_zero hs
  have q := fun x => p.2.1 x ((kernel_membership_iff_scalar_zero L ℝ 0 x).2 (by simp))
  refine ⟨J, ⟨Matrix.ext_of_mulVec_single fun i => ?_, PosDef.of_dotProduct_mulVec_pos (IsHermitian.neg ?_) fun x hx => ?_⟩, ?_⟩
  · rw [neg_mulVec]; exact (q _).1
  · show (transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))ᵀ = _
    rw [transpose_mul, ad_trace_form_symmetric, transpose_add, transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add,
      smul_mul_assoc, mul_assoc, ad_transpose_anti_commute, mul_neg, ← mul_assoc, ad_transpose_anti_commute, neg_mul, neg_neg, mul_assoc, one_mul, mul_one,
      mul_smul_comm]
  · rw [neg_mulVec, dotProduct_neg, star_trivial]
    refine neg_pos.2 ((q x).2 hx ?_)
    rw [show bounded_of_le ℝ (trivial_structure_from_L L).w = 0 from funext fun i => by simp [bounded_of_le, trivial_structure_from_L], mulVec_zero, dotProduct_zero]
  · funext i; simp [trivial_structure_from_L, ad, real_to_complex]

theorem complexify_cone_eq_image (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) : automorphic_transfer_framework.affine_set (trivial_structure_from_L L) (real_to_complex J₀) = real_to_complex '' almost_complex_lattice_automorphic.affine_set L J₀ := by
  have c1 : Continuous (real_to_complex (n := n)) := continuous_pi fun i => by unfold real_to_complex; fun_prop
  have c2 : Continuous (embed_to_r_vector (n := n)) := continuous_pi fun i => by unfold embed_to_r_vector; fun_prop
  unfold automorphic_transfer_framework.affine_set almost_complex_lattice_automorphic.affine_set
  rw [complex_span_image_eq_image]
  refine Set.Subset.antisymm (fun μ m => ?_) ((isPreconnected_connectedComponentIn.image _ c1.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h, rfl⟩ (Set.image_mono (connectedComponentIn_subset _ _)))
  obtain ⟨J, -, rfl⟩ := connectedComponentIn_subset _ _ m
  refine ⟨J, (isPreconnected_connectedComponentIn.image _ c2.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (Set.mem_image_of_mem _ h), neg_imag_of_neg_i_mul_is_id _⟩ ?_ ⟨_, m, neg_imag_of_neg_i_mul_is_id _⟩, rfl⟩
  rintro _ ⟨μ, m, rfl⟩
  obtain ⟨J, j, rfl⟩ := connectedComponentIn_subset _ _ m
  rwa [neg_imag_of_neg_i_mul_is_id]

theorem mem_complexify_cone_iff (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) : real_to_complex J ∈ automorphic_transfer_framework.affine_set (trivial_structure_from_L L) (real_to_complex J₀) ↔ J ∈ almost_complex_lattice_automorphic.affine_set L J₀ := by
  rw [complexify_cone_eq_image h, real_to_complex_injective.mem_set_image]

theorem stabilizer_complexification_characterization (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) {a : Matrix (Fin n) (Fin n) ℝ} : automorphic_transfer_framework.preserves_structure (trivial_structure_from_L L) (real_to_complex J₀) a ↔
    a.det ≠ 0 ∧ parabolic_automorphism_structure L a ∧ a.mulVec '' almost_complex_lattice_automorphic.affine_set L J₀ = almost_complex_lattice_automorphic.affine_set L J₀ := by
  unfold automorphic_transfer_framework.preserves_structure
  rw [complexify_cone_eq_image h, Set.image_image, ← real_to_complex_injective.image_injective.eq_iff (a := a.mulVec '' _), Set.image_image]
  simp only [real_to_complex_commutes_matvec]
  exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, fun s hs => by rw [T_decomposition two_ne_zero hs, mulVec_zero], e.2.2⟩⟩

theorem gl_stabilizer_complexify_iff (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) {γ : GL (Fin n) ℤ} :
    automorphic_transfer_framework.preserves_structure (trivial_structure_from_L L) (real_to_complex J₀) (γ.1.map (Int.cast : ℤ → ℝ)) ↔ almost_complex_lattice_automorphic.preserves_structure L J₀ γ := by
  rw [stabilizer_complexification_characterization h]
  refine ⟨fun e => ⟨fun x => ?_, e.2.2⟩, fun e => ⟨(isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv (R := ℝ) γ).1).ne_zero, ad_int_equivariance e, e.2⟩⟩
  have a : ∀ x : Fin n → ℤ, ad L ℝ (fun i => x i) = (ad L ℤ x).map (Int.castRingHom ℝ) := fun x => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
  have b := e.2.1 fun i => x i
  rw [show γ.1.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ)) = fun i => ((γ.1 *ᵥ x) i : ℝ) from
    funext fun i => by simp [mulVec, dotProduct], a, a] at b
  refine Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
  simp only [Matrix.map_mul]
  exact b

theorem mulvec_maps_to_image {a a' : Matrix (Fin n) (Fin n) ℝ} (m : parabolic_automorphism_structure L a) (e : a * a' = 1) (h : J ∈ almost_complex_lattice_automorphic.affine_set L J₀) (h' : a *ᵥ J ∈ almost_complex_lattice_automorphic.affine_set L J₀) :
    a.mulVec '' almost_complex_lattice_automorphic.affine_set L J₀ ⊆ almost_complex_lattice_automorphic.affine_set L J₀ := by
  refine subset_of_subset_of_eq ((isPreconnected_connectedComponentIn.image _
    a.mulVecLin.continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn ⟨_, h, rfl⟩ ?_)
    (connectedComponentIn_eq h').symm
  rintro _ ⟨y, p, rfl⟩
  exact m.special_mu_set e (connectedComponentIn_subset _ _ p)

theorem trans (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) (j : J ∈ almost_complex_lattice_automorphic.affine_set L J₀) : ∃ a, automorphic_transfer_framework.preserves_structure (trivial_structure_from_L L) (real_to_complex J₀) a ∧ a *ᵥ J = J₀ := by
  obtain ⟨Y, -, ⟨u, m⟩, e⟩ := (almost_complex_lattice_automorphic.L.lie_algebra_property_instance _ L _ h).2.2.2.2.2.1 J j
  generalize NormedSpace.exp (ad L ℝ Y) = a at u m e
  have u' := (isUnit_iff_isUnit_det _).1 u
  have e1 := mul_nonsing_inv a u'
  have e2 := nonsing_inv_mul a u'
  have e' : a⁻¹ *ᵥ J = J₀ := by rw [e, mulVec_mulVec, e2, one_mulVec]
  have ring_int_embedding : J₀ ∈ almost_complex_lattice_automorphic.affine_set L J₀ := mem_connectedComponentIn h
  refine ⟨a⁻¹, (stabilizer_complexification_characterization h).2 ⟨(isUnit_det_of_right_inverse e2).ne_zero, parabolic_automorphism_structure.action_preserves_membership m e1,
    (mulvec_maps_to_image (parabolic_automorphism_structure.action_preserves_membership m e1) e2 j (e' ▸ ring_int_embedding)).antisymm fun y p => ⟨a *ᵥ y, mulvec_maps_to_image m e1 ring_int_embedding (e ▸ j) ⟨y, p, rfl⟩, ?_⟩⟩, e'⟩
  rw [mulVec_mulVec, e2, one_mulVec]

variable (L J₀) in
def eigenframe_def {d : ℕ} (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ almost_complex_lattice_automorphic.affine_set L J₀ ∧ (ad L ℝ J).map ofReal * of B = I • of B ∧ (of B).rank = d

theorem frames (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) {d : ℕ} (hd : d = almost_complex_lattice_automorphic.good_dim L J₀) (j : J ∈ almost_complex_lattice_automorphic.affine_set L J₀) : ∃ B : Fin n → Fin d → ℂ, eigenframe_def L J₀ J B ∧
    ∀ F : Fin n → Fin d → ℂ, eigenframe_def L J₀ J F → ((of F)ᴴ * transpose_relation L ℂ * of F).det ≠ 0 ∧
      ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of F = of B * u := by
  subst hd
  obtain ⟨B₀, T, d, c, -, -, -, f⟩ := almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers.congruence_lift_step almost_complex_lattice_automorphic.L.lie_algebra_property_instance almost_complex_lattice_automorphic.L.lie_instance ⟨n, L, J₀, h⟩
  obtain ⟨f1, -, -, -, -, f2⟩ := f J j
  exact ⟨_, f1, fun F p => ⟨automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up p, (f2 F p).2.imp fun u q => ⟨q.1, q.2.1⟩⟩⟩

theorem ad_complex_map_of_real_automorphic_forms_and_modular_properties (J : Fin n → ℝ) : ad L ℂ (real_to_complex J) = -I • (ad L ℝ J).map ofReal := by rw [real_to_complex_eq_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_complex_lifts_real]

theorem span_covers_top {d : Type} (A : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) d ℂ) : (-I • A) * F = F ↔ A * F = I • F := by
  rw [Matrix.smul_mul]
  refine ⟨fun e => ?_, fun e => by rw [e, smul_smul]; simp⟩
  conv_rhs => rw [← e, smul_smul]
  simp

theorem at_J0_eq_one (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) : automorphic_transfer_framework.good_dim (trivial_structure_from_L L) (real_to_complex J₀) = almost_complex_lattice_automorphic.good_dim L J₀ := by
  have k := (M_nonsingular (R := ℂ) h).isUnit
  obtain ⟨B, b, -⟩ := frames h rfl (mem_connectedComponentIn h)
  have e : (ad L ℂ (real_to_complex J₀) + 1).rank = (1 - ad L ℂ (real_to_complex J₀)).rank := by
    rw [← rank_transpose, ← rank_mul_eq_left_of_isUnit_det _ _ k, ← rank_mul_eq_right_of_isUnit_det _ (1 - _) k,
      transpose_add, transpose_one, add_mul, ad_transpose_anti_commute, mul_sub, mul_one, one_mul, neg_add_eq_sub]
  have r := (1 - ad L ℂ (real_to_complex J₀)).mulVecLin.finrank_range_add_finrank_ker
  have s : (1 - ad L ℂ (real_to_complex J₀)).mulVecLin.ker = (of B).mulVecLin.range := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hx' : ad L ℂ (real_to_complex J₀) * replicateCol Unit x = replicateCol Unit x := by
        rw [← replicateCol_mulVec]
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
        rw [← hx]
      rw [ad_complex_map_of_real_automorphic_forms_and_modular_properties, span_covers_top] at hx'
      have := automorphic_forms_lie_algebra.compact_range_matrix_bounds.applied_to_eigenvector (D := automorphic_forms_lie_algebra.compact_range_matrix_bounds.map_ofReal_formula (ad L ℝ J₀)) hx'
      rw [automorphic_forms_lie_algebra.compact_range_matrix_bounds.equals_gram_projection (B := B) b, ← replicateCol_mulVec, ← mulVec_mulVec] at this
      exact ⟨_, replicateCol_injective this⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul, ad_complex_map_of_real_automorphic_forms_and_modular_properties, (span_covers_top _ _).2 b.2.1,
        Matrix.one_mul, sub_self, zero_mulVec]
  rw [s, show Module.finrank ℂ (of B).mulVecLin.range = _ from b.2.2, Module.finrank_fin_fun] at r
  show n - (ad L ℂ (real_to_complex J₀) + 1).rank = _
  rw [e]
  change (1 - ad L ℂ (real_to_complex J₀)).rank + _ = n at r
  omega

theorem complexify_solution_iff (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) (F : period_domain_seminorm_axiom_bundle (trivial_structure_from_L L) (real_to_complex J₀)) :
    automorphic_transfer_framework.matrix_factorization_of_submodule (trivial_structure_from_L L) (real_to_complex J₀) (real_to_complex J) (transpose_relation L ℂ * of F :) ↔ eigenframe_def L J₀ J F := by
  have k := (M_nonsingular (R := ℂ) h).isUnit
  refine and_congr (mem_complexify_cone_iff h) (and_congr ?_ ?_)
  · show (ad L ℂ (real_to_complex J))ᵀ * (transpose_relation L ℂ * of F) = -(transpose_relation L ℂ * of F) ↔ _
    rw [← Matrix.mul_assoc, ad_transpose_anti_commute, Matrix.neg_mul, neg_inj, Matrix.mul_assoc, ← span_covers_top, ← ad_complex_map_of_real_automorphic_forms_and_modular_properties]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rw [← nonsing_inv_mul_cancel_left _ (ad L ℂ (real_to_complex J) * of F) k, e, nonsing_inv_mul_cancel_left _ _ k]
  · show (transpose_relation L ℂ * of F).rank = _ ↔ _
    rw [rank_mul_eq_right_of_isUnit_det _ _ k]

theorem complex_solution_decomposition (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) {μ : Fin n → ℂ} {B : period_domain_seminorm_axiom_bundle (trivial_structure_from_L L) (real_to_complex J₀)} (f : automorphic_transfer_framework.matrix_factorization_of_submodule (trivial_structure_from_L L) (real_to_complex J₀) μ B) :
    ∃ (J : Fin n → ℝ) (F : period_domain_seminorm_axiom_bundle (trivial_structure_from_L L) (real_to_complex J₀)), eigenframe_def L J₀ J F ∧ μ = real_to_complex J ∧ B = (transpose_relation L ℂ * of F :) := by
  obtain ⟨J, -, rfl⟩ := (complexify_cone_eq_image h).le f.1
  have e : B = (transpose_relation L ℂ * ((transpose_relation L ℂ)⁻¹ * of B) :) := (mul_nonsing_inv_cancel_left _ (of B) (M_nonsingular (R := ℂ) h).isUnit).symm
  refine ⟨J, ((transpose_relation L ℂ)⁻¹ * of B :), (complexify_solution_iff h _).1 ?_, rfl, e⟩
  rw [e] at f
  exact f

theorem GL_action_preserves_form (h : J₀ ∈ almost_complex_lattice_automorphic.special_mu_set L) {a : Matrix (Fin n) (Fin n) ℝ} (m : automorphic_transfer_framework.preserves_structure (trivial_structure_from_L L) (real_to_complex J₀) a) {d : ℕ}
    {F : Fin n → Fin d → ℂ} (f : eigenframe_def L J₀ J F) : ∃ (J' : Fin n → ℝ) (F' : Fin n → Fin d → ℂ), eigenframe_def L J₀ J' F' ∧ a *ᵥ J' = J ∧
      of F = a.map ofReal * of F' ∧ (a.map ofReal)ᵀ * (transpose_relation L ℂ * of F) = transpose_relation L ℂ * of F' ∧
      (of F)ᴴ * transpose_relation L ℂ * of F = (of F')ᴴ * transpose_relation L ℂ * of F' := by
  obtain ⟨u, m, s⟩ := (stabilizer_complexification_characterization h).1 m
  obtain ⟨J', j, rfl⟩ := s.ge f.1
  have e := mul_nonsing_inv a u.isUnit
  have mm : ∀ x y : Matrix (Fin n) (Fin n) ℝ, (x * y).map ofReal = x.map ofReal * y.map ofReal := fun x y =>
    Matrix.map_mul (f := ofRealHom)
  have e1 : a.map ofReal * a⁻¹.map ofReal = 1 := by rw [← mm, e, Matrix.map_one _ ofReal_zero ofReal_one]
  have e2 := mul_eq_one_comm.1 e1
  have k : (a.map ofReal)ᵀ * transpose_relation L ℂ * a.map ofReal = transpose_relation L ℂ := by rw [complex_set_is_real_embedding, ← transpose_map, ← mm, ← mm, m.transpose_relation e]
  obtain ⟨F', hF⟩ : ∃ F' : Fin n → Fin d → ℂ, of F = a.map ofReal * of F' :=
    ⟨(a⁻¹.map ofReal * of F :), show _ = a.map ofReal * (a⁻¹.map ofReal * of F) by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]⟩
  obtain ⟨-, f2, l_fixes_vector_c⟩ := f
  rw [hF] at f2 l_fixes_vector_c
  refine ⟨J', F', ⟨j, ?_, ?_⟩, rfl, hF, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← mm, ← m J', mm, Matrix.mul_assoc, ← Matrix.mul_smul] at f2
    rw [← Matrix.one_mul (_ * of F'), ← e2, Matrix.mul_assoc, f2, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  · rwa [rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse e1)] at l_fixes_vector_c
  · rw [hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k]
  · conv_rhs => rw [← k]
    rw [hF, conjTranspose_mul, show (a.map ofReal)ᴴ = (a.map ofReal)ᵀ from Matrix.ext fun i j => by simp]
    simp only [Matrix.mul_assoc]
end automorphic_transfer_framework.C
