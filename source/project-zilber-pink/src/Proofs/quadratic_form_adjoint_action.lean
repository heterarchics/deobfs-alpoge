import Proofs.cardinality_eigenvalue_bounds
import Proofs.archimedean_height_extension
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.nat_le_mul_class
open Matrix NumberField basis_good_condition
open L (parabolic_automorphism_structure left_mult_conjugation ad_antisymmetric_simultaneous_diagonalization_lie ad_smul_linear_bilinear_symplectic_bounds ad_subtractive_simultaneous_diagonalization_lie ad_additive_adjoint_structure_constants ad_finset_sum ad_zero_simultaneous_diagonalization_lie dot_product_symmetry ad_transpose_anti_commute)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula evaluation_norm_bound)
open W (integrality_conditions_main)

section
variable {n m : ℕ} {L : structure_alt_jac n} {L₁ : structure_alt_jac m} {T : Submodule ℂ (vec_2 n ℂ)} (R : weight_space_structure L T) {e ε π : sq_matrix n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : is_isomorphism_data L L₁ J J' ε) {Y : vec_2 m ℂ} {u : vec_2 n ℂ}
def evaluated_family_in_kernel (L : structure_alt_jac n) (π : sq_matrix n ℂ) (u : vec_2 n ℂ) : ℂ := u ⬝ᵥ transpose_relation L ℂ *ᵥ π *ᵥ u
theorem quadratic_form_ring_equiv_compat (σ : ℂ ≃+* ℂ) : σ (evaluated_family_in_kernel L π u) = evaluated_family_in_kernel L (π.map σ) (σ ∘ u) := by simp [evaluated_family_in_kernel, dotProduct, mulVec, transpose_relation, map_sum]
theorem conditional_select (k : Fin R.m) (a b : vec_2 n ℂ) : (R.π (R.star_pair_index k) *ᵥ a) ⬝ᵥ transpose_relation L ℂ *ᵥ b = a ⬝ᵥ transpose_relation L ℂ *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← transpose_projection_relation, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem valuation_quadratic_form_bound (auxiliary_result_B : uniform_bounded_prime_existence) (v : Val ℂ) {b r : ℝ} (index_three : 0 ≤ b) (height_zero_real : 0 ≤ r) (h : lifting_condition_integrality_embedding_bounded v b π) (q : OpSubgroupStructure v r u) :
    v.ν (evaluated_family_in_kernel L π u) ≤ r * (1 * (b * r)) := sum_bounded_by Finset.univ (by positivity) fun i _ => (map_mul v.ν _ _).trans_le (mul_le_mul (q i)
  (lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring (A := transpose_relation L ℂ) (fun _ _ => (auxiliary_result_B 2).2.1 v _ (isIntegral_intCast _)) (h.fin_enum_to_poly_ring q index_three height_zero_real) one_pos.le (by positivity) i) (v.ν.nonneg _) height_zero_real)
theorem commute_adjoin_element (d : (transpose_relation L ℂ).det ≠ 0) {x : vec_2 n ℂ} (t : x - e *ᵥ x ∈ T) (k : Fin R.m) (h : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (R.z j) * e = 0)
    (o : evaluated_family_in_kernel L (R.π k) u ≠ 0) : ad L ℂ x * R.π k = R.π k * ad L ℂ x := by
  have a : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (e *ᵥ x) * R.π j = 0 := fun j w => eigenvector_separation fun y => by
    obtain ⟨c, q⟩ := pi_k_spanning R j y
    rw [← mulVec_mulVec, ← q, mulVec_smul, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, h j w, zero_mulVec, neg_zero, smul_zero, zero_mulVec]
  have b : R.π k * ad L ℂ (e *ᵥ x) = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← transpose_projection_relation, mul_assoc, ← neg_neg (transpose_relation L ℂ * _), ← ad_transpose_anti_commute, mul_neg, ← mul_assoc, ← transpose_mul,
      a _ fun w => o (by rw [evaluated_family_in_kernel, ← conditional_select, w, zero_dotProduct]), transpose_zero, zero_mul, neg_zero])
  rw [← sub_add_cancel x (e *ᵥ x), ad_additive_adjoint_structure_constants, add_mul, mul_add, b, pi_k_right_eigenvalue R k t, pi_k_left_eigenvalue R k t,
    a k fun w => o (by rw [evaluated_family_in_kernel, w, mulVec_zero, dotProduct_zero])]
include p
theorem quadratic_form_jacobian_identity : evaluated_family_in_kernel L π (J' *ᵥ Y) = Y ⬝ᵥ transpose_relation L₁ ℂ *ᵥ J *ᵥ π *ᵥ J' *ᵥ Y := by rw [dot_product_symmetry, over_matrix_identity p, dot_product_symmetry, evaluated_family_in_kernel]
theorem left_cancel_J_mul_Jprime {ι : Matrix (Fin m) (Fin n) ℂ} (h : J * J' * ι = J) : J' * ι = ε := by
  rw [← p.c, ← p.a, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J, h]
theorem invariant_under_GL_action {x : vec_2 m ℂ} {t : GL (Fin m) ℂ} (h : parabolic_automorphism_structure L₁ t.1) (c : ∀ M, M * ad L₁ ℂ x = ad L₁ ℂ x * M → M * t.1 = t.1 * M)
    (q : ad L ℂ (J' *ᵥ x) * π = π * ad L ℂ (J' *ᵥ x)) : evaluated_family_in_kernel L π (J' *ᵥ t.1 *ᵥ Y) = evaluated_family_in_kernel L π (J' *ᵥ Y) := by
  have := congrArg (· *ᵥ Y) (c (J * π * J') (eigenvector_separation fun y => by
    simp only [← mulVec_mulVec]; rw [j_invariant_like p, real_part_of_2i_mu p, mulVec_mulVec _ π, ← q, ← mulVec_mulVec]))
  simp only [← mulVec_mulVec] at this
  rw [quadratic_form_jacobian_identity p, quadratic_form_jacobian_identity p, this, ← vecMul_transpose t.1 Y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.transpose_relation t.mul_inv]
theorem nil' (h : IsNilpotent (ad L₁ ℂ Y)) {w : vec_2 n ℂ} {c : ℂ} (w_is_grade_zero : w ≠ 0) (q : ad L ℂ (J' *ᵥ Y) *ᵥ w = c • w) : c = 0 := by
  by_cases z : J *ᵥ w = 0
  · rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← J_prime_left_inverse_adjoint p, z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, neg_zero, eq_comm, smul_eq_zero] at q
    exact q.resolve_right w_is_grade_zero
  · exact multiplicative_map_preserves_nilpotent h z (by rw [real_part_of_2i_mu p, q, mulVec_smul])
theorem centralizer_zero (z : good_homomorphism_data R e) (h : IsNilpotent (ad L₁ ℂ Y))
    (q : ∀ j, ad L ℂ (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * ad L₁ ℂ Y * J) *ᵥ a = 0) :
    (∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0) ∧ ad L ℂ (J' *ᵥ Y) * e = 0 := by
  have a : ∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0 := fun j w => by_contra fun o => by
    have t : R.c j ∈ T := (R.co j).1
    have := q j o _ t
    simp only [← mulVec_mulVec] at this
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, mulVec_neg, J_prime_left_inverse_adjoint p, prime_in_base_ring R t, iterate_R_ge_two, neg_eq_zero, smul_eq_zero] at this
    exact this.elim two_ne_zero w
  have t := (R.dec (J' *ᵥ Y)).1
  have b : ad L ℂ (J' *ᵥ Y - ∑ k, R.π k *ᵥ J' *ᵥ Y) * e = ad L ℂ (J' *ᵥ Y) * e := by
    rw [ad_subtractive_simultaneous_diagonalization_lie, ad_finset_sum, sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    obtain ⟨c, w⟩ := pi_k_spanning R k (J' *ᵥ Y)
    by_cases o : R.π k *ᵥ J' *ᵥ Y = 0
    · rw [o, ad_zero_simultaneous_diagonalization_lie, zero_mul]
    · rw [← w, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, a k o, smul_zero]
  refine ⟨a, b ▸ eigenvector_separation fun y => (mulVec_mulVec _ _ _).symm.trans ((ad_mul_vec_swap_right R z (LinearMap.ker (mulVecLin _)) (R.span_covers_top _ t).1
    (fun k w => (((R.span_covers_top _ t).2 k).1).trans ?_) y).trans (zero_mulVec y).symm)⟩
  have := congrArg (· *ᵥ R.z k) b
  simp only [← mulVec_mulVec, w] at this
  rw [nil' p h (R.existence_of_commuting_projection k).1 (this.symm.trans ((R.span_covers_top _ t).2 k).1), zero_smul]
theorem valuation_power_decay {x r : vec_2 m ℝ} (hx : x ∈ special_mu_set L₁) (t : J' *ᵥ unit_conjugate x ∈ T) (a : J.map matrix_conjugate = J) (a' : J'.map matrix_conjugate = J') (k : Fin R.m)
    (c : (R.π k).map matrix_conjugate = R.π (R.star_pair_index k)) : ‖evaluated_family_in_kernel L (R.π k) (J' *ᵥ unit_conjugate r)‖ ≤ r ⬝ᵥ (-(transpose_relation L₁ ℝ * left_mult_conjugation L₁ x)) *ᵥ r ∧
      (evaluated_family_in_kernel L (R.π k) (J' *ᵥ unit_conjugate r) = 0 → R.π k *ᵥ J' *ᵥ unit_conjugate r = 0) := by
  have s : star (unit_conjugate r) = unit_conjugate r := funext fun i => Complex.conj_ofReal _
  have i : R.π k *ᵥ J' *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ unit_conjugate r = R.π k *ᵥ J' *ᵥ unit_conjugate r := by
    rw [mulVec_mulVec _ J' J, p.a, mulVec_mulVec, mulVec_mulVec, projection_idempotent_on_subspace R k p.e, ← mulVec_mulVec, mulVec_mulVec _ ε, p.c]
  have M : (-(transpose_relation L₁ ℝ * left_mult_conjugation L₁ x)).map Complex.ofReal = -(transpose_relation L₁ ℂ * left_mult_conjugation L₁ (unit_conjugate x)) := by
    change Complex.ofRealHom.mapMatrix _ = _
    rw [left_mult_conjugation, left_mult_conjugation, two_smul, two_smul, map_neg, map_mul, map_add, map_add, map_one, map_pow, almost_complex_lattice_automorphic.L.complex_set_is_real_embedding, almost_complex_lattice_automorphic.L.ad_complex_lifts_real]; rfl
  rw [quadratic_form_jacobian_identity p]
  have b := real_part_of_2i_mu p (unit_conjugate x) (R.π k *ᵥ J' *ᵥ unit_conjugate r)
  have o : star (unit_conjugate r - J *ᵥ R.π k *ᵥ J' *ᵥ unit_conjugate r) ⬝ᵥ transpose_relation L₁ ℂ *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ unit_conjugate r = 0 := by
    rw [star_sub, show star (J *ᵥ _) = _ from map_mulVec_commute_spectral_height_and_semilinear_maps matrix_conjugate _ _, map_mulVec_commute_spectral_height_and_semilinear_maps, map_mulVec_commute_spectral_height_and_semilinear_maps, show matrix_conjugate ∘ unit_conjugate r = _ from s, s, a, a', c, sub_dotProduct,
      over_matrix_identity p, conditional_select, i, ← quadratic_form_jacobian_identity p, evaluated_family_in_kernel, sub_self]
  rw [mulVec_mulVec _ (ad L ℂ _), pi_k_right_eigenvalue R k t, smul_mulVec, mulVec_smul] at b
  obtain ⟨w, hw⟩ : ∃ w, w = J *ᵥ R.π k *ᵥ J' *ᵥ unit_conjugate r := ⟨_, rfl⟩
  rw [← hw] at b o i ⊢
  obtain ⟨μ, q, u⟩ : ∃ μ : ℂ, transpose_relation L₁ ℂ *ᵥ w = μ • (-(transpose_relation L₁ ℂ * left_mult_conjugation L₁ (unit_conjugate x))) *ᵥ w ∧ ‖μ‖ = 1 := by
    obtain rfl | w_is_grade_zero := eq_or_ne w 0
    · exact ⟨1, by simp, norm_one⟩
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, left_mult_conjugation L₁ (unit_conjugate x) *ᵥ w = μ • w := ⟨1 + 2 * R.α k (J' *ᵥ unit_conjugate x) * R.α k (J' *ᵥ unit_conjugate x), by
      rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, b, smul_smul, smul_smul, add_smul,
        one_smul]⟩
    have h : μ * μ = 1 := smul_left_injective ℂ w_is_grade_zero (show _ • w = _ • w by
      rw [mul_smul, ← q, ← mulVec_smul, ← q, mulVec_mulVec, almost_complex_lattice_automorphic.L.left_mult_involution (almost_complex_lattice_automorphic.L.ad_left_cubed_is_neg_self hx), one_mulVec, one_smul])
    exact ⟨-μ, by rw [neg_mulVec, neg_smul_neg, ← mulVec_mulVec, q, mulVec_smul, smul_smul, h, one_smul], by
      rw [norm_neg]; exact (mul_self_eq_one_iff.1 h).elim (· ▸ norm_one) (· ▸ (norm_neg _).trans norm_one)⟩
  have := is_K (r := r ⬝ᵥ (-(transpose_relation L₁ ℝ * left_mult_conjugation L₁ x)) *ᵥ r) (almost_complex_lattice_automorphic.L.one_over_E_positive hx.2) (q.trans (congrArg (μ • · *ᵥ w) M.symm)) u o (by
    rw [s, ← almost_complex_lattice_automorphic.L.mat_vec_mul_commutes_real_embedding]; simp only [dotProduct, unit_conjugate, Complex.ofReal_sum, Complex.ofReal_mul]; rfl)
  rw [s] at this
  exact ⟨this.1, fun z => by rw [← i, this.2 z, mulVec_zero, mulVec_zero]⟩
end
theorem ultrametric_alg_closed_embedding {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q) {w : vec_2 D₁.n ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ *ᵥ w = 0) : w = 0 := by
  rw [← one_mulVec w, ← b.rat.2.2.2.2.2, sum_mulVec]
  exact Finset.sum_eq_zero fun σ _ => by rw [bounded_mat_mul, ← mulVec_mulVec, h, mulVec_zero]

variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s} (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁)
theorem extract_witness_from_existential_bounded_field_degree_framework (auxiliary_result_B : uniform_bounded_prime_existence) (v : Val ℂ) {r : ℝ} (height_zero_real : 0 ≤ r) {U : vec_2 κ.D₁.n ℂ} (h : OpSubgroupStructure v r U) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    v.ν (evaluated_family_in_kernel D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ U)) ≤ (v.ν q₁)⁻¹ ^ 3 * r ^ 2 :=
  have index_three := inv_nonneg.2 (v.ν.nonneg q₁)
  (valuation_quadratic_form_bound auxiliary_result_B v index_three (mul_nonneg index_three height_zero_real) (valuation_bound_of_mapped_matrix (.refl ℂ) auxiliary_result_B v (s.scaling_factor_existence.2.1.pr j).2.1 κ.num.1 κ.b.quarter_min.2.1)
    ((valuation_bound_of_mapped_matrix σ auxiliary_result_B v κ.b.rat.2.2.2.1 dvd_rfl κ.b.quarter_min.2.1).fin_enum_to_poly_ring h index_three height_zero_real)).trans_eq (by ring)
theorem valuation_bound_padic (auxiliary_result_B : uniform_bounded_prime_existence) {l : e7_structure} (m : l ∈ τ.𝓛) {y : vec_2 κ.D₁.n ℚ_[l]} {r : ℝ} (height_zero_real : 0 ≤ r)
    (h : (∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ ((τ.v l).κ ∘ y) ≠ 0 → ad D.L ℂ (s.R'.z j) * i.e = 0) ∧
      ad D.L ℂ (κ.b.J' *ᵥ ((τ.v l).κ ∘ y)) * i.e = 0)
    (sp : ad κ.D₁.L ℚ_[l] y * (κ.d l m).e = 0 → OpSubgroupStructure (p_adic_val l) r ((κ.d l m).t₀⁻¹.1 *ᵥ y)) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    (τ.v l).ν (evaluated_family_in_kernel D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ ((τ.v l).κ ∘ y))) ≤ ((τ.v l).ν q₁)⁻¹ ^ 3 * r ^ 2 := by
  have span_of_algebra_map_image := (κ.on l m).2.2.2.2.2.2
  generalize κ.d l m = d at *
  generalize τ.v l = v at *
  have p := relation_preserved_under_b κ.b s.determinant_nat_abs.1.fa.2.2.1
  have component_x : ∀ σ ρ, is_vanishing_on_set i.F σ ρ → κ.b.J'.map σ = κ.b.J'.map ρ := fun σ ρ a => Matrix.ext fun x y => a _ (κ.b.rat.2.1 x y)
  have U := extract_witness_from_existential_bounded_field_degree_framework κ auxiliary_result_B v.toVal height_zero_real (U := v.κ ∘ (d.t₀⁻¹.1 *ᵥ y)) fun k => (v.nm _).trans_le (sp (eigenvector_separation fun w => pure_shimura_bounds_composite_structure.comp_injective_on_functions v.κ (by
    rw [zero_mulVec, pure_shimura_bounds_composite_structure.f_comp_zero]
    refine ultrametric_alg_closed_embedding κ.b fun σ => ?_
    by_cases col_dot_symm : ∃ ρ, v.direct_sum_decomposition ρ ∧ is_vanishing_on_set i.F σ ρ
    · obtain ⟨ρ, col_dot_symm, a⟩ := col_dot_symm
      rw [component_x σ ρ a, ← show ρ ∘ v.κ ∘ _ = v.κ ∘ _ from funext fun k => col_dot_symm _, ← map_mulVec_commute_spectral_height_and_semilinear_maps, map_mulVec_commute_spectral_height_and_semilinear_maps v.κ, bounded_mat_mul, map_ad_map, mulVec_mulVec,
        ← Matrix.mul_assoc, p.right_intertwining, Matrix.mul_assoc, span_of_algebra_map_image.on.2.1, ← Matrix.mul_assoc, h.2, Matrix.zero_mul, zero_mulVec, pure_shimura_bounds_composite_structure.f_comp_zero]
    · rw [← d.cut.2.2.1, ← mul_assoc, ← d.cut.1, mul_assoc, ← mulVec_mulVec, map_mulVec_commute_spectral_height_and_semilinear_maps, mulVec_mulVec, (span_of_algebra_map_image.off σ col_dot_symm).1,
        zero_mulVec])) k)
  obtain ⟨t, identity_germ, t1, t2⟩ := pure_shimura_bounds_composite_structure.tor ((pure_shimura_bounds_composite_structure.bounded_invariant_under_composition v.κ).2 d.ty.1.level_c_preservation.2.1) (u := (l.1 : ℂ) ^ (τ.a l : ℤ))
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero))
  have := pure_shimura_bounds_composite_structure.weight_space_determination_of_homomorphism d.ty.1.level_c_preservation.2.1 (fun y => t.1 *ᵥ (v.κ ∘ y) = v.κ ∘ (d.t₀.1 *ᵥ y)) (by rw [mulVec_zero, pure_shimura_bounds_composite_structure.f_comp_zero, mulVec_zero])
    (fun x y a b => by rw [mulVec_add, pure_shimura_bounds_composite_structure.f_comp_add, pure_shimura_bounds_composite_structure.f_comp_add, mulVec_add, a, b]) (fun k _ y a => by
      rw [t1 k _ ((pure_shimura_bounds_composite_structure.weight_space_equiv_under_reindex v.κ).2 a), d.tt.2.2 k y a, pure_shimura_bounds_composite_structure.f_comp_smul, map_zpow₀, map_natCast, _root_.zpow_mul]) (d.t₀⁻¹.1 *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  by_cases col_dot_symm : ∃ ρ, v.direct_sum_decomposition ρ ∧ is_vanishing_on_set i.F σ ρ
  · obtain ⟨ρ, col_dot_symm, a⟩ := col_dot_symm
    obtain ⟨k, hk⟩ := (s.scaling_factor_existence.2.1.pr j).2.2.2.2.2 ρ.symm
    rw [component_x σ ρ a, ← show ρ ∘ v.κ ∘ y = v.κ ∘ y from funext fun k => col_dot_symm _, ← map_mulVec_commute_spectral_height_and_semilinear_maps,
      show s.R'.π j = (s.R'.π k).map ρ from Matrix.ext fun x y => by simp [← hk], ← quadratic_form_ring_equiv_compat, v.iso ρ col_dot_symm]
    by_cases o : evaluated_family_in_kernel D.L (s.R'.π k) (κ.b.J' *ᵥ (v.κ ∘ y)) = 0
    · rw [o, map_zero]; positivity
    rw [← this, invariant_under_GL_action p (pure_shimura_bounds_composite_structure.group_G_membership.1 identity_germ).1 t2 (commute_adjoin_element s.R' (L.M_nonsingular D.mem) ?_ k h.1 o)]
    · exact U (.refl ℂ) k
    rw [span_of_algebra_map_image.on.2.2.2]
    obtain w | w := τ.top_level_sigma_equals_base.mem.2.2.2.2 <;> rw [w]
    exacts [Submodule.span_mono (Set.image_mono s.determinant_nat_abs.2.1) s.determinant_nat_abs.1.mu.2.2.2.2.1, (sub_self τ.x).symm ▸ zero_mem _]
  · rw [← this, invariant_under_GL_action (p.map σ) (pure_shimura_bounds_composite_structure.group_G_membership.1 identity_germ).1 t2 (by
      rw [← d.cut.2.2.2.1, map_mulVec_commute_spectral_height_and_semilinear_maps, mulVec_mulVec, (span_of_algebra_map_image.off σ col_dot_symm).1, zero_mulVec, ad_zero_simultaneous_diagonalization_lie, zero_mul, mul_zero])]
    exact U σ j

theorem scaled_matrix (M_of : step_2_commutator_property) (instance_algebraic_integer_cardinality_3 : product_formula_bound) (auxiliary_result_B : uniform_bounded_prime_existence) (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : linear_recurrence_and_polynomial_bounds := by
  intro c c₁
  refine (M_of c₁).imp fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e coordinate_cell pa submatrix_2
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := finite_dimensional_join s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := relation_preserved_under_b κ.b s.determinant_nat_abs.1.fa.2.2.1
  have q0 := κ.b.quarter_min.2.1
  have coefficient_inl : map_ofReal_formula (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (unit_conjugate (int_to_rat_coe y')) := map_ad_map (Rat.castHom ℂ) y'
  have param_b_n_k_product : IsNilpotent (ad κ.D₁.L ℂ (unit_conjugate (int_to_rat_coe y'))) := coefficient_inl ▸ coordinate_cell.map (Rat.castHom ℂ).mapMatrix
  have ce := centralizer_zero s.R' p (int_weight_to_lie s mod_p_ring_hom) param_b_n_k_product (coefficient_inl ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y')) = κ.b.J'.map σ *ᵥ unit_conjugate (int_to_rat_coe y') := fun σ =>
    (map_mulVec_commute_spectral_height_and_semilinear_maps σ _ (unit_conjugate (int_to_rat_coe y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => valuation_power_decay s.R' (p.map σ) (r := int_to_rat_coe y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.quarter_min.2.2.1.2.2.2.1 _ s.scaling_factor_existence.2.1.pt.1.1)) (by
      rw [approximation_data_weight_decomposition_proximity.x', integrality_conditions_main, L.mat_vec_mul_commutes_real_embedding, show Matrix.map _ Complex.ofReal = (matrix_int_cast ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [matrix_int_cast],
        mulVec_mulVec, ← bounded_mat_mul, left_cancel_J_mul_Jprime p κ.b.pair_element.2.2.2.1]
      exact projection_preserves_T s.R' (p.map σ).e (L.lie_algebra_galois_descent.2 fun φ =>
        L.toR_mem_span_toR.1 s.scaling_factor_existence.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (replace_form s κ.b.rat.1 σ) (replace_form s κ.b.rat.2.1 σ) k (s.scaling_factor_existence.2.1.pr k).2.2.2.2.1
  have le_add_dup : ∀ (l : e7_structure) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (evaluated_family_in_kernel D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ unit_conjugate (int_to_rat_coe y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [pure_shimura_bounds_composite_structure.valuation_inverse_formula_approximation_and_galois_equivariance _ h]; exact one_le_pow₀ (height_one_inv_le_two l)
    have alg_independent_y : OpSubgroupStructure (p_adic_val l) 1 (Rat.castHom ℚ_[l] ∘ cast_vec_int_to_rat y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have eval_mv_poly_map : Rat.castHom ℚ_[l] ∘ y' = (shifted_finsupp_construction l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ cast_vec_int_to_rat y) := e ▸ map_mulVec_commute_spectral_height_and_semilinear_maps _ _ _
    rw [show unit_conjugate (int_to_rat_coe y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, bound_upper_root_height_bounds_3, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine valuation_bound_padic κ auxiliary_result_B m (by positivity) ce (fun z => mem_filter_decreasing (sp l m k ((κ.on l m).2.2.1 ▸ bound_upper_root_height_bounds_3) _ z ?_) ?_) σ j
      · rw [eval_mv_poly_map, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring kK.1.2.1.1 alg_independent_y one_pos.le one_pos.le
      · rw [pow_mul', ← pure_shimura_bounds_composite_structure.valuation_inverse_formula_approximation_and_galois_equivariance (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine extract_witness_from_existential_bounded_field_degree_framework κ auxiliary_result_B _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [eval_mv_poly_map]
      refine (lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring ((tr.2.2 l).1 m).1 alg_independent_y (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← valuation_of_natural_at_least_one_over_n (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have block_determinant_construction : ∀ k, (κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      action_preserves_membership (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * evaluated_family_in_kernel D.L (s.R'.π j) (κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (block_determinant_construction k)
        (action_preserves_membership (A := transpose_relation D.L ℂ) (fun _ _ => intCast_mem _ _) (action_preserves_membership (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.scaling_factor_existence.2.1.pr j).2.2.1 a b)) block_determinant_construction) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * evaluated_family_in_kernel D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ unit_conjugate (int_to_rat_coe y')) := fun φ => by
      obtain ⟨σ, h⟩ := lie_adjugation_intertwining.contraction_like_map.ring_hom_extension_exists (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.scaling_factor_existence.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [quadratic_form_ring_equiv_compat, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ evaluation_norm_bound κ.D₁ κ.x' (int_to_rat_coe y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := instance_algebraic_integer_cardinality_3 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * evaluation_norm_bound κ.D₁ κ.x' (int_to_rat_coe y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (le_add_dup ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) submatrix_2 Module.finrank_pos.ne').not_ge this)
  have t := lift_zero_mem s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ unit_conjugate (int_to_rat_coe y') = 0 := L.ad_trivial_kernel D.mem (matrix_eq_of_agree_on_basis s.R' (fun b w => by rw [zero_mulVec, (s.R'.span_covers_top _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.span_covers_top _ t).2 k).1, nil' p param_b_n_k_product (s.R'.existence_of_commuting_projection k).1 ((s.R'.span_covers_top _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (ultrametric_alg_closed_embedding κ.b fun σ => by rw [← sY, u, pure_shimura_bounds_composite_structure.f_comp_zero]) k))
  have : cast_vec_int_to_rat y = 0 := by rw [← one_mulVec (cast_vec_int_to_rat y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end almost_complex_lattice_automorphic.weight_decomposition_proximity.nat_le_mul_class
