import Proofs.projector_eigenvalue_determinant
import Proofs.integral_denominator_clearing
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (height_growth_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up proj_second_component image_density_property integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (prod_X_sub_C E zero_mem_V)
open N (is_good_transform is_fixed_point_condition)
open Z.ultraproduct_germs_and_hyperfilter (map_ofReal_preserves map_ofReal_preserves_action positive_component_mul exists_inverse_pair_acting_on_y0 congruence_element_maps_to_group map_ofReal_inverse)
open scoped ComplexOrder

theorem small {β : ℂ} (i : IsIntegral ℤ β) (h : ∀ σ : ℂ ≃+* ℂ, ‖σ β‖ < 1) : β = 0 := by
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have r : ∀ b, b ∈ ((minpoly ℤ β).map (algebraMap ℤ ℂ)).roots ↔ Polynomial.aeval b (minpoly ℤ β) = 0 := fun b => by
    rw [Polynomial.mem_roots m.ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem ((r β).2 (minpoly.aeval ℤ β))
  have k := congrArg norm ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic m)
  have l : ‖t.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ 1) t (fun a b p q => (norm_mul a b).trans_le (mul_le_one₀ p (norm_nonneg _) q))
    norm_one.le fun b hb => by
      obtain ⟨s, rfl⟩ := almost_complex_lattice_automorphic.H.countability_and_automorphisms.conjugate_root_automorphism_integral_closure_denominator_clearing i ((r b).1 (e ▸ Multiset.mem_cons_of_mem hb))
      simpa using (h s.symm).le
  rw [e, Multiset.prod_cons, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Polynomial.coeff_map, eq_intCast,
    norm_intCast] at k
  have z : (minpoly ℤ β).coeff 0 = 0 := Int.abs_lt_one_iff.1 (by
    exact_mod_cast k.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (h (.refl ℂ))))
  obtain ⟨s, e⟩ := almost_complex_lattice_automorphic.H.countability_and_automorphisms.conjugate_root_automorphism_integral_closure_denominator_clearing i (b := 0) (by rw [← Polynomial.coeff_zero_eq_aeval_zero', z, map_zero])
  rw [← e, map_zero]
theorem idempotent_conjugate_inverse {n : ℕ} {P A A' : sq_matrix n ℂ} (p : P * P = P) (a : P * A * P = A * P) (d : (prod_X_sub_C P A).det = 1) (e : A' * A = 1) :
    P * A' * P = A' * P := by
  have k : A' * P = P * (prod_X_sub_C P A)⁻¹ := by
    have := congrArg (A' * P * ·) (mul_nonsing_inv (prod_X_sub_C P A) (d ▸ isUnit_one))
    simp only [← mul_assoc, mul_one] at this
    rw [← this, mul_assoc A', prod_X_sub_C, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, p, a, mul_one, sub_self, add_zero, ← mul_assoc, e, one_mul]
  rw [mul_assoc, k, ← mul_assoc, p]
theorem proj {n : ℕ} (V : Submodule ℂ (vec_2 n ℂ)) : ∃ P : sq_matrix n ℂ, (∀ v, P *ᵥ v = v ↔ v ∈ V) ∧
    ∀ T : sq_matrix n ℂ, (∀ v ∈ V, T *ᵥ v ∈ V) → P * T * P = T * P := by
  obtain ⟨r, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have a : ∀ v, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v ∈ V := fun v => by rw [LinearMap.toMatrix'_mulVec]; exact (r v).2
  have b : ∀ v ∈ V, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v = v := fun v m => by
    rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)
  exact ⟨_, fun v => ⟨fun k => k ▸ a v, b v⟩, fun T t => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b _ (t _ (a v))])⟩

variable {H D : data_bundle_almost_complex_lattice_automorphic} {z : vec_2 D.n ℝ} {q : ℝ} {x y : vec_2 H.n ℝ} {a b : ℕ} {c : sq_matrix D.n ℝ} {g' : sq_matrix H.n ℝ} {γ : gl_int D.n}
theorem group_action_implies_isogeny_relation (r : uniformly_expressible_family D c) : intertwining_data_cone_pullback_descent D D c 0 1 := ⟨fun x => (r.1.2 x).symm, by rw [ad_zero_simultaneous_diagonalization_lie, zero_mul], fun y m => by simpa using r.2 y m,
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det c).2 r.1.1), by rw [one_smul, (is_conj_transpose_inverse r).transpose_relation]⟩
theorem lift_mul_invariance (r : uniformly_expressible_family D c) (f : c *ᵥ D.y₀ = D.y₀) {μ : ℂ} {v : vec_2 D.n ℂ} (v0 : v ≠ 0) (e : c.map ofReal *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have p := (one_over_E_positive (show (D.real_quadratic_operator D.y₀).PosDef from D.mem.2)).dotProduct_mulVec_pos v0
  have k : cᵀ * D.real_quadratic_operator D.y₀ * c = D.real_quadratic_operator D.y₀ := by
    have := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action r.1 D.y₀
    rw [f] at this
    rw [this, ← mul_assoc, ← transpose_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ r.1.1, nonsing_inv_mul _ r.1.1, transpose_one,
      one_mul, ← this]
  have t : star (μ • v) ⬝ᵥ (D.real_quadratic_operator D.y₀).map ofReal *ᵥ μ • v = star v ⬝ᵥ (D.real_quadratic_operator D.y₀).map ofReal *ᵥ v := by
    rw [← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show (c.map ofReal)ᴴ = cᵀ.map ofReal from
      Matrix.ext fun _ _ => conj_ofReal _, ← mapMatrix_mul, ← mapMatrix_mul, k]
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul, mul_eq_right₀ p.ne'] at t
  have := congrArg norm t
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg μ]
theorem scaled_cardinality (m : γ ∈ D.tag_of 3) : ∃ B : sq_matrix D.n ℤ, γ.1 = 1 + (3 : ℤ) • B := by
  choose B e using (((field_property_instance D 3).1 γ).1 m).2
  exact ⟨of B, eq_add_of_sub_eq' (Matrix.ext fun i j => (e i j).trans (by simp))⟩
theorem existence_of_unit_function {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : intertwining_data_cone_pullback_descent H D φ z q) (cn : image_density_property) (k : domain_regular_axiom) : ∃ u ∈ H.tempered_analytic_functions, (fun y => (u y)⁻¹) ∈ H.tempered_analytic_functions ∧
    ∀ x ∈ H.X, u x ≠ 0 ∧ ‖u x‖ ^ 2 * inner_product_of_Z_up (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)) (φ *ᵥ x + z) = inner_product_of_Z_up D (φ *ᵥ x + z) ∧ ∀ g y, is_good_transform D g →
      is_fixed_point_condition D g (φ *ᵥ x + z) (φ *ᵥ y + z) → u y * D.twisted_determinant g (φ *ᵥ x + z) = (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)).twisted_determinant g (φ *ᵥ x + z) * u x := by
  obtain ⟨G, G', r, r', e, f⟩ := exists_inverse_pair_acting_on_y0 (h.mem _ zero_mem_V)
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ (φ *ᵥ H.y₀ + z) := by rw [← f, i.symm.b_matrix_equality_from_gamma]
  have j : ∀ M x, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)).twisted_determinant M x = D.twisted_determinant (i.matrix_conjugate M) (G' *ᵥ x) := fun M x =>
    (i.twisted_determinant (m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 (h.mem _ zero_mem_V)) (m' := D.mem) f' M x).symm
  have j' : ∀ x, proj_second_component D (G' *ᵥ x) = i.matrix_conjugate (proj_second_component (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)) x) := i.proj_second_component (m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 (h.mem _ zero_mem_V)) (m' := D.mem) f'
  have o : ∀ x ∈ D.X, ∀ M, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)).twisted_determinant M x * real_part_of_2i_mu D G' x = D.twisted_determinant (G'.map ofReal * M) x := fun x m M => by
    rw [j, ← bilinear_form_group_action_transform r' m, i.conjugation_map_apply, mul_assoc, map_ofReal_inverse e, mul_one]
  have one_le_I_one : ∀ x ∈ D.X, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)).twisted_determinant (G.map ofReal) x * real_part_of_2i_mu D G' x = 1 := fun x m => by
    rw [o x m, i.e_map_i_idempotent, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn m]
  refine ⟨fun y => real_part_of_2i_mu D G' (φ *ᵥ y + z), h.tempered_analytic_functions k (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn (G'.map ofReal)), matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X
    (h.bool_flag_fin4.tempered_analytic_functions k (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined (D := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)) cn (G.map ofReal)))
    fun y m => inv_eq_of_mul_eq_one_left (one_le_I_one _ (h.mem y m)), fun x m => ⟨right_ne_zero_of_mul_eq_one (one_le_I_one _ (h.mem x m)), ?_,
      fun g y p t => ?_⟩⟩
  · rw [← jacobian_norm_measure_invariance r' (h.mem x m), matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, j, j']
  · rw [o _ (h.mem x m), ((cn D).1 _ p _ (h.mem x m) _ t).2.1]
    rfl
theorem weighted_trace {φ : Matrix (Fin D.n) (Fin H.n) ℚ} (h : intertwining_data_cone_pullback_descent H D (map_to_real_x φ) z q) (cn : image_density_property) (bs : D.y₀ = map_to_real_x φ *ᵥ H.y₀ + z) (ad_orthogonality : b * q = a)
    (m : γ ∈ D.tag_of 3) (m' : g' ∈ height_growth_structure H) (i : gl_int_to_matrix_R ℝ γ * map_to_real_x φ = map_to_real_x φ * g' ∧ gl_int_to_matrix_R ℝ γ *ᵥ z = z) {n : ℕ} (l : D.n ≤ n) (hy : y ∈ H.X) :
    real_part_of_2i_mu D (gl_int_to_matrix_R ℝ γ) (map_to_real_x φ *ᵥ y + z) ^ (b * n.factorial) = real_part_of_2i_mu H g' y ^ (a * n.factorial) := by
  classical
  obtain ⟨g, L⟩ := h.lift cn bs ad_orthogonality m'
  obtain ⟨B, hB⟩ := scaled_cardinality m
  have u := L.submonoid_element_is_nonsingular.1.1.1
  have r := positive_component_mul (congruence_element_maps_to_group (((field_property_instance D 3).1 γ).1 m).1) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation L.submonoid_element_is_nonsingular.1)
  have c1 : gl_int_to_matrix_R ℝ γ * g⁻¹ * map_to_real_x φ = map_to_real_x φ * (1 : sq_matrix H.n ℝ) ∧ (gl_int_to_matrix_R ℝ γ * g⁻¹) *ᵥ z = z := ⟨mul_nonsing_inv g' L.submonoid_element_is_nonsingular.2.1.1 ▸
    intertwine_mul i.1 (intertwine_inverse L.semiconj_submodule.1 u L.submonoid_element_is_nonsingular.2.1.1), by rw [← L.semiconj_submodule.2, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ u, i.2, L.semiconj_submodule.2]⟩
  have c0 := nonsing_inv_mul_cancel_right g (gl_int_to_matrix_R ℝ γ) u
  have linear_bound_coefficient := mapMatrix_mul (gl_int_to_matrix_R ℝ γ) g⁻¹
  generalize gl_int_to_matrix_R ℝ γ * g⁻¹ = c at r c1 c0 linear_bound_coefficient
  have c2 : c *ᵥ D.y₀ = D.y₀ := by rw [bs, lift_vector_action c1, one_mulVec]
  have abs_le_one_cases : ∀ Z, c.map ofReal *ᵥ (map_to_real_x φ).map ofReal *ᵥ Z = (map_to_real_x φ).map ofReal *ᵥ Z := fun Z => by
    rw [mulVec_mulVec, ← mapMatrix_mul, c1.1, Matrix.mul_one]
  have main_result_step_three := (congrArg (Matrix.map · ofReal) c0).symm.trans (mapMatrix_mul c g)
  generalize hG : (gl_int_to_matrix_R ℝ γ).map ofReal = G at main_result_step_three linear_bound_coefficient
  have eta2_over_eta3_cubed : G = 1 + (3 : ℂ) • B.map (Int.castRingHom ℂ) := hG ▸ Matrix.ext fun i j => by simp [gl_int_to_matrix_R, hB, one_apply, apply_ite, -zsmul_eq_mul]
  have d1 : ∀ P, ad_invariant_submodule_filtration_weight_decomposition D ((map_to_real_x φ).map ofReal) P → P * G * P = G * P → ‖(prod_X_sub_C P G).det‖ = 1 := fun P p s => by
    have t := idempotent_conjugate_inverse p.1 (L.st P p).1 (L.st P p).2 (map_ofReal_inverse (nonsing_inv_mul g u))
    rw [main_result_step_three, det_block_diagonal_map p.1 (L.st P p).1, (L.st P p).2, mul_one, ← mem_sphere_zero_iff_norm]
    exact exists_good_element_independent_family_triangular_decomposition (Submonoid.unitSphere ℂ) p.1 (by rw [linear_bound_coefficient, mul_assoc, mul_assoc, ← t]; simp only [← mul_assoc, s])
      fun μ v v0 e => mem_sphere_zero_iff_norm.2 (lift_mul_invariance r c2 v0 e)
  have d2 : ∀ P, ad_invariant_submodule_filtration_weight_decomposition D ((map_to_real_x φ).map ofReal) P → P * G * P = G * P → (prod_X_sub_C P G).det = 1 := fun P p s => by
    obtain ⟨β, i, e⟩ := exists_good_element_independent_family_triangular_decomposition
      { carrier := {μ | ∃ β, IsIntegral ℤ β ∧ μ = 1 + 3 * β}
        one_mem' := ⟨0, isIntegral_zero, by ring⟩
        mul_mem' := fun ⟨β, i, e⟩ ⟨β', i', e'⟩ => ⟨_, (i.add i').add ((i.mul i').nsmul 3), by rw [e, e']; ring⟩ } p.1 s
      fun μ v v0 e => ⟨(μ - 1) / 3, ⟨_, B.charpoly_monic, by
        have := factorization_exponent_stability_result.2 ⟨v, v0, show B.map (Int.castRingHom ℂ) *ᵥ v = ((μ - 1) / 3) • v by
          rw [eta2_over_eta3_cubed, add_mulVec, one_mulVec, smul_mulVec] at e
          linear_combination (norm := module) (3⁻¹ : ℂ) • e⟩
        rw [charpoly_map] at this
        exact (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots this)⟩, by ring⟩
    rw [e, small i fun σ => ?_, mul_zero, add_zero]
    have s1 : σ.mapMatrix G = G := hG ▸ Matrix.ext fun i j => by simp [gl_int_to_matrix_R]
    have := d1 (σ.mapMatrix P) ⟨by rw [← map_mul, p.1], fun Z => by
      have t : σ.mapMatrix (ad D.L ℂ ((map_to_real_x φ).map ofReal *ᵥ (σ.symm ∘ Z))) = ad D.L ℂ ((map_to_real_x φ).map ofReal *ᵥ Z) :=
        Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, mulVec, dotProduct, map_to_real_x]
      rw [← t, ← map_mul, ← map_mul, p.2, map_mul]⟩ (by rw [← s1, ← map_mul, ← map_mul, s, map_mul])
    rw [← s1, prod_X_sub_C, ← map_one σ.mapMatrix, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← RingEquiv.map_det, ← prod_X_sub_C, e, map_add, map_one,
      map_mul, map_ofNat] at this
    have t := norm_sub_le (1 + 3 * σ β) 1
    rw [this, add_sub_cancel_left, norm_mul, norm_one, Complex.norm_ofNat] at t
    linarith
  have d3 : (prod_X_sub_C (D.filter_add_step D.y₀) (c.map ofReal)).det ^ n.factorial = 1 :=
    exists_good_element_independent_family_triangular_decomposition (MonoidHom.mker (powMonoidHom n.factorial)) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter zero_mem_V) (by
      have := (group_action_implies_isogeny_relation r).filter_add_step D.y₀
      rw [add_zero, c2] at this
      rw [this, mul_assoc, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter zero_mem_V]) fun μ v v0 e => by
      obtain ⟨P, p1, p2⟩ := proj (LinearMap.eqLocus (c.map ofReal).mulVecLin (μ • LinearMap.id))
      replace p2 : ∀ T, T * c.map ofReal = c.map ofReal * T → P * T * P = T * P := fun T t => p2 T fun w (k : _ = μ • w) =>
        show c.map ofReal *ᵥ T *ᵥ w = μ • T *ᵥ w by rw [← intertwine_mat_vec t, ← mulVec_smul, ← k]; rfl
      have p : ad_invariant_submodule_filtration_weight_decomposition D ((map_to_real_x φ).map ofReal) P := ⟨by simpa using p2 1, fun Z => p2 _ (by rw [← ((group_action_implies_isogeny_relation r).intertwining_ad_complex _).1, abs_le_one_cases])⟩
      have s := p2 _ rfl
      have t := d2 P p (by rw [main_result_step_three, mul_assoc, mul_assoc, ← (L.st P p).1]; simp only [← mul_assoc, s])
      rw [main_result_step_three, det_block_diagonal_map p.1 (L.st P p).1, (L.st P p).2, mul_one, det_eq_prod_roots_charpoly, Multiset.prod_eq_pow_single μ
        fun ν d k => (eigenvalue_decomposition_of_idempotent p.1 s k).resolve_right fun ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ => d (smul_left_injective ℂ w_is_grade_zero (w_of_WEx_identity.symm.trans ((p1 w).1 w_of_EE_identity)))] at t
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (Multiset.count_pos.2 (factorization_exponent_stability_result.2 ⟨v, v0, show prod_X_sub_C P (c.map ofReal) *ᵥ v = μ • v by
        rw [prod_X_sub_C, s, add_mulVec, sub_mulVec, ← mulVec_mulVec, (p1 v).2 e, one_mulVec, sub_self, add_zero, e]⟩))
        ((Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans (by simpa using l)))
      exact show μ ^ _ = 1 by rw [hk, pow_mul, t, one_pow]
  have one_le_y_x := L.submonoid_element_is_nonsingular.2.2 y hy
  rw [real_part_of_2i_mu, hG, main_result_step_three, bilinear_form_group_action_transform L.submonoid_element_is_nonsingular.1 (h.mem y hy), mul_pow, pow_mul (real_part_of_2i_mu _ _ _), L.j y hy, ← pow_mul, lift_vector_action L.semiconj_submodule, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.shift_identity_analytic_inverse_branch,
    matrix_entrywise_analytic_complex_structure_analytic_matrices.P.projector_transform_congruence (N := c.map ofReal) (by
      have := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound arc_relation_property_instance eventual_algebraicity_holds (h.mem _ one_le_y_x)).2.2
      rw [E, congrArg D.co bs, h.co zero_mem_V one_le_y_x] at this ⊢
      rw [← (group_action_implies_isogeny_relation r).e2, abs_le_one_cases, ← mul_assoc, this]), pow_mul', d3, one_pow, one_mul]
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
