import Proofs.integral_norm_idempotent_projection
import Proofs.siegelberg_symplectic_relations

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (height_growth_structure irreducibility_and_nonzero symplectic_structure over_morphism_component_properties integrality_conditions_main)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open Z.ultraproduct_germs_and_hyperfilter (congruence_element_maps_to_group)

variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : vec_2 D.n ℝ} {q : ℚ} {l : sq_matrix D.n ℚ} {γ : gl_int D.n} {γ' : gl_int H.n}
theorem height_inv_inv_le {a b : ℕ} {φ : Matrix (Fin a) (Fin b) ℚ} (r : φ.rank = b) : ∃ ψ : Matrix (Fin b) (Fin a) ℚ, ψ * φ = 1 := by
  obtain ⟨s, e⟩ := φ.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := φ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = b from r] at this
    omega))
  exact ⟨LinearMap.toMatrix' s, mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e v)⟩
theorem mod_p_ring_hom (D : data_bundle_almost_complex_lattice_automorphic) : map_to_real_x (transpose_relation D.L ℚ) = transpose_relation D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem zeta_first_n_coords {n : ℕ} (γ : gl_int n) : map_to_real_x (map_int_to_rat γ) = gl_int_to_matrix_R ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem eq_map_of_real (γ : gl_int D.n) : integer_cast_bound_at_level D γ = (gl_int_to_matrix_R ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem gamma_membership_preserved {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} (g : γ ∈ D.tag_of M) : γ ∈ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 hy).tag_of M :=
  let p := ((field_property_instance D M).1 γ).1 g
  Subgroup.subset_closure ⟨⟨p.1.1, (on_X_is_X hy).symm ▸ p.1.2⟩, p.2⟩
theorem homomorphism_existence (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ∀ x, ad D.L ℝ z *ᵥ int_to_rat_coe (φ *ᵥ x) = 0)
    (m : ∀ y ∈ H.X, map_to_real_x φ *ᵥ y + z ∈ D.X) (k : φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ) : intertwining_data_cone_pullback_descent H D (map_to_real_x φ) z q where
  hom x := by
    induction (mem_real_span_top : x ∈ _) using Submodule.span_induction with
    | mem x b =>
      obtain ⟨x, -, rfl⟩ := b
      rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, ← a, rat_det_mul]
    | zero => simp [ad_zero_simultaneous_diagonalization_lie]
    | add x z _ _ a b => rw [mulVec_add, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, intertwine_add a b]
    | smul c x _ a => rw [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, intertwine_smul c a]
  cast_vec_int_to_rat := Matrix.ext fun i j => by simpa [int_to_rat_coe, map_to_real_x, mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (c (Pi.single j 1)) i
  mem := m
  inj := let ⟨ψ, e⟩ := height_inv_inv_le r
    Function.LeftInverse.injective (g := (map_to_real_x ψ).mulVec) fun v => by rw [mulVec_mulVec, ← rat_det_mul, e, coe_matrix_one, one_mulVec]
  transpose_relation := by
    rw [← mod_p_ring_hom, ← mod_p_ring_hom, show (map_to_real_x φ)ᵀ = map_to_real_x φᵀ from rfl, ← rat_det_mul, ← rat_det_mul, k]
    exact Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem homomorphism_from_structured_data (s : algebra_homomorphism_data D l H φ z) (k : φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ) : intertwining_data_cone_pullback_descent H D (map_to_real_x φ) z q :=
  homomorphism_existence s.hom.2.1 (fun x => (s.hom.2.2 x).1) (fun x => (s.hom.2.2 x).2) (fun y m => (s.g_S_bound.subset ⟨y, m, rfl⟩).1) k
theorem scaling_factor_positive_cone_pullback_descent (s : algebra_homomorphism_data D l H φ z) (k : φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ) : 0 < q := by
  obtain ⟨q', p, k'⟩ := s.transpose_relation
  have : NeZero H.n := ⟨(transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s.hom.1).ne'⟩
  rwa [smul_left_injective ℚ (fun e => M_nonsingular (R := ℚ) H.mem (by rw [e, det_zero])) (k.symm.trans k')]
theorem teichmuller_downward (property_downward : joint_property_prop) (s : irreducibility_and_nonzero H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (m : γ ∈ D.tag_of 3)
    (e : map_int_to_rat γ * φ = φ * map_int_to_rat γ') (p : ∀ y ∈ H.X, multiplicative_action_instance γ' y ∈ H.X) : gl_int_to_matrix_R ℝ γ' ∈ height_growth_structure H := by
  obtain ⟨ψ, i⟩ := height_inv_inv_le r
  have c : ∀ A B : sq_matrix H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  obtain ⟨B, hB⟩ := scaled_cardinality m
  refine zeta_first_n_coords γ' ▸ property_downward H (map_int_to_rat γ') 1 s ⟨transfer_data_structure_weight_decomposition_proximity.lift_mul_invariance.2 (.of_mul_eq_one _ (gl_int_to_matrix_R_inv γ').1), rfl, fun x => c _ _ ?_, fun y k => (congrArg (· *ᵥ y)
    (zeta_first_n_coords γ')).symm ▸ p y k⟩ (by decide) ?_
  · rw [← intertwine_mul e (a x).symm, ← intertwine_mul (a _).symm e, ← intertwine_mat_vec e]
    exact congrArg (· * φ) (ad_int_equivariance (((field_property_instance D 3).1 γ).1 m).1 _)
  · refine ⟨B.charpoly, B.charpoly_monic, c _ _ ?_⟩
    have k : ∀ P : Polynomial ℤ, Polynomial.aeval (B.map (Int.castRingHom ℚ)) P * φ =
        φ * Polynomial.aeval ((((1 : ℕ) : ℚ) / 3) • (map_int_to_rat γ' - 1)) P := fun P => by
      induction P using Polynomial.induction_on with
      | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, intertwine_one, Matrix.mul_smul]
      | add _ _ u v => rw [map_add, map_add, intertwine_add u v]
      | monomial _ _ u =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X]
        refine intertwine_mul u ((congrArg (· * φ) (Matrix.ext fun i j => ?_)).trans (intertwine_smul _ (intertwine_sub e intertwine_one)))
        simp [map_int_to_rat, hB, one_apply, -zsmul_eq_mul]
    refine (k _).symm.trans ?_
    rw [show B.map _ = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom B from rfl, Polynomial.aeval_algHom_apply, aeval_self_charpoly]
    simp
theorem ring_aut_fixes_primitive_root (s : algebra_homomorphism_data D l H φ z) (m : γ ∈ D.tag_of 3) (e : map_int_to_rat γ * φ = φ * map_int_to_rat γ') (f : map_int_to_rat γ * l = l * map_int_to_rat γ) {y : vec_2 H.n ℝ} (hy : y ∈ H.X) :
    (gl_int_to_matrix_R ℝ γ * map_to_real_x φ = map_to_real_x φ * gl_int_to_matrix_R ℝ γ' ∧ gl_int_to_matrix_R ℝ γ *ᵥ z = z) ∧ multiplicative_action_instance γ' y ∈ H.X := by
  obtain ⟨q, -, k⟩ := s.transpose_relation
  have h := homomorphism_from_structured_data s k
  have a := (((field_property_instance D 3).1 γ).1 m).1
  have e' : gl_int_to_matrix_R ℝ γ * map_to_real_x φ = map_to_real_x φ * gl_int_to_matrix_R ℝ γ' := by rw [← zeta_first_n_coords, ← zeta_first_n_coords, ← rat_det_mul, e, rat_det_mul]
  have f' : map_to_real_x l * gl_int_to_matrix_R ℝ γ = gl_int_to_matrix_R ℝ γ * map_to_real_x l := by rw [← zeta_first_n_coords, ← rat_det_mul, ← f, rat_det_mul]
  obtain ⟨x, hx, t⟩ := s.g_S_bound.superset (show gl_int_to_matrix_R ℝ γ *ᵥ (map_to_real_x φ *ᵥ y + z) ∈ symplectic_structure D (over_morphism_component_properties l) from ⟨(congruence_element_maps_to_group a).2 _ (h.mem y hy),
    (intertwine_mat_vec f' _).trans (congrArg _ (s.g_S_bound.subset ⟨y, hy, rfl⟩).2)⟩)
  replace t : map_to_real_x φ *ᵥ (x - gl_int_to_matrix_R ℝ γ' *ᵥ y) = gl_int_to_matrix_R ℝ γ *ᵥ z - z := by
    rw [mulVec_sub, ← intertwine_mat_vec e', sub_eq_sub_iff_add_eq_add, ← mulVec_add, add_comm z]; exact t
  have u : x - gl_int_to_matrix_R ℝ γ' *ᵥ y = 0 := ad_trivial_kernel H.mem (max_bound_bounded_arithmetic_instances_3_2 fun v => h.inj (by
    rw [← intertwine_mat_vec (h.hom _), t, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_mulVec v (ad _ _ z), h.cast_vec_int_to_rat, ← one_mulVec v, ← (gl_int_to_matrix_R_inv γ').1, ← mulVec_mulVec,
      ← intertwine_mat_vec e', intertwine_mat_vec (ad_int_equivariance a z).symm, mulVec_mulVec _ (ad _ _ z), h.cast_vec_int_to_rat]
    simp))
  rw [u, mulVec_zero] at t
  exact ⟨⟨e', sub_eq_zero.1 t.symm⟩, (sub_eq_zero.1 u ▸ hx :)⟩
theorem up (k : domain_regular_axiom) (s : algebra_homomorphism_data D l H φ z) (i : D.matroid_isomorphism D l) (height_of_nat_inv_le_two : l * l = 1) {f : vec_2 H.n ℝ → ℂ} (a : H.smooth_decay_condition f) :
    ∃ F, D.smooth_decay_condition F ∧ ∀ y ∈ H.X, f y = F (integrality_conditions_main φ y + z) := by
  obtain ⟨q, -, t⟩ := s.transpose_relation
  have h := homomorphism_from_structured_data s t
  obtain ⟨ψ, e⟩ := height_inv_inv_le s.hom.2.1
  obtain ⟨F, p, r⟩ := a
  have y0_in_domain_X := s.g_S_bound.subset ⟨_, zero_mem_V, rfl⟩
  have I : Is D.L D.L (map_to_real_x l) (map_to_real_x l) := ⟨by rw [← rat_det_mul, height_of_nat_inv_le_two, coe_matrix_one], hom_equivariance_of_ad i.2.2⟩
  have c : ∀ x, D.co (map_to_real_x φ *ᵥ H.y₀ + z) (map_to_real_x l *ᵥ x) = (map_to_real_x l).map ofReal *ᵥ D.co (map_to_real_x φ *ᵥ H.y₀ + z) x := fun x =>
    (congrArg (D.co · _) y0_in_domain_X.2).symm.trans (I.co _ x)
  have b : ∀ y ∈ H.X, (map_to_real_x ψ).map ofReal *ᵥ D.co (map_to_real_x φ *ᵥ H.y₀ + z) (map_to_real_x φ *ᵥ y + z) = H.co H.y₀ y := fun y m => by
    rw [h.co zero_mem_V m, mulVec_mulVec, ← mapMatrix_mul, ← rat_det_mul, e, coe_matrix_one]; simp
  let T := ((map_to_real_x ψ).map ofReal).mulVecLin ∘ₗ ((2 : ℂ)⁻¹ • (LinearMap.id + ((map_to_real_x l).map ofReal).mulVecLin))
  refine ⟨_, ((k D _ y0_in_domain_X.1).1 _).2 ⟨F ∘ T, p.comp (LinearMap.toContinuousLinearMap T).differentiableOn ?_, fun _ _ => rfl⟩,
    fun y m => (r y m).trans (congrArg F ((b y m).symm.trans (congrArg _ ?_)))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, o⟩ := R.cocycle_image_convex y0_in_domain_X.1 ⟨x, hx, rfl⟩ ⟨_, i.2.2.2 x hx, c x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    replace o : D.co (map_to_real_x φ *ᵥ H.y₀ + z) w = (2 : ℂ)⁻¹ • (D.co (map_to_real_x φ *ᵥ H.y₀ + z) x + (map_to_real_x l).map ofReal *ᵥ D.co (map_to_real_x φ *ᵥ H.y₀ + z) x) :=
      o.trans (funext fun i => by simp [mul_add]; rfl)
    obtain ⟨y, m, rfl⟩ := s.g_S_bound.superset ⟨hw, R.cocycle_fiber_injective y0_in_domain_X.1 (i.2.2.2 w hw) hw ((c w).trans ((by
      rw [o, mulVec_smul, mulVec_add, mulVec_mulVec, I.e_map_i_idempotent, one_mulVec, add_comm] : _ = D.co (map_to_real_x φ *ᵥ H.y₀ + z) w)))⟩
    exact ⟨y, m, (b y m).symm.trans (congrArg _ o)⟩
  · have := c (map_to_real_x φ *ᵥ y + z)
    rw [show map_to_real_x l *ᵥ (map_to_real_x φ *ᵥ y + z) = map_to_real_x φ *ᵥ y + z from (s.g_S_bound.subset ⟨y, m, rfl⟩).2] at this
    change _ = (2 : ℂ)⁻¹ • (D.co (map_to_real_x φ *ᵥ H.y₀ + z) (map_to_real_x φ *ᵥ y + z) + _ *ᵥ D.co (map_to_real_x φ *ᵥ H.y₀ + z) (map_to_real_x φ *ᵥ y + z))
    rw [← this]; module
theorem holds_cone_pullback_descent (cn : image_density_property) (k : domain_regular_axiom) (property_downward : joint_property_prop) : padic_prop_statement := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z bounded_of_succ _ i height_of_nat_inv_le_two s t => ?_⟩
  have h := homomorphism_from_structured_data s t
  have q0 := Rat.num_pos.2 (scaling_factor_positive_cone_pullback_descent s t)
  have ad_orthogonality : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := existence_of_unit_function h cn k
  refine ⟨fun f => ⟨up k s i height_of_nat_inv_le_two, fun ⟨F, a, b⟩ => (h.jet_implies k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition H) u1 _, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X (pow_mem (S := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition H) double_submodule_via_product _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (inner_product_of_Z_up H y), ← h.bool_flag_fin4.inner_product_of_Z_up cn rfl ad_orthogonality m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (triple_product_of_t_minus_one_is_zero y m).2.1]
    rfl
  have a := congruence_element_maps_to_group (((field_property_instance D 3).1 γ).1 g).1
  have b := ring_aut_fixes_primitive_root s g e f m
  have c := (triple_product_of_t_minus_one_is_zero y m).2.2 _ (multiplicative_action_instance γ' y) (Z.ultraproduct_germs_and_hyperfilter.map_ofReal_preserves a.1) (lift_vector_action b.1 y ▸ Z.ultraproduct_germs_and_hyperfilter.map_ofReal_preserves_action a (h.mem y m))
  have d := weighted_trace (D := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)) h.bool_flag_fin4 cn rfl ad_orthogonality (gamma_membership_preserved _ g)
    (teichmuller_downward property_downward s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (ring_aut_fixes_primitive_root s g e f m).2) b.1 bounded_of_succ m
  rw [eq_map_of_real, eq_map_of_real, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
