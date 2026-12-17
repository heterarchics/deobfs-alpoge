import Proofs.skew_form_symplectic_map
import Proofs.automorphic_transfer_hypotheses_3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.S
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set Filter Topology
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over anti_commutes_with_J symm_implies cast_to_complex inverse_sq_list)
open theta_series_lie_algebra (submodule_of_sub make_tuple seminorm_axioms orbit_decomposition_axioms complex_conjugation_axioms real_cast_bound_at_level delta_i abs_ev at_5 extended_siegel_domain)
variable {n m g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {y y₀ v v₀ : vec_2 n ℝ} {s s₀ μ : vec_2 n ℂ}

theorem real_valuation_zero (h : is_admissible_sub D y) : iterated_power_tower_bounded_height_finiteness D ℝ y = 0 := by_contra fun c => by
  have a : ∀ s ∈ G D ℝ 2, s = 0 := fun s q =>
    (smul_eq_zero.1 ((ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) y q).symm.trans (h.2.2.2 s q))).resolve_left (mul_ne_zero two_ne_zero c)
  have b : ∀ v ∈ G D ℝ 1, v = 0 := fun v q => by_contra fun z => by
    simpa [a _ (ad_preserves_grading q (ad_preserves_grading (j := 0) h.1 q)), -mulVec_mulVec] using (h.2.2.1.choose_spec v q).2 z
  have e : W D ℝ = 0 := eigenvector_separation fun u => by rw [← c_vertex_element (D := D) u, a _ (double_poly_map u), b _ (identity_map_ofReal u), add_zero, add_zero, group_G_membership.1 (zero_ring_subsingleton u)]; simp
  exact c (by rw [unfolding_x, ad_trace_bilinear_form y, ← W, e]; simp)
theorem complex_lift_vanishes (h : is_admissible_sub D y) : iterated_power_tower_bounded_height_finiteness D ℂ (unit_conjugate y) = 0 := (projection_commutes_with_map_special_eigenspace_transform ofRealHom y).symm.trans (by rw [real_valuation_zero h, map_zero])
theorem scaled_evaluation_set {k : ℕ} (h : v ∈ G D ℝ k) : unit_conjugate v ∈ G D ℂ k := G_map_ring_hom ofRealHom h
theorem predicate_local_constancy (h : hermitian_complex_structure D y v) : ∀ᶠ χ in 𝓝 v, hermitian_complex_structure D y χ := by
  have := ((isCompact_sphere (0 : vec_2 n ℝ) 1).inter_right (G D ℝ 1).closed_of_finiteDimensional).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun χ u => 0 < χ ⬝ᵥ ad D.L ℝ u *ᵥ ad D.L ℝ y *ᵥ u) fun u q => continuous_const.continuousAt.eventually_lt
      (continuous_fst.dotProduct (((ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).matrix_mulVec
        (continuous_const.matrix_mulVec continuous_snd))).continuousAt (h u q.2 (by rintro rfl; simpa using q.1))
  refine this.mono fun χ a u q z => ?_
  have p := norm_pos_iff.2 z
  have := a (‖u‖⁻¹ • u) ⟨by simp [norm_smul, p.ne'], (G D ℝ 1).smul_mem _ q⟩
  rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
def good_element_structure_valuation_integral_closure_convergence (D : theta_structure_torus_fourier_theta_series n) (χ : Fin r → vec_2 n ℚ) : Prop := (r = 0 ∧ D.w = 0) ∨ (r ≠ 0 ∧ iterated_power_tower_bounded_height_finiteness D ℚ D.w = 1 ∧
  ∃ N : ℕ, ∀ i, ∃ j j', ∀ x : vec_2 n ℚ, x i = N * (2 * (2 * χ j ⬝ᵥ x) - 2 * (2 * χ j' ⬝ᵥ x)))
theorem Z_F_family (h : is_admissible_sub D y) : ∃ (r : ℕ) (χ : Fin r → vec_2 n ℚ), (∀ j, hermitian_complex_structure D y (bounded_of_le ℝ (χ j))) ∧ good_element_structure_valuation_integral_closure_convergence D χ := by
  obtain w | w := perturbation_weight h
  · exact ⟨0, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩⟩
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (predicate_local_constancy (D := D) (y := y) fun u q => (h.2.2.1.choose_spec u q).2)
  obtain ⟨N, q⟩ := (eventually_all.2 fun i : Fin n => (show Tendsto (fun N : ℕ => bounded_of_le ℝ χ + (1 / ((N : ℝ) + 1)) • Pi.single i 4⁻¹)
    atTop (𝓝 (bounded_of_le ℝ χ)) by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Pi.single i 4⁻¹ : vec_2 n ℝ)).const_add (bounded_of_le ℝ χ)).eventually
      (predicate_local_constancy p)).exists
  refine ⟨n + 1, Fin.cons χ fun i => χ + (1 / ((N : ℚ) + 1)) • Pi.single i 4⁻¹, Fin.cases p fun i => ?_,
    .inr ⟨n.succ_ne_zero, w, N + 1, fun i => ⟨i.succ, 0, fun x => ?_⟩⟩⟩
  · convert q i using 1
    funext j
    by_cases e : j = i <;> simp [bounded_of_le, e]
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    push_cast; field_simp; ring

def iterated_twist (D : theta_structure_torus_fourier_theta_series n) (y v : vec_2 n ℝ) (s : vec_2 n ℂ) : vec_2 n ℂ :=
  ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ fun i => -I * y i - D.w i / 2
theorem transform_action_identities (h : is_admissible_sub D y) (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) :
    poly_p D ℂ *ᵥ iterated_twist D y v s = -I • unit_conjugate y - (2 : ℂ)⁻¹ • bounded_of_le ℂ D.w ∧
    poly_q D ℂ *ᵥ iterated_twist D y v s = I • ad D.L ℂ (unit_conjugate y) *ᵥ unit_conjugate v + (2 : ℂ)⁻¹ • unit_conjugate v ∧
    lie_adjoint_and_bilinear_forms D ℂ *ᵥ iterated_twist D y v s = (I / 2) • ad D.L ℂ (unit_conjugate v) *ᵥ ad D.L ℂ (unit_conjugate y) *ᵥ unit_conjugate v + s := by
  have a := scaled_evaluation_set (k := 0) h.1
  have b := scaled_evaluation_set boolean_component_weight
  have c : _ ∈ G D ℂ 1 := ad_preserves_grading (j := 0) (k := 1) a b
  have d : _ ∈ G D ℂ 2 := ad_preserves_grading (j := 1) (k := 1) b c
  have := is_lift_unique (sub_mem (Submodule.smul_mem _ (-I) a) (Submodule.smul_mem _ (2 : ℂ)⁻¹ w_is_grade_zero)) (add_mem (Submodule.smul_mem _ I c)
    (Submodule.smul_mem _ (2 : ℂ)⁻¹ b)) (add_mem (Submodule.smul_mem _ (I / 2) d) hs)
  refine (congrArg (fun z => poly_p D ℂ *ᵥ z = _ ∧ poly_q D ℂ *ᵥ z = _ ∧ lie_adjoint_and_bilinear_forms D ℂ *ᵥ z = _) ?_).mp this
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal = 1 + ad D.L ℂ (unit_conjugate v) + (2 : ℂ)⁻¹ • ad D.L ℂ (unit_conjugate v) ^ 2 := by
    change ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, map_matrix_half_commutes, map_pow, ad_complex_lifts_real]; rfl
  rw [iterated_twist, e, show (fun i => -I * y i - D.w i / 2) = -I • unit_conjugate y - (2 : ℂ)⁻¹ • bounded_of_le ℂ D.w from
    funext fun i => by simp [unit_conjugate, bounded_of_le, div_eq_inv_mul]]
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, ad_on_w_gives_negative_scalar b,
    ad_on_w_gives_negative_scalar hs, ad_antisymmetric_simultaneous_diagonalization_lie (unit_conjugate v) (unit_conjugate y), ad_antisymmetric_simultaneous_diagonalization_lie s (unit_conjugate y), ad_self_zero, ad_grade_two_times_grade_one_is_zero hs b, ad_grade_two_times_grade_one_is_zero hs c, ad_grade_two_times_grade_two_is_zero hs d,
    ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) _ hs, complex_lift_vanishes h, mulVec_zero]
  module
theorem height_bound_iff_monic_polynomial (h : is_admissible_sub D y₀) (boolean_component_weight : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ affine_set D (iterated_twist D y₀ v₀ s₀) ↔ ∃ y ∈ has_relatively_compact_range D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = iterated_twist D y v s := by
  have p : ∀ {y v s}, is_admissible_sub D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → (fun i => -((poly_p D ℂ *ᵥ iterated_twist D y v s) i).im) = y := fun a b c => by
    rw [(transform_action_identities a b c).1]; funext i; simp [unit_conjugate, bounded_of_le]
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    refine ⟨y, (isPreconnected_connectedComponentIn.image (fun μ i => -((poly_p D ℂ *ᵥ μ) i).im) (by fun_prop)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (F := special_mu_set D) ⟨_, _, _, h, boolean_component_weight, hs, rfl⟩, p h boolean_component_weight hs⟩ ?_ ⟨_, q, p a b c⟩, v, b, s, c, rfl⟩
    rintro _ ⟨_, q, rfl⟩
    obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    exact (congrArg (is_admissible_sub D) (p a b c)).mpr a
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    refine ((isPreconnected_connectedComponentIn.prod ((G D ℝ 1).convex.isPreconnected.prod
      ((G D ℂ 2).restrictScalars ℝ).convex.isPreconnected)).image (fun t => iterated_twist D t.1 t.2.1 t.2.2)
      (Continuous.continuousOn ?_)).subset_connectedComponentIn ⟨(y₀, v₀, s₀), ⟨mem_connectedComponentIn h, boolean_component_weight, hs⟩, rfl⟩ ?_
        ⟨(y, v, s), ⟨a, b, c⟩, rfl⟩
    · unfold iterated_twist ad; fun_prop
    · rintro _ ⟨t, q, rfl⟩
      exact ⟨_, _, _, has_relatively_compact_range.nondegenerate_implies_pure q.1, q.2.1, q.2.2, rfl⟩
theorem square_neg_one_in_torus {X : matrix_over g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ symm_implies g, cast_to_complex τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have g_inverse_lipschitz : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : matrix_quadratic_form_bounds.triplet_structure g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at g_inverse_lipschitz; exact congrFun (congrFun g_inverse_lipschitz k) l
  rw [cast_to_complex, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp
theorem torus_param_injective_on_commuting (l : inverse_sq_list) {τ τ' : matrix_quadratic_form_bounds.triplet_structure g} (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g) (c : cast_to_complex τ * cast_to_complex τ' = cast_to_complex τ' * cast_to_complex τ) : τ = τ' := by
  obtain ⟨a, -, b, -⟩ := (l g).1 τ h
  obtain ⟨a', -, b', -⟩ := (l g).1 τ' h'
  refine (l g).2.1 h h' (sub_eq_zero.1 ((b.add b').isUnit.mul_right_eq_zero.1 ?_))
  simp only [matrix_quadratic_form_bounds.neg_j_times_tau]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (c - a + a')
theorem map_r_matrix_injective {a b : Type} : Function.Injective (real_cast_bound_at_level : Matrix a b ℝ → _) := map_injective ofReal_injective
theorem complexify_preserves_matrix_mul {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : real_cast_bound_at_level (A * B) = real_cast_bound_at_level A * real_cast_bound_at_level B :=
  Matrix.map_mul (f := ofRealHom)
theorem inj_on (l : inverse_sq_list) (M : seminorm_axioms) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) : InjOn theta_series_lie_algebra.to_onnf_abbrev (extended_siegel_domain g r) := fun T h T' h' e => by
  rw [(valuation_integral_closure_convergence g r T h).2.2.1, (valuation_integral_closure_convergence g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : delta_i T = delta_i T' := (l g).2.1 h.2 h'.2 (map_r_matrix_injective e.2.1)
  have b : abs_ev T = abs_ev T' := Matrix.ext fun i j => by simpa [real_cast_bound_at_level] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, sub_left_inj] at c
  rw [← ((block_matrix_type g r).1 T h).1, ← ((block_matrix_type g r).1 T' h').1, a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) c]

namespace automorphic_data_structure_automorphic_equivariance_bounds
variable (k : automorphic_data_structure_automorphic_equivariance_bounds D g r)
theorem scaled_y_in_torus_image (h : is_admissible_sub D y) (p : ∀ j, hermitian_complex_structure D y (bounded_of_le ℝ (k.χ j))) : ∃ τ ∈ symm_implies g, cast_to_complex τ = (2 : ℝ) • k.a ℝ y := by
  have e : ∀ j, ∀ u ∈ G D ℝ 1, k.a ℝ y *ᵥ map_int_poly_to_rat ℝ (k.E j) *ᵥ u = map_int_poly_to_rat ℝ (k.E j) *ᵥ ad D.L ℝ y *ᵥ u := fun j u q => by
    rw [k.a_E_j_commute _ q, real_valuation_zero h, (e_operators_on_grade_zero h.1).1, zero_smul, sub_zero]
  refine square_neg_one_in_torus (k.ext1 fun j u q => ?_) (PosDef.of_dotProduct_mulVec_pos ?_ fun u z => ?_)
  · have := congrArg (map_int_poly_to_rat ℝ (k.E j) *ᵥ ·) (h.2.2.1.choose_spec u q).1
    simp only [← mulVec_mulVec, smul_mulVec, mulVec_smul, pow_two, e j _ q, e j _ (ad_preserves_grading (j := 0) h.1 q), neg_mulVec, one_mulVec,
      mulVec_neg] at this ⊢
    linear_combination (norm := module) this
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    have := k.a_is_weight_vector (perturbation_weight h) y
    simp only [anti_commutes_with_J, two_smul, transpose_neg, transpose_mul, transpose_add, J_transpose] at this ⊢
    linear_combination (norm := noncomm_ring) this + this
  · obtain ⟨j, c⟩ : ∃ j, map_int_poly_to_rat ℝ (k.F j) *ᵥ u ≠ 0 := by_contra fun c => z (by
      rw [← k.matrix_image u]; exact Finset.sum_eq_zero fun j _ => by rw [not_not.1 fun q => c ⟨j, q⟩, mulVec_zero])
    rw [star_trivial, ← k.matrix_image u, sum_dotProduct]
    simp only [neg_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, e _ _ (k.F_j_maps_into_G u), dotProduct_neg, dotProduct_smul,
      dotProduct_sum, k.cross_inner_product_E, smul_ite, smul_zero, neg_ite, neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_neg, neg_neg, (e_operators_on_grade_one (k.F_j_maps_into_G u)).2.1,
      (e_operators_on_grade_one (ad_preserves_grading (j := 0) h.1 (k.F_j_maps_into_G u))).2.1]
    refine Finset.sum_pos' (fun i _ => mul_nonneg two_pos.le ?_) ⟨j, Finset.mem_univ j, mul_pos two_pos (p j _ (k.F_j_maps_into_G u) c)⟩
    by_cases c : map_int_poly_to_rat ℝ (k.F i) *ᵥ u = 0
    exacts [by simp [c, -mulVec_mulVec], (p i _ (k.F_j_maps_into_G u) c).le]
variable {R : Type} [Field R] [CharZero R] (S : good_element_structure_valuation_integral_closure_convergence D k.χ) (M : seminorm_axioms)
theorem rho_decomposition (x : vec_2 n R) : k.ρ R M x = submodule_of_sub (-iterated_power_tower_bounded_height_finiteness D R (poly_p D R *ᵥ x)) (k.a R (poly_p D R *ᵥ x)) (k.v R (poly_q D R *ᵥ x)) (k.s R (lie_adjoint_and_bilinear_forms D R *ᵥ x)) := by
  rw [invariance_under, coefficient_zero_on_inr, v_invariant_under_proj, bound_qa_le_j_negation_vector_bounds_3]; rfl
theorem rho_inverse_characterization {c : R} {a v S x} : submodule_of_sub c a v S = k.ρ R M x ↔ (r = 0 ∨ c = -iterated_power_tower_bounded_height_finiteness D R x) ∧ a = k.a R x ∧ v = k.v R x ∧ S = k.s R x :=
  ((M g r).1 R _ _ 0 _ _ _ _ _ _).2.1
theorem rho_eq_iff_all_invariants_eq {x y : vec_2 n R} : k.ρ R M y = k.ρ R M x ↔ (r = 0 ∨ -iterated_power_tower_bounded_height_finiteness D R y = -iterated_power_tower_bounded_height_finiteness D R x) ∧ k.a R y = k.a R x ∧ k.v R y = k.v R x ∧
    k.s R y = k.s R x := k.rho_inverse_characterization M
theorem rho_eq_s_on_G2 {x : vec_2 n R} (h : x ∈ G D R 2) : k.ρ R M x = submodule_of_sub 0 0 0 (k.s R x) := by simp [k.rho_decomposition, e_operators_on_grade_two h, iterated_power_tower_bounded_height_finiteness]
include S
theorem r_zero_or_distance_one : r = 0 ∨ iterated_power_tower_bounded_height_finiteness D R (bounded_of_le R D.w) = 1 :=
  S.imp And.left fun q => (projection_commutes_with_map_special_eigenspace_transform (Rat.castHom R) _).symm.trans (by rw [q.2.1, map_one])
theorem alpha_mul_w_zero : k.a R (bounded_of_le R D.w) = 0 := k.ext1 fun j u q => by
  rw [k.a_E_j_commute _ q, (k.r_zero_or_distance_one S).resolve_left j.pos.ne', (e_operators_on_grade_zero w_is_grade_zero).1, ← W, group_G_membership.1 q]; simp
theorem mem_open_map_mul (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (h : is_admissible_sub D y) (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) {τ : matrix_quadratic_form_bounds.triplet_structure g} (t : τ ∈ symm_implies g)
    (e : cast_to_complex τ = (2 : ℝ) • k.a ℝ y) : ∃ T ∈ extended_siegel_domain g r, delta_i T = τ ∧ abs_ev T = k.v ℝ v ∧ theta_series_lie_algebra.to_onnf_abbrev T = (2 * I) • k.ρ ℂ M (iterated_twist D y v s) := by
  obtain ⟨a, b, c, d, -⟩ := (block_matrix_type g r).2.1 τ t (k.v ℝ v) (k.s ℂ s) (isSymm_diagonal _)
  obtain ⟨f_i_nonzero, f1, f2⟩ := transform_action_identities h boolean_component_weight hs
  have y0_in_domain_X := scaled_evaluation_set (k := 0) h.1
  have v1 := scaled_evaluation_set boolean_component_weight
  have e1 : real_cast_bound_at_level (cast_to_complex τ) = (2 : ℂ) • k.a ℂ (unit_conjugate y) := by rw [e, two_smul, two_smul, ← map_add, ← map_add]; exact (k.a_commutes_with_map ofRealHom _).trans (congrArg _ (funext fun _ => ofReal_add _ _))
  have e2 : real_cast_bound_at_level (k.v ℝ v) = k.v ℂ (unit_conjugate v) := k.v_commutes_with_map ofRealHom v
  have g_inverse_lipschitz : k.v ℂ (ad D.L ℂ (unit_conjugate y) *ᵥ unit_conjugate v) = k.a ℂ (unit_conjugate y) * k.v ℂ (unit_conjugate v) := by
    rw [k.v_of_ad_bracket, ← k.v_invariant_under_proj (unit_conjugate y), (e_operators_on_grade_zero y0_in_domain_X).2.1, complex_lift_vanishes h]; simp
  refine ⟨_, a, b, c, ?_⟩
  rw [(valuation_integral_closure_convergence g r _ a).2.2.1, b, c, d, ← map_smul (k.ρ ℂ M), k.rho_decomposition, mulVec_smul, mulVec_smul, mulVec_smul, f_i_nonzero, f1, f2,
    ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1, complexify_preserves_matrix_mul, show real_cast_bound_at_level (make_tuple _ _) = make_tuple (real_cast_bound_at_level _) (real_cast_bound_at_level _) from symplectic_pairing_map_ring_hom ofRealHom _ _, complexify_preserves_matrix_mul, e1, e2]
  simp only [map_smul, map_sub, map_add, k.alpha_mul_w_zero S, g_inverse_lipschitz, k.s_of_ad_bracket (perturbation_weight h) (unit_conjugate v), ad_mul_vec_is_zero, vanishes_on_G_succ v1, make_tuple, Matrix.smul_mul, Matrix.mul_smul,
    transpose_smul]
  refine ⟨(k.r_zero_or_distance_one (R := ℂ) S).imp_right fun q => ?_, ?_, ?_, ?_⟩
  · rw [iterated_power_tower_bounded_height_finiteness, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← iterated_power_tower_bounded_height_finiteness, ← iterated_power_tower_bounded_height_finiteness, q, complex_lift_vanishes h]; simp only [smul_eq_mul]; ring
  all_goals match_scalars <;> ring_nf <;> simp
variable {L' : structure_alt_jac m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : weight_split_data D L' α β) (h : is_admissible_sub D y₀)
include A h
theorem inj (x : vec_2 n ℚ) (e : k.ρ ℚ M x = 0) (q : α *ᵥ x = 0) : x = 0 := by
  suffices t : x ∈ G D ℚ 0 ∧ ad D.L ℚ x = 0 by
    have z : ad D.L ℝ (bounded_of_le ℝ x) = 0 := (map_ad_map (Rat.castHom ℝ) x).symm.trans (by rw [t.2, Matrix.map_zero _ (map_zero _)])
    exact funext fun i => Rat.cast_eq_zero.1 (congrFun (A.cast_vec_int_to_rat (d := bounded_of_le ℝ x) h (G_map_ring_hom (Rat.castHom ℝ) t.1)
      (A.alpha_mul_x_zero_iff.2 (by rw [z, mul_zero])) (by simp [ad_trace_bilinear_form, z]) (by simp [ad_trace_bilinear_form, z])) i)
  obtain ⟨-, w⟩ | ⟨height_zero_real, -, N, p⟩ := S
  · exact ⟨zero_w_in_G_zero w x, eigenvector_separation fun u => ((A.alpha_x_zero_iff_orthogonal (zero_w_in_G_zero w x)).1 q u (zero_w_in_G_zero w u)).trans (zero_mulVec u).symm⟩
  obtain ⟨c, e0, e1, e2⟩ := (k.rho_eq_iff_all_invariants_eq M).1 (e.trans (map_zero (k.ρ ℚ M)).symm)
  rw [map_zero] at e0 e1 e2
  have c : iterated_power_tower_bounded_height_finiteness D ℚ x = 0 := by simpa [iterated_power_tower_bounded_height_finiteness] using c.resolve_left height_zero_real
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero height_zero_real)
  have u : ∀ z, map_int_poly_to_rat ℚ (k.E j) *ᵥ z = 0 → poly_q D ℚ *ᵥ z = 0 := fun z a => by
    simpa [a, -mulVec_mulVec] using (k.orthogonality_E_F (i := j) (j := j) z).symm
  have c0_prime_bound : lie_adjoint_and_bilinear_forms D ℚ *ᵥ x = 0 := funext fun i => by
    obtain ⟨j, j', p⟩ := p i
    have := fun j => (diagonal_apply_eq _ j).symm.trans (congrFun (congrFun e2 j) j)
    rw [p (lie_adjoint_and_bilinear_forms D ℚ *ᵥ x), ← vec_map_rat_cast_rat (k.χ j), ← vec_map_rat_cast_rat (k.χ j'), this, this]; simp
  have x0 : x ∈ G D ℚ 0 := by
    rw [← c_vertex_element (D := D) x, c0_prime_bound, u x (funext fun i => congrFun (congrFun e1 i) j), add_zero, add_zero]; exact zero_ring_subsingleton x
  refine ⟨x0, eigenvector_separation fun z => ?_⟩
  have := k.a_E_j_commute (j := j) x (identity_map_ofReal z)
  rw [e0, c, (e_operators_on_grade_zero x0).1, zero_smul, sub_zero, zero_mulVec] at this
  rw [← c_vertex_element (D := D) z, mulVec_add, mulVec_add, (A.alpha_x_zero_iff_orthogonal x0).1 q _ (zero_ring_subsingleton z), ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) _ (double_poly_map z), c, ← (e_operators_on_grade_one (ad_preserves_grading x0 (identity_map_ofReal z))).2.1,
    u _ this.symm]
  simp
theorem injectivity_from_rho_and_quadratic_form {x x' : vec_2 n R} (e : k.ρ R M x = k.ρ R M x') (q : map_int_poly_to_rat R α *ᵥ x = map_int_poly_to_rat R α *ᵥ x') : x = x' :=
  sub_eq_zero.1 (vec_eq_of_map_linear_eq_zero fun φ => k.inj S M A h _ (by
    rw [← sub_eq_zero, ← map_sub, ← k.rho_expand_via_basis] at e
    rw [← k.rho_expand_via_basis, ← Matrix.map_zero φ φ.map_zero, ← e]
    exact (Finset.sum_congr rfl fun i _ => (map_smul_rational_matrix_special_eigenspace_transform φ _ _).symm).trans (map_sum φ.mapMatrix _ _).symm)
    (by rw [← map_mulVec_rational_matrix, mulVec_sub, q, sub_self]; exact funext fun _ => φ.map_zero))
theorem rel (l : inverse_sq_list) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (p : ∀ j, hermitian_complex_structure D y₀ (bounded_of_le ℝ (k.χ j))) (boolean_component_weight : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ affine_set D (iterated_twist D y₀ v₀ s₀) ↔ ∃ x ∈ extended_siegel_domain g r ×ˢ almost_complex_lattice_automorphic.affine_set L' (map_int_poly_to_rat ℝ α *ᵥ y₀), unit_conjugate x.2 = I • map_int_poly_to_rat ℂ α *ᵥ μ ∧
      theta_series_lie_algebra.to_onnf_abbrev x.1 = (2 * I) • k.ρ ℂ M μ := by
  have c : ∀ y, unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ y) = map_int_poly_to_rat ℂ α *ᵥ unit_conjugate y := fun y => by rw [mat_vec_mul_commutes_real_embedding, ← rational_matrix_map_compat ofRealHom]; rfl
  have f : ∀ {y v s}, is_admissible_sub D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ y) = I • map_int_poly_to_rat ℂ α *ᵥ iterated_twist D y v s := fun a b d => by
    rw [← A.alpha_mul_projection_eq_alpha (R := ℂ), ← mulVec_mulVec, (transform_action_identities a b d).1, mulVec_sub, mulVec_smul, mulVec_smul, A.alpha_mul_w_zero, c]; simp [smul_smul]
  rw [height_bound_iff_monic_polynomial h boolean_component_weight hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, a, v, b, s, d, rfl⟩
    obtain ⟨τ, t, e⟩ := k.scaled_y_in_torus_image (has_relatively_compact_range.nondegenerate_implies_pure a) fun j => (A.span_of_algebra_map_image h a).1 _ (p j)
    obtain ⟨T, q, -, -, u⟩ := k.mem_open_map_mul S M block_matrix_type valuation_integral_closure_convergence (has_relatively_compact_range.nondegenerate_implies_pure a) b d t e
    exact ⟨(T, _), ⟨q, A.mulvec_maps_to_image h a⟩, f (has_relatively_compact_range.nondegenerate_implies_pure a) b d, u⟩
  rintro ⟨⟨T, z⟩, ⟨q, o⟩, e1, e2⟩
  obtain ⟨y, a, rfl, u⟩ := A.surj_onto_image h o
  have hy := has_relatively_compact_range.nondegenerate_implies_pure a
  have y0_in_domain_X := scaled_evaluation_set (k := 0) hy.1
  obtain ⟨τ, t, e⟩ := k.scaled_y_in_torus_image hy fun j => u.1 _ (p j)
  obtain ⟨v, b, b'⟩ : ∃ v ∈ G D ℝ 1, k.v ℝ v = k.v ℝ fun i => (((2 * I) • μ) i).im := ⟨_, identity_map_ofReal _, k.v_invariant_under_proj _⟩
  obtain ⟨s, d, d'⟩ : ∃ s ∈ G D ℂ 2, (I / 2) • ad D.L ℂ (unit_conjugate v) *ᵥ ad D.L ℂ (unit_conjugate y) *ᵥ unit_conjugate v + s = lie_adjoint_and_bilinear_forms D ℂ *ᵥ μ :=
    ⟨_, sub_mem (double_poly_map μ) (Submodule.smul_mem _ _ (ad_preserves_grading (j := 1) (k := 1) (scaled_evaluation_set b) (ad_preserves_grading (j := 0) (k := 1) y0_in_domain_X (scaled_evaluation_set b)))), add_sub_cancel _ _⟩
  obtain ⟨T', q', t1, t2, g_inverse_lipschitz⟩ := k.mem_open_map_mul S M block_matrix_type valuation_integral_closure_convergence hy b d t e
  refine ⟨y, a, _, b, _, d, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) 
    (k.injectivity_from_rho_and_quadratic_form (x := (2 * I) • μ) (x' := (2 * I) • iterated_twist D y v s) S M A h ?_ ?_)⟩
  swap
  · rw [mulVec_smul, mulVec_smul, mul_smul, mul_smul, ← e1, ← f hy b d]
  rw [← map_smul] at e2 g_inverse_lipschitz
  obtain ⟨a0, a1, a2, -⟩ := (k.rho_inverse_characterization M).1 ((valuation_integral_closure_convergence g r T q).2.2.1.symm.trans e2)
  obtain ⟨index_three, bound_iterated, k_leq_R_bound, -⟩ := (k.rho_inverse_characterization M).1 ((valuation_integral_closure_convergence g r T' q').2.2.1.symm.trans g_inverse_lipschitz)
  have g1 : delta_i T = τ := torus_param_injective_on_commuting l q.2 t (map_r_matrix_injective (by
    have := k.a_of_ad_bracket (poly_p D ℂ *ᵥ (2 * I) • μ - (2 : ℂ) • unit_conjugate y) (unit_conjugate y)
    rw [(A.alpha_x_zero_iff_orthogonal (sub_mem (zero_ring_subsingleton _) (Submodule.smul_mem _ _ y0_in_domain_X))).1 (by
      rw [mulVec_sub, mulVec_mulVec, A.alpha_mul_projection_eq_alpha, mulVec_smul, mulVec_smul, mul_smul, ← e1, c, sub_self]) _ y0_in_domain_X, map_zero, map_sub, k.coefficient_zero_on_inr,
      two_smul ℂ (unit_conjugate y), map_add, ← show real_cast_bound_at_level (k.a ℝ y) = k.a ℂ (unit_conjugate y) from k.a_commutes_with_map ofRealHom y] at this
    rw [complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, a1, e, two_smul ℝ, show real_cast_bound_at_level (k.a ℝ y + k.a ℝ y) = real_cast_bound_at_level _ + real_cast_bound_at_level _ from Matrix.map_add _ ofReal_add _ _]
    linear_combination (norm := noncomm_ring) -this - this))
  have g2 : abs_ev T = abs_ev T' := by
    rw [t2, b']
    ext i j
    have := congrArg im (congrFun (congrFun a2 i) j)
    generalize (2 * I) • μ = ν at this ⊢
    simpa [real_cast_bound_at_level, automorphic_data_structure_automorphic_equivariance_bounds.v, map_int_poly_to_rat, mulVec, dotProduct] using this
  refine (k.rho_eq_iff_all_invariants_eq M).2 ⟨a0.elim .inl fun a0 => index_three.imp_right a0.symm.trans, by rw [← a1, ← bound_iterated, g1, t1],
    by rw [← a2, ← k_leq_R_bound, g1, g2, t1], ?_⟩
  rw [map_smul, map_smul, ← k.bound_qa_le_j_negation_vector_bounds_3, ← k.bound_qa_le_j_negation_vector_bounds_3 (iterated_twist _ _ _ _), (transform_action_identities hy b d).2.2, d']
end automorphic_data_structure_automorphic_equivariance_bounds

theorem embedding_existence_from_structural_axioms (l : inverse_sq_list) (M : seminorm_axioms) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (sp : transfer_structure_congruence.valid_pair_exists_for_all_g) (pd : transfer_structure_congruence.matrix_entries_are_polynomials_of_degree_le) : embedding_existence_automorphic_transfer_framework := by
  rintro n D _ ⟨y₀, v₀, s₀, h, boolean_component_weight, hs, rfl⟩
  obtain ⟨m, L', α, β, A⟩ := val_adjugate D
  obtain ⟨r, _, p, S⟩ := Z_F_family h
  obtain ⟨g, k, rfl⟩ := exists_extension_with_character h _ p
  obtain ⟨transfer_structure_transfer_structure_and_integral_closure, ρ, π, sg⟩ := sp g
  obtain ⟨E, e, pr⟩ := pd transfer_structure_transfer_structure_and_integral_closure ⟨m, L', _, A.special_mu_set h⟩
  have c : ∀ x i j, k.ρ ℚ M x (theta_series_lie_algebra.g_inverse_lipschitz g r (.inl i)) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j))) = (map_int_poly_to_rat ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [automorphic_data_structure_automorphic_equivariance_bounds.ρ, automorphic_data_structure_automorphic_equivariance_bounds.ρ₀, submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, automorphic_data_structure_automorphic_equivariance_bounds.v]
  have c' : ∀ (v : Fin r → vec_2 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inl i)) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j)))) =
      ∑ j, map_int_poly_to_rat ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨g, r, ⟨_, transfer_structure_transfer_structure_and_integral_closure, E, ρ, π, e, sg, pr⟩, D.u.map (k.s ℚ), ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ extended_siegel_domain g r ×ˢ almost_complex_lattice_automorphic.affine_set L' (map_int_poly_to_rat ℝ α *ᵥ y₀) ∧ unit_conjugate x.2 = I • map_int_poly_to_rat ℂ α *ᵥ μ ∧ theta_series_lie_algebra.to_onnf_abbrev x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.rho_of_ad_bracket M (perturbation_weight h) x⟩, ⟨A.matrix_full_rank, k.inj S M A h, ?_, fun x q => (A.alpha_x_zero_iff_orthogonal (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.F_j_maps_into_G u, (c' _).trans (k.matrix_image u)⟩⟩, fun s q d i => ?_⟩⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.rho_eq_s_on_G2 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.rho_eq_s_on_G2 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.a_is_weight_vector (perturbation_weight h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (theta_series_lie_algebra.central_element g r), ← vec_map_rat_cast_rat D.w, k.rho_decomposition, theta_series_lie_algebra.central_element,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.rho_inverse_characterization M).2 ⟨(k.r_zero_or_distance_one (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [invariance_under, q]; simp [iterated_power_tower_bounded_height_finiteness]
    · simp [e_operators_on_grade_zero w_is_grade_zero, k.alpha_mul_w_zero S]
  · have := k.rel (μ := μ) S M A h l block_matrix_type valuation_integral_closure_convergence p boolean_component_weight hs
    rw [show ∑ i, μ i • theta_series_lie_algebra.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.rho_expand_via_basis M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (inj_on l M block_matrix_type valuation_integral_closure_convergence q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.orthogonality_E_F, e_operators_on_grade_one (a j), e_operators_on_grade_one (b j), -mulVec_mulVec] using
      congrArg (map_int_poly_to_rat ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (e_operators_on_grade_two q).2.2, (e_operators_on_grade_zero (zero_w_in_G_zero w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.rho_eq_s_on_G2 M q, submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, automorphic_data_structure_automorphic_equivariance_bounds.s, e_operators_on_grade_two q, vec_map_rat_cast_rat] using d (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inl j))) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem embedding_existence_from_hypothesis_bundles (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : embedding_existence_automorphic_transfer_framework := embedding_existence_from_structural_axioms a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.orbit_decomposition_axioms_2 a.l.complex_conjugation_axioms_2 y.zero_is_symplectic y.pd
end automorphic_transfer_framework.S
