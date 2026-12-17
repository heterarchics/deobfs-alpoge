import Proofs.analytic_convergence_rigidity
import Proofs.analytic_inverse_twist
import Proofs.lie_group_action_analytic
import Proofs.matrix_adjoint_invertibility

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.local_data_structure_weight_decomposition_proximity
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.galois_descent_framework.Ab
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (group_action_preserves_subset)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)

structure good_element_structure_graded_factorization_step : Prop where
  cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property
  cast_to_complex : trivial_spectrum
  over_matrix_identity : jet_bundle_axioms
  term_soudpy : central_idempotent_axioms
  it : analytic_function_axioms
  rk : jet_polynomial_factorization
  un : nilpotent_matrix_statement
  p_lifts_to_ring : local_jet_extension_axioms
  reindex_family_via_equiv_structure_transfer_via_reindexing : contractible_trace_balls_covering
  el : group_action_closure_axioms
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (H : good_element_structure_graded_factorization_step) {k w r : ℕ} {f f' g g' : function_fin_to_complex D} {x y y' : vec_2 D.n ℝ} {c d : compatible_data D} {a : sq_matrix D.n ℚ}
  {β γ : gl_int D.n} {e : sq_matrix D.n ℝ} {θ η : vec_2 D.n ℝ → Fin r → ℂ} {h h' : sq_matrix D.n ℂ}

theorem base_case_zero_index (σ : ℂ ≃+* ℂ) (A B : sq_matrix D.n ℂ) : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem map_invariant_ring_equiv (σ : ℂ ≃+* ℂ) : (le_pow_base_bound D a).map σ = le_pow_base_bound D a := Matrix.ext fun i j => by simp [le_pow_base_bound, map_to_real_x]
theorem mul_integral_extension_automorphism_4 (a b : sq_matrix D.n ℚ) : le_pow_base_bound D (a * b) = le_pow_base_bound D a * le_pow_base_bound D b :=
  (congrArg (·.map ofReal) (L.rat_det_mul a b)).trans (Matrix.map_mul (f := ofRealHom))
theorem transformed_gamma_eval_eq (γ : gl_int D.n) : map_to_real_x (int_vec_to_rat γ) = L.gl_int_to_matrix_R ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem transformed_index_eq (γ : gl_int D.n) : le_pow_base_bound D (int_vec_to_rat γ) = integer_cast_bound_at_level D γ := Matrix.ext fun i j => by simp [le_pow_base_bound, map_to_real_x, int_vec_to_rat, integer_cast_bound_at_level]
theorem invariance_under_map : fiber_set_bounded_dependence_structure D (map_to_real_x (int_vec_to_rat γ)) k f = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f := by rw [transformed_gamma_eval_eq, galois_descent_framework.K.coercion_commutes]
theorem D_DX : growth_bound_structure D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem operator_congruence (e : ∀ x ∈ D.X, f x = g x) (m : γ ∈ D.tag_of 3) (hx : x ∈ D.X) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f x = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k g x :=
  congrArg (· / _) (e _ (group_action_preserves_subset (membership_implies_condition m) hx))
theorem insert_root {A B Z E : sq_matrix D.n ℂ} (u : IsUnit A.det) (v : IsUnit B.det) (q : A * E = E * A) (h : A⁻¹ * E = B⁻¹ * Z * E) :
    B * E = Z * A * E := calc
  _ = B * (A⁻¹ * E) * A := by rw [mul_assoc, mul_assoc, ← q, nonsing_inv_mul_cancel_left _ _ u]
  _ = _ := by rw [h, mul_assoc B⁻¹, mul_nonsing_inv_cancel_left _ _ v, mul_assoc, ← q, mul_assoc]
theorem ring_hom_poly_eval_compat (σ : ℂ →+* ℂ) {R : Polynomial (MvPolynomial (Fin r) ℂ)} {v : Fin r → ℂ} {z : ℂ}
    (h : (R.map (MvPolynomial.eval v)).eval z = 0) :
    ((R.map (MvPolynomial.map σ)).map (MvPolynomial.eval (σ ∘ v))).eval (σ z) = 0 := by
  have := congrArg σ h
  rwa [Polynomial.eval_map, Polynomial.hom_eval₂, map_zero, show σ.comp (MvPolynomial.eval v) =
    (MvPolynomial.eval (σ ∘ v)).comp (MvPolynomial.map σ) from MvPolynomial.ringHom_ext (by simp) (by simp),
    ← Polynomial.eval_map, ← Polynomial.map_map] at this

include H
theorem transformed_gamma_satisfies_condition (m : γ ∈ D.tag_of 3) : degree_bound_transfer D (int_vec_to_rat γ) := (H.el D).2.2.1 γ m
theorem submonoid_element_is_nonsingular (q : degree_bound_transfer D a) : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (map_to_real_x a) := ((H.el D).2.1 a q).2.1
theorem jet_implies (m : f ∈ D.tempered_analytic_functions) (hx : x ∈ D.X) : analytic_at_point_galois_descent_framework D f x := (H.it D f).1.1 m.1 x hx
theorem eq_on_nhds_implies_eq (m : f ∈ D.tempered_analytic_functions) (m' : g ∈ D.tempered_analytic_functions) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (H.it D f).2.2 g _ D_DX isPreconnected_connectedComponentIn (fun _ h => ⟨jet_implies H m h, jet_implies H m' h⟩) y hy e
theorem lift_matrix_invariance {ι : Type} [Finite ι] {f : ι → function_fin_to_complex D} (h : ∀ i, finite_generation_bound D k (f i)) : ∃ Γ : Subgroup (gl_int D.n),
    Γ.relIndex (D.tag_of 3) ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (f i) x = f i x := by
  let Γ : Subgroup (gl_int D.n) :=
    { carrier := {γ | γ ∈ D.tag_of 3 ∧ ∀ i, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (f i) x = f i x}
      one_mem' := ⟨one_mem _, fun i x hx => by rw [galois_descent_framework.K.coercion_commutes, L.gl_int_to_matrix_R_one, galois_descent_framework.K.identity_group_action_invariance_and_polynomial_algebra H.cn hx]⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun i x hx =>
        (mat2_mul_apply H.cn b.1 hx).symm.trans ((operator_congruence (a.2 i) b.1 hx).trans (b.2 i x hx))⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun i x hx => (operator_congruence (a.2 i) (inv_mem a.1) hx).symm.trans (mat2_inv_formula H.cn a.1 hx)⟩ }
  have := fun i => (h i).2.to_subtype
  have : Finite (D.tag_of 3 ⧸ Γ.subgroupOf (D.tag_of 3)) := Finite.of_injective (fun q i => (⟨_, q.out⁻¹.1, q.out⁻¹.2, rfl⟩ :
      (fun γ (y : D.X) => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (f i) y) '' D.tag_of 3)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨(q.out⁻¹ * q'.out).2, fun i x hx => (mat2_mul_apply H.cn q'.out.2 hx).symm.trans ((operator_congruence (g := matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D q'.out.1⁻¹ k (f i)) (fun y hy =>
      congrFun (congrArg Subtype.val (congrFun e i)) ⟨y, hy⟩) q'.out.2 hx).trans ?_)⟩
    simpa using mat2_inv_formula H.cn q'.out⁻¹.2 hx
  exact ⟨Γ, Subgroup.index_ne_zero_of_finite, fun γ m => m.2⟩

variable {K}
theorem alg_hom_rename (j : K.J c k f f') : analytic_at_point_galois_descent_framework D f c.y ∧ analytic_at_point_galois_descent_framework D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    ∀ g, K.J c k f g ↔ f' =ᶠ[𝓝[D.X] c.y'] g :=
  let ⟨a, b, c, d, _⟩ := (H.over_matrix_identity D K c).2.2.2.1 k f f' j
  ⟨a, b, c, d⟩
theorem J_relation_respects_eq (j : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' :=
  (jet_local_equality_characterization K H.over_matrix_identity (((alg_hom_rename H j).2.2.2 g').2 (eventually_mem_nhdsWithin.mono b))).2 (eventually_mem_nhdsWithin.mono a)
variable (K)
theorem comp (c d : compatible_data D) (h : d.y = c.y') : ∃ u : compatible_data D, u.σ = c.σ.trans d.σ ∧ u.y = c.y ∧ u.y' = d.y' ∧
    u.h = d.h * c.h.map d.σ ∧ K.lam u = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J d k f' f'' → (K.J u k f f'' ↔ K.J c k f f') := by
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -, h_snd_bound, h_inv_pow6_lower⟩ := (H.over_matrix_identity D K c).2.2.2.2.2.2.2.1 d h
  obtain ⟨d', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, bound_g_by_beta_J, -, height_one_spectrum_at_five, v6⟩ := (H.over_matrix_identity D K u).2.2.2.2.2.2.2.1 d' (k_leq_R_bound.trans triple_product_of_t_minus_one_is_zero.symm)
  have ev : v = c := jet_equality_from_invariants K (by rw [v1, u1, bound_iterated]; ext z; simp) (v2.trans double_submodule_via_product) (v3.trans (card_le_two_pow_T.trans h)) (by
    rw [bound_g_by_beta_J, block_matrix_assembly, bound_iterated, u4, ← base_case_zero_index, nonsing_inv_mul_cancel_left _ _ d.ok.2.2.1.1]
    exact Matrix.ext fun _ _ => d.σ.symm_apply_apply _) (H.over_matrix_identity D K c).1 (d.σ.injective (by
      rw [height_one_spectrum_at_five, bound_iterated, map_mul, RingEquiv.apply_symm_apply, h_snd_bound, mul_assoc, mul_comm (K.lam d), le_two_pow_T, mul_one]))
  exact ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound, fun k f f' f'' j => ⟨fun i => ev ▸ v6 _ _ _ _ i ((poly_struct_invariance _ _ _).1 j), fun i => h_inv_pow6_lower _ _ _ _ i j⟩⟩
theorem mk (c : compatible_data D) (a : N.is_good_transform D h) (hy : y ∈ D.X) (t : N.is_fixed_point_condition D h y y') {l : ℂ} (p_adic_prime_nonzero : l ≠ 0) : ∃ d : compatible_data D, d.σ = .refl ℂ ∧
    d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = l ∧ ∀ k f f', analytic_at_point_galois_descent_framework D f' y' → f =ᶠ[𝓝[D.X] y] l ^ k • rescaled_function D h k f' → K.J d k f f' := by
  obtain ⟨d, d1, rfl, rfl, rfl, complex_sum_bounded_by⟩ := (H.over_matrix_identity D K c).2.2.2.2.2.2.2.2.2 h a y hy y' t
  let d' : compatible_data D := ⟨d.σ, d.y, d.y', d.h, d.s * l, d.ok.1, d.ok.2.1, a, mul_ne_zero d.ok.2.2.2.1 p_adic_prime_nonzero, d.ok.2.2.2.2⟩
  have e : K.lam d' = l := (mul_right_comm _ _ _).trans ((congrArg (· * l) complex_sum_bounded_by).trans (one_mul l))
  exact ⟨d', d1, rfl, rfl, rfl, e, fun k f f' p q => (((H.over_matrix_identity D K d').2.2.2.2.2.2.2.2.1 d1).2 k f f').2 ⟨p, e.symm ▸ q⟩⟩
include K in
theorem transformed_operator_agrees (q : degree_bound_transfer D a) (hx : x ∈ D.X) : rescaled_function D (le_pow_base_bound D a) k f x = fiber_set_bounded_dependence_structure D (map_to_real_x a) k f x :=
  congrArg (f · / _) (H.cast_to_complex D K _ (matrix_flow_and_coordinate_transform.invertibility_preserved_under_ofReal (submonoid_element_is_nonsingular H q).1) x hx _ (matrix_flow_and_coordinate_transform.mapped_matrix_preserves_domain ((submonoid_element_is_nonsingular H q).2 x hx))).1
theorem co_exp_ad_eq_xi (c : compatible_data D) (q : degree_bound_transfer D a) (hy : y ∈ D.X) : ∃ m : compatible_data D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = map_to_real_x a *ᵥ y ∧ m.h = le_pow_base_bound D a ∧
    K.lam m = 1 ∧ ∀ k f, analytic_at_point_galois_descent_framework D f (map_to_real_x a *ᵥ y) → K.J m k (fiber_set_bounded_dependence_structure D (map_to_real_x a) k f) f :=
  let ⟨m, a, b, c, d, e, p⟩ := mk K H c (matrix_flow_and_coordinate_transform.invertibility_preserved_under_ofReal (submonoid_element_is_nonsingular H q).1) hy (matrix_flow_and_coordinate_transform.mapped_matrix_preserves_domain ((submonoid_element_is_nonsingular H q).2 y hy)) one_ne_zero
  ⟨m, a, b, c, d, e, fun k f h => p k _ f h (eventually_mem_nhdsWithin.mono fun x hx => by
    rw [one_pow, one_smul]; exact (transformed_operator_agrees K H q hx).symm)⟩
omit K in
theorem e_is (i_e_anticommutation : idempotent_projection D e) (s : c.σ = .refl ℂ) : c.h * e.map ofReal = e.map ofReal * c.h :=
  (H.term_soudpy D e i_e_anticommutation).2.2.1 c fun _ _ => by rw [s]; rfl
include K in
theorem root_of_unity_map (c : compatible_data D) (i_e_anticommutation : idempotent_projection D e) (q : degree_bound_transfer D a) : le_pow_base_bound D a * e.map ofReal = e.map ofReal * le_pow_base_bound D a :=
  let ⟨_, a, _, _, d, _⟩ := co_exp_ad_eq_xi K H c q c.ok.1
  d ▸ e_is H i_e_anticommutation a
theorem pre (q : degree_bound_transfer D a) (hy : y ∈ D.X) (e : d.y = map_to_real_x a *ᵥ y) : ∃ u : compatible_data D, u.σ = d.σ ∧ u.y = y ∧ u.y' = d.y' ∧
    u.h = d.h * le_pow_base_bound D a ∧ K.lam u = K.lam d ∧ ∀ k f f', K.J d k f f' → K.J u k (fiber_set_bounded_dependence_structure D (map_to_real_x a) k f) f' := by
  obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure, galois_analytic_div⟩ := co_exp_ad_eq_xi K H d q hy
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound, h_inv_pow6_lower⟩ := comp K H m d (e.trans ad_J_is_idempotent_cubed.symm)
  exact ⟨u, by rw [u1, m1]; rfl, double_submodule_via_product.trans double_poly_map, triple_product_of_t_minus_one_is_zero, by rw [u4, galois_division_valuation, map_invariant_ring_equiv], by rw [h_snd_bound, transfer_integral_closure, map_one, one_mul],
    fun k f f' j => (h_inv_pow6_lower _ _ _ _ j).2 (galois_analytic_div k f (e ▸ (alg_hom_rename H j).1))⟩
theorem post (c : compatible_data D) (q : degree_bound_transfer D a) : ∃ u : compatible_data D, u.σ = c.σ ∧ u.y = c.y ∧ u.y' = map_to_real_x a *ᵥ c.y' ∧ u.h = le_pow_base_bound D a * c.h ∧
    ∀ k f, ∀ f' ∈ D.tempered_analytic_functions, K.J u k f f' ↔ K.J c k f (fiber_set_bounded_dependence_structure D (map_to_real_x a) k f') := by
  obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, -, galois_analytic_div⟩ := co_exp_ad_eq_xi K H c q c.ok.2.1
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -, h_inv_pow6_lower⟩ := comp K H c m double_poly_map
  exact ⟨u, by rw [u1, m1]; rfl, double_submodule_via_product, triple_product_of_t_minus_one_is_zero.trans ad_J_is_idempotent_cubed, by rw [u4, galois_division_valuation, m1]; rfl,
    fun k f f' p => h_inv_pow6_lower _ _ _ _ (galois_analytic_div k f' (jet_implies H p (ad_J_is_idempotent_cubed ▸ m.ok.2.1)))⟩
theorem composition_lift_existence (q : degree_bound_transfer D a) (s : d.σ = c.σ) (e : d.y = map_to_real_x a *ᵥ c.y) : ∃ T : compatible_data D, T.σ = .refl ℂ ∧ T.y = c.y' ∧ T.y' = d.y' ∧
    T.h * c.h = d.h * le_pow_base_bound D a ∧ K.lam T * K.lam c = K.lam d ∧
    ∀ k f f' f'', K.J d k f f' → (K.J T k f'' f' ↔ K.J c k (fiber_set_bounded_dependence_structure D (map_to_real_x a) k f) f'') := by
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound, h_inv_pow6_lower⟩ := pre K H q c.ok.1 e
  obtain ⟨c', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := (H.over_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties⟩ := comp K H c' u (double_submodule_via_product.trans a3.symm)
  refine ⟨T, by rw [t1, a1, u1, s]; ext z; simp, t2.trans a2, sum_bounded_by_next_growth.trans triple_product_of_t_minus_one_is_zero, ?_, by
    rw [implies_four_properties, u1, s, h_snd_bound, mul_right_comm, ackermann_bound_by_A, one_mul], fun k f f' f'' j => (implies_conjunction_of_properties _ _ _ _ (h_inv_pow6_lower _ _ _ j)).trans (iterate_ack_four_le_ack_six _ _ _).symm⟩
  rw [opaque_implication_3, u4, a_le_t_minus_invR_times_J_with_Q, u1, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _,
    nonsing_inv_mul_cancel_right _ _ c.ok.2.2.1.1]

variable {K} (B : cartan_matrix_condition 3 k θ)
include B
theorem third_root_scalar_existence (i_e_anticommutation : idempotent_projection D e) (b_jacobi_identity : K.flat_up_to_order c k η θ) (s : d.σ = c.σ) (p : d.y = c.y) (integrated_counting_function : K.flat_up_to_order d k η θ) : ∃ β ∈ D.tag_of 3,
    d.y' = multiplicative_action_instance β c.y' ∧ (c.σ = .refl ℂ → d.h * e.map ofReal = integer_cast_bound_at_level D β * c.h * e.map ofReal) ∧
    ∀ w f f', k ∣ w → (K.J d w f f' ↔ K.J c w f (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β w f')) := by
  obtain ⟨c', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -, iterate_ack_four_le_ack_six⟩ := (H.over_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨d', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -, poly_struct_invariance⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.1
  obtain ⟨-, β, m, p1, p2, two_pow_le_ack_three⟩ := H.un D K k r θ B e c' d' η i_e_anticommutation (fun i => (iterate_ack_four_le_ack_six _ _ _).1 (b_jacobi_identity i)) (by rw [a1, bound_iterated, s])
    (by rw [a3, card_le_two_pow_T, p]) fun i => (poly_struct_invariance _ _ _).1 (integrated_counting_function i)
  refine ⟨β, m, by rw [← a2, ← k_leq_R_bound, p1], fun z => insert_root c.ok.2.2.1.1 d.ok.2.2.1.1 (e_is H i_e_anticommutation z) ?_, ?_⟩
  · rw [a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly, a1, s, z] at p2
    exact p2
  · rintro _ f f' ⟨j, rfl⟩
    rw [iterate_ack_four_le_ack_six, poly_struct_invariance, two_pow_le_ack_three]
include K in
theorem independence_under_group_translation (v : k ∣ w) (m : finite_generation_bound D w f) (q : degree_bound_transfer D a) : finite_generation_bound D w (fiber_set_bounded_dependence_structure D (map_to_real_x a) w f) := by
  obtain ⟨j, rfl⟩ := v
  exact ((H.rk D K k r θ B).1 j f).1 m a q
theorem theta_components_satisfy (i : Fin r) : finite_generation_bound D k (θ · i) := ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, m, rfl⟩
  exact funext fun y => twist_trivial_on_invariant H.cn (B.2.2.1 i) m y.2)⟩
theorem up (b_jacobi_identity : K.flat_up_to_order c k θ θ) (t : ∀ x ∈ D.X, ∃ d, shift_le_x K k θ θ c.σ x d) {ι : Type} [Fintype ι] {w : ι → ℕ} {f : ι → function_fin_to_complex D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, finite_generation_bound D (w i) (f i)) : ∃ f' : ι → function_fin_to_complex D, (∀ i, finite_generation_bound D (w i) (f' i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d, shift_le_x K k θ θ c.σ x d ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  choose j hj using v
  obtain rfl : w = fun i => k * j i := funext hj
  obtain ⟨f', p, q⟩ := H.p_lifts_to_ring D K k r θ B c θ D.X ι j f D_DX (H.reindex_family_via_equiv_structure_transfer_via_reindexing D _ c.ok.1).2.1 t c.ok.2.1 b_jacobi_identity m
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, monomial_to_poly, z⟩ := (H.rk D K k r θ B).2 ι j f m _ c.ok.1
  refine ⟨f', fun i => ⟨((H.rk D K k r θ B).1 _ _).2 _ ((monomial_to_poly i).map (MvPolynomial.map (c.σ : ℂ →+* ℂ))) ((H.it D _).1.2 fun x hx =>
    (q x hx).elim fun d h => h.1.2.1 ▸ (alg_hom_rename H (h.2 i)).2.1) fun s x hx => ?_, p i⟩, q⟩
  obtain ⟨d, ⟨d1, rfl, d3⟩, D4_vec_mul_injective⟩ := q x hx
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  convert ring_hom_poly_eval_compat (c.σ : ℂ →+* ℂ) ((z (c.σ.symm (s / d.s ^ k)) _ d.ok.1).2 i).1 using 2
  · rw [RingHom.coe_coe, map_mul, map_pow, RingEquiv.apply_symm_apply, ← d1, (alg_hom_rename H (D4_vec_mul_injective i)).2.2.1, pow_mul, ← mul_assoc,
      ← mul_pow, div_mul_cancel₀ _ s0]
  · refine congrArg (Polynomial.map · _) (congrArg _ (funext fun l => (map_mul c.σ _ _).trans ?_).symm)
    rw [RingEquiv.apply_symm_apply, ← d1, (alg_hom_rename H (d3 l)).2.2.1, ← mul_assoc, div_mul_cancel₀ _ s0]
    rfl
theorem teichmuller_downward (b_jacobi_identity : K.flat_up_to_order c k θ θ) (t : full_point c.σ (K.flat_up_to_order · k θ θ)) {ι : Type} [Fintype ι] {w : ι → ℕ} {f' : ι → function_fin_to_complex D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, finite_generation_bound D (w i) (f' i)) : ∃ f : ι → function_fin_to_complex D, (∀ i, finite_generation_bound D (w i) (f i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d : compatible_data D, d.σ = c.σ ∧ d.y = x ∧ K.flat_up_to_order d k θ θ ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  obtain ⟨c', a1, -, -, -, -, iterate_ack_four_le_ack_six⟩ := (H.over_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨f, p, q⟩ := up H B (c := c') (fun i => (iterate_ack_four_le_ack_six _ _ _).1 (b_jacobi_identity i)) (fun x hx => by
    obtain ⟨d, d1, d2, d3⟩ := (t x hx).1
    obtain ⟨d', bound_iterated, -, card_le_two_pow_T, -, -, poly_struct_invariance⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.1
    exact ⟨d', by rw [bound_iterated, a1, d1], card_le_two_pow_T.trans d2, fun i => (poly_struct_invariance _ _ _).1 (d3 i)⟩) v m
  refine ⟨f, fun i => (p i).imp_right (iterate_ack_four_le_ack_six _ _ _).2, fun x hx => ?_⟩
  obtain ⟨d, ⟨d1, d2, d3⟩, D4_vec_mul_injective⟩ := q x hx
  obtain ⟨d', bound_iterated, k_leq_R_bound, -, -, -, poly_struct_invariance⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.1
  exact ⟨d', by rw [bound_iterated, d1, a1]; rfl, k_leq_R_bound.trans d2, fun i => (poly_struct_invariance _ _ _).1 (d3 i), fun i => (poly_struct_invariance _ _ _).1 (D4_vec_mul_injective i)⟩

end almost_complex_lattice_automorphic.galois_descent_framework.local_data_structure_weight_decomposition_proximity
