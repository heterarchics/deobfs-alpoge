import Proofs.eigenform_twist_character
import Proofs.galois_analytic_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.local_data_structure_weight_decomposition_proximity
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.galois_descent_framework.Ab
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (group_action_preserves_subset action_composition_group_action_height_bounds_2)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (H : good_element_structure_graded_factorization_step) (lv : F.theta_abelian_variety_heights) (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (bs : existence_of_special_jets) {k w r N M : ℕ} {x y : vec_2 D.n ℝ} {c d : compatible_data D}
  {β γ : gl_int D.n} {e : sq_matrix D.n ℝ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {a a' g : sq_matrix D.n ℚ} {f f' : function_fin_to_complex D}

theorem set_antitone_in_M (v : M ∣ N) : D.tag_of N ≤ D.tag_of M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 v).trans (h.2 i j)⟩
theorem approx_restrict (v : M ∣ N) (m : D.symplectic_change_of_basis M w f) : D.symplectic_change_of_basis N w f := ⟨m.1, fun γ h => m.2 γ (set_antitone_in_M v h)⟩
theorem character_mul_homomorphism (β γ : gl_int D.n) : int_vec_to_rat (β * γ) = int_vec_to_rat β * int_vec_to_rat γ := L.gl_int_to_matrix_R_mul β γ
def finite_type_cartan_matrix (K : matrix_inverse_data D) (k : ℕ) (θ : vec_2 D.n ℝ → Fin r → ℂ) (c : compatible_data D) (N : ℕ) (d : compatible_data D) : Prop := d.σ = c.σ ∧ K.flat_up_to_order d k θ θ ∧
  ∀ w f f', k ∣ w → finite_generation_bound D w f → D.symplectic_change_of_basis N w f' → K.J c w f f' → K.J d w f f'
def structure_lt_m (K : matrix_inverse_data D) (k : ℕ) (c : compatible_data D) (N : ℕ) (g a : sq_matrix D.n ℚ) : Prop := degree_bound_transfer D a ∧
  ∀ w f f', k ∣ w → finite_generation_bound D w f → D.symplectic_change_of_basis N w f' → K.J c w f f' → K.J c w (fiber_set_bounded_dependence_structure D (map_to_real_x g) w f) (fiber_set_bounded_dependence_structure D (map_to_real_x a) w f')
theorem structure_lt_m.le (v : M ∣ N) (h : structure_lt_m K k c N g a) : structure_lt_m K k c M g a := ⟨h.1, fun w f f' p q m => h.2 w f f' p q (approx_restrict v m)⟩

theorem inj (i_e_anticommutation : idempotent_projection D e) (q : degree_bound_transfer D a) (q' : degree_bound_transfer D a') (h : e.map ofReal * le_pow_base_bound D a = e.map ofReal * le_pow_base_bound D a') : a = a' := by
  replace h : e * map_to_real_x a = e * map_to_real_x a' := Matrix.map_injective ofReal_injective
    ((Matrix.map_mul (f := ofRealHom)).trans (h.trans (Matrix.map_mul (f := ofRealHom)).symm))
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) (Matrix.ext fun i j => ?_)
  obtain ⟨u, hu⟩ : ∃ u, u = map_to_real_x a *ᵥ int_to_rat_coe (Pi.single j 1) - map_to_real_x a' *ᵥ int_to_rat_coe (Pi.single j 1) := ⟨_, rfl⟩
  have z : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ u = 0 := fun y hy => by
    have := (i_e_anticommutation.2 u).2 y hy
    rwa [show e *ᵥ u = 0 by rw [hu, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, sub_self], sub_zero] at this
  have relation_B_unique : u = int_to_rat_coe (a *ᵥ Pi.single j 1 - a' *ᵥ Pi.single j 1) := by
    rw [hu, L.coe_matrix_vecMul_commute, L.coe_matrix_vecMul_commute]
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have key : ∀ b, degree_bound_transfer D b → ∀ v, (map_to_real_x b *ᵥ v) ⬝ᵥ transpose_relation D.L ℝ *ᵥ u = v ⬝ᵥ transpose_relation D.L ℝ *ᵥ u := fun b p v => by
    have : map_to_real_x b *ᵥ u = u := by rw [relation_B_unique, L.coe_matrix_vecMul_commute, p.2 _ (relation_B_unique ▸ z)]
    conv_rhs => rw [← L.parabolic_automorphism_structure.transpose_relation (galois_descent_framework.K.rational_matrix_to_real_group p.1).1.2 (galois_descent_framework.K.rational_matrix_inverse_product p.1), ← mulVec_mulVec, this, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  have u0 : u = 0 := by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, neg_eq_zero]
    nth_rw 1 [hu]
    rw [sub_dotProduct, key a q, key a' q', sub_self])
  have := congrFun (relation_B_unique.symm.trans u0) i
  simpa [int_to_rat_coe, sub_eq_zero] using this

include H
theorem eigenvalue_eigenvector_equiv (m : γ ∈ D.tag_of N) (hy : y ∈ D.X) :
    f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w * f y ↔ matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ w f y = f y :=
  (mul_comm (f y) _ ▸ div_eq_iff (pow_ne_zero w (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x H.cn (membership_implies_condition m) hy).1)).symm
theorem twist_composition_law (q : degree_bound_transfer D a') (hx : x ∈ D.X) : fiber_set_bounded_dependence_structure D (map_to_real_x a') w (fiber_set_bounded_dependence_structure D (map_to_real_x a) w f) x = fiber_set_bounded_dependence_structure D (map_to_real_x (a * a')) w f x := by
  rw [galois_descent_framework.K.composition_law_group_action_invariance_and_polynomial_algebra H.cn _ (submonoid_element_is_nonsingular H q) hx, L.rat_det_mul]
theorem big_o_mul_of_big_o (q : degree_bound_transfer D a) (q' : degree_bound_transfer D a') : degree_bound_transfer D (a * a') := ((H.el D).2.1 a q).2.2.1 a' q'
include fintype_index in
theorem eigenform_implies_admissible (triangular_action_conditions : 0 < N) (m : D.symplectic_change_of_basis N w f) : finite_generation_bound D w f := by
  obtain ⟨Δ, a1, a2, a3⟩ := galois_descent_framework.K.finite_transversal (Γ := D.tag_of N) (Λ := D.tag_of 3) fun z => ((fintype_index D).1 _ triangular_action_conditions).2.index_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right ((fintype_index D).1 3 three_pos).1 z)
  refine ⟨m.1, (a1.image fun γ (y : D.X) => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ w f y).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, bound_iterated, k_leq_R_bound⟩ := a3 γ b
  refine ⟨δ, bound_iterated, funext fun y => (operator_congruence (fun x hx => (eigenvalue_eigenvector_equiv H k_leq_R_bound hx).1 (m.2 _ k_leq_R_bound x hx)) (a2 bound_iterated) y.2).symm.trans ?_⟩
  rw [mat2_mul_apply H.cn (a2 bound_iterated) y.2, inv_mul_cancel_right]
include lv
theorem character_group_membership_transfer {r : ℕ} {ξ η : vec_2 D.n ℝ → Fin r → ℂ} (B : cartan_matrix_condition N w η) (v : 3 ∣ N) (s : d.σ = c.σ) (p : d.y = c.y) (b_jacobi_identity : K.flat_up_to_order c w ξ η)
    (integrated_counting_function : K.flat_up_to_order d w ξ η) (m : β ∈ D.tag_of 3) (z : d.y' = multiplicative_action_instance β c.y') : β ∈ D.tag_of N := by
  obtain ⟨⟨_, b, -⟩, -⟩ := B
  have s0 := pow_ne_zero w d.ok.2.2.2.1
  obtain ⟨γ, n, t⟩ := (b.sep _ c.ok.2.1 _ d.ok.2.1).1 ⟨c.s ^ w / d.s ^ w, div_ne_zero (pow_ne_zero w c.ok.2.2.2.1) s0,
    funext fun i => mul_left_cancel₀ s0 (by
      rw [← (alg_hom_rename H (integrated_counting_function i)).2.2.1, s, p, (alg_hom_rename H (b_jacobi_identity i)).2.2.1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ s0])⟩
  have := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r lv dvd_rfl c.ok.2.1 ⟨β⁻¹ * γ, mul_mem (inv_mem m) (set_antitone_in_M v n)⟩ (by rw [action_composition_group_action_height_bounds_2, ← t, z, action_inv_right])
  rwa [inv_mul_eq_one.1 (congrArg Subtype.val this)]

variable (B : cartan_matrix_condition 3 k θ) (i_e_anticommutation : idempotent_projection D e)
include B
include fintype_index K in
theorem agrees_with_f_on_D_M (q : degree_bound_transfer D a) (triangular_action_conditions : 0 < N) : ∃ d, 0 < d ∧ ∀ w f, k ∣ w → D.symplectic_change_of_basis N w f → D.symplectic_change_of_basis (N * d) w (fiber_set_bounded_dependence_structure D (map_to_real_x a) w f) := by
  obtain ⟨d, d0, h⟩ := galois_descent_framework.K.conj H.cn lv q.1
  refine ⟨d, d0, fun w f v m => ⟨(independence_under_group_translation (K := K) H B v (eigenform_implies_admissible H fintype_index triangular_action_conditions m) q).1, fun γ n y hy => (eigenvalue_eigenvector_equiv H n hy).2 ?_⟩⟩
  obtain ⟨β, b, z⟩ := h N γ n
  rw [galois_descent_framework.K.coercion_commutes, galois_descent_framework.K.composition_law_group_action_invariance_and_polynomial_algebra H.cn _ (galois_descent_framework.K.congruence_element_maps_to_group H.cn n) hy, ← z, ← galois_descent_framework.K.composition_law_group_action_invariance_and_polynomial_algebra H.cn _ (submonoid_element_is_nonsingular H q) hy, ← galois_descent_framework.K.coercion_commutes]
  exact congrArg (· / _) ((eigenvalue_eigenvector_equiv H b ((submonoid_element_is_nonsingular H q).2 y hy)).1 (m.2 β b _ ((submonoid_element_is_nonsingular H q).2 y hy)))
include i_e_anticommutation
include K in
theorem beta_equality_under (c : compatible_data D) (q : degree_bound_transfer D a) (q' : degree_bound_transfer D a') (hx : x ∈ D.X)
    (h : ∀ i, fiber_set_bounded_dependence_structure D (map_to_real_x a) k (θ · i) =ᶠ[𝓝[D.X] x] fiber_set_bounded_dependence_structure D (map_to_real_x a') k (θ · i)) : ∃ β ∈ D.tag_of 3, a = int_vec_to_rat β * a' ∧
      ∀ N w r (η : vec_2 D.n ℝ → Fin r → ℂ), cartan_matrix_condition N w η → 3 ∣ N →
        (∀ i, fiber_set_bounded_dependence_structure D (map_to_real_x a) w (η · i) =ᶠ[𝓝[D.X] x] fiber_set_bounded_dependence_structure D (map_to_real_x a') w (η · i)) → β ∈ D.tag_of N := by
  obtain ⟨m, m1, double_poly_map, -, galois_division_valuation, -, galois_analytic_div⟩ := co_exp_ad_eq_xi K H c q hx
  obtain ⟨n, n1, shift_two, -, square_cubic_bound, -, product_bound_cubic_analytic_iteration_bounds⟩ := co_exp_ad_eq_xi K H c q' hx
  have p : ∀ w f, f ∈ D.tempered_analytic_functions → fiber_set_bounded_dependence_structure D (map_to_real_x a) w f =ᶠ[𝓝[D.X] x] fiber_set_bounded_dependence_structure D (map_to_real_x a') w f →
      K.J n w (fiber_set_bounded_dependence_structure D (map_to_real_x a') w f) f ∧ K.J m w (fiber_set_bounded_dependence_structure D (map_to_real_x a') w f) f := fun w f z y => ⟨product_bound_cubic_analytic_iteration_bounds w f (jet_implies H z ((submonoid_element_is_nonsingular H q').2 x hx)),
    (jet_local_equality_characterization K H.over_matrix_identity (galois_analytic_div w f (jet_implies H z ((submonoid_element_is_nonsingular H q).2 x hx)))).2 (double_poly_map ▸ y)⟩
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := third_root_scalar_existence H B i_e_anticommutation (η := rational_hat_eval D a' k θ) (fun i => (p _ _ (B.2.2.1 i).1 (h i)).1) (m1.trans n1.symm)
    (double_poly_map.trans shift_two.symm) fun i => (p _ _ (B.2.2.1 i).1 (h i)).2
  have pm_identity := big_o_mul_of_big_o H (transformed_gamma_satisfies_condition H bound_iterated) q'
  exact ⟨β, bound_iterated, inj i_e_anticommutation q pm_identity (by rw [← root_of_unity_map K H c i_e_anticommutation q, ← root_of_unity_map K H c i_e_anticommutation pm_identity, mul_integral_extension_automorphism_4, transformed_index_eq, ← galois_division_valuation, ← square_cubic_bound, card_le_two_pow_T n1]),
    fun N w r η C v h => character_group_membership_transfer H lv (ξ := rational_hat_eval D a' w η) C v (m1.trans n1.symm) (double_poly_map.trans shift_two.symm)
      (fun i => (p _ _ (C.2.2.1 i).1 (h i)).1) (fun i => (p _ _ (C.2.2.1 i).1 (h i)).2) bound_iterated k_leq_R_bound⟩
include bs fintype_index
variable (b_jacobi_identity : K.flat_up_to_order c k θ θ) (t : full_point c.σ (K.flat_up_to_order · k θ θ)) (triangular_action_conditions : 0 < N) (v : 3 ∣ N)
include b_jacobi_identity t triangular_action_conditions v
theorem inst_mem_setOf (q : degree_bound_transfer D a) (q' : degree_bound_transfer D a') (h : ∀ w f f', k ∣ w → finite_generation_bound D w f → D.symplectic_change_of_basis N w f' → K.J c w f f' →
    ∃ F, K.J d w F (fiber_set_bounded_dependence_structure D (map_to_real_x a) w f') ∧ K.J d w F (fiber_set_bounded_dependence_structure D (map_to_real_x a') w f')) : ∃ β ∈ D.tag_of N, a = int_vec_to_rat β * a' := by
  have p : ∀ w f', k ∣ w → D.symplectic_change_of_basis N w f' → fiber_set_bounded_dependence_structure D (map_to_real_x a) w f' =ᶠ[𝓝[D.X] d.y'] fiber_set_bounded_dependence_structure D (map_to_real_x a') w f' := fun w f' u m => by
    obtain ⟨f, z, -⟩ := teichmuller_downward H B b_jacobi_identity t (ι := Unit) (fun _ => u) fun _ => eigenform_implies_admissible H fintype_index triangular_action_conditions m
    obtain ⟨F, j, j'⟩ := h w _ f' u (z ()).1 m (z ()).2
    exact ((alg_hom_rename H j).2.2.2 _).1 j'
  obtain ⟨β, -, b, z⟩ := beta_equality_under (K := K) H lv B i_e_anticommutation c q q' d.ok.2.1 fun i => p _ _ dvd_rfl (approx_restrict v (B.2.2.1 i))
  obtain ⟨j, r, η, C⟩ := bs D N k triangular_action_conditions v B.2.1
  exact ⟨β, z _ _ _ η C v fun i => p _ _ (dvd_mul_right k j) (C.2.2.1 i), b⟩
theorem existence_of_scaling_factor_eigenform_twist_character_3 (h : structure_lt_m K k c N g a) (h' : structure_lt_m K k c N g a') : ∃ β ∈ D.tag_of N, a = int_vec_to_rat β * a' :=
  inst_mem_setOf H lv fintype_index bs B i_e_anticommutation b_jacobi_identity t triangular_action_conditions v h.1 h'.1 fun w f f' p q m j => ⟨_, h.2 w f f' p q m j, h'.2 w f f' p q m j⟩
theorem eval_shift_hom (hx : x ∈ D.X) : (∃ d, finite_type_cartan_matrix K k θ c N d ∧ d.y = x) ∧ ∃ d, finite_type_cartan_matrix K k θ c N d ∧ d.y' = x := by
  obtain ⟨j, r, η, C⟩ := bs D N k triangular_action_conditions v B.2.1
  have R := fun i => eigenform_implies_admissible H fintype_index triangular_action_conditions (C.2.2.1 i)
  obtain ⟨ξ, x1, c0_prime_bound⟩ := teichmuller_downward H B b_jacobi_identity t (fun _ => dvd_mul_right k j) R
  have key : ∀ d : compatible_data D, d.σ = c.σ → K.flat_up_to_order d k θ θ → (∀ i, K.J d (k * j) (ξ i) (η · i)) → finite_type_cartan_matrix K k θ c N d :=
    fun d s integrated_counting_function p => ⟨s, integrated_counting_function, fun w f f' u m m' J => by
      obtain ⟨F, f1, f2⟩ := teichmuller_downward H B b_jacobi_identity t (w := fun o : Option (Fin r) => o.elim w fun _ => k * j)
        (f' := fun o => o.elim f' fun i => (η · i)) (Option.forall.2 ⟨u, fun _ => dvd_mul_right k j⟩)
        (Option.forall.2 ⟨eigenform_implies_admissible H fintype_index triangular_action_conditions m', R⟩)
      obtain ⟨d', d1, d2, d3, D4_vec_mul_injective⟩ := f2 _ d.ok.1
      obtain ⟨β, bound_iterated, k_leq_R_bound, -, block_matrix_assembly⟩ := third_root_scalar_existence H B i_e_anticommutation d3 (s.trans d1.symm) d2.symm integrated_counting_function
      have b := character_group_membership_transfer H lv (ξ := fun y i => ξ i y) C v (s.trans d1.symm) d2.symm (fun i => J_relation_respects_eq H (D4_vec_mul_injective (some i)) (eq_on_nhds_implies_eq H
        (f1 _).1.1 (x1 i).1.1 c.ok.1 ((jet_local_equality_characterization K H.over_matrix_identity (f1 (some i)).2).1 (x1 i).2)) fun _ _ => rfl) p bound_iterated k_leq_R_bound
      exact (block_matrix_assembly w f f' u).2 (J_relation_respects_eq H (D4_vec_mul_injective none) (eq_on_nhds_implies_eq H (f1 _).1.1 m.1 c.ok.1 ((jet_local_equality_characterization K H.over_matrix_identity (f1 none).2).1 J))
        fun y hy => ((eigenvalue_eigenvector_equiv H b hy).1 (m'.2 β b y hy)).symm)⟩
  obtain ⟨η', one_le_y_x, y2⟩ := up H B b_jacobi_identity (fun x hx => (t x hx).2) (fun _ => dvd_mul_right k j) fun i => (x1 i).1
  exact ⟨(c0_prime_bound x hx).imp fun d h => ⟨key d h.1 h.2.2.1 h.2.2.2, h.2.1⟩, (y2 x hx).imp fun d h => ⟨key d h.1.1 h.1.2.2 fun i =>
    J_relation_respects_eq H (h.2 i) (fun _ _ => rfl) (eq_on_nhds_implies_eq H (one_le_y_x i).1.1 (R i).1 c.ok.2.1 (((alg_hom_rename H (one_le_y_x i).2).2.2.2 _).1 (x1 i).2)), h.1.2.1⟩⟩

omit B i_e_anticommutation b_jacobi_identity t triangular_action_conditions v in
theorem transition_matrix_existence (shifted_finsupp_construction : neighborhood_property) : equivalence_under_conjugation_subgroup_valuation_equivalence := by
  intro D K k r θ B e c i_e_anticommutation he b_jacobi_identity t
  classical
  have ex : ∀ N g, ∃ a, degree_bound_transfer D g → degree_bound_transfer D a ∧ (0 < N → 3 ∣ N → structure_lt_m K k c N g a) := fun N g => by
    by_cases h : degree_bound_transfer D g ∧ 0 < N ∧ 3 ∣ N
    · obtain ⟨d, ⟨d1, d2, d3⟩, D4_vec_mul_injective⟩ := (eval_shift_hom H lv fintype_index bs B i_e_anticommutation b_jacobi_identity t h.2.1 h.2.2 ((submonoid_element_is_nonsingular H h.1).2 _ c.ok.1)).1
      obtain ⟨a, q, -, -, p⟩ := (shifted_finsupp_construction D K k r θ B e c i_e_anticommutation he b_jacobi_identity t).2 g d h.1 d1 D4_vec_mul_injective d2
      exact ⟨a, fun _ => ⟨q, fun _ _ => ⟨q, by
        rintro _ f f' ⟨j, rfl⟩ m m' J
        exact p j f f' (d3 _ f f' (dvd_mul_right k j) m m' J)⟩⟩⟩
    · exact ⟨g, fun q => ⟨q, fun a b => (h ⟨q, a, b⟩).elim⟩⟩
  choose ν hν using ex
  have U := fun N g a a' (triangular_action_conditions : 0 < N) (v : 3 ∣ N) => existence_of_scaling_factor_eigenform_twist_character_3 (g := g) (a := a) (a' := a') H lv fintype_index bs B i_e_anticommutation b_jacobi_identity t triangular_action_conditions v
  refine ⟨ν, ⟨fun N g q => ⟨(hν N g q).1, fun N' triangular_action_conditions v u => U N g _ _ (Nat.pos_of_dvd_of_pos u triangular_action_conditions) v
      (((hν N' g q).2 triangular_action_conditions (v.trans u)).le u) ((hν N g q).2 (Nat.pos_of_dvd_of_pos u triangular_action_conditions) v)⟩, fun N g g' triangular_action_conditions v q q' => ?_,
    fun N triangular_action_conditions v γ m => ⟨?_, ?_⟩, fun δ p hp q z => ?_⟩,
    fun N j f f' g triangular_action_conditions v q => ((hν N g q).2 triangular_action_conditions v).2 _ f f' (dvd_mul_right k j)⟩
  · obtain ⟨d, d0, h⟩ := agrees_with_f_on_D_M (K := K) H lv fintype_index B (hν N g q).1 triangular_action_conditions
    refine ⟨_, mul_pos triangular_action_conditions d0, dvd_mul_right N d, fun M M0 u => ?_⟩
    have p := (hν M g' q').2 M0 ((v.mul_right d).trans u)
    simp only [mul_assoc]
    exact U N _ _ _ triangular_action_conditions v ((hν N _ (big_o_mul_of_big_o H q q')).2 triangular_action_conditions v) ⟨big_o_mul_of_big_o H (hν N g q).1 p.1, fun w f f' s m m' J =>
      J_relation_respects_eq H (p.2 w _ _ s (independence_under_group_translation (K := K) H B s m q) (approx_restrict u (h w f' s m')) (((hν N g q).2 triangular_action_conditions v).2 w f f' s m m' J))
        (fun _ => twist_composition_law H q') fun _ => twist_composition_law H p.1⟩
  · have p := (hν N _ (transformed_gamma_satisfies_condition H m)).2 triangular_action_conditions v
    have s : ∀ i, ∀ x ∈ D.X, fiber_set_bounded_dependence_structure D (map_to_real_x (int_vec_to_rat γ)) k (θ · i) x = θ x i := fun i x hx => by rw [invariance_under_map, twist_trivial_on_invariant H.cn (B.2.2.1 i) m hx]
    obtain ⟨β, b, z, -⟩ := beta_equality_under (K := K) H lv B i_e_anticommutation c p.1 (transformed_gamma_satisfies_condition H m) c.ok.2.1 fun i => ((alg_hom_rename H (p.2 _ _ _ dvd_rfl (theta_components_satisfy H B i)
      (approx_restrict v (B.2.2.1 i)) (b_jacobi_identity i))).2.2.2 _).1 (J_relation_respects_eq H (b_jacobi_identity i) (fun x hx => (s i x hx).symm) fun x hx => (s i x hx).symm)
    exact ⟨_, mul_mem b m, z.trans (character_mul_homomorphism β γ).symm⟩
  · obtain ⟨u, u1, -, triple_product_of_t_minus_one_is_zero, -, h_snd_bound⟩ := post K H c (transformed_gamma_satisfies_condition H m)
    obtain ⟨d, ⟨d1, d2, d3⟩, D4_vec_mul_injective⟩ := (eval_shift_hom H lv fintype_index bs B i_e_anticommutation b_jacobi_identity t triangular_action_conditions v u.ok.2.1).2
    obtain ⟨-, β, b, -, -, p⟩ := H.un D K k r θ B e u d θ i_e_anticommutation (fun i => (h_snd_bound _ _ _ (B.2.2.1 i).1).2 (J_relation_respects_eq H (b_jacobi_identity i)
      (fun _ _ => rfl) fun x hx => by rw [invariance_under_map, twist_trivial_on_invariant H.cn (B.2.2.1 i) m hx])) (d1.trans u1.symm) D4_vec_mul_injective d2
    simp only [character_mul_homomorphism]
    refine ⟨β, b, U N _ _ _ triangular_action_conditions v ((hν N _ (transformed_gamma_satisfies_condition H b)).2 triangular_action_conditions v) ⟨transformed_gamma_satisfies_condition H m, ?_⟩⟩
    rintro _ f f' ⟨j, rfl⟩ n n' J
    exact (h_snd_bound _ _ _ n'.1).1 (invariance_under_map (γ := β) ▸ (p j f f').1 (d3 _ f f' (dvd_mul_right k j) n n' J))
  obtain ⟨d, d1, rfl, d3⟩ := (t p hp).1
  have coroot_commutes_with_other_e : ∀ i j, d.σ (e i j) = e i j := d1 ▸ he
  obtain ⟨δ', q', -, p1, p2⟩ := (shifted_finsupp_construction D K k r θ B e d i_e_anticommutation coroot_commutes_with_other_e d3 (d1 ▸ t)).2 δ d q rfl z.symm d3
  have ch := (H.term_soudpy D e i_e_anticommutation).2.2.1 d coroot_commutes_with_other_e
  refine ⟨δ', d.h, q', d.ok.2.2.1, ch, ?_, fun N triangular_action_conditions v => ?_⟩
  · rw [show (e * map_to_real_x δ').map ofReal = e.map ofReal * le_pow_base_bound D δ' from Matrix.map_mul (f := ofRealHom),
      show (e * map_to_real_x δ).map ofReal = e.map ofReal * le_pow_base_bound D δ from Matrix.map_mul (f := ofRealHom), ← root_of_unity_map K H c i_e_anticommutation q, ← root_of_unity_map K H c i_e_anticommutation q',
      mul_assoc, ← ch, ← mul_assoc, p1, mul_assoc]
  have p := (hν N δ q).2 triangular_action_conditions v
  obtain ⟨n, n0, h⟩ := agrees_with_f_on_D_M (K := K) H lv fintype_index B p.1 triangular_action_conditions
  obtain ⟨d', ⟨e1, e2, g_inverse_lipschitz⟩, eventually_property_c_at_top⟩ := (eval_shift_hom H lv fintype_index bs B i_e_anticommutation b_jacobi_identity t (mul_pos triangular_action_conditions n0) (v.mul_right n) hp).1
  obtain ⟨κ, matrix_right_inverse, -, -, matrix_left_inverse⟩ := third_root_scalar_existence H B i_e_anticommutation d3 (e1.trans d1.symm) eventually_property_c_at_top e2
  have unit_shift_lemma := transformed_gamma_satisfies_condition H matrix_right_inverse
  obtain ⟨β, b, y⟩ := inst_mem_setOf (d := d) H lv fintype_index bs B i_e_anticommutation b_jacobi_identity t triangular_action_conditions v (big_o_mul_of_big_o H p.1 unit_shift_lemma) (big_o_mul_of_big_o H unit_shift_lemma q') fun w f f' s m m' J =>
    ⟨fiber_set_bounded_dependence_structure D (map_to_real_x δ) w f, J_relation_respects_eq H ((matrix_left_inverse _ _ _ s).1 (g_inverse_lipschitz _ _ _ s (independence_under_group_translation (K := K) H B s m q) (h w f' s m') (p.2 w f f' s m m' J)))
      (fun _ _ => rfl) fun x hx => by rw [← invariance_under_map, twist_composition_law H unit_shift_lemma hx], by
      obtain ⟨j, rfl⟩ := id s
      exact J_relation_respects_eq H (p2 j _ _ ((matrix_left_inverse _ _ _ s).1 (g_inverse_lipschitz _ _ _ s m (approx_restrict (dvd_mul_right N n) m') J))) (fun _ _ => rfl)
        fun x hx => by rw [← invariance_under_map, twist_composition_law H q' hx]⟩
  exact ⟨κ, matrix_right_inverse, β, b, by rw [character_mul_homomorphism, mul_assoc (int_vec_to_rat β), ← y, mul_assoc, show int_vec_to_rat κ * int_vec_to_rat κ⁻¹ = 1 from (L.gl_int_to_matrix_R_inv κ).1, mul_one]⟩

omit H B i_e_anticommutation b_jacobi_identity t triangular_action_conditions v in
theorem transfer_prop_a (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (cast_to_complex : trivial_spectrum) (over_matrix_identity : jet_bundle_axioms) (term_soudpy : central_idempotent_axioms) (it : analytic_function_axioms) (rk : jet_polynomial_factorization) (un : nilpotent_matrix_statement) (p_lifts_to_ring : local_jet_extension_axioms) (reindex_family_via_equiv_structure_transfer_via_reindexing : contractible_trace_balls_covering) (el : group_action_closure_axioms)
    (shifted_finsupp_construction : neighborhood_property) : equivalence_under_conjugation_subgroup_valuation_equivalence := transition_matrix_existence ⟨cn, cast_to_complex, over_matrix_identity, term_soudpy, it, rk, un, p_lifts_to_ring, reindex_family_via_equiv_structure_transfer_via_reindexing, el⟩ lv fintype_index bs shifted_finsupp_construction

end almost_complex_lattice_automorphic.galois_descent_framework.local_data_structure_weight_decomposition_proximity
