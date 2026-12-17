import Proofs.iterate_factorial_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition valuation_embedding_lifting
open frobenius_lift_framework (graded_structure)
open algebraic_group_decomposition.differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2)
open LT.A (fixed_weight_structure)
open fast_growing_bounds_algebraic.algebraic_group_decomposition (tower_base_case_bounds exists_bound_for_factorial_invertibility exists_bound_for_two_properties reduce_mod_p_from_bounded_denominators inverse_matrix_localization_bound exists_separating_weight_vector exists_nonvanishing_exponent_vector Q_bounded_denominators inverse_Q_bounded_denominators projection_bounded_denominators)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.norm_bound_via_real_span (w : loc_global_hypotheses) : fast_growing_bounds_algebraic.algebraic_group_decomposition.bounded_prime_existence (fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure · 31) heat_kernel_expansion rfl := fun D C g _ R₀ norm_bound_hyp => by
  have hT := tower_base_case_bounds norm_bound_hyp.1
  have option_degree_weight := trivial_proposition_congruence_adic_lifting w
  classical
  obtain ⟨-, u, al, -⟩ := g.approximation_main_estimate
  replace u := (isUnit_iff_isUnit_det _).1 u
  obtain ⟨⟨c, _, hc⟩, c₀, _, h₀⟩ := inverse_matrix_localization_bound w norm_bound_hyp.2.2.1.1 (by omega) norm_bound_hyp.2.2.2
  refine ⟨∑ s, c s + c₀ + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT norm_bound_hyp
  refine And.right (a := True) ⟨trivial, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : sq_matrix D.n e.W, P.map (option_eval_selector e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (local_embedding_injective _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (inv_map_ring_hom v (option_eval_selector e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.sigma_on_W = P := Matrix.ext fun i j => local_embedding_injective _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k left_kernel_of_one_minus_eps hx => ?_⟩
  choose z hz using fun i => (option_degree_weight.2 p e.toLoc (by omega)).1 _ k (galois_fixed_matrix_vector_product f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := proportional_entries_from a_le_t_minus_invR_times_J_t_eq_one (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => conjugate_fixed_by_galois u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact inner_product_identity.2 fun i j h => by simp [left_kernel_of_one_minus_eps σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show unit_conjugate (int_to_rat_coe (θ *ᵥ fun i => z i)) = le_pow_base_bound θ *ᵥ fun i => z i from funext fun i => by simp [unit_conjugate, int_to_rat_coe, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = option_eval_selector e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, phi_mul_vec_compat]
    by_cases h : i ∈ J <;> simp [h, option_eval_selector]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨galois_fixed_matrix_vector_product ((inv_map_ring_hom v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.p_adic_norm_formula (w : loc_global_hypotheses) : fast_growing_bounds_algebraic.algebraic_group_decomposition.bounded_prime_existence (fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure · 32) m_def_14 rfl := fun D C g s R₀ norm_bound_hyp => by
  have hT := tower_base_case_bounds norm_bound_hyp.1
  have product_height := all_data_admit_good_polynomial_valuation_embedding_lifting_3
  have pp := galois_fixed_matrix_factorization_from_countable_subfield a_le_t_minus_invR_times_J_t_eq_one
  obtain ⟨c, _ : c ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 31, c0, ap⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.norm_bound_via_real_span w D C g s R₀ norm_bound_hyp
  have m := product_height D C g
  obtain ⟨c', _, -, parameterized_level_map⟩ := exists_bound_for_two_properties m.σ norm_bound_hyp.2.2.1 hT.1
  refine ⟨c + c' + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT norm_bound_hyp
  refine And.right (a := True) ⟨trivial, fun p _ e eg o ν z k frobenius_lift_degree_bound_result => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, val_in_ring_of_int⟩ := ap p e eg (by omega)
  subst eg
  change main_structure_graded_algebra_evaluation_complex D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, index_map_apply, r⟩ := p_adic_main_theorem m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := prime_power_vanishing w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.lift_mul_invariance fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, one_le_y_x, y2, -, h_zero_set_cover⟩ := algebraic_group_decomposition.unit_separated_ring.at_4 (H := e.H₀)
    (parameterized_level_map c' le_rfl _ (factorial_unit_in_local_ring h.hp (by omega) (twisted_discriminant (eq_locus_regularity_and_adic_completeness e.sigma_on_W (w.2 p e.toLoc).2.1.1 h.exists_compl_x).1))).1
  obtain ⟨a, x, embed_single_coord, hx⟩ := val_in_ring_of_int {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).char_zero_cancellation q, (m.sj σ).nonzero_weight_reflects_from_H0 q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have action_preserves_C : ∀ f : e.W →+* ℂ, f ∘ x ∈ kernel_zero_submodule e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, valuation_embedding_lifting.property_z_monotone_in_R e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (map_ad_map f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = valuation_embedding_lifting.property_z_monotone_in_R e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := rational_root_bound m.σ (action_preserves_C f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := exists_units_with_galois_and_divisibility (Set.finite_range _) ρ r e.sigma_on_W (option_eval_selector e.toLoc) (fun x => ((trivial_proposition_congruence_adic_lifting w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (map_ad_map e.sigma_on_W x) _ _).symm.trans (by
      rw [show e.sigma_on_W ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (option_eval_selector e.toLoc)) j).trans ((m.sj σ).matrix_eq_entrywise (action_preserves_C _) q)
      rw [index_map_apply σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (option_eval_selector e.toLoc) ∘ x) =
        e.P₀ *ᵥ (option_eval_selector e.toLoc ∘ x) from
        (phi_mul_vec_compat σ.toRingHom e.P₀ (option_eval_selector e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) embed_single_coord.symm).trans (.trans (funext fun i => by
          simp [unit_conjugate, int_to_rat_coe]) embed_single_coord)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (map_ad_map (H := e.H₀) (Subring.subtype _) y) i i
        rw [one_le_y_x, map_apply, diagonal_apply_eq] at this
        rw [local_embedding_injective _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.ad_subtractive_simultaneous_diagonalization_lie, ad_formula_weight_support_and_adic_conditions]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((h_zero_set_cover i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν frobenius_lift_degree_bound_result
  have h_solution_bundle : ∀ v, (P * diagonal_torus_element_root_group_frobenius e.H₀ v * P').map (option_eval_selector e.toLoc) = e.P₀ * (diagonal_torus_element_root_group_frobenius e.H₀ v).map (option_eval_selector e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, sum_bounded_by_next_growth⟩ := pp D p e.w ((P * diagonal_torus_element_root_group_frobenius e.H₀ v * P').map (option_eval_selector e.toLoc)) ((P * diagonal_torus_element_root_group_frobenius e.H₀ v⁻¹ * P').map (option_eval_selector e.toLoc)) D.y₀
    m.tower_one_lower_bound.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [h_solution_bundle, commutes_with_ring_hom_valuation_embedding_lifting_3, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, algebraic_group_decomposition.differential_order.diagonal_is_weyl_group_element, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [h_solution_bundle, h_solution_bundle, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, algebraic_group_decomposition.differential_order.diagonal_inv, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [h_solution_bundle]
      refine conjugate_fixed_by_galois u σ.toRingHom ?_
      rw [diagonal_torus_element_root_group_frobenius, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact inner_product_identity.2 fun i j q => by rw [index_map_apply σ i j q]; exact v2 σ _)
    (by
      have := (m.eval_shift_hom (e.P₀⁻¹ *ᵥ unit_conjugate D.y₀)).1 (by
        rw [pi]; exact L.lie_algebra_galois_descent.2 fun φ => L.toR_mem_span_toR.1 m.tower_one_lower_bound.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [h_solution_bundle, commutes_with_ring_hom_valuation_embedding_lifting_3, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [diagonal_torus_element_root_group_frobenius, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, algebraic_group_decomposition.differential_order.prod_pow_units_at_zero_equals_one, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, sum_bounded_by_next_growth, by rw [t1, h_solution_bundle, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => algebraic_group_decomposition.differential_order.prod_pow_units_single v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (index_map_apply σ)⟩⟩
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.opaque_relation_index_33 (w : loc_global_hypotheses) : fast_growing_bounds_algebraic.algebraic_group_decomposition.bounded_prime_existence (fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure · 33) F_divisibility_and_fixed_point_condition rfl := fun D C g s R₀ norm_bound_hyp => by
  have hT := tower_base_case_bounds norm_bound_hyp.1
  have product_height := all_data_admit_good_polynomial_valuation_embedding_lifting_3
  obtain ⟨c, _ : c ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 32, c0, fiber_norm_scaling⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.p_adic_norm_formula w D C g s R₀ norm_bound_hyp
  have m := product_height D C g
  obtain ⟨ν₁, _, h₁⟩ := exists_separating_weight_vector norm_bound_hyp.weight_function_sieve_bilinear_intersection_axioms hT.1 g.hH.1
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT norm_bound_hyp
  refine And.right (a := True) ⟨trivial, fun p _ e eg o F etale_and_subring => ?_⟩
  replace fiber_norm_scaling := fiber_norm_scaling p e eg (by omega)
  subst eg
  change main_structure_graded_algebra_evaluation_complex D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := prime_power_vanishing w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), matrix_to_complex e (a * b) = matrix_to_complex e a * matrix_to_complex e b :=
    fun a b => Matrix.map_mul (f := option_eval_selector e.toLoc)
  have q : intertwining_matrix_structure_valuation_embedding_lifting e.H e.H₀ (matrix_to_complex e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, etale_and_subring.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := etale_and_subring.sec
      exact ⟨(e.P₀⁻¹ * matrix_to_complex e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (option_eval_selector e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (kernel_zero_submodule e.H).comap (matrix_to_complex e F).mulVecLin)).2 ?_
        (L.span_rational_characterization.2 (L.lie_algebra_galois_descent.1 ((m.eval_shift_hom x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = unit_conjugate (int_to_rat_coe a)) (etale_and_subring.fr.2.2 a b)⟩
  obtain ⟨V, index_map_apply⟩ := q.index_map_apply
  have one : ∀ k ν (z : e.Wˣ), e.sigma_on_W z = z → ∃ θ v, (∀ k, e.sigma_on_W (v k).1 = v k) ∧ matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ transpose_2 θ D.y₀ = D.y₀ ∧
      matrix_to_complex e F * le_pow_base_bound θ = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (prod_pow_units v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift index_map_apply ν
    obtain ⟨θ, v, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := fiber_norm_scaling ν z k f
    refine ⟨θ, fun k => prod_pow_units v (V k), fun k => phi_fixes_construction_units a_le_t_minus_invR_times_J_with_Q _, a1, a2, ?_, fun i => by rw [unit_product_matrix_commute, dotProduct_mulVec]; exact (ackermann_bound_by_A _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (le_pow_base_bound θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v) = _ from commutes_with_ring_hom_valuation_embedding_lifting_3 (option_eval_selector e.toLoc) v, show matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H fun k => prod_pow_units v (V k)) = _ from commutes_with_ring_hom_valuation_embedding_lifting_3 (option_eval_selector e.toLoc) _,
      index_map_apply.diagonal_torus_element_root_group_frobenius, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [prod_pow_units, map_prod, map_zpow]
  have poly_size_bound : ∀ v, (∀ k, e.sigma_on_W (v k).1 = v k) → diagonal_torus_element_root_group_frobenius e.H v ∈ fixed_torus_set e := fun v f => ⟨algebraic_group_decomposition.differential_order.mem_torus_iff_diagonal.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (commutes_with_ring_hom_valuation_embedding_lifting_3 _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := algebraic_group_decomposition.differential_order.mem_torus_iff_diagonal.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ fixed_torus_set e, matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ transpose_2 θ D.y₀ = D.y₀ ∧ matrix_to_complex e F * le_pow_base_bound θ = matrix_to_complex e (t' * F) ∧
      has_relatively_compact_range p k t' (diagonal_torus_element_root_group_frobenius e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ ⟨θ', t', bound_iterated, ⟨d', k_leq_R_bound, card_le_two_pow_T⟩, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 bound_iterated.1, by rw [Matrix.map_mul, a1.2, bound_iterated.2]⟩, ⟨_, a2.mul_left k_leq_R_bound, K.mul_integral_extension_automorphism_3 a3 card_le_two_pow_T⟩,
          by rw [hom_composition_action, block_matrix_assembly, a_le_t_minus_invR_times_J_with_Q], by rw [K.mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, ackermann_bound_by_A, cm, Matrix.mul_assoc, le_two_pow_T, ← cm, Matrix.mul_assoc],
          algebraic_group_decomposition.differential_order.diagonal_mul_2 v v' ▸ block_diagonal_map_mul iterate_ack_four_le_ack_six poly_struct_invariance⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, poly_size_bound v a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, fun i j => by
        rw [diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [prod_pow_units] using ackermann_bound_by_A i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := one k (Pi.single r 1) (v r) (by
      simpa [diagonal_torus_element_root_group_frobenius, hi, algebraic_group_decomposition.differential_order.prod_pow_units_single] using congrFun₂ b i i)
    exact ⟨θ, _, poly_size_bound v' a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, diagonal_sub, diagonal_apply, algebraic_group_decomposition.differential_order.prod_pow_const_eq_dot]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (ackermann_bound_by_A i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => prod_pow_units v (e.H.wt i), ⟨a2, a3, etale_and_subring.fr.1, a_le_t_minus_invR_times_J_with_Q.trans (cm _ _), fun i j b => h.lift_mul_invariance fun t => (h.mem _).1 ?_
    ((unit_difference_is_unit h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, algebraic_group_decomposition.differential_order.prod_pow_units_at_zero_equals_one],
    fun i => ⟨i, phi_fixes_construction_units a1 _, rfl⟩⟩, fun i => phi_fixes_construction_units a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (ackermann_bound_by_A i).sub (ackermann_bound_by_A j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))
end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
