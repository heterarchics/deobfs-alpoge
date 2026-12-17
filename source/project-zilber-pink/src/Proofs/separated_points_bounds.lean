import Proofs.quasi_triangle_packing
import Proofs.schwarz_lemma_monotonicity
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Filter Topology Asymptotics Metric almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open frobenius_lift_framework (integrated)
open W (derivation_as_end)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level proj_second_component inner_product_of_Z_up image_density_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition action_composition_group_action_height_bounds_2 gl_rep_one group_action_preserves_subset evaluation_map_well_defined zero_mem_V analytic_implies_continuous_galois_analytic_approximation)
open Z.covering_condition_weight_decomposition_proximity (gamma_in_level3_implies_L_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {c c' k : ℕ}
attribute [local irreducible] t_pow_r_eq coercion_difference matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up data_bundle_almost_complex_lattice_automorphic.twisted_determinant

theorem scaled_product_sum (j : ℕ) : ∃ (m : ℕ) (g : Fin j → ℂ), 0 < m ∧ m ^ 2 ≤ 2 * (j + 1) ∧ ∀ i, ‖g i‖ ≤ 2 * m ∧ ∀ i', i ≠ i' → 1 ≤ ‖g i - g i'‖ := by
  have a := Nat.sqrt_le j
  have b := Nat.lt_succ_sqrt j
  have k : ∀ {u v : ℕ}, u ≠ v → (1 : ℝ) ≤ |(u : ℝ) - v| := fun n => by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Int.natCast_inj.ne.2 n))
  refine ⟨j.sqrt + 1, fun i => ⟨(i % (j.sqrt + 1) : ℕ), (i / (j.sqrt + 1) : ℕ)⟩, Nat.succ_pos _,
    by nlinarith [sq_nonneg ((j.sqrt : ℤ) - 1)], fun i => ⟨(norm_le_abs_re_add_abs_im _).trans ((add_le_add
      ((Nat.abs_cast _).trans_le (Nat.cast_le.2 (Nat.mod_lt _ (Nat.succ_pos _)).le)) ((Nat.abs_cast _).trans_le
        (Nat.cast_le.2 (Nat.div_le_of_le_mul (i.2.trans b).le)))).trans_eq (two_mul _).symm), fun i' n => ?_⟩⟩
  by_cases e : i.1 % (j.sqrt + 1) = i'.1 % (j.sqrt + 1)
  · exact le_trans (by exact k fun z => n (Fin.ext (Nat.ext_div_mod z e))) (abs_im_le_norm _)
  · exact le_trans (by exact k e) (abs_re_le_norm _)

variable (cn : image_density_property) (norm_le_of_product_norm_le : domain_regular_axiom) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (N : seminorm_structure c D)
include cn norm_le_of_product_norm_le matrix_entry_bound_conjTranspose N
theorem seminorm_growth_bound {β : (Fin (derivation_as_end D) → ℂ) →L[ℂ] vec_2 D.n ℂ} {χ} (hy : y ∈ D.X) (h : matrix_determinant_diophantine_approximation.matrix_inverse_data c' D 1 y β χ) {F : vec_2 D.n ℝ → ℂ} (m : F ∈ D.tempered_analytic_functions)
    {B : ℝ} (b : ∀ x ∈ D.X, W.p_adic_norm_formula D (k + 1) F x ≤ B) (o : integrated D F y (k + 1)) {a : Fin (derivation_as_end D) → ℂ} (ha : ‖a‖ < 1) :
    W.p_adic_norm_formula D (k + 1) F (χ a) ≤ B * (2 ^ c * ‖a‖) ^ (k + 1) := by
  obtain ⟨ch, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, mG, gb_result⟩ : ∃ G ∈ symplectic_family_condition D, ∀ x, G x = D.twisted_determinant (proj_second_component D y) x ^ (k + 1) / √(inner_product_of_Z_up D y ^ (k + 1)) :=
    ⟨_, (symplectic_family_condition D).smul_mem ((symplectic_family_condition D).pow_mem (evaluation_map_well_defined cn _) _) _, fun _ => inv_mul_eq_div _ _⟩
  obtain ⟨φ, d, e⟩ := ((norm_le_of_product_norm_le D y hy).1 _).1 ((symplectic_family_condition D).mul_mem m mG).1
  have extended_sum_with_sigma := fun a q => (h.pt a q).1.1
  have dl : ∀ a ∈ ball 0 1, coercion_difference D y (χ a) ≤ ‖a‖ ^ 2 := fun a q => by
    simpa only [h.surj_onto_image.1, zero_sub, norm_neg] using ((h.pt 0 (mem_ball_self one_pos)).2.2 a q).2
  have fiber_norm_scaling : ∀ x ∈ D.X, W.p_adic_norm_formula D (k + 1) F x = ‖F x * G x‖ * √(t_pow_r_eq D x y ^ (k + 1)) := fun x q => by
    have := (kernel_coefficient_norm_identity (k := k + 1) cn norm_le_of_product_norm_le (one_mem _) q hy).2
    rw [inv_one, gl_rep_one, witt_vector_twist, show integer_cast_bound_at_level D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one] at this
    rw [← this, gb_result, ← mul_assoc, ← norm_mul, mul_assoc, div_mul_div_cancel₀ (ofReal_ne_zero.2
      (Real.sqrt_pos.2 (pow_pos (g y hy).1 _)).ne'), div_self (pow_ne_zero _ ((norm_le_of_product_norm_le D y hy).2.2.1 x q).2.1), mul_one, W.p_adic_norm_formula]
  obtain ⟨s, s0, hs⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.pos_def_lower_bound_bilinear_symplectic_bounds (kernel_posDef hy)
  have is_special_vector_id : (fun a => χ a - y) =O[𝓝 0] fun a : Fin (derivation_as_end D) → ℂ => a - 0 := .of_bound √s⁻¹
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun a q => (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
      rw [mul_pow, Real.sq_sqrt (by positivity), sub_zero, le_inv_mul_iff₀ s0]; exact (hs _).trans (dist_quadratic_form.symm.trans_le (dl a q))))
  have linear_map_algebraic_identities := (IsBigO.comp_tendsto (hasDeriv_mul o (hasDeriv_zero_of_continuous (analytic_implies_continuous_galois_analytic_approximation ch mG.1 y hy))) (tendsto_nhdsWithin_iff.2
    ⟨tendsto_sub_nhds_zero_iff.1 (is_special_vector_id.trans_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)),
      mem_of_superset (ball_mem_nhds 0 one_pos) extended_sum_with_sigma⟩)).trans (is_special_vector_id.norm_norm.pow (k + 1))
  have z : F (χ 0) * G (χ 0) = 0 := linear_map_algebraic_identities.eq_zero_imp.self_of_nhds (by simp)
  have := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun a => F (χ a) * G (χ a)) (n := k) (R₂ := B * (2 ^ c) ^ (k + 1))
    ((d.comp β.differentiableOn fun a q => ⟨_, extended_sum_with_sigma a q, (h.pt a q).2.1⟩).congr fun a q =>
      (e _ (extended_sum_with_sigma a q)).trans (congrArg φ (h.pt a q).2.1)) (fun a q => by
      have r := N _ (extended_sum_with_sigma a q) y hy
      rw [z, mem_closedBall_zero_iff]
      refine (le_mul_of_one_le_right (norm_nonneg _) ((one_le_pow₀ (n := k + 1) (r.2.2.1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (dist_nonneg_quadratic_form_packing_bounds hy)) (show _ ≤ 2 by
          linarith [dl a q, pow_le_one₀ (n := 2) (norm_nonneg a) (mem_ball_zero_iff.1 q).le]) c) r.1.le))).trans
        ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right (pow_le_sqrt_pow r.1.le (N.entry_le_one (extended_sum_with_sigma a q) hy))
          (by positivity))))).trans ?_
      rw [← mul_assoc, ← fiber_norm_scaling _ (extended_sum_with_sigma a q)]
      exact mul_le_mul_of_nonneg_right (b _ (extended_sum_with_sigma a q)) (by positivity))
    (by
      simp only [z, sub_zero (_ : ℂ)]
      exact linear_map_algebraic_identities.trans_isLittleO ((isLittleO_pow_pow k.lt_succ_self).comp_tendsto (tendsto_norm_sub_self 0)))
    (mem_ball_zero_iff.2 ha)
  have q := extended_sum_with_sigma a (mem_ball_zero_iff.2 ha)
  rw [z, dist_zero_right, dist_zero_right, div_one, mul_assoc, ← mul_pow] at this
  exact (fiber_norm_scaling _ q).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2
    (pow_le_one₀ (N _ q y hy).1.le (N.entry_le_one q hy)))).trans this)

theorem sup_of_scaled_elements (c0 : 0 < c) (T : auxiliary_data_weight_decomposition_proximity c' D) (c1 : 0 < c') {Γ : Subgroup (gl_int D.n)} (le : Γ ≤ D.tag_of 3) {ι : Type} [Fintype ι]
    {P : ι → vec_2 D.n ℝ} (hP : ∀ i, P i ∈ D.X) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1)
    (sep : ∀ i j, ∀ γ ∈ Γ, coercion_difference D (P i) (multiplicative_action_instance γ (P j)) < δ → i = j ∧ γ = 1) (matrix_right_inverse : c * c' * 2 ≤ k)
    (matrix_left_inverse : 2 * (c' * 2 ^ c') * c' ≤ (k / 4 : ℕ) * δ) : ∃ f : ι → vec_2 D.n ℝ → ℂ, (∀ i, lie_adjugation_intertwining.modular_form_transforms D Γ k (f i)) ∧ ∀ a : ι → ℂ,
      (∀ x ∈ D.X, W.p_adic_norm_formula D k (fun x => ∑ i, a i * f i x) x ≤ ‖a‖ * (c' * 2 ^ c')) ∧
        ∀ i, ‖a i‖ ≤ W.p_adic_norm_formula D k (fun x => ∑ i, a i * f i x) (P i) + ‖a‖ / 2 := by
  classical
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  replace T := fun R k s x a b c => T (ι × Γ) (fun q => multiplicative_action_instance q.2.1⁻¹ (P q.1)) δ R k s x a d0 d1 b c fun q =>
    ⟨group_action_preserves_subset (gamma_in_level3_implies_L_property (inv_mem (le q.2.2))) (hP _), fun q' n => not_lt.1 fun l => by
      rw [← dist_invariant_under_isometry cn (gamma_in_level3_implies_L_property (le q.2.2)), ← action_composition_group_action_height_bounds_2, ← action_composition_group_action_height_bounds_2, mul_inv_cancel, gl_rep_one] at l
      obtain ⟨a, b⟩ := sep _ _ _ (mul_mem q.2.2 (inv_mem q'.2.2)) l
      exact n (Prod.ext a (Subtype.ext (mul_inv_eq_one.1 b)))⟩
  have c2 : (1 : ℝ) ≤ c' := Nat.one_le_cast.2 c1
  have germ_valuation_axioms := one_le_mul_of_one_le_of_one_le c2 (one_le_pow₀ (n := c') one_le_two)
  have derivation_vanishes_on_k0 : c' ≤ k := le_trans (by nlinarith) matrix_right_inverse
  have k_leq_R_bound : c' * (1 + 1 / (k * δ)) ^ c' ≤ c' * 2 ^ c' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
    linarith [div_le_one_of_le₀ ((one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two germ_valuation_axioms) c2).trans
      (matrix_left_inverse.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.div_le_self 4)) d0.le))) (by positivity)]) _) (by positivity)
  refine ⟨_, fun i => final_property cn norm_le_of_product_norm_le matrix_entry_bound_conjTranspose N c0 le (hP i) matrix_right_inverse ((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
    T 0 (c' * 2) s _ zero_mem_V le_rfl (by omega) fun _ _ => dist_nonneg_quadratic_form_packing_bounds zero_mem_V).prod_factor i), fun a => ?_⟩
  let t := fun x (q : ι × Γ) => a q.1 * witt_vector_twist k (P q.1) q.2.1 x * (√(inner_product_of_Z_up D x ^ k) : ℝ)
  have twisted_coeval_term : ∀ x ∈ D.X, ∀ q, ‖t x q‖ = ‖a q.1‖ * √(t_pow_r_eq D x (multiplicative_action_instance q.2.1⁻¹ (P q.1)) ^ k) := fun x m q => by
    rw [← (kernel_coefficient_norm_identity cn norm_le_of_product_norm_le (le q.2.2) m (hP _)).2, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  have monomial_eval_polynomial_representation_degree : ∀ x ∈ D.X, ∀ (R : ℝ) (s : Finset (ι × Γ)), 0 ≤ R → (∀ q ∈ s, R ≤ coercion_difference D x (multiplicative_action_instance q.2.1⁻¹ (P q.1))) →
      ∑ q ∈ s, ‖t x q‖ ≤ ‖a‖ * (c' * 2 ^ c' / (1 + R / c') ^ (k / 4)) := fun x m R s r l =>
    (Finset.sum_le_sum fun q _ => (twisted_coeval_term x m q).trans_le (mul_le_mul_of_nonneg_right (norm_le_pi_norm a _)
      (Real.sqrt_nonneg _))).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left ((T R k s x m r derivation_vanishes_on_k0 l).trans
        (div_le_div_of_nonneg_right k_leq_R_bound (by positivity))) (norm_nonneg _)))
  have hs : ∀ x ∈ D.X, ∃ S, HasSum (t x) S ∧ W.p_adic_norm_formula D k (fun x => ∑ i, a i * ∑' γ : Γ, witt_vector_twist k (P i) γ.1 x) x = ‖S‖ := fun x m => by
    have := Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) fun s => monomial_eval_polynomial_representation_degree x m 0 s le_rfl fun _ _ => dist_nonneg_quadratic_form_packing_bounds m)
    refine ⟨_, this.hasSum, ?_⟩
    rw [this.tsum_prod, tsum_fintype]
    simp only [t, tsum_mul_right, tsum_mul_left, ← Finset.sum_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), W.p_adic_norm_formula]
  refine ⟨fun x m => ?_, fun i => ?_⟩
  · obtain ⟨S, h, e⟩ := hs x m
    exact e.trans_le (count_in_set h fun s => (monomial_eval_polynomial_representation_degree x m 0 s le_rfl fun _ _ => dist_nonneg_quadratic_form_packing_bounds m).trans_eq (by simp))
  obtain ⟨S, h, e⟩ := hs _ (hP i)
  have r1 : ‖t (P i) (i, 1)‖ = ‖a i‖ := by
    have := (N _ (hP i) _ (hP i)).2.2.1
    rw [distance_self_zero_quadratic_form_packing_bounds, add_zero, one_pow, mul_one] at this
    rw [twisted_coeval_term _ (hP i), OneMemClass.coe_one, inv_one, gl_rep_one, (N.entry_le_one (hP i) (hP i)).antisymm this, one_pow, Real.sqrt_one, mul_one]
  have := count_in_set (B := ‖a‖ / 2) (hasSum_ite_sub_hasSum h (i, 1)) fun s => by
    rw [← Finset.sum_erase (a := (i, 1)) _ (by simp), Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
    refine (monomial_eval_polynomial_representation_degree _ (hP i) δ _ d0.le fun q m => not_lt.1 fun l => ?_).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq
      (mul_one_div _ _))
    · obtain ⟨a, b⟩ := sep _ _ _ (inv_mem q.2.2) l
      exact Finset.ne_of_mem_erase m (Prod.ext a.symm (Subtype.ext (inv_eq_one.1 b)))
    · rw [div_le_div_iff₀ (by positivity) two_pos, one_mul]
      refine le_trans ?_ (one_add_mul_le_pow (le_trans (by norm_num) (div_nonneg d0.le c'.cast_nonneg)) _)
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < c')).2 matrix_left_inverse, mul_div_assoc ((k / 4 : ℕ) : ℝ) δ c']
  rw [e, ← r1]
  linarith [norm_sub_norm_le (t (P i) (i, 1)) S, norm_sub_rev S (t (P i) (i, 1))]

omit N in
theorem dimension_bound_from_chart_and_distortion (nu : ackermann_growth_bounds_3) (ta : sum_decay_bound) (chart_existence_from_domain_regular : self_referential_bounded_existence_a) : dimension_bound_statement := fun n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₁, p1, chart_existence_from_domain_regular⟩ := chart_existence_from_domain_regular n
  obtain ⟨c₂, p2, ta⟩ := drop_prefix_x ta n
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, fun D Γ M Z Ξ l lv tail_span j k hk => ?_⟩
  have N : seminorm_structure c₀ D := fun x a y b => let ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, _⟩ := nu D l x a y b
    ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, ((norm_le_of_product_norm_le D y b).2.2.1 x a).2.2.1, u4⟩
  have extended_sum_with_sigma := fun y : Ξ => (tail_span y y.2).1
  have : ∀ y : Ξ, ∃ β χ, matrix_determinant_diophantine_approximation.matrix_inverse_data c₁ D 1 y.1 (d := derivation_as_end D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := chart_existence_from_domain_regular D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, extended_sum_with_sigma y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := scaled_product_sum j
  have kappa_injective : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have matrix_right_inverse : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans kappa_injective
  have matrix_left_inverse : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) kappa_injective)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) matrix_right_inverse)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have double_poly_map : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have germ_valuation_axioms := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have edge_valuation_dichotomy : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, h_lam_eq_3⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) germ_valuation_axioms) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (derivation_as_end D) → Fin j) → Fin (derivation_as_end D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have pi_type_subset := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, coercion_difference D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).surj_onto_image.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (derivation_as_end D) → Fin j)) (n := Ξ.card * j ^ good_dim D.L D.y₀) (by simp)).symm
  obtain ⟨f, theta_specialization, hf⟩ := sup_of_scaled_elements cn norm_le_of_product_norm_le matrix_entry_bound_conjTranspose N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => pi_type_subset _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have property_N := gamma_in_level3_implies_L_property (lv.2.2.2 q)
      have t1 := N.f_j_in_trivial_submodule (z := multiplicative_action_instance γ y') (extended_sum_with_sigma y) (pi_type_subset y I) ((dl y I).trans e1)
      have t2 := N.f_j_in_trivial_submodule (z := multiplicative_action_instance γ y') (pi_type_subset y I) (group_action_preserves_subset property_N (pi_type_subset y' I')) (l.le.trans (d1.trans e1))
      rw [dist_invariant_under_isometry cn property_N, (N _ (extended_sum_with_sigma y') _ (pi_type_subset y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (tail_span y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (dist_quadratic_form.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) edge_valuation_dichotomy) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [gl_rep_one, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) matrix_right_inverse (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have double_submodule_via_product : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [h_lam_eq_3]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 matrix_left_inverse) (by positivity))
  refine ⟨f, theta_specialization, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((seminorm_growth_bound cn norm_le_of_product_norm_le matrix_entry_bound_conjTranspose N (extended_sum_with_sigma _) (ch _) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sum_preserves_S _ fun i => (symplectic_family_condition D).smul_mem (theta_specialization i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
