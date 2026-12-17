import Proofs.teichmuller_conjugacy_sigma
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order IsLocalRing
open frobenius_lift_framework (graded_structure)
open filtration_structure_module_map_teichmuller_2 (bounded_degree_condition_witness_weighted_valuation)
variable {n l : ℕ} {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ bound_3 t : sq_matrix n F}
theorem conjugate_t_in_t {O : ValuationSubring F} (γ : conjunction_prop_special_vectors_and_weights H O.toSubring) (h : ϱ ∈ N H Λ O.toSubring) (e : ϱ * bound_3 = 1)
    (a : t ∈ T H O.toSubring) : ϱ * t * bound_3 ∈ T H O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨w, m⟩ := normalizer_has_weight γ h
  have k := mul_mem (mul_mem h.1 (differential_order.torus_in_group_G a)) (inv_eq_right_inv e ▸ (inverse_in_group_G δ.tohypothesis_structure_nonzero_weights h.1).1)
  exact δ.tor (group_elements_satisfy_homogeneous_degree_bound δ.tohypothesis_structure_nonzero_weights k) (inverse_in_group_G δ.tohypothesis_structure_nonzero_weights k).2.1 ((m.action_preserves_membership e).coprimality_of_Z_up (m.mul (torus_weight_shifted_refl a))) fun i => differential_order.G_entries_in_A γ.d.two k i i
theorem map_power_in_t (γ : conjunction_prop_special_vectors_and_weights H F) (τ : F ≃+* F) (h : ϱ ∈ G H Λ ⊤) (a : ϱ⁻¹ * ϱ.map τ ∈ N H Λ ⊤) {c : ℕ} (d : n.factorial ∣ c) :
    ϱ⁻¹ * ϱ.map (τ ^ c : F ≃+* F) ∈ T H ⊤ := by
  obtain ⟨h1, h2, -⟩ := inverse_in_group_G γ.d.tohypothesis_structure_nonzero_weights h
  obtain ⟨a1, w, m, -⟩ := γ.d.normal_subgroup_in_torus a
  have k := mul_mem h1 (group_map_ring_hom_preserves_membership ((τ ^ c : F ≃+* F) : F →+* F) γ.d.two (fun _ _ => trivial) h)
  refine γ.d.tor (group_elements_satisfy_homogeneous_degree_bound γ.d.tohypothesis_structure_nonzero_weights k) (inverse_in_group_G γ.d.tohypothesis_structure_nonzero_weights k).2.1 (fun i j f => A_triple_iterated_Ackermann τ h2 m c i j fun z => f (sub_eq_zero.2 ?_))
    fun _ => trivial
  rw [z, Module.End.pow_apply]
  exact Function.IsPeriodicPt.trans_dvd (affine_transform H.wt w.injective (fun a => (m.ex γ.d.tohypothesis_structure_nonzero_weights a1 a).imp fun _ => And.left) j) d
variable (E : bounded_degree_condition_witness_weighted_valuation p ε K F)
theorem embedding_power_properties (j : ℕ) : (∀ a, E.ι ((E.σ ^ j : K ≃+* K) a) = (E.s ^ j : F ≃+* F) (E.ι a)) ∧ (E.s ^ j : F ≃+* F) E.v = E.v ∧
    (∀ a, E.σ a = a → (E.σ ^ j : K ≃+* K) a = a) ∧ ∀ a, (E.s ^ j : F ≃+* F) a = E.s^[j] a := by
  induction j with
  | zero => exact ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', Function.iterate_succ']
    exact ⟨fun a => (E.p_adic_main_theorem.1 _).symm.trans (congrArg E.s (ih.1 a)), (congrArg E.s ih.2.1).trans E.p_adic_main_theorem.2.1,
      fun a h => (congrArg E.σ (ih.2.2.1 a h)).trans h, fun a => congrArg E.s (ih.2.2.2 a)⟩
theorem main_conclusion_under_induction {u : Fˣ} (h : u ∈ E.O.toSubring.toSubmonoid.units) {j : ℕ} (e : (E.s ^ j : F ≃+* F) u = u) :
    E.v⁻¹.1 * (u.1 ^ (p ^ j - 1) - 1) ∈ E.O := by
  have k : ∀ j, ∀ x : E.O, ∃ y : E.O, y.1 = E.s^[j] x ∧ residue E.O y = residue E.O x ^ p ^ j := fun j x => by
    induction j with
    | zero => exact ⟨x, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨y, a, b⟩ := ih
      refine ⟨⟨_, (E.iso _).1.2 y.2⟩, by rw [Function.iterate_succ_apply', ← a], ?_⟩
      rw [pow_succ, pow_mul, ← b, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, residue_zero_iff_valuation_lt_one_etale_ring_hom E.laurent_quotient_is_power_series.2.1]
      have := ((E.iso _).2.2 y.2).1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this
  obtain ⟨y, a, b⟩ := k j ⟨u.1, h.1⟩
  rw [eq_comm, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, residue_zero_iff_valuation_lt_one_etale_ring_hom E.laurent_quotient_is_power_series.2.1] at b
  refine (unit_mul_mem_iff (A := E.O.toSubring) h).1 ?_
  rw [mul_assoc, sub_mul, pow_sub_one_mul (pow_pos E.laurent_quotient_is_power_series.2.2.2.2.1.pos j).ne', one_mul]
  nth_rw 2 [← e]
  rwa [(embedding_power_properties E j).2.2.2, ← a]
theorem galois_conjugate_in_w (γ : conjunction_prop_special_vectors_and_weights H E.W.toSubring) {g y b : sq_matrix n K} {m : ℕ → Fin l → ℤ} (h : ϱ ∈ G H Λ ⊤) (g_at_base : g ∈ G H Λ ⊤)
    (a : ϱ⁻¹ * ϱ.map E.s ∈ N H Λ E.O.toSubring) (bs : b.map E.σ = b) (one_le_y_x : g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring)
    (y2 : ϱ⁻¹ * y.map E.ι * ϱ ∈ T H E.O.toSubring) (h_zero_set_cover : ϱ⁻¹ * y.map E.ι * ϱ * diagonal_torus_element_root_group_frobenius H (trace_norm_weight E m) = ϱ⁻¹ * b.map E.ι * ϱ)
    (pl : ∀ j ∈ G H Λ (⊤ : Subring K), transfer_structure_embedding_tower_proportionality E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 → g⁻¹ * j * g ∈ G H Λ E.W.toSubring)
    {c : ℕ} (hc : c = n.factorial * ε.factorial) : g⁻¹ * g.map (E.σ ^ (c * (p ^ c - 1)) : K ≃+* K) ∈ G H Λ E.W.toSubring := by
  have gamma_inv_map := (unit_inverse_in_group E γ).d.tohypothesis_structure_nonzero_weights
  have set_matrix_gamma := (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := inverse_in_group_G set_matrix_gamma h
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := inverse_in_group_G gamma_inv_map g_at_base
  have cs : ∀ M : sq_matrix n K, (M.map (E.σ ^ c : K ≃+* K)).map E.ι = (M.map E.ι).map (E.s ^ c : F ≃+* F) := fun M =>
    Matrix.ext fun _ _ => (embedding_power_properties E c).1 _
  have fx : ∀ M : sq_matrix n K, ϱ⁻¹ * M.map E.ι * ϱ ∈ T H ⊤ → (ϱ⁻¹ * M.map E.ι * ϱ).map (E.s ^ c : F ≃+* F) =
      ϱ⁻¹ * (M.map (E.σ ^ c : K ≃+* K)).map E.ι * ϱ := fun M d => by
    have := congrArg (· * (ϱ⁻¹.map (E.s ^ c : F ≃+* F) * ϱ)) (T_H_A_commutative (map_power_in_t (isomorphism_property_F E γ) E.s h ⟨G_monotone_in_A le_top a.1, a.2⟩ (c := c)
      (hc ▸ dvd_mul_right _ _)) (T_map_subring ((E.s ^ c : F ≃+* F) : F →+* F) (fun _ _ => trivial) d))
    simp only [RingHom.coe_coe, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting (E.s ^ c : F ≃+* F) r2), minimum_exponential_sum_implies_zero_derivative, mul_one] at this
    rw [mul_assoc ϱ⁻¹, ← this, cs]
    simp only [Matrix.map_mul, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting (E.s ^ c : F ≃+* F) r2)]
  have z : (E.s ^ c : F ≃+* F) E.ζ = E.ζ := by
    have := NeZero.of_pos E.laurent_quotient_is_power_series.2.2.2.2.2
    obtain ⟨i, hi⟩ : E.ζ.1 ∈ Set.range fun i : Fin ε => E.ζ.1 ^ i.1 :=
      ((algebraic_fixed_point E).eq_pow_of_pow_eq_one (algebraic_fixed_point E).1).elim fun i h => ⟨⟨i, h.1⟩, h.2⟩
    rw [(embedding_power_properties E c).2.2.2, ← hi]
    exact Function.IsPeriodicPt.trans_dvd (affine_transform (fun i : Fin ε => E.ζ.1 ^ i.1) E.s.injective (fun i =>
      ((algebraic_fixed_point E).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_right_comm, (algebraic_fixed_point E).1, one_pow, map_one])).elim
        fun i h => ⟨⟨i, h.1⟩, h.2⟩) i) (hc ▸ dvd_mul_left _ _)
  have def_delta_weighted_term : y.map (E.σ ^ c : K ≃+* K) = y := by
    have := congrArg (·.map (E.s ^ c : F ≃+* F)) h_zero_set_cover
    beta_reduce at this
    rw [Matrix.map_mul, fx y (torus_mem_top y2), fx b (h_zero_set_cover ▸ mul_mem (torus_mem_top y2) (diagonal_in_full_torus _)),
      show b.map (E.σ ^ c : K ≃+* K) = b from Matrix.ext fun i j => (embedding_power_properties E c).2.2.1 _ (matrix_eq_entrywise bs i j), ← h_zero_set_cover,
      show (diagonal_torus_element_root_group_frobenius H (trace_norm_weight E m)).map (E.s ^ c : F ≃+* F) = diagonal_torus_element_root_group_frobenius H (trace_norm_weight E m) by
        rw [diagonal_torus_element_root_group_frobenius, diagonal_map (map_zero _)]
        simp only [of_product_formula, twist_unit, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg,
          Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, z, (embedding_power_properties E c).2.1]] at this
    exact map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ minimum_exponential_sum_implies_zero_derivative).mul_left_cancel ((IsUnit.of_mul_eq_one _ r2).mul_right_cancel
      ((IsUnit.of_mul_eq_one _ (diagonal_inv _)).mul_right_cancel this)))
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → ∀ j : ℕ, M.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring := fun a j => by
    induction j with
    | zero => exact a
    | succ j ih => rw [pow_succ']; exact group_map_ring_hom_preserves_membership (E.σ : K →+* K) gamma_inv_map.two (sigma_mem_W_iff E) ih
  have k : ∀ j : ℕ, ∃ u : sq_matrix n K, g⁻¹ * u * g.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * u.map E.ι * ϱ ∈ T H E.O.toSubring ∧ u.map (E.σ ^ c : K ≃+* K) = u := fun j => by
    induction j with
    | zero => exact ⟨1, by rw [mul_one]; exact eta2_over_eta3_cubed.symm ▸ one_mem _, by
        rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, minimum_exponential_sum_implies_zero_derivative]; exact one_mem _, Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := ih
      refine ⟨(y * u).map E.σ, ?_, ?_, ?_⟩
      · convert mul_mem one_le_y_x (group_map_ring_hom_preserves_membership (E.σ : K →+* K) gamma_inv_map.two (sigma_mem_W_iff E) u1) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.σ g2), pow_succ']
        rfl
      · convert conjugate_t_in_t (isomorphism_property_O E γ) a (product_of_inverses minimum_exponential_sum_implies_zero_derivative (map_one_eq_one_congruence_adic_lifting E.s r2)) (T_map_subring (E.s : F →+* F) (fun a => (E.iso a).1.2) (mul_mem y2 double_submodule_via_product)) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.s r2), algebraic_element]
      · rw [show ((y * u).map E.σ).map (E.σ ^ c : K ≃+* K) = ((y * u).map (E.σ ^ c : K ≃+* K)).map E.σ from
          Matrix.ext fun _ _ => DFunLike.congr_fun ((pow_succ E.σ c).symm.trans (pow_succ' E.σ c)) _,
          Matrix.map_mul (f := (E.σ ^ c : K ≃+* K)), def_delta_weighted_term, triple_product_of_t_minus_one_is_zero]
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := k c
  have matrix_left_inverse : ∀ j : ℕ, g⁻¹ * u ^ j * g.map (E.σ ^ (c * j) : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * (u ^ j).map E.ι * ϱ = (ϱ⁻¹ * u.map E.ι * ϱ) ^ j ∧ (u ^ j).map (E.σ ^ c : K ≃+* K) = u ^ j := fun j => by
    induction j with
    | zero => exact ⟨by rw [pow_zero, mul_one]; exact eta2_over_eta3_cubed.symm ▸ one_mem _, by
        rw [pow_zero, Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, minimum_exponential_sum_implies_zero_derivative, pow_zero], Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      refine ⟨?_, by rw [pow_succ', pow_succ', ← ih.2.1]; simp only [Matrix.map_mul, mul_assoc, lift_factorization_existence r2],
        by rw [pow_succ', Matrix.map_mul, triple_product_of_t_minus_one_is_zero, ih.2.2]⟩
      convert mul_mem u1 (sg ih.1 c) using 1
      rw [mul_add_one c, add_comm (c * j), pow_add E.σ]
      simp only [Matrix.map_mul, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting (E.σ ^ c : K ≃+* K) g2), pow_succ', ih.2.2]
      rfl
  obtain ⟨q_bracket_bound, -, pm_identity⟩ := inverse_in_group_G gamma_inv_map (pl (u ^ (p ^ c - 1)) (pow_mem (main_height_and_denominator_result (unit_inverse_in_group E γ) E.ι (by
    have := mul_mem (mul_mem h (differential_order.torus_in_group_G (torus_mem_top double_submodule_via_product))) r1
    rwa [mul_assoc ϱ⁻¹, lift_factorization_existence r2, mul_assoc _ ϱ, r2, mul_one] at this)) _) (by
      have f := fx u (torus_mem_top double_submodule_via_product)
      obtain ⟨d, d1, d2⟩ := mem_torus_iff_diagonal.1 double_submodule_via_product
      rw [triple_product_of_t_minus_one_is_zero, d2] at f
      rw [(matrix_left_inverse _).2.1, d2, diagonal_torus_element_root_group_frobenius, diagonal_pow, transfer_structure_embedding_tower_proportionality, ← diagonal_one, diagonal_sub, ← diagonal_smul]
      refine mem_matrix_iff_entrywise.2 fun i j => ?_
      rw [diagonal_apply]
      split_ifs
      · exact main_conclusion_under_induction E (prod_pow_units_mem_subgroup d1 _) (by simpa [diagonal_torus_element_root_group_frobenius] using matrix_eq_entrywise f i i)
      · exact zero_mem _))
  have := mul_mem q_bracket_bound (matrix_left_inverse (p ^ c - 1)).1
  rwa [← lift_factorization_existence g2 (g.map _), ← mul_assoc _ g, lift_factorization_existence pm_identity] at this
theorem index_type_constructor : filtration_structure_module_map_teichmuller_2.main_implication_chain_two_group_action_analytic_solution := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.parameterized_level_map
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.laurent_quotient_is_power_series.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => distance_bound_for_approximants_probabilistic_independence_bounds E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : conjunction_prop_special_vectors_and_weights H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have gamma_inv_map := (unit_inverse_in_group E γ).d.tohypothesis_structure_nonzero_weights
  have set_matrix_gamma := (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights
  have iso_property := isomorphism_property_O E γ
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := inverse_in_group_G set_matrix_gamma h
  obtain ⟨w, m, hw, m1, double_poly_map, ad_J_is_idempotent_cubed, ⟨s, s1, w', s2, cancellation_mod_three⟩, g, g_at_base, ν, hν, ⟨k, matrix_right_inverse, r⟩, y, one_le_y_x, y2, h_zero_set_cover⟩ := lifting_existence_in_W E γ
    (primitive_root_conjugacy E γ (u c2 (by omega)) (distance_bound_for_approximants_probabilistic_independence_bounds E (Nat.coprime_of_lt_prime E.laurent_quotient_is_power_series.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (conjugacy_existence_under_frobenius E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := inverse_in_group_G gamma_inv_map g_at_base
  obtain ⟨matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := inverse_in_group_G set_matrix_gamma matrix_right_inverse
  have h_alg_indep_2 := product_of_inverses (mul_inverse_eq_one (H := H) ν E.v) unit_shift_lemma
  have r' : ϱ⁻¹ = k⁻¹ * H.nat_poly_bound_growth_bound_predicates (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ product_of_inverses (map_one_eq_one_congruence_adic_lifting E.ι g2) h_alg_indep_2)
  obtain ⟨t, t1, t2, k₀, sum_bounded_by_next_growth, opaque_implication_3, z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := count_in_set E h_alg_indep_2 (w := w) (by
    rwa [r', r, Matrix.map_mul, partition_data, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι eta2_over_eta3_cubed)] at hw) γ hν matrix_right_inverse rfl m1 double_poly_map ad_J_is_idempotent_cubed (fun i f => f.2) (by omega)
  replace sum_bounded_by_next_growth := G_monotone_in_Lambda inf_le_left sum_bounded_by_next_growth
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := inverse_in_group_G gamma_inv_map (mul_mem sum_bounded_by_next_growth s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := group_map_ring_hom_preserves_membership (E.σ : K →+* K) gamma_inv_map.two (sigma_mem_W_iff E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), transfer_structure_embedding_tower_proportionality E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem q_bracket_bound (pair_compat E γ hν (mul_mem (mul_mem g1 a) g_at_base) (by
      have := b.matrix_conjugate (mem_G_implies_smem iso_property matrix_right_inverse) (mem_G_implies_smem iso_property matrix_left_inverse)
      rw [mul_one, unit_shift_lemma, r', r] at this
      simpa only [unfolding_x, Matrix.map_mul, mul_assoc, lift_factorization_existence unit_shift_lemma, unit_shift_lemma, mul_one] using this))) (mul_mem sum_bounded_by_next_growth s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem g_at_base (G_monotone_in_A le_top (mul_mem sum_bounded_by_next_growth s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ minimum_exponential_sum_implies_zero_derivative).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ h_alg_indep_2).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← h_zero_set_cover, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 h_alg_indep_2, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset⟩ := inverse_in_group_G set_matrix_gamma (group_preservation_W_to_O E γ s1)
  have e7_weight_finset : spanning_communicator_condition H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem q_bracket_bound one_le_y_x) (sg (mul_mem (G_monotone_in_Lambda inf_le_left opaque_implication_3) s1)), ?_⟩, mem_matrix_iff_entrywise (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (iff_congruent_mod_v.1 b), galois_conjugate_in_w E γ h h1 (a _ (.inl rfl)) bs ?_ y2 h_zero_set_cover pl rfl, s.map E.ι,
    ⟨G_monotone_in_A le_top (group_preservation_W_to_O E γ s1), fun j f => (e7_weight_finset.ex set_matrix_gamma (group_preservation_W_to_O E γ s1) j).imp fun i e => e7_weight_finset.vec_single_of_vanishing f e.1⟩, _,
    mul_mem (mul_mem (group_preservation_W_to_O E γ q_bracket_bound) (G_monotone_in_Lambda inf_le_left integer_matrix_one)) (group_preservation_W_to_O E γ s1), iff_congruent_mod_v.2 ?_, ?_⟩
  · rw [← ideal_fixed_by_sigma E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.nat_poly_bound_growth_bound_predicates cancellation_mod_three, lift_factorization_existence (H_inv_mul_self _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι eta2_over_eta3_cubed), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (mem_G_implies_smem iso_property matrix_left_inverse) (mem_matrix_iff_entrywise.2 fun i j => ?_)) (mem_G_implies_smem iso_property (group_preservation_W_to_O E γ (mul_mem sum_bounded_by_next_growth s1)))
    rw [graded_structure.nat_poly_bound_growth_bound_predicates, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.laurent_quotient_is_power_series.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((monic_polynomial_eval E.laurent_quotient_is_power_series.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem q_bracket_bound one_le_y_x) (sg (mul_mem sum_bounded_by_next_growth s1))
  · have := total_scale.matrix_conjugate (mem_G_implies_smem iso_property (group_preservation_W_to_O E γ q_bracket_bound)) (mem_G_implies_smem iso_property (group_preservation_W_to_O E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, map_one_eq_one_congruence_adic_lifting E.ι ev_negation_identity] at this
  · convert galois_equiv_iff e7_weight_finset iterated_ack_right_bound power_p_minus_one_in_closure cancellation_mod_three using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at pm_identity
    simp only [mul_assoc, lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι eta2_over_eta3_cubed), lift_factorization_existence (map_one_eq_one_congruence_adic_lifting E.ι pm_identity)]
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
