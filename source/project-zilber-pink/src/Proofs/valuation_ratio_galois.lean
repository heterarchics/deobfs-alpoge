import Proofs.galois_stable_family_valuation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open Matrix almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence IntermediateField Module NumberField
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {M : ℕ} {D : data_bundle_almost_complex_lattice_automorphic}

theorem valuation_nat_eq_one_when_coprime (O : ValuationSubring ℂ) {p N : ℕ} (h : p.Coprime N) (v : O.valuation (p : ℂ) < 1) : O.valuation (N : ℂ) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have k : ∀ (a : ℤ) (u : ℂ), O.valuation u < 1 → O.valuation (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O a))).trans_lt s)
  refine (O.valuation.map_add_lt (k a _ v) (k b _ w)).ne ?_
  rw [show (a : ℂ) * p + b * N = 1 by exact_mod_cast e, map_one]
theorem finite_transversal (D : data_bundle_almost_complex_lattice_automorphic) (M0 : 0 < M) : ∃ Δ : Finset (gl_int D.n), ∀ γ ∈ D.tag_of 3, ∃ δ ∈ Δ, δ ∈ D.tag_of 3 ∧ γ * δ⁻¹ ∈ D.tag_of M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : sq_matrix D.n (ZMod M)) (h : ∃ γ ∈ D.tag_of 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨(Set.finite_range r).toFinset, fun γ g => ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, r1 _ ⟨γ, g, rfl⟩,
    (mem_set_iff_norm_and_coprime g (r1 _ ⟨γ, g, rfl⟩)).2 (congruent_mod_N_iff_map_zmod.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem evaluation_invariance_under_gamma (C : D.galois_descent_data_approximation_admissibility) {a : ℕ} {𝒜 : Fin a → sq_matrix D.n ℚ} (L : filtration_pair M 𝒜) {γ x} (g : γ ∈ D.tag_of M) (m : x ∈ D.X) (c₀) :
    inv_sq C M 𝒜 c₀ (multiplicative_action_instance γ x) = inv_sq C M 𝒜 c₀ x := by
  funext j
  rcases j with j | ⟨i, s, t⟩
  · exact normalize_proportional (theta_proportional_under_action (C.base M L.1 (scaled_cardinality L)).1 g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  have := normalize_proportional (theta_proportional_under_action (card_le_two_pow_T C) d (matvec_mem_S (L.2.1.choose_spec.2 i).1.1 m)) s t
  rw [← of_scalar_gamma, ← transitivity_of, ← e, transitivity_of, of_scalar_gamma] at this
  exact this
theorem fixed_field_of_ring_automorphism (σ : ℂ ≃+* ℂ) : ∃ F : vector_field_and_frame_conditions, ∀ a, a ∈ F ↔ σ a = a :=
  ⟨(RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q, fun _ => Iff.rfl⟩
theorem rational_num_bound (A : ℝ) (B e : ℕ) : ∃ c : ℕ, ∀ (d d' : ℕ) (l R : ℝ), 0 ≤ A → 0 ≤ R → 0 < d' → d' ≤ d * B → l ≤ d' ^ e * (R + A) →
    l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A + B + 1) one_lt_two
  refine ⟨(m + 1) * e + (m + 1) + 1, fun d d' l R mem_A_zero_iff pair_relation_def d0 h h' => ?_⟩
  have d1 : (1 : ℝ) ≤ d' := Nat.one_le_cast.2 d0
  have h1 : (d' : ℝ) ≤ d * B := by exact_mod_cast h
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = d + 2 := ⟨_, rfl⟩
  have homogeneous_valuation_norm_bounds : 2 ≤ Y := hY ▸ le_add_of_nonneg_left d.cast_nonneg
  have h2 := hm.le.trans (pow_le_pow_left₀ zero_le_two homogeneous_valuation_norm_bounds m)
  have h3 : (d' : ℝ) ≤ Y ^ (m + 1) := h1.trans ((mul_le_mul (by linarith) (by linarith) e_base_sequence (by linarith)).trans (pow_succ' Y m).ge)
  have h4 : A + 1 ≤ Y ^ (m + 1) := by rw [pow_succ]; nlinarith
  have h5 := pow_le_pow_left₀ (by linarith) h3 e
  have reduction_coordinate_height_dichotomy : 1 ≤ (Y ^ (m + 1)) ^ e := one_le_pow₀ (by linarith)
  rw [← hY, pow_succ, pow_add, pow_mul]
  generalize (Y ^ (m + 1)) ^ e = U at h5 reduction_coordinate_height_dichotomy
  generalize Y ^ (m + 1) = V at h3 h4
  have h7 : l ≤ U * (V * (R + 1)) := h'.trans (mul_le_mul h5 (by nlinarith) (by linarith) (by linarith))
  have z_sub_x_ne_zero : V ≤ V * (R + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_sub_ne_zero : V * (R + 1) ≤ U * (V * (R + 1)) := le_mul_of_one_le_left (by linarith) reduction_coordinate_height_dichotomy
  have eval_sum_result : l / d' ≤ U * (V * (R + 1)) := (div_le_div_of_nonneg_right h7 (by linarith)).trans (div_le_self (by linarith) d1)
  have := mul_le_mul_of_nonneg_right homogeneous_valuation_norm_bounds (show 0 ≤ U * (V * (R + 1)) by linarith)
  linarith

theorem div_p_in_V (f1 : bilinear_form_shift_operator.solve_linear_system) (sc_implies : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) (gcd_in_span_bound : matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element) (r2 : ramified_prime_divides_discriminant) (ga : torus_fourier_theta_series) (fr : odd_prime_quadratic_form_condition) : valuation_power_of_prime := by
  intro D C M a 𝒜 L
  classical
  have block_matrix_type := scaled_cardinality L
  obtain ⟨N, triangular_action_conditions, hN⟩ := fr D C M L.1 block_matrix_type
  obtain ⟨Δ, hΔ⟩ := finite_transversal D L.1
  obtain ⟨e, he⟩ := gcd_in_span_bound
  haveI := adjoin.finiteDimensional (C.base M L.1 block_matrix_type).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  have vanishing_propagation := mul_ne_zero triangular_action_conditions.ne' (Int.natAbs_ne_zero.2 (discr_ne_zero ℚ⟮C.ζ M⟯))
  refine (rational_num_bound (∑ p ∈ (N * (discr ℚ⟮C.ζ M⟯).natAbs).primeFactors, Real.log p) (finrank ℚ ℚ⟮C.ζ M⟯ * Δ.card) e).imp
    fun c hc y k _ R I max_distance x m p c₀ => ?_
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → σ (C.ζ M) = C.ζ M → ∃ γ ∈ D.tag_of 3,
      matrix_quadratic_form_bounds.F.filtered_module_data D.X (C.θ M) σ x (multiplicative_action_instance γ x) ∧ ∀ c₀ j, σ (inv_sq C M 𝒜 c₀ x j) = inv_sq C M 𝒜 c₀ (multiplicative_action_instance γ x) j := fun σ s modular_filter_def => by
    obtain ⟨γ, g, u, a1, a2⟩ := existence_of_gamma_and_u_for_zeta3 C L.1 block_matrix_type (s _ I.2.2.1) modular_filter_def m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (normalize_proportional p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 block_matrix_type modular_filter_def).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L (s _ I.2.2.1) modular_filter_def a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ ℚ⟮C.ζ M⟯) _ (inv_sq C M 𝒜 c₀ x) (Δ.image fun δ => inv_sq C M 𝒜 c₀ (multiplicative_action_instance δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w))
      (s _ (le_sup_right (a := k) (mem_adjoin_simple_self ℚ _)))
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← evaluation_invariance_under_gamma C L d3 (scaled_sum_in_lattice d2 m), ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]
  obtain ⟨K, _, -, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (inv_sq C M 𝒜 c₀ x)) ≤ K := adjoin_le_iff.2 (Set.range_subset_iff.2 K2)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI product_sum_eval : NumberField (adjoin ℚ (Set.range (inv_sq C M 𝒜 c₀ x))) := {}
  have theta_log_map : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, product_sum_eval, fun j => subset_adjoin _ _ ⟨j, rfl⟩, hc _ _ _ R (Finset.sum_nonneg fun q _ => theta_log_map q)
    (Finset.sum_empty.ge.trans (max_distance ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans (mul_assoc _ _ _).le))) ((he _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ diophantine_triple_conditions C y O]
  refine add_le_add (max_distance _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun q h => ?_) fun q _ _ => theta_log_map q)
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, vanishing_propagation⟩
  obtain ⟨O, σ, v, iterated_f_final_property, b, bound_iterated, k_leq_R_bound⟩ := sc_implies _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v iterated_f_final_property ⟨b, w, z⟩)))
    (by_contra fun z => nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v iterated_f_final_property ⟨_, mem_adjoin_simple_self ℚ _, z⟩)).mul_left N))
  obtain ⟨s, s1, s2⟩ := finite_family_valuation_bounded O ((C.base M L.1 block_matrix_type).1.model.ne x m)
  obtain ⟨K', _, -, -, base_case_prop⟩ := fin s
  have ceil_ratio_k := hN x m γ g O s (valuation_nat_eq_one_when_coprime O (qp.coprime_iff_not_dvd.2 fun z => nd (z.mul_right _)) v)
    (fun ⟨t, t1, t2, sum_bounded_by_next_growth⟩ => h' (.inr ⟨O, v, t, by simpa only [normalize_proportional p] using t1, (nonzero_equivalence p t).1 t2,
      by simpa only [normalize_proportional p] using sum_bounded_by_next_growth⟩)) s1 ((theta_nonzero_equiv_under_relation j s).2 s1) fun i => ⟨s2 i, by
        rw [← sigma_preserves j]
        exact iterated_f_final_property _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, base_case_prop (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := fixed_field_of_ring_automorphism σ
  exact k_leq_R_bound ((hF b).1 (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (evaluation_invariance_under_gamma C L ceil_ratio_k m c₀) i))) bound_iterated))

end almost_complex_lattice_automorphic.Z.OpSubgroupStructure
