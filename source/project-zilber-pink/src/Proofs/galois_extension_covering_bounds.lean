import Proofs.ackermann_tower_properties
import Proofs.valuation_ratio_galois
import Proofs.discriminant_bound_number_field

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open Matrix almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence IntermediateField Module NumberField
open fast_growing_bounds_algebraic (A vanishing_ideal_cone_geometry)
open fast_growing_bounds_algebraic.Z (ackermann_level_ordering tower_additivity nat_poly_bound_growth_bound_predicates trace_nilpotency_bound bound_A_monotone)

theorem exists_small_covering_set_valuation_ratios_and_galois_families (D : data_bundle_almost_complex_lattice_automorphic) {M : ℕ} (M0 : 0 < M) : ∃ Δ : Finset (gl_int D.n), Δ.card ≤ (M ^ D.n) ^ D.n ∧
    ∀ γ ∈ D.tag_of 3, ∃ δ ∈ Δ, δ ∈ D.tag_of 3 ∧ γ * δ⁻¹ ∈ D.tag_of M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ ∈ D.tag_of 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp), fun γ g => ⟨_, Finset.mem_image_of_mem r (Finset.mem_univ _),
    r1 _ ⟨γ, g, rfl⟩, (mem_set_iff_norm_and_coprime g (r1 _ ⟨γ, g, rfl⟩)).2 (congruent_mod_N_iff_map_zmod.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem existence_bound_A32 {d d' Y c : ℕ} {l R : ℝ} (pair_relation_def : 0 ≤ R) (d0 : 0 < d') (h : d' ≤ d * Y) (h' : l ≤ d' ^ 2 * (R + Y))
    (e : Y + 1 + Y ≤ c) : l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  have t : Y + 1 ≤ (d + 2) ^ Y := Nat.lt_pow_self (by omega)
  have k : (d' * (Y + 1) : ℝ) ≤ (d + 2) ^ c := by
    exact_mod_cast (Nat.mul_le_mul (h.trans (Nat.mul_le_mul (d.le_add_right 2) (Y.le_succ.trans t))) t).trans
      (by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) e)
  have u : l / d' ≤ d' * (R + Y) := (div_le_iff₀' (Nat.cast_pos.2 d0)).2 (h'.trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ R + 1 by linarith), mul_nonneg (mul_nonneg d'.cast_nonneg Y.cast_nonneg) pair_relation_def]

theorem existence_bounded_degree_extension (f1 : bilinear_form_shift_operator.solve_linear_system) (sc_implies : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) (r2 : ramified_prime_divides_discriminant) (ga : torus_fourier_theta_series) (fl : fast_growing_bounds_algebraic.K.bounded_set_finiteness) (fr : fast_growing_bounds_algebraic.Z.valuation_transfer_property_independence_tower) : fast_growing_bounds_algebraic.Z.bounded_field_extension_property_independence_tower := by
  intro D C b M a 𝒜 B structure_factorization_bound y k _ R I max_distance x m p c₀
  classical
  have L := structure_factorization_bound.lv.1
  have block_matrix_type := scaled_cardinality L
  have hN := fr D C b M a 𝒜 B structure_factorization_bound
  obtain ⟨Δ, h_continuous_eval, hΔ⟩ := exists_small_covering_set_valuation_ratios_and_galois_families D L.1
  obtain ⟨E, _, e1, e2, g_inverse_lipschitz⟩ : ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), (∀ z : ℂ, vanishing_ideal_cone_geometry b z → z ∈ E) ∧
      finrank ℚ E ≤ A 1 b ∧ |discr E| ≤ A 1 b := by
    obtain ⟨-, -, ζ, -, i, e, -, h⟩ := fl b {z | vanishing_ideal_cone_geometry b z} B fun _ => id
    haveI : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry b z}) := e ▸ adjoin.finiteDimensional i.tower_top
    haveI product_sum_eval : NumberField (adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry b z}) := {}
    exact ⟨_, product_sum_eval, fun z m => subset_adjoin _ _ m, h⟩
  have vanishing_propagation := mul_ne_zero (A 30 b).factorial_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero E))
  have ax_schining_main : (A 30 b).factorial * (discr E).natAbs ≤ A 31 b := (Nat.mul_le_mul (Nat.factorial_le_pow _)
    (le_trans (by rw [Int.abs_eq_natAbs] at g_inverse_lipschitz; exact_mod_cast g_inverse_lipschitz) (ackermann_level_ordering (by omega) b))).trans
      (((pow_succ _ _).ge.trans (nat_poly_bound_growth_bound_predicates (by omega) (by omega))).trans_eq (tower_additivity 1 30 b))
  have sz := structure_factorization_bound.sz.1
  have matrix_determinant_diophantine_approximation : finrank ℚ E * Δ.card ≤ A 31 b := ((Nat.mul_le_mul (e2.trans (bound_A_monotone 1 _)) (h_continuous_eval.trans (nat_poly_bound_growth_bound_predicates (b := A 1 b)
    ((nat_poly_bound_growth_bound_predicates (by omega) (by omega)).trans (Nat.le_add_right _ _)) (by have := bound_A_monotone 1 b; omega)))).trans
      ((pow_two _).ge.trans (nat_poly_bound_growth_bound_predicates (Nat.le_add_right _ 3) (by omega)))).trans (by rw [tower_additivity, tower_additivity]; exact ackermann_level_ordering (by omega) b)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → (∀ b ∈ E, σ b = b) → ∃ γ ∈ D.tag_of 3,
      matrix_quadratic_form_bounds.F.filtered_module_data D.X (C.θ M) σ x (multiplicative_action_instance γ x) ∧ ∀ c₀ j, σ (inv_sq C M 𝒜 c₀ x j) = inv_sq C M 𝒜 c₀ (multiplicative_action_instance γ x) j := fun σ s z => by
    have modular_filter_def := z _ (e1 _ structure_factorization_bound.sz.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := existence_of_gamma_and_u_for_zeta3 C L.1 block_matrix_type (s _ I.2.2.1) modular_filter_def m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (normalize_proportional p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 block_matrix_type modular_filter_def).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L (s _ I.2.2.1) modular_filter_def a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ E) _ (inv_sq C M 𝒜 c₀ x) (Δ.image fun δ => inv_sq C M 𝒜 c₀ (multiplicative_action_instance δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w)) fun b w => s b (le_sup_right (a := k) w)
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← evaluation_invariance_under_gamma C L d3 (scaled_sum_in_lattice d2 m), ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]
  obtain ⟨K, _, K0, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (inv_sq C M 𝒜 c₀ x)) ⊔ E ≤ K :=
    sup_le (adjoin_le_iff.2 (Set.range_subset_iff.2 K2)) (le_sup_right.trans K0)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI product_sum_eval : NumberField ↥(adjoin ℚ (Set.range (inv_sq C M 𝒜 c₀ x)) ⊔ E) := {}
  have theta_log_map : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, product_sum_eval, fun j => le_sup_left (b := E) (subset_adjoin _ _ ⟨j, rfl⟩), fun z w => le_sup_right (b := E) (e1 z w),
    existence_bound_A32 (Y := A 31 b) (Finset.sum_empty.ge.trans (max_distance ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ matrix_determinant_diophantine_approximation)))))
      ((matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.local_ring_discriminant.P.base_vectors_list _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      ((le_trans (by rw [pow_two]; nlinarith only []) (nat_poly_bound_growth_bound_predicates (b := A 31 b) (k := 2) le_rfl (by omega))).trans
        (by rw [tower_additivity]; exact ackermann_level_ordering (by omega) b))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ diophantine_triple_conditions C y O]
  refine add_le_add (max_distance _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := ((A 30 b).factorial * (discr E).natAbs).primeFactors) (fun q h => ?_)
      fun q _ _ => theta_log_map q).trans ?_)
  swap
  · rw [← Real.log_prod fun q h => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors h).ne', ← Nat.cast_prod]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero vanishing_propagation) (Nat.prod_primeFactors_dvd _)).trans ax_schining_main))
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, vanishing_propagation⟩
  obtain ⟨O, σ, v, iterated_f_final_property, b, bound_iterated, k_leq_R_bound⟩ := sc_implies _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  have norm_estimate_quadratic_remainder : ∀ b ∈ E, σ b = b := fun b w => by_contra fun z =>
    nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v iterated_f_final_property ⟨_, w, z⟩)).mul_left _)
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v iterated_f_final_property ⟨b, w, z⟩))) norm_estimate_quadratic_remainder
  obtain ⟨s, s1, s2⟩ := finite_family_valuation_bounded O ((C.base M L.1 block_matrix_type).1.model.ne x m)
  obtain ⟨K', _, -, -, base_case_prop⟩ := fin s
  have ceil_ratio_k := hN q qp (not_le.1 fun z => nd ((qp.dvd_factorial.2 z).mul_right _)) O v x m γ g s
    (fun ⟨t, t1, t2, sum_bounded_by_next_growth⟩ => h' (.inr ⟨O, v, t, by simpa only [normalize_proportional p] using t1, (nonzero_equivalence p t).1 t2,
      by simpa only [normalize_proportional p] using sum_bounded_by_next_growth⟩)) s1 ((theta_nonzero_equiv_under_relation j s).2 s1) fun i => ⟨s2 i, by
        rw [← sigma_preserves j]
        exact iterated_f_final_property _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, base_case_prop (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := fixed_field_of_ring_automorphism σ
  exact k_leq_R_bound ((hF b).1 (sup_le (c := F) (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (evaluation_invariance_under_gamma C L ceil_ratio_k m c₀) i)))) (fun z w => (hF z).2 (norm_estimate_quadratic_remainder z w)) bound_iterated))

end almost_complex_lattice_automorphic.Z.OpSubgroupStructure
