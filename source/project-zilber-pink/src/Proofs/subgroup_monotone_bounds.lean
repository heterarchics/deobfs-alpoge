import Proofs.galois_stability_bound_framework
import Proofs.binomial_coefficient_bound
import Proofs.bounded_complex_properties_2
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.triple_lift
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.U.minimal_idempotent_structure fast_growing_bounds_algebraic.F.iterated_tower_bounds analytic_homogeneous_polynomial_framework Matrix

theorem bound_monotone_in_kappa {c x κ κ' : ℕ} (n δ e : ℕ) (h : c ≤ κ') (h' : x ≤ saturation_set n κ' δ e) (l : κ' + 1 ≤ κ) : c * x ≤ saturation_set n κ δ e := by
  have u : ∀ m x, iterated_power_tower_bounded_height_finiteness m x < iterated_power_tower_bounded_height_finiteness m (x + 1) := fun m x => m.rec x.lt_succ_self fun _ => Nat.pow_lt_pow_right one_lt_two
  have v : ∀ m x, iterated_power_tower_bounded_height_finiteness (m + 2) x * iterated_power_tower_bounded_height_finiteness (m + 2) x ≤ iterated_power_tower_bounded_height_finiteness (m + 2) (x + 1) := fun m x => by
    change 2 ^ 2 ^ iterated_power_tower_bounded_height_finiteness m x * 2 ^ 2 ^ iterated_power_tower_bounded_height_finiteness m x ≤ 2 ^ 2 ^ iterated_power_tower_bounded_height_finiteness m (x + 1)
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (u m x))
  exact (Nat.mul_le_mul (h.trans (le_add_self.trans (F.iterated_tower_bounds.iterate_extensive _ _))) h').trans ((v (n ^ 2 + 97) _).trans (monotone_in_second_arg_approximation_data_main _ (by omega)))
theorem set_monotone_in_bound {n r M s a b : ℕ} {L : structure_alt_jac n} {J} {θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ} {ζ C} (h : j_invariant_height_bound_weierstrass_period_bounds L J θ M s ζ C a) (p : 0 < a) (l : a ≤ b) :
    j_invariant_height_bound_weierstrass_period_bounds L J θ M s ζ C b := fun Γ u V w r' Θ δ d e K e0 k z c c' => let ⟨a1, a2, a3⟩ := h Γ u V w r' Θ δ d e K e0 k z c c'
  ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
    rw [← Nat.cast_mul]
    rcases (C δ 1 * d).eq_zero_or_pos with y | y
    · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩
theorem six_zero_instance {D : data_bundle_almost_complex_lattice_automorphic} (M : ℕ) {Γ : Subgroup (gl_int D.n)} (h : ∀ γ ∈ Γ, preserves_structure D.L D.y₀ γ) :
    ∃ Λ, D.tag_of M ≤ Λ ∧ Λ ≤ D.tag_of 1 ∧ ∀ T, jet_universe_contains_special_set (D.tag_of M) (jet_universe_contains_special_set Γ T) = jet_universe_contains_special_set Λ T := by
  have one : ∀ γ, γ ∈ D.tag_of 1 ↔ preserves_structure D.L D.y₀ γ := fun γ => ((L.field_property_instance D 1).1 γ).trans (and_iff_left fun i j => by simp)
  have le : D.tag_of M ≤ D.tag_of 1 := fun β b => (one β).2 (((L.field_property_instance D M).1 β).1 b).1
  have nm : ∀ γ ∈ Γ, ∀ β ∈ D.tag_of M, γ * β * γ⁻¹ ∈ D.tag_of M := fun γ a β b => ((L.field_property_instance D M).1 _).2
    ⟨(one _).1 (mul_mem (mul_mem ((one γ).2 (h γ a)) (le b)) (inv_mem ((one γ).2 (h γ a)))), fun i j => by
      rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul], mul_apply]
      refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
      rw [mul_apply]
      exact Finset.dvd_sum fun l _ => ((((L.field_property_instance D M).1 β).1 b).2 l k).mul_left _⟩
  have am : ∀ (a b : gl_int D.n) x, multiplicative_action_instance (a * b) x = multiplicative_action_instance a (multiplicative_action_instance b x) := fun a b x =>
    (congrArg (· *ᵥ x) (L.gl_int_to_matrix_R_mul a b)).trans (mulVec_mulVec ..).symm
  refine ⟨{ carrier := {g | ∃ γ ∈ Γ, g * γ⁻¹ ∈ D.tag_of M}
            mul_mem' := fun ⟨γ, u, p⟩ ⟨δ, v, q⟩ => ⟨γ * δ, mul_mem u v, by simpa [mul_assoc] using mul_mem p (nm γ u _ q)⟩
            one_mem' := ⟨1, one_mem _, by simp⟩
            inv_mem' := fun ⟨γ, u, p⟩ => ⟨γ⁻¹, inv_mem u, by simpa [mul_assoc] using nm γ⁻¹ (inv_mem u) _ (inv_mem p)⟩ },
    fun β b => ⟨1, one_mem _, by simpa using b⟩, fun g ⟨γ, u, p⟩ => by simpa using mul_mem (le p) ((one γ).2 (h γ u)), fun T => Set.ext fun y =>
      ⟨fun ⟨β, b, _, ⟨γ, u, x, m, rfl⟩, e⟩ => ⟨β * γ, ⟨γ, u, by simpa using b⟩, x, m, e.trans (am ..).symm⟩,
        ?_⟩⟩
  rintro ⟨g, ⟨γ, u, p⟩, x, m, e⟩
  exact ⟨_, p, _, ⟨γ, u, x, m, rfl⟩, by rw [e, ← am, inv_mul_cancel_right]⟩

theorem top : goal_g := fun sp fr inv_apply_2 submatrix_2 mv tr compatible_structure_canonical_family etale_and_subring cm F ok gamma_existence_2 eq n L J M s m sl M0 block_matrix_type l r θ ζ monomial_to_poly => by
  have g := ok.to_onnf_abbrev.1.tofast_growing_structure
  have b : growth_param_conditions (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (sc_from_growth g b).tower_10_pow_100 i := fun i => le_self_add.trans ((sc_from_growth g b).up (Nat.zero_le i))
  have subspace_rank_closure : ∀ i, choice_admissibility L ((sc_from_growth g b).tower_10_pow_100 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', delta_x_expansion_sum, delta_eq_difference⟩ := ok.y0_in_domain_X n L _ b (subspace_rank_closure 0) J m
  obtain ⟨θ', monomial_to_poly, back⟩ := mv n L J m J' delta_x_expansion_sum M s r θ ζ monomial_to_poly
  refine back _ _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ delta_x_expansion_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : bounded_integral_element_bounded_integrality D ((sc_from_growth g b).tower_10_pow_100 1) := ⟨(sc_from_growth g b).f_preserves_bound 1, subspace_rank_closure 1, delta_eq_difference⟩
  have lv : OpSubgroupStructure M ((sc_from_growth g b).tower_10_pow_100 1) := ⟨M0, block_matrix_type, l.trans (o 1)⟩
  obtain ⟨S, N, implies_E⟩ := universal_constructible_structure_exists ok.product_height
  have e2 := (sc_from_growth g b).bounded_succ_instance 1
  have u0 : ackermann_13 ((sc_from_growth g b).tower_10_pow_100 1) ≤ (sc_from_growth g b).tower_10_pow_100 2 := (ok.to_onnf_abbrev.1.f_i_nonzero _).trans e2.ge
  obtain ⟨n1, ⟨k₀, shift_two, bs⟩, -, square_cubic_bound, -⟩ := N.nm D M _ sd lv
  have : sc_reaches_class (sc_from_growth g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : sc_reaches_class (sc_from_growth g b) r 0 := ⟨monomial_to_poly.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, matrix_right_inverse, ch, i_two_ge_one, col_dot_symm⟩ := inv_apply_2 D M k₀ _ _ r θ' _ ζ M0 block_matrix_type bs ((sc_from_growth g b).f_preserves_bound 2) (shift_two.trans u0) (monotone_iterated_tower_bounds_2 monomial_to_poly (o 2))
  have : sc_reaches_class (sc_from_growth g b) k 2 := ⟨matrix_right_inverse⟩
  obtain ⟨α, a1, a2, a3⟩ := G.algebra_map_preserves_structure (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.to_onnf_abbrev D D α 0 M M _ sd sd lv lv a1 (fun _ => idempotent_is_integral sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have vanishing_on_invertible_R_matrices : complex_invariance ((sc_from_growth g b).tower_10_pow_100 9) (· ∈ differential_matrix_data D.X ((S.C D).θ M)) := P.approx_relation_monotone_approximation_and_algebraic_transfer ((((class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g b) (P.approx_relation_monotone_approximation_and_algebraic_transfer gp u0)).comp _
    (fun x => (x, x)) _).congr_pred fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((sc_from_growth g b).up (by decide))
  have B := ((S.C D).base M M0 block_matrix_type).1
  obtain ⟨a', x1, c0_prime_bound⟩ := submatrix_2 D M _ _ _ M0 block_matrix_type B _ k a ch.hom.1 ch.hom.2 i_two_ge_one _ ((sc_from_growth g b).f_preserves_bound 9) (count_in_set _ _ _) (count_in_set _ _ _) (count_in_set _ _ _) vanishing_on_invertible_R_matrices
    (P.approx_relation_monotone_approximation_and_algebraic_transfer col_dot_symm (construct_submodule_family g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, -⟩ := K.holds_free_lattice_evaluation.pair_action_identity ((sc_from_growth g b).tower_10_pow_100 19) {z | vanishing_ideal_cone_geometry ((sc_from_growth g b).tower_10_pow_100 19) z} ((sc_from_growth g b).f_preserves_bound 19) fun _ => id
  have four_vector_interleave : ∀ z, vanishing_ideal_cone_geometry ((sc_from_growth g b).tower_10_pow_100 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => power_p_minus_one_in_closure ▸ IntermediateField.subset_adjoin _ _ h
  have iterate_f_bound := G.ackermann_bounded_rank g ok.to_onnf_abbrev.2 s b
  have k_leq_R_bound : 65536 ≤ (sc_from_growth g b).tower_10_pow_100 2 := (sc_from_growth g b).f_preserves_bound 2
  have exists_decomposition := ok.exists_decomposition D _ M _ sd (implies_E D) lv
  have cast_to_complex := ok.cast_to_complex D _ M _ sd (implies_E D) lv
  beta_reduce at exists_decomposition cast_to_complex
  rw [show F ((sc_from_growth g b).tower_10_pow_100 1) = (sc_from_growth g b).tower_10_pow_100 2 from e2.symm] at exists_decomposition cast_to_complex
  have ch' : chart_data_structure D _ θ' Θ k (k₀ - 1) a' := ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩, fun y u => G.relation_trans_bounded_dependence_structure (ch.par y u) (c0_prime_bound y u), ch.inv⟩
  have sc := sp S D M M0 block_matrix_type ξ (four_vector_interleave _ (integral_element_ring_monotone square_cubic_bound (u0.trans (sc_from_growth g b).up)))
  have : sc_reaches_class (sc_from_growth g b) s 0 := ⟨o 0⟩
  have : sc_reaches_class (sc_from_growth g b) M 0 := ⟨l.trans (o 0)⟩
  have : sc_reaches_class (sc_from_growth g b) D.n 0 := ⟨(subspace_rank_closure 0).1⟩
  have : sc_reaches_class (sc_from_growth g b) k₀ 2 := ⟨shift_two.trans u0⟩
  refine ⟨set_monotone_in_bound (compatible_structure_canonical_family D M s r θ' ζ ((sc_from_growth g b).tower_10_pow_100 2) ((sc_from_growth g b).tower_10_pow_100 10) _ _ _ M0 block_matrix_type monomial_to_poly (e2 ▸ (gamma_existence_2 D _ sd).2.2 1 one_pos (count_in_set _ _ _)) (count_in_set _ _ _) (by omega)
    (tr D M _ _ _ M0 block_matrix_type B r θ' Θ k _ a' ξ ((sc_from_growth g b).tower_10_pow_100 20) _ _ ch' (count_in_set _ _ _) (count_in_set _ _ _) (count_in_set _ _ _) (count_in_set _ _ _) (integral_element_ring_monotone integer_matrix_one (construct_submodule_family g b 19 1 le_rfl))
      (fun m i => four_vector_interleave _ (integral_element_ring_monotone ((x1 m).2.2 i) (construct_submodule_family g b 9 10 le_rfl))) (fun σ f y u => (sc.p_adic_main_theorem σ f y u).imp fun _ c => c.1.2)
      (fr D M _ _ _ M0 block_matrix_type B ξ _ _ total_scale.tower_top.isAlgebraic sc exists_decomposition cast_to_complex (by omega) (count_in_set _ _ _)))
    fun δ e => bound_monotone_in_kappa (κ' := (sc_from_growth g b).tower_10_pow_100 30) _ δ e (count_in_set _ _ _) (jacobian_criterion_structure.main_inequality_bound_quadratic_form_packing_bounds _ δ e (count_in_set _ _ _) (sc_from_growth g b).up (count_in_set _ _ _) (count_in_set _ _ _))
      ((count_in_set (sc_from_growth g b) _ 99).trans iterate_f_bound)) (by omega) ((count_in_set (sc_from_growth g b) _ 99).trans iterate_f_bound), fun Γ ar T => ⟨fun ω ⟨E, c, d, t⟩ => ?_, cm D M Γ M0 ar T⟩⟩
  have b' : growth_param_conditions (ω + s + 65536) := le_add_self
  have up : ∀ i, (sc_from_growth g b).tower_10_pow_100 i ≤ (sc_from_growth g b').tower_10_pow_100 i := fun i => g.mono.iterate i (show s + 65536 ≤ ω + s + 65536 by omega)
  have o' : ω ≤ (sc_from_growth g b').tower_10_pow_100 1 := (show ω ≤ ω + s + 65536 by omega).trans ((sc_from_growth g b').up (Nat.zero_le 1))
  have embed_to_r_vector : ∀ {σ} {P : MvPolynomial σ ℂ} {x y}, analytic_path_structure x P → x ≤ y → analytic_path_structure y P := fun p l => ⟨p.1.trans l, fun i => integral_element_ring_monotone (p.2 i) l⟩
  obtain ⟨Λ, u, v, w⟩ := six_zero_instance M ar.1
  obtain ⟨𝒢, g1, g2⟩ := eq D _ M _ (monotone_in_rank_bound sd (up 1)) (implies_E D) ⟨M0, block_matrix_type, lv.2.2.trans (up 1)⟩ Λ u v (jet_universe_contains_special_set (D.tag_of M) T)
    ⟨E, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d, (congrArg _ t).trans (w _)⟩
  obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := etale_and_subring D _ r _ θ' Θ k _ a' ((sc_from_growth g b').tower_10_pow_100 20) _ ch' ((sc_from_growth g b').f_preserves_bound 20) ((count_in_set _ _ 20).trans (up 20))
    ((count_in_set _ _ 20).trans (up 20)) ((count_in_set _ _ 20).trans (up 20)) (fun m => embed_to_r_vector (x1 m).2 ((construct_submodule_family g b 9 11 le_rfl).trans (up 20)))
    (P.approx_relation_monotone_approximation_and_algebraic_transfer vanishing_on_invertible_R_matrices ((count_in_set _ _ 20).trans (up 20))) ⟨𝒢, fun P h => embed_to_r_vector (g1 P h) (((sc_from_growth g b').bounded_succ_instance 1).ge.trans (sc_from_growth g b').up), g2⟩
  have e := ((construct_submodule_family (k := 60) g b' 20 7 le_rfl).trans (sc_from_growth g b').up).trans (G.ackermann_bounded_rank g ok.to_onnf_abbrev.2 (ω + s) b')
  have z : ∀ {σ} {P : MvPolynomial σ ℤ}, spectral_gap_data _ P → spectral_gap_data _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
  exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩

end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.triple_lift
