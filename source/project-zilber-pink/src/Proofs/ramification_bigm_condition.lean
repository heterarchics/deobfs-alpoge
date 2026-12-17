import Proofs.diophantine_lift_statement
import Proofs.galois_valuation_transfer
import Proofs.bounded_poly_vanishing

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.R
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic NumberField
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial fraction_ring_embedding lift_zmod_equidistribution_approximation)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point good_set_conditions multiplicative_submultiplicative)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (scaling_factor_existence ht p_adic_condition inner_derivation_mod)
open Classical in
def localization_stability : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (proportional_entries_from (C.θ 3) c₀ p)) →
  fast_growing_bounds_algebraic.growth_param_conditions X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → fast_growing_bounds_algebraic.bounded_growth_height_transcendence.valuation_injectivity_condition C ζ m₀ X → (∀ ψ ∈ Ψ, fast_growing_bounds_algebraic.bounded_growth_height_transcendence.theta_function_properties_trace_identities_and_valuation_bounds t (N * ψ) X) →
  ∀ a m (I : index_data_structure C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : transcendental_witness),
    coeff_ratio_eq Ψ N e a t → I.c₀ = c₀ → ¬ I.t → shift_le_x I ζ x (fun i => y i) → approximation_growth_bounds.E 9 X ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    prime_set_valuation_condition I ζ m₀ (approximation_growth_bounds.E 9 X) P x y 𝒬
end automorphic_transfer_framework.R
namespace almost_complex_lattice_automorphic.H.transcendence_basis_automorphism.frame_homomorphism_existence
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 almost_complex_lattice_automorphic.H.countability_and_automorphisms almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open approximation_growth_bounds (E)
open fast_growing_bounds_algebraic.bounded_growth_height_transcendence (theta_function_properties_trace_identities_and_valuation_bounds)

open Classical in
theorem ramification_condition_holds (field_automorphism_transfer_instance : field_automorphism_transfer) (hm : h_linear_dependence_transfer) (to_witness : primitive_root_conjugation) (pu : h_polynomial_valuation_bound) (automorphism_power_factorization_height_bound_galois_descent : almost_complex_lattice_automorphic.N.automorphism_power_factorization_analytic_structural_axioms) : automorphic_transfer_framework.R.localization_stability := by
  intro D C ζ hz m₀ n N e M B K _ _ _ j Ψ t b c₀ p hp triangular_action_conditions e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = h_val_order
  intro hb hB lt fr hψ
  have h0 : Ψ ⊆ h_val_order := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  have h2 : ∀ ψ ∈ h_val_order, theta_function_properties_trace_identities_and_valuation_bounds t (N * ψ) B := fun ψ h => ((@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ h)).elim
    (fun h => by rw [h, mul_zero]; exact fast_growing_bounds_algebraic.bounded_growth_height_transcendence.bounded_zero_bounded_growth_height_transcendence hB) (hψ _)
  have h3 : h_val_order.card ≤ B := hΨ ▸ (@Finset.card_insert_le _ _ (_) _).trans (by omega)
  have cr : Fintype.card (Fin (C.r 3)) ≤ B := by rw [Fintype.card_fin]; omega
  obtain ⟨q, hq, eq⟩ := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.exists_annihilating_poly_finite_family hB (T := t) (a := fun c => N * b (some c)) cr fun c => h2 _ (hb _).1
  obtain ⟨W, main_result_step_three, main_result_final, coefficient_sum_norm, v0, v1, v2, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6, colon_bound_2⟩ := rational_num_bound hB (N := N) (M := M) (n := n) (by omega) (by omega) (by omega)
  generalize E 1 B = c1 at hq v1
  have x1 := (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) e).mul .identity_is_polynomial_growth
  have c0_prime_bound := x1.mul .identity_is_polynomial_growth
  have one_le_y_x := (c0_prime_bound.add .identity_is_polynomial_growth).add (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) (c1 + N * M + 1))
  have integer_matrix_one := (one_le_y_x.scaling_factor_existence.scaling_factor_existence.add (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) 1)).add (((((fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) (n ^ n)).mul one_le_y_x).pow
    (Fintype.card (Fin (C.r 3)))).mul one_le_y_x).pow 2)
  have n0_times_c0_cubed_bound := (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) m₀).mul .identity_is_polynomial_growth
  have h4 := ((((fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) (N * M)).add (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.identity_is_polynomial_growth.pow B)).add (x1.add (c0_prime_bound.mul c0_prime_bound))).add
    ((n0_times_c0_cubed_bound.mul n0_times_c0_cubed_bound).mul (((integer_matrix_one.mul integer_matrix_one).mul (integer_matrix_one.mul integer_matrix_one)).add ((integer_matrix_one.add (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.transcendental_witness.const (X := W) 1)).mul integer_matrix_one)))).ex coefficient_sum_norm
  rw [bound_g_by_beta_J] at h4
  generalize E 9 B = combined_symplectic_specialization_result at height_one_spectrum_at_five colon_bound_2
  refine fun a m I s s' x k _ y P 𝒬 tow hI ht' loc countable_polynomial z0 r1 r2 minimum_exponential_sum_implies_zero_derivative hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl homogeneous_valuation_norm_bounds => ?_⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_lt_one_comap_iff O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  obtain ⟨𝓔, g1, g2⟩ := predicate_monotone_in_radius_v2 hB j h_val_order ht.1 (fun r => h0 (tow.2.1 r)) h3 triangular_action_conditions (by omega) h2
  rw [v6] at g1
  replace h4 := h4 (P + Y) (by omega)
  obtain ⟨L, _, _, _, i, J, T, hT, left_kernel_of_one_minus_eps, mon, tr⟩ := p_adic_lift_bound ht j fun r => e * Nat.card Λ.G * a (t r)
  have bounded_by_rho : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ bounded_by_rho
  have ju : ∀ o, J (i (b o) / M) = root_of_unity_or_theta C ζ I.c₀ p o := fun o => by
    rw [map_div₀, left_kernel_of_one_minus_eps, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := algebraically_closed_root_existence Λ hp p0 J fun c => ju (some c)
  have variable_inl : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have teichmuller_lift_zero_teichmuller_lift_aggregation : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e variable_inl) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, fin24_to_fin4_integer_table, etale_lifting_2⟩ := two_polynomial_root_structure hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (bound_monotonicity_diophantine_approximation_valuation_3 hq' (by omega)) (bound_monotonicity_diophantine_approximation_valuation_3 hq (by omega)) (mul_pos triangular_action_conditions M0) (up_integer_matrix_bound Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((lattice_reindexing_linear_maps.projection_2 _).pow _).mul (lattice_reindexing_linear_maps.projection_2 _)).mono (by have := teichmuller_lift_zero_teichmuller_lift_aggregation (ha _ (tow.2.1 r)).le; omega) (by simpa using one_le_pow_two _),
        mul_mem (pow_mem (mem_adjoin_range_T T _) _) (mem_adjoin_range_T T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show eval_ring_hom_transcendence_valuation_bounds_3 (fun r => i (t r)) = i.comp (eval_ring_hom_transcendence_valuation_bounds_3 t) from RingHom.ext fun f => (ring_hom_commutes_aeval_valuation_injectivity_ring_hom i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 fin24_to_fin4_integer_table etale_lifting_2
  generalize one_point_weighted_sum_probabilistic_independence_bounds : scaling_factor_existence (scaling_factor_existence Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at etale_lifting_2
  have S : good_tuple_structure_polynomial_representation_and_determinant_solvers Λ I.c₀ p Ψ t N e M ((N * M) ^ scaling_factor_existence Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (etale_lifting_2 _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (((N * M) ^ scaling_factor_existence Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (etale_lifting_2 _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := bounded_coefficient_multivariate_polynomial_existence hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos triangular_action_conditions M0) _).ne')
      (sub_ne_zero.2 h)) (height_monotone_in_index this.1 (by omega)) ((orbit_card_bound hT this.2).trans (by omega))
    exact ⟨N', a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 shift_two using key
  obtain ⟨NF, f_i_nonzero, f1, f2⟩ := fr l Y Λ homogeneous_valuation_norm_bounds p hp _ p0
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos triangular_action_conditions M0) f_i_nonzero) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    up_integer_matrix_bound (product_of_powers_of_two_bound (product_of_powers_of_two_bound (product_of_powers_of_two_bound Nat.lt_two_pow_self.le (up_integer_matrix_bound f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) B)))
      (product_of_powers_of_two_bound (up_integer_matrix_bound Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e variable_inl)) (factorial_exponential_bound (teichmuller_lift_zero_teichmuller_lift_aggregation le_rfl))))
      (up_integer_matrix_bound (product_bound_by_power_valuation_injectivity_ring_hom n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v eval_shift_hom => ⟨0, fun h_valuation_subring_4 O h _ nd hO => ?_⟩⟩
  obtain ⟨w_of_WEx_identity, W_cubed_zero, π, j', ring_int_embedding, left_comp_is_lie_hom, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3⟩ := hQ h_valuation_subring_4 h
  rw [← hO] at w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen h_val_eq_max extended_weight_root_height_bounds_3
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy submatrix_2
  replace submatrix_2 : ∀ f, analytic_path_structure f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    submatrix_2 f a ((ring_hom_commutes_aeval_valuation_injectivity_ring_hom (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := orbit_embedding hO nd
  have twisted_action_on_triple := divisor_valuation_is_unit (dvd_mul_right _ _) u
  have ub := divisor_valuation_is_unit (dvd_mul_right _ _) twisted_action_on_triple
  have nonunit_shift_preserves_nonunit := divisor_valuation_is_unit (dvd_mul_left _ _) twisted_action_on_triple
  have is_unit_det_of_is_unit := divisor_valuation_is_unit (dvd_mul_right _ _) ub
  have integer_matrix_one : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have nat_poly_bound_growth_bound_predicates : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence, map_pow, map_pow] at h; exact h
  have matrix_right_inverse : ∀ f : MvPolynomial h_val_order ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    g2 F G.j _ fun f hf => (aeval_rename _ _ _).symm.trans (submatrix_2 (rename (fun ψ : h_val_order => s ψ) f)
      (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.rename_preserves_coeff_bound _ (mv_poly_height_bound_mono (g1 f hf).1 (by omega))) ((aeval_rename _ _ _).trans (r1 f (g1 f hf).2)))
  clear g1 g2
  have matrix_left_inverse : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using submatrix_2 _ (mv_poly_height_bound_mono (mv_poly_height_bound_sub (mv_poly_height_bound_mono (variable_satisfies (s (b o))) (Nat.le_add_left 1 M)) (mv_poly_height_bound_mul
        (mv_poly_const_height_bound (n := M) Nat.lt_two_pow_self.le) (variable_satisfies (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have unit_shift_lemma : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using submatrix_2 _ ((((integer_matrix_properties.X (s (t r))).mono (by omega) le_rfl).sub_2 ((((integer_matrix_properties.X I.z).pow (a (t r))).mul
        (integer_matrix_properties.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using prime_at_least_two (a := 1) (b := P) (by omega))) (by simp [minimum_exponential_sum_implies_zero_derivative])
  have pair_four_eq_neg_2 : ∀ z, V z ∈ over_element_in_subring fun o => i (b o) / M := fun z => adjoin_membership_transfer (.id L)
    (fun c => T_i_in (fun o => i (b o) / M) (some c)) (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨q', hq'.1, (hV z).2⟩)
  have K_difference_in_span : ξ I.z ≠ 0 := fun h => integer_matrix_one ((hy _).symm.trans (by rw [h, val_phi_zero]))
  obtain ⟨φ, g, g_at_base, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := S.scaled_y0 tr h0 (fun o => ⟨(hb o).1, hu o⟩) pair_four_eq_neg_2 G ok K_difference_in_span matrix_right_inverse matrix_left_inverse unit_shift_lemma
  obtain ⟨q'', V', hq'', hV'⟩ := algebraically_closed_root_existence Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.max_bound_bounded_arithmetic_instances_3_2 field_automorphism_transfer_instance to_witness pu automorphism_power_factorization_height_bound_galois_descent loc eval_shift_hom lp integer_matrix_one w_of_WEx_identity (fun ψ h => ⟨(W_cubed_zero ψ h).1.le, nat_poly_bound_growth_bound_predicates (W_cubed_zero ψ h).2⟩) ((matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_lt_one_comap_iff O _ _).1 W_Ex_zero_if_EE_eigen)
    (fun z h c => (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_le_comap_iff O _ _ _).1 (h_val_eq_max ⟨z, h⟩ ((matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_lt_one_comap_iff O _ _).2 c))) (nat_poly_bound_growth_bound_predicates extended_weight_root_height_bounds_3)
    (Nat.not_dvd_of_pos_of_lt ring_int_embedding (by omega)) f2 ?_ (divisor_valuation_is_unit (dvd_mul_right _ _) nonunit_shift_preserves_nonunit) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g g_at_base g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, is_unit_det_of_is_unit, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, divisor_valuation_is_unit (dvd_mul_right _ _) is_unit_det_of_is_unit, divisor_valuation_is_unit (dvd_mul_left _ _) nonunit_shift_preserves_nonunit, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := shift_two (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ divisor_valuation_is_unit ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact adjoin_membership_transfer (.id F) (fun c => T_i_in ξ _) (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨q'', hq''.1, (hV' z).2⟩)
end almost_complex_lattice_automorphic.H.transcendence_basis_automorphism.frame_homomorphism_existence
