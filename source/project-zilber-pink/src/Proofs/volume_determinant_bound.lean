import Proofs.analytic_matrix_symplectic
import Proofs.gram_matrix_trace_pairing

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic
open Matrix Complex almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (matrix_over triplet_structure multiplicative_submultiplicative omega_is_good tau_matrix extract_row_from_torus anti_commutes_with_J multiplicative_action_instance den)
open theta_series_lie_algebra (extended_siegel_domain at_5 delta_i low submodule_of_sub corner_pair orbit_stabilizer_axioms)
open theta_series_lie_algebra.siegel_parabolic_covering
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (matrix_quadratic_form_bounds.separating_model_data g M))}

theorem volume_scaling_by_determinant (H : derivation_basis_structure) {γ : multiplicative_submultiplicative (g + r)} (a : theta_series_lie_algebra.fixes_low_vectors γ) {T : triplet_structure (g + r)} (t : T ∈ extended_siegel_domain g r) :
    imag_det_def T = ‖(den γ.1 T).det‖ ^ 2 * imag_det_def (multiplicative_action_instance γ.1 T) := by
  refine imag_det_scaling_under_equiv t.1 (H.action_preserves_parabolic a t).1 (by ext; simp) ?_ (fun j => funext fun k => ?_) (integral_gamma_relation (H.det_nonzero_one_point a t))
  · have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
    rw [map_mul, map_mul] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_J] at this
    exact this
  · have := congrArg (Int.cast : ℤ → ℂ) (congrFun (a j) k)
    simpa [low, Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ)] using this
theorem uniform_bound_from_quadratic (H : derivation_basis_structure) (G : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯) {f : triplet_structure (g + r) → ℂ} {m : theta_series_lie_algebra.neighborhood_structure r ℚ} {e : ℕ} {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ T ∈ extended_siegel_domain g r, ‖f T‖ ^ 2 * imag_det_def T ^ e ≤ K * ‖weighted_trace m (at_5 T)‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ extended_siegel_domain g r, ‖f T‖ ≤ C * ‖matrix_quadratic_form_bounds.rational_theta_series M (delta_i T)‖ ^ (2 * e) * ‖weighted_trace m (at_5 T)‖ := by
  have c0 := G.red.1
  refine uniform_upper_bound H G (C := √(K / ((c ^ 2) ^ g) ^ e)) (Real.sqrt_nonneg _) fun γ a T t => ?_
  have x := h _ (H.action_preserves_parabolic a t.1)
  rw [theta_norm_formula_siegel_parabolic_covering, H.imaginary_part_map_invariance a t.1, ← theta_norm_formula_siegel_parabolic_covering] at x
  have y : ((c ^ 2) ^ g) ^ e ≤ imag_det_def T ^ e := pow_le_pow_left₀ (by positivity) (imag_det_lower_bound c0 t.2.1) e
  rw [volume_scaling_by_determinant H a t.1, mul_pow, ← pow_mul ‖_‖] at y
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖f (multiplicative_action_instance γ.1 T)‖ ^ 2 * (‖(den γ.1 T).det‖ ^ (2 * e) * imag_det_def (multiplicative_action_instance γ.1 T) ^ e) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = ‖(den γ.1 T).det‖ ^ (2 * e) * (‖f (multiplicative_action_instance γ.1 T)‖ ^ 2 * imag_det_def (multiplicative_action_instance γ.1 T) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)

theorem main_result_step_two (H : derivation_basis_structure) (transfer_integral_closure : orbit_stabilizer_axioms) (st : matrix_quadratic_form_bounds.power_existence_for_subgroups) (bound_iterated : theta_series_lie_algebra.germ_valuation_axioms) (hb : theta_series_lie_algebra.measurable_bounded_measurable_bounded_integrability) (main_bounded_result : theta_series_lie_algebra.main_conjecture_unfolded) (quarter_min : theta_functoriality) (tr : real_periodicity_property) (fr : analytic_torsor_property) : zero_sum_existence := by
  rintro n g r 𝔲 D ρ T₀ μ₀ P h₀ M c 𝒯 Γ G im F ⟨k, s, f, hf, hF⟩
  have graded_alg_hom_iterated := hb g r M c 𝒯 G
  obtain ⟨-, B, t, d_a_param, -, hB⟩ := fr n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨t1, t2, -⟩ := tr n g r 𝔲 D ρ T₀ μ₀ P h₀
  have law : ∀ T μ p (a : sq_matrix n ℂ) T', shift_le_x ρ T μ → local_data_structure_p_adic_valuation_galois_2 ρ ℂ p a → shift_le_x ρ T' (a *ᵥ μ) → ∃ (d : triplet_structure (g + r)) (z : ℂ),
      p * extract_row_from_torus T = extract_row_from_torus T' * d ∧ (d = 1 → z = 1) ∧ z ^ 2 = d.det ^ (2 * (g + r + 1)) ∧
        ∀ χ ∈ s, f χ (aᵀ * Matrix.of (B T')) = z ^ k * f χ (B T) := fun T μ p a T' h A h' => by
    obtain ⟨d, y, d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by⟩ := (hB T μ h).2.2 p a T' A h'
    have y0_in_domain_X : y.det ≠ 0 := fun o => pow_ne_zero _ d2 (by rw [← D4_vec_mul_injective, o, zero_pow two_ne_zero])
    refine ⟨d, y.det, d1, fun o => by rw [d3 o, det_one], D4_vec_mul_injective, fun χ m => ?_⟩
    have := (hf χ m).1.wt μ _ (hB T μ h).1 y⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero y0_in_domain_X)
    rw [← complex_sum_bounded_by, mul_nonsing_inv_cancel_right _ _ (Ne.isUnit y0_in_domain_X), det_nonsing_inv, Ring.inverse_eq_inv'] at this
    rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ y0_in_domain_X, one_pow, mul_one]
  have option_degree_weight : ∀ χ ∈ s, ∃ m, growth_condition_siegel_parabolic_covering M (2 * ((g + r + 1) * k)) m fun T => f χ (B T) := fun χ x => by
    obtain ⟨m, e⟩ := P.property_R_monotone_with_params quarter_min H.m1 χ
    have fintype_index : ∀ T ∈ extended_siegel_domain g r, ∀ S : triplet_structure r, S.IsSymm → f χ (B (T + corner_pair g S)) = weighted_trace m S * f χ (B T) := fun T u S y => by
      obtain ⟨μ, h⟩ := P.existence_of_valid_Q_relation_factorization_and_transfer_2 transfer_integral_closure u
      obtain ⟨v, v2, q⟩ := P.nat_mul_exp_sub_one_le quarter_min y
      obtain ⟨A, w⟩ := P.matrix_block_embedding quarter_min H.m1 H.ad_J_is_idempotent_cubed H.galois_division_valuation y q
      obtain ⟨d, z, d1, d2, -, d3⟩ := law T μ _ _ _ h A (w T μ h)
      have := ((hf χ x).1.index v v2 _ _ (hB _ _ (w T μ h)).1).symm.trans (d3 χ x)
      rw [d2 (by rw [d_from_p_and d1, zero_zero_from_blocks, ← fromBlocks_one, fromBlocks_add]; simp), one_pow, one_mul] at this
      rw [← this, ← mul_assoc, weighted_trace, e S v y q, one_mul]
    obtain ⟨C, hC⟩ := (hf χ x).1.bdd μ₀ _ (hB _ _ h₀).1
    have q0 : 0 ≤ imag_det_def T₀ := h₀.1.2.2.det_pos.le
    refine ⟨m, (hf χ x).1.holo.differentiableOn.comp d_a_param.differentiableOn fun T u => (P.existence_of_valid_Q_relation_factorization_and_transfer_2 transfer_integral_closure u).imp fun μ h => (hB _ μ h).1,
      fintype_index, uniform_bound_from_quadratic H G (K := C ^ 2 * imag_det_def T₀ ^ ((g + r + 1) * k) * ‖weighted_trace m (-at_5 T₀)‖ ^ 2) (by positivity) fun T u => ?_⟩
    have y : (at_5 T₀ - at_5 T).IsSymm := ((H.ad_J_is_idempotent_cubed g r).1 _ h₀.1).2.1.sub ((H.ad_J_is_idempotent_cubed g r).1 _ u).2.1
    obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -⟩ := H.matrix_block_embedding u y
    obtain ⟨μ, h⟩ := P.existence_of_valid_Q_relation_factorization_and_transfer_2 transfer_integral_closure u1
    obtain ⟨p, a, A, w⟩ := t2 _ μ h (by rw [triple_product_of_t_minus_one_is_zero, add_sub_cancel])
    have A' := A.map ofRealHom
    obtain ⟨d, z, d1, -, d2, d3⟩ := law _ μ _ _ T₀ h A' (w.symm ▸ h₀)
    have q_bracket_bound := imag_det_scaling_under_equiv u1.1 h₀.1.1 (by ext; simp) (SymplecticGroup.mem_iff'.1 A'.1) A'.2.1 d1
    rw [imag_det_def, double_submodule_via_product, ← imag_det_def] at q_bracket_bound
    have b := pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (d3 χ x)).symm.trans_le (hC a (t1 p a A))) 2
    have i : f χ (B T) = weighted_trace m (-at_5 T₀) * weighted_trace m (at_5 T) * f χ (B (T + corner_pair g (at_5 T₀ - at_5 T))) := by
      rw [fintype_index T u _ y, ← mul_assoc, ← weighted_trace_additive_to_multiplicative, ← weighted_trace_additive_to_multiplicative, show -at_5 T₀ + at_5 T + (at_5 T₀ - at_5 T) = 0 by abel, theta_zero_matrix, one_mul]
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul, ← norm_pow, d2, norm_pow, ← pow_mul, mul_assoc 2] at b
    rw [i, q_bracket_bound, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, ← pow_mul ‖d.det‖]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right b (show 0 ≤ imag_det_def T₀ ^ ((g + r + 1) * k) * ‖weighted_trace m (-at_5 T₀)‖ ^ 2 *
      ‖weighted_trace m (at_5 T)‖ ^ 2 by positivity)).trans_eq ?_) <;> ring
  obtain ⟨e, e0, holds_quadratic_form_packing_bounds⟩ := wt H st G.compatible_structure_canonical_family (θ := theta_series_lie_algebra.co (g := g) (r := r) M) fun T u x => co_none_eq bound_iterated u x
  have w := pow_preserves_growth_class full_space_dense (d := 0) (Submodule.sum_mem (exists_bounded_solution_with_divisibility g M _ Set.univ) fun χ x =>
    (option_degree_weight χ x).elim fun m h => h.shifted_set trivial) (2 * e)
  have := zero_locus_finite_siegel_parabolic_covering bound_iterated main_bounded_result G graded_alg_hom_iterated w fun T u T' u' z hz => by
    obtain ⟨δ, x, rfl⟩ := graded_alg_hom_iterated.sep T u T' u' ⟨z, fun o => ((graded_alg_hom_iterated.off T' u').2 none).elim fun c q => q (by simp [hz, o]), hz⟩
    obtain ⟨a, b⟩ := (graded_alg_hom_iterated.mem δ).1 x
    obtain ⟨γ, m, A⟩ := im.2 δ x
    obtain ⟨μ, h⟩ := P.existence_of_valid_Q_relation_factorization_and_transfer_2 transfer_integral_closure u
    obtain ⟨A', h'⟩ := h.multiplicative_action_instance H.choice_q_H_pi_bound H.galois_division_valuation A
    obtain ⟨d, y, d1, -, d2, d3⟩ := law T μ _ _ _ h A' h'
    obtain rfl : d = den δ.1 T := d_from_p_and d1
    simp only [Pi.pow_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun χ q => ((hf χ q).1.inv γ m _ _ (hB _ _ h').1).symm.trans (d3 χ q), ← Finset.mul_sum, mul_pow,
      pow_mul z, holds_quadratic_form_packing_bounds δ a b T u z hz, ← pow_mul y, show k * (2 * e) = 2 * (k * e) by ring, pow_mul y, d2, ← pow_mul, ← pow_mul]
    congr 2; ring
  refine (congrArg (theta_series_lie_algebra.ring_like_structure_on_relation _ _) (Set.ext fun T => ?_)).mpr this
  simp only [Set.mem_setOf_eq, Pi.pow_apply, Finset.sum_apply, pow_eq_zero_iff (mul_ne_zero two_ne_zero e0.ne')]
  exact ⟨fun ⟨μ, h, z⟩ => ⟨h.1, (hF μ _ (hB T μ h).1).1 z⟩, fun ⟨u, z⟩ =>
    (P.existence_of_valid_Q_relation_factorization_and_transfer_2 transfer_integral_closure u).imp fun μ h => ⟨h, (hF μ _ (hB T μ h).1).2 z⟩⟩

end automorphic_transfer_framework.analytic_matrix_symplectic
