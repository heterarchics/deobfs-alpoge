import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.eigenvector_norm_bounds

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.matrix_action_eigenvalue_bounds
open almost_complex_lattice_automorphic Matrix Complex Filter K almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
variable {D : data_bundle_almost_complex_lattice_automorphic} {a : D.cone_data_approximation_admissibility} {R b : ℕ}

instance integer_matrix_norm_bound {s : Sc} {i j k l : ℕ} {α : Type} [derivation_basis_structure ℝ α] [sc_reaches_class s a.m k] [sc_reaches_class s D.n j] [∀ x y, sc_reaches_class s (a.N x y).natAbs l] {f : α → Fin a.m → ℂ}
    [h : strong_transcendental_witness ℝ s f i] : transcendental_witness ℝ s (fun p => a.cone_vector (f p)) (max (max i j) (max k l) + 4) :=
  have := h.p; have : sc_reaches_class s (to_lex_ordering ℝ α) i := ⟨h.p.c⟩
  (inferInstance : transcendental_witness ℝ s (fun p => ∑ j, f p j • fun i => (a.N j i : ℂ)) _).up'
theorem m_leq_D_n (a : D.cone_data_approximation_admissibility) : a.m ≤ D.n := by simpa using a.ind.fintype_card_le_finrank

set_option maxHeartbeats 1000000 in
theorem valuation_of_zero_eq_zero (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) (h : bounded_integral_element_bounded_integrality D R) (l : A 300 R ≤ b) (c : diophantine_approximation_and_covering.algebraic_element R a) : differential_matrix_data R b a := by
  have B := h.1
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two B
  have : diophantine_approx_class (sc_from_ack_two B) D 0 := ⟨h⟩
  have : sc_reaches_class (sc_from_ack_two B) a.m 0 := ⟨(m_leq_D_n a).trans h.2.1.1⟩
  have : ∀ x y, sc_reaches_class (sc_from_ack_two B) (a.N x y).natAbs 0 := fun x y => .implies_X (c.N x y)
  obtain ⟨ρ, product_triple_le, e⟩ := c.K
  have : sc_reaches_class (sc_from_ack_two B) ρ 0 := ⟨product_triple_le⟩
  have mk : ∀ x, x ∈ a.K ↔ x ∈ D.X ∧ ‖x‖ ≤ ρ := fun x => by rw [e]; rfl
  obtain ⟨π, p0, p1, -, two_pow_le_ack_three, pow_four_le_two_pow⟩ := c.to_onnf_abbrev
  have : ∀ i, K.algebraic_element ℚ (sc_from_ack_two B) (π i) 0 := fun i => .e_is_idempotent (p0 i)
  have bad_reduction_condition : 1 ≤ R := le_trans (by decide) B
  have lb : ∀ j ≤ 299, A 1 (A j R) ≤ b := fun j q => (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by omega))).trans l
  have sq : ∀ {α : sq_matrix D.n ℚ}, coordinate_integrality ℚ ((sc_from_ack_two B).tower_10_pow_100 20) α → neighborhood_structure b α := fun q => square_upper_bound (fun i j => q (i, j, ())) ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans l)
  have iso := pow_four_le_two_pow R (Nat.cast_pos.2 bad_reduction_condition)
  have matrix_right_inverse := top a p1 two_pow_le_ack_three R
  have sα : K.algebraic_element ℚ (sc_from_ack_two B) (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) 20 := ⟨by
    rw [Finset.sum_congr rfl fun (i : Fin 5) _ => show (R : ℚ) ^ (2 - (i.val : ℤ)) • π i = ((R : ℚ) ^ 2 * (R : ℚ)⁻¹ ^ i.val) • π i by
      rw [zpow_sub₀ (Nat.cast_pos.2 bad_reduction_condition).ne', zpow_natCast, div_eq_mul_inv, inv_pow, zpow_ofNat]]
    exact cons_bit _ 20⟩
  generalize (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) = α at iso matrix_right_inverse sα
  have H : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.structure_morphism_data (a.cone_vector fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧
      ‖map_to_real_x α *ᵥ y‖ ≤ b + ‖y‖ / R ∧ ∀ g, uniformly_expressible_family D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ b * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ b * (1 + ‖g *ᵥ y‖) := by
    refine asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound B) (S := fun u => ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.structure_morphism_data (a.cone_vector fun j => I * t j) x y →
      ‖y‖ ≤ u * (1 + ‖t‖) ∧ ‖map_to_real_x α *ᵥ y‖ ≤ u + ‖y‖ / R ∧ ∀ g, uniformly_expressible_family D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ u * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ u * (1 + ‖g *ᵥ y‖)) (by simp only [mk]; exact predicate_approximation_truncation (sc_from_ack_two B) 150) ?_ (lb 150 (by decide))
    obtain ⟨U, upper_sub, hU⟩ := uniform_bound_for_parametric_family a
    obtain ⟨V, eval_subst_valuation, hV⟩ := coordinate_growth_bound cn a
    obtain ⟨W, hW⟩ := is_rat_of a (by positivity) matrix_right_inverse
    filter_upwards [eventually_ge_atTop U, eventually_ge_atTop V, eventually_ge_atTop W, eventually_ge_atTop (U * V)]
      with u l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound x hx t t0 y q
    have r1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 bad_reduction_condition
    refine ⟨(hU _ (le_add_of_nonneg_right (norm_nonneg t)) t (fun j => ⟨t0 j, le_add_of_nonneg_of_le zero_le_one
      ((le_abs_self _).trans (norm_le_pi_norm t j))⟩) x hx y q).trans (by gcongr), (hW x hx t t0 y q).trans (add_le_add m_divisible_by_three ?_),
      fun g r i => ?_⟩
    · rw [inv_mul_eq_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg y) (by linarith) (by nlinarith)
    have v := hV x (a.annihilator_is_zero.2 hx) t t0 y q g r i
    exact ⟨((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (Real.norm_of_nonneg (t0 j)).trans_le (v j)).trans (by gcongr),
      (hU _ (one_le_mul_of_one_le_of_one_le eval_subst_valuation (le_add_of_nonneg_right (norm_nonneg _))) t (fun j => ⟨t0 j, v j⟩) x hx y q).trans
        ((mul_assoc _ _ _).ge.trans (by gcongr))⟩
  have G := fun γ (g : preserves_structure D.L D.y₀ γ) x hx t t0 y q => (H x hx t t0 y q).2.2 _ (inverse_gamma_preserves_property g) fun j => integer_scaling_in_lattice γ⁻¹ (a.ind.ne_zero j)
  refine ⟨fun x hx z integer_matrix_one => ?_, fun x hx t t0 y q => ⟨(H x hx t t0 y q).1, ?_⟩, fun y _ γ g ⟨t, t0, x, hx, q⟩ => ?_,
    ⟨α, ⟨iso, sq sα.al⟩, fun y ⟨t, t0, x, hx, q⟩ => (H x hx t t0 y q).2.1⟩, fun ν s => ?_⟩
  · have E := asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound B) (S := fun u => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ u * (z j).im) → ∃ y, D.structure_morphism_data (a.cone_vector z) x y)
      (by simp only [mk]; exact predicate_approximation_truncation (sc_from_ack_two B) 150) (by
        obtain ⟨η, eta_pos, O, -, o, k, -⟩ := block_embed D 1 a a.K one_pos a.annihilator_is_zero.1 a.annihilator_is_zero.2
        filter_upwards [eventually_gt_atTop η⁻¹] with u l x hx z integer_matrix_one
        refine k x (a.annihilator_is_zero.2 hx) (o ⟨x, hx, rfl⟩) z fun j => lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ (integer_matrix_one j)) ((inv_pos.2 eta_pos).trans l).le
        linarith [(inv_lt_iff_one_lt_mul₀ eta_pos).1 l]) (b := (sc_from_ack_two B).tower_10_pow_100 151) gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le
    have total_scale : ∀ j, -1 ≤ ((sc_from_ack_two B).tower_10_pow_100 151 : ℝ) * (z j).im := fun j => le_trans (by
      rw [mul_neg, mul_one_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (Nat.cast_le.2 ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans l)) b.cast_nonneg)
        (mul_le_mul_of_nonneg_left (integer_matrix_one j) (Nat.cast_nonneg _))
    obtain ⟨y, q⟩ := E x hx z total_scale
    exact ⟨y, q, asymptotic_relation_real_two_dim (gl_scaling_invariance.tower_one_lower_bound B) (S := fun p => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ ((sc_from_ack_two B).tower_10_pow_100 151 : ℝ) * (z j).im) → ‖z‖ ≤ p.1 →
      ∀ y, D.structure_morphism_data (a.cone_vector z) x y → ‖y‖ ≤ p.2 ∧ ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ≤ p.2 ∧ 1 ≤ p.2 * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖)
      (by simp only [mk]; exact bounded_equivalence_monotone (sc_from_ack_two B) 200) (transpose_2 cn a E) (fun t t' u _ l k x hx z integer_matrix_one total_scale => k x hx z integer_matrix_one (total_scale.trans l))
      (lb 200 (by decide)) (norm_nonneg z) le_rfl x hx z total_scale le_rfl y q⟩
  · simpa only [one_mulVec] using ((H x hx t t0 y q).2.2 1 ⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩ fun j => by
      have := integer_scaling_in_lattice 1 (a.ind.ne_zero j)
      rwa [show gl_int_to_matrix_R ℝ (1 : gl_int D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one] at this).1
  · simpa only [multiplicative_action_instance, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).2, one_mulVec] using (G γ g x hx t t0 _ q).2
  · have : K.algebraic_element ℚ (sc_from_ack_two B) ν 0 := ⟨fun y => s y.1⟩
    exact ⟨_, ⟨(coprimality_of_Z_up a ν rfl).1, sq (cons_bit _ 20)⟩, (coprimality_of_Z_up a ν rfl).2⟩

theorem small_nats_distinct_mod_p_private (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) {F : ℕ → ℕ} (g : fast_growing_structure F) : galois_descent_framework (iterate_99 F) :=
  fun _ R _ h l _ c => valuation_of_zero_eq_zero cn block_embed h ((infl_bound_via_A g (by decide) R).trans l) c

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.matrix_action_eigenvalue_bounds
