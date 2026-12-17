import Proofs.iterated_power_inequalities
import Proofs.level3_conjugation_embedding
import Proofs.equivariant_homomorphism

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation gl_scaling_invariance
open W (multiplicative_submultiplicative irreducibility_and_nonzero derivation_as_end integrality_conditions_main)

variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem identity_action_trivial_approximation_valuation_bounds_2 (y : vec_2 D.n ℝ) : multiplicative_action_instance (1 : gl_int D.n) y = y := by
  simp [multiplicative_action_instance, Matrix.map_one]
theorem action_multiplicative_approximation_valuation_bounds_2 (a b : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance (a * b) y = multiplicative_action_instance a (multiplicative_action_instance b y) := by
  rw [← of_equals, mul_integral_extension_automorphism_2, matrix_product_composition_filtered_ring_approximation, of_equals, of_equals]
theorem action_preserves_set_X_approximation_valuation_bounds_2 {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) {y : vec_2 D.n ℝ} (m : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X :=
  of_equals γ y ▸ (gamma_in_level3_implies h).2.2.2 y m
theorem trivial_module_map_preservation {α : sq_matrix D.n ℚ} (a : D.matroid_isomorphism D α) {U : nat_le_mul_class D.n} (h : D.shift_deriv U = ⊥) :
    D.shift_deriv (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : nat_le_mul_class D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem action_preserves_condition_approximation_valuation_bounds_2 {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) {x : vec_2 D.n ℝ} (c : D.matrix_entrywise_bounded_analytic x) : D.matrix_entrywise_bounded_analytic (multiplicative_action_instance γ x) := by
  have a := gamma_in_level3_implies h
  obtain ⟨-, -, -, m, -⟩ := f_property D D (map_int_to_rat γ) _ x a (strong_implies_weak_condition (projection_satisfies_relation c.1))
  refine ⟨action_preserves_set_X_approximation_valuation_bounds_2 h c.1, ?_⟩
  rw [← of_equals]
  change D.shift_deriv (D.minimal_sub_object (map_to_real_x (map_int_to_rat γ) *ᵥ x)) = ⊥
  rw [m]
  exact trivial_module_map_preservation a c.2
theorem determinant_bound_lower {B : ℕ} (f_preserves_bound : growth_param_conditions B) (z : gl_scaling_invariance.spectral_gap_data D B) : (transpose_relation D.L ℤ).det.natAbs + 1 ≤ A 6 B := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => (det_minor_abs_bound z i j))
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (transpose_relation D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n := by
    have : ((transpose_relation D.L ℤ).det.natAbs : ℤ) ≤ ((D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast at h ⊢; exact h
    exact_mod_cast this
  have n1 : D.n ≤ A 0 B := z.1
  have index_three : B ≤ A 0 B := le_rfl
  have m1 : B * B ≤ A 1 B := filter_mul_step f_preserves_bound index_three index_three
  have double_poly_map : D.n * (B * B) ≤ A 2 B := filter_mul_step f_preserves_bound (up n1) m1
  have ad_J_is_idempotent_cubed : D.n * (D.n * (B * B)) ≤ A 3 B := filter_mul_step f_preserves_bound (up n1) double_poly_map
  have pow_four_le_two_pow : (D.n * (D.n * (B * B))) ^ D.n ≤ A 4 B := nat_poly_bound_growth_bound_predicates f_preserves_bound ad_J_is_idempotent_cubed (up n1)
  have bracket_mul_vec_commute_phi : D.n.factorial ≤ A 4 B := up (A_factorial_bound f_preserves_bound n1)
  have field_extension_rational_function_closure := filter_mul_step f_preserves_bound bracket_mul_vec_commute_phi pow_four_le_two_pow
  exact (Nat.add_le_add_right h' 1).trans (ad f_preserves_bound field_extension_rational_function_closure (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))
theorem determinant_instance : W.theta_functoriality D D 1 ((transpose_relation D.L ℤ).det.natAbs + 1) ((transpose_relation D.L ℤ).det.natAbs + 1) := by
  refine ⟨⟨1, one_pos, by omega, fun i j => ?_⟩, by simp, fun x => by simp, fun y m => by simpa [integrality_conditions_main] using m, ?_,
    fun v _ => Submodule.subset_span ⟨1, v, fun z => by simp, by simp⟩⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · push_cast; rw [Int.abs_eq_natAbs]; omega
theorem algebraic_approximation_transfer {F : ℕ → ℕ} (g : fast_growing_structure F) {B k c : ℕ} (f_preserves_bound : growth_param_conditions B) (hn : D.n ≤ B) (hk : k ≤ B) (hc : c ≤ F B)
    (hX : (transpose_relation D.L ℤ).det.natAbs + 1 ≤ A 6 B) {t : gl_int D.n} {w : vec_2 D.n ℝ}
    (st : pure_shimura_bounds_composite_structure ((D.n * F B + 1) ^ B) t)
    (al : coordinate_integrality ℝ (F (((transpose_relation D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B)) w) : coordinate_integrality ℝ (iterate_99 F B) (multiplicative_action_instance t w) := by
  have scaled_basis_function : growth_param_conditions (F B) := f_preserves_bound.trans (eval_le_constant_bound g B)
  have a1 : (transpose_relation D.L ℤ).det.natAbs + 1 + B ≤ A 7 B := ad f_preserves_bound hX (base_three_property_automorphism_valuation_transfer le_rfl)
  have a2 : (transpose_relation D.L ℤ).det.natAbs + 1 + B + k ≤ A 8 B := ad f_preserves_bound a1 (base_three_property_automorphism_valuation_transfer hk)
  have a3 : (transpose_relation D.L ℤ).det.natAbs + 1 + B + k + 2 ≤ A 0 (F B) := (up (ad f_preserves_bound a2 (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) (by decide : 9 ≤ 9)).trans (g.le B)
  have a_le_t_minus_invR_times_J_with_Q : ((transpose_relation D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B ≤ A 2 (F B) := ad scaled_basis_function (nat_poly_bound_growth_bound_predicates scaled_basis_function a3 hc) (base_three_property_automorphism_valuation_transfer (eval_le_constant_bound g B))
  have ackermann_bound_by_A : F (((transpose_relation D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B) ≤ F (F (F B)) :=
    g.mono ((up a_le_t_minus_invR_times_J_with_Q (by decide : 2 ≤ 9)).trans (g.le _))
  have s1 : D.n * F B ≤ A 1 (F B) := filter_mul_step scaled_basis_function (hn.trans (eval_le_constant_bound g B)) le_rfl
  have s2 : D.n * F B + 1 ≤ A 2 (F B) := ad scaled_basis_function s1 (ring_hom_agreement_on_vanishing_elements scaled_basis_function (by decide))
  have cancellation_mod_three : (D.n * F B + 1) ^ B ≤ A 3 (F B) := nat_poly_bound_growth_bound_predicates scaled_basis_function s2 (base_three_property_automorphism_valuation_transfer (eval_le_constant_bound g B))
  have existence_bound_nat_param : (D.n * F B + 1) ^ B ≤ F (F (F B)) := ((up cancellation_mod_three (by decide : 3 ≤ 9)).trans (g.le _)).trans (eval_le_constant_bound g _)
  have witt_frobenius_correction_poly : growth_param_conditions (F (F (F B))) := (scaled_basis_function.trans (eval_le_constant_bound g _)).trans (eval_le_constant_bound g _)
  have K2 : 2 ≤ F (F (F B)) := (show 2 ≤ 65536 by decide).trans witt_frobenius_correction_poly
  have fin : A 1 (F (F (F B))) ≤ iterate_99 F B := bound_witness g (i := 3) (j := 1) le_rfl
  intro j
  change vanishing_ideal_cone_geometry (iterate_99 F B) (∑ l, ((t.1 j.1 l : ℤ) : ℝ) * w l)
  have hm : ∀ l ∈ (Finset.univ : Finset (Fin D.n)), vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[4] (F (F (F B)))) (((t.1 j.1 l : ℤ) : ℝ) * w l) := fun l _ =>
    tower_exp_and_integral_bounds.set_closed_under_mul_representation_galois_scaled_hom (tower_exp_and_integral_bounds.alpha_k_is_integer ((st j.1 l).1.trans (by exact_mod_cast existence_bound_nat_param)) (by omega)) (tower_exp_and_integral_bounds.denominator_monotone (al (l, ())) ackermann_bound_by_A) K2
  have hs := tower_exp_and_integral_bounds.bounded_finsum (s := Finset.univ) (by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (hn.trans ((eval_le_constant_bound g B).trans ((eval_le_constant_bound g _).trans (eval_le_constant_bound g _)))).trans (tower_exp_and_integral_bounds.R_le_iterated_F 4 _)) hm
  exact tower_exp_and_integral_bounds.denominator_monotone hs (by rw [← Function.iterate_add_apply]; exact (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k witt_frobenius_correction_poly).trans fin)
theorem conditional_property_d_holds : conditional_property_d := fun cos F g red span_implies_adjoin dim bounded_vanishing_extends D R s submatrix_2 => by
  have e0 : ∀ B, F B ≤ iterate_99 F B := fun B => A_compose_function_bound g (j := 0) (by decide)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro B hB Γ k n f lv sec li
    have filter_bilinear_form_step := monotone_in_rank_bound s hB
    have f_preserves_bound : growth_param_conditions B := filter_bilinear_form_step.1
    obtain ⟨c, hc, e⟩ := dim D B filter_bilinear_form_step submatrix_2
    have h := e D 1 _ Γ B k n (fun i y => f y i) submatrix_2 le_rfl determinant_instance lv sec li
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have scaled_basis_function : growth_param_conditions (F B) := f_preserves_bound.trans (eval_le_constant_bound g B)
    have x0 : (transpose_relation D.L ℤ).det.natAbs + 1 + 2 ≤ A 0 (F B) :=
      (up (ad f_preserves_bound (determinant_bound_lower f_preserves_bound (implies_galois_descent_iterated_bounds_4 filter_bilinear_form_step)) (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) (by decide : 7 ≤ 9)).trans (g.le B)
    have p1 : ((transpose_relation D.L ℤ).det.natAbs + 1 + 2) ^ c ≤ A 1 (F B) := nat_poly_bound_growth_bound_predicates scaled_basis_function x0 hc
    exact (filter_mul_step scaled_basis_function p1 (base_three_property_automorphism_valuation_transfer (eval_le_constant_bound g B))).trans (A_compose_function_bound g (by decide))
  · intro B hB Γ k hk f lv sec hf
    have filter_bilinear_form_step := monotone_in_rank_bound s hB
    have f_preserves_bound : growth_param_conditions B := filter_bilinear_form_step.1
    obtain ⟨c, hc, e⟩ := bounded_vanishing_extends D.n B f_preserves_bound filter_bilinear_form_step.2.1.1
    refine e D _ le_rfl submatrix_2 determinant_instance.2.2.2.2.1 Γ B k f lv sec fun y sp => ?_
    have h_lattice_le_t : R ≤ ((transpose_relation D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B := hB.trans le_add_self
    obtain ⟨⟨γ, hγ, cm, al⟩, -⟩ := span_implies_adjoin D _ y (monotone_in_rank_bound s h_lattice_le_t) (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.approximation_level_monotone sp le_self_add)
    have gen := (red D B filter_bilinear_form_step).2.2 3 (by decide) ((show 3 ≤ 65536 by decide).trans f_preserves_bound)
    obtain ⟨t, ht, st, hδ⟩ := cos D (F B) B Γ gen lv γ⁻¹ (inv_mem hγ)
    have Y_main : y ∈ D.X := sp.1.1
    have growth_rate_param : multiplicative_action_instance t (multiplicative_action_instance γ y) ∈ D.X := action_preserves_set_X_approximation_valuation_bounds_2 ht (action_preserves_set_X_approximation_valuation_bounds_2 hγ Y_main)
    have ye : y = multiplicative_action_instance (γ⁻¹ * t⁻¹) (multiplicative_action_instance t (multiplicative_action_instance γ y)) := by
      rw [← action_multiplicative_approximation_valuation_bounds_2, ← action_multiplicative_approximation_valuation_bounds_2, show γ⁻¹ * t⁻¹ * t * γ = 1 by group, identity_action_trivial_approximation_valuation_bounds_2]
    have local_surjectivity_near_identity := (equivariant_function_characterization_filtered_ring_approximation.1 sec).2 _ hδ _ growth_rate_param
    rw [ye, local_surjectivity_near_identity, hf _ ⟨action_preserves_condition_approximation_valuation_bounds_2 ht cm, algebraic_approximation_transfer g f_preserves_bound filter_bilinear_form_step.2.1.1 hk hc (determinant_bound_lower f_preserves_bound (implies_galois_descent_iterated_bounds_4 filter_bilinear_form_step)) st al⟩, mul_zero]
  · intro B hB M lv
    obtain ⟨h1, h2⟩ := (red D B (monotone_in_rank_bound s hB)).2.2 M lv.1 lv.2.2
    have l := e0 B
    have sg : ∀ γ : gl_int D.n, pure_shimura_bounds_composite_structure (F B) γ → pure_shimura_bounds_composite_structure (iterate_99 F B) γ := fun γ h i j =>
      ⟨(h i j).1.trans (by exact_mod_cast l), (h i j).2.trans (by exact_mod_cast l)⟩
    exact ⟨h1.trans (Subgroup.closure_mono fun γ h => ⟨h.1, sg γ h.2⟩), fun γ m => (h2 γ m).imp fun t h => ⟨sg t h.1, h.2⟩⟩
end fast_growing_bounds_algebraic.approximation_valuation_bounds
