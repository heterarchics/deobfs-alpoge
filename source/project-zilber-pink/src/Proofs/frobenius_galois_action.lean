import Proofs.galois_scaled_homomorphisms
import Proofs.bounded_degree_growth_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.prime_ideal_covering_property
open Matrix Module Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U IntermediateField
open expressible_by_small_shifted_circuit (fixed_weight_structure scaling_factor_existence)
open frobenius_lift_framework (rule_entry)
open matrix_degree_bounded (multiplier_structure)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open transfer_structure_congruence.p_adic_density_averaging (sum_bounded_by_pow pow_le_pow_of_le_pow)

def valuation_bound_condition_height_growth_bounds_2 (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (v : rule_entry p) x δ, c < p → diophantine_valuation_approximation.has_relatively_compact_range v → v.σ ζ = ζ →
  D.matrix_entrywise_bounded_analytic x → PerfectoidData D v x δ → ∀ x' u, (S.C D).is_Galois_equivariant_pair v.σ x x' u → ∃ α, (∃ j, multiplier_structure D D (p ^ j) α) ∧ matrix_degree_bounded.transpose_2 α x = x' ∧
    ∀ d β, Nat.Coprime d p → multiplier_structure D D d β → matrix_degree_bounded.transpose_2 β x' = x → ∀ (z : vec_2 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (I • unit_conjugate x) *ᵥ z = (k : ℂ) • z → matrix_degree_bounded.le_pow_base_bound (β * α) *ᵥ z = a • z → v.ν a = v.ν p ^ k
def separable_unitary_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ x ∈ D.X, ∀ δ, D.Hom D δ → δ.det ≠ 0 → map_to_real_x δ *ᵥ x = x → (minpoly ℚ δ).Separable ∧ ∀ b ∈ scaling_factor_existence δ, ‖b‖ = 1

theorem ramification_controlled_set.add_union_x {Y Y' M M' T} (h : ramification_controlled_set Y M) (h' : ramification_controlled_set Y' M') (a : M ∣ T) (b : M' ∣ T) (t : 0 < T) : ramification_controlled_set (Y ∪ Y') T :=
  ⟨t, fun l O σ p v i d x m => m.elim (h.2 l O σ p v i (fun e => d (e.trans a)) x) (h'.2 l O σ p v i (fun e => d (e.trans b)) x)⟩
theorem rel_from_commuting_products {κ : Type} {x : κ → ℂ} (h : x ≠ 0) {σ τ : fixed_weight_structure} (e : ∀ i j, σ (x i / x j) = τ (x i / x j)) :
    valid_params_probabilistic_independence_bounds (fun i => σ (x i)) fun i => τ (x i) := by
  obtain ⟨j, a : x j ≠ 0⟩ := Function.ne_iff.1 h
  have b := (map_ne_zero τ).2 a
  exact ⟨τ (x j) / σ (x j), div_ne_zero b ((map_ne_zero σ).2 a), funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← map_div₀, e, map_div₀, div_mul_cancel₀ _ b]⟩
theorem rational_num_bound (C C₀ c n : ℕ) (c0 : 0 < C₀) : ∃ a : ℕ, ∀ d N q E : ℕ, 0 < d → 0 < N → N ≤ C * E ^ 2 → E ≤ ((q * 2) ^ n) ^ n →
    q ≤ (⌈Real.log (C₀ * N : ℕ)⌉₊ + d + 2) ^ c → (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a := by
  refine ⟨C + ((C₀ + 1 + 1 + 1 + 1) * c + 1) * n * n * 2, fun d N q E d0 triangular_action_conditions h1 h2 h3 => ?_⟩
  obtain ⟨l1, choice_q_H_pi_bound⟩ := log_three_n_bounds triangular_action_conditions
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 d0
  have t := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg (C₀ * N))).le
  generalize ⌈Real.log (C₀ * N : ℕ)⌉₊ = m at t h3
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 c0.ne') (Nat.cast_ne_zero.2 triangular_action_conditions.ne')] at t
  have m_divisible_by_three := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 c0)
  have x1 : Real.log N ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have c0_prime_bound : (d : ℝ) + 2 ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have x0 : 2 ≤ d * Real.log (3 * N) + 2 := by nlinarith
  generalize d * Real.log (3 * N) + 2 = X at *
  have one_le_y_x : (q : ℝ) ≤ _ := (show (q : ℝ) ≤ (m + d + 2 : ℝ) ^ c by exact_mod_cast h3).trans (pow_le_pow_of_le_pow (by positivity)
    (le_trans (by linarith) (sum_bounded_by_pow x0 (sum_bounded_by_pow x0 (nat_cast_le_pow_of_ge_two x0 C₀) x1) c0_prime_bound)) c)
  have y2 : (E : ℝ) ≤ _ := (show (E : ℝ) ≤ ((q * 2 : ℝ) ^ n) ^ n by exact_mod_cast h2).trans (pow_le_pow_of_le_pow (by positivity)
    (pow_le_pow_of_le_pow (by positivity) ((mul_le_mul one_le_y_x x0 zero_le_two (by positivity)).trans_eq (pow_succ X _).symm) n) n)
  rw [pow_add]
  exact (show (N : ℝ) ≤ C * (E : ℝ) ^ 2 by exact_mod_cast h1).trans
    (mul_le_mul (nat_cast_le_pow_of_ge_two x0 C) (pow_le_pow_of_le_pow (by positivity) y2 2) (by positivity) (by positivity))
theorem norm_le_l1_bound {p : ℕ} (v : rule_entry p) {k : ℤ} (h : |k| ≤ 1) {a : ℂ} (e : v.ν a = v.ν p ^ k) : v.ν (p * a) ≤ 1 := by
  have := v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)
  rw [map_mul, e, ← zpow_one_add₀ this.ne']
  exact zpow_le_one₀ this (expressible_by_small_shifted_circuit.units_map_uniformizer v).le (by have := abs_le.1 h; omega)
theorem hom_composition_action {D : data_bundle_almost_complex_lattice_automorphic} (α β : sq_matrix D.n ℚ) (x) : matrix_degree_bounded.transpose_2 (α * β) x = matrix_degree_bounded.transpose_2 α (matrix_degree_bounded.transpose_2 β x) :=
  (congrArg (· *ᵥ x) (rat_det_mul α β)).trans (mulVec_mulVec _ _ _).symm
theorem inverse_action_identity {D : data_bundle_almost_complex_lattice_automorphic} {α β : sq_matrix D.n ℚ} (h : α * β = 1) (x) : matrix_degree_bounded.transpose_2 α (matrix_degree_bounded.transpose_2 β x) = x :=
  (hom_composition_action α β x).symm.trans (h ▸ (congrArg (· *ᵥ x) coe_matrix_one).trans (one_mulVec x))

theorem main_conclusion_bounded_degree_galois_centralizer (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (esymm_small_valuation_identity_gaussian_sum_period_domain : matrix_quadratic_form_bounds.gaussian_sum_period_domain.degree_bound_and_log_growth) (f1 : bilinear_form_shift_operator.solve_linear_system) (combine_tori : matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element) (multiplicative_theta_operator_algebra : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) (ch : E.arc_relation_property) (pl : diophantine_valuation_approximation.arith_frob_at_existence)
    (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (property_N : separable_unitary_condition) (S : zeta_measure_structure) (fr : valuation_bound_condition_height_growth_bounds_2 S) {D : data_bundle_almost_complex_lattice_automorphic} (ite_choice : Top.is_zero_or_monomial D) : bounded_degree_growth_bounded_degree_galois_centralizer S D := by
  classical
  obtain ⟨c₀, ζ, analytic_at_zeta, fr⟩ := fr D ite_choice
  obtain ⟨B, a3⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨f, f_i_nonzero, h_infinite_place, h_automorphism_fix, l_fixes_vector_c⟩ : ∃ f : Polynomial ℚ, f ≠ 0 ∧ I ∈ f.rootSet ℂ ∧ ζ ∈ f.rootSet ℂ ∧ (S.C D).ζ 3 ∈ f.rootSet ℂ := by
    obtain ⟨f, a, b⟩ : IsAlgebraic ℚ I := (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).isAlgebraic
    obtain ⟨⟨g, a', b'⟩, h, a'', b''⟩ := And.intro analytic_at_zeta a3
    have := mul_ne_zero (mul_ne_zero a a') a''
    exact ⟨_, this, by simp only [Polynomial.mem_rootSet_of_ne this, map_mul, b, b', b'', mul_zero, zero_mul, and_self]⟩
  obtain ⟨M₀, u0⟩ := galois_descent_valuation_2 (f.rootSet_finite ℂ) (fun σ _ => expressible_by_small_shifted_circuit.ring_equiv_preserves_roots σ) fun a m => ⟨f, f_i_nonzero, (Polynomial.mem_rootSet.1 m).2⟩
  obtain ⟨c, two⟩ := iterate_R_ge_two esymm_small_valuation_identity_gaussian_sum_period_domain f1 combine_tori multiplicative_theta_operator_algebra ch pl ((f.rootSet ℂ).ncard + (2 * D.n + 1) ^ D.n * D.n)
  have C0 : 0 < M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (transpose_relation D.L ℤ).det.natAbs) := by
    have := u0.1; have := Int.natAbs_pos.2 (uniform_bound_on_J_prime D); positivity
  obtain ⟨a, nm⟩ := rational_num_bound (D.n.factorial * (D.n + 1) ^ D.n * (transpose_relation D.L ℤ).det.natAbs) _ c D.n C0
  obtain ⟨b, g⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain.2 a
  refine ⟨b, fun x k hk cm => ?_⟩
  have ex := (le_H_plus_one_times_pi D _ x (strong_implies_weak_condition (projection_satisfies_relation cm.1))).1
  have bounded_of_succ := Nat.find_spec ex
  have basis_product := fun N' => Nat.find_min' ex (m := N')
  generalize Nat.find ex = N at bounded_of_succ basis_product
  refine ⟨N, ⟨_, projection_satisfies_relation cm.1, (projection_satisfies_relation cm.1).2.1, bounded_of_succ⟩, g _ _ ?_⟩
  have teichmuller_lift_one_teichmuller_lift_aggregation : {a | ∃ σ i, h_lift_zmod x σ i = a} = (fun q : vec_2 D.n ℂ × Fin D.n => q.1 q.2) ''
      (Set.range (h_lift_zmod x) ×ˢ Set.univ) := Set.ext fun a => by simp
  have threshold_bound_height_bound_thue_siegel := (orbit_pair_finite cm).1.prod (Set.finite_univ (α := Fin D.n))
  have diagonal_twist : (2 * D.n).factorial * (N * (transpose_relation D.L ℤ).det).natAbs ∣
      M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (transpose_relation D.L ℤ).det.natAbs) * N :=
    ⟨M₀ * (6 * c₀.factorial), by rw [Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
  obtain ⟨_, _, two⟩ := two _ _ ((f.rootSet_finite ℂ).union (teichmuller_lift_one_teichmuller_lift_aggregation.symm ▸ threshold_bound_height_bound_thue_siegel.image _ : {a | ∃ σ i, h_lift_zmod x σ i = a}.Finite))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ((congrArg Set.ncard teichmuller_lift_one_teichmuller_lift_aggregation).trans_le ((Set.ncard_image_le threshold_bound_height_bound_thue_siegel).trans
      (Set.ncard_prod.trans_le (Nat.mul_le_mul (orbit_pair_finite cm).2 (by simp))))) _))
    (fun σ a m => m.imp (expressible_by_small_shifted_circuit.ring_equiv_preserves_roots σ) fun ⟨ρ, i, e⟩ => ⟨ρ.trans σ, i, congrArg σ e⟩)
    (u0.add_union_x (weight_coordinates_bounded_denominator cm bounded_of_succ) (((dvd_mul_right _ _).mul_right _).mul_right N) diagonal_twist (mul_pos C0 bounded_of_succ.1))
  have extend_scalars_submodule_theta_series_lie_algebra := subset_adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, h_lift_zmod x σ i = a})
  generalize adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, h_lift_zmod x σ i = a}) = K at *
  have scalar_coefficient_map : ∀ i, unit_conjugate x i ∈ K := fun i => (congrArg (· ∈ K) (inv_mul_cancel_left₀ I_ne_zero _)).mp
    (mul_mem (inv_mem (extend_scalars_submodule_theta_series_lie_algebra (.inl h_infinite_place))) (extend_scalars_submodule_theta_series_lie_algebra (.inr ⟨.refl ℂ, i, rfl⟩)))
  have step := fun p (v : rule_entry p) (h : ¬ p ∣ _ * N ∧ expressible_by_small_shifted_circuit.One v K) =>
    have t : ¬ p ∣ 6 * c₀.factorial := fun z => h.1 (((z.mul_left M₀).mul_right _).mul_right N)
    have e := (S.C D).ex 3 v.σ three_pos dvd_rfl (h.2.span_implies _ (extend_scalars_submodule_theta_series_lie_algebra (.inl l_fixes_vector_c)))
    (e.1 x cm.1).imp fun x' m => And.intro (e.2 _ _ _ m.choose_spec.1 m.choose_spec.2)
      (fr p v x _ (not_le.1 fun z => t ((v.hp.1.dvd_factorial.2 z).mul_left 6)) h.2.1 (h.2.span_implies _ (extend_scalars_submodule_theta_series_lie_algebra (.inl h_automorphism_fix))) cm
        (at_4 cm bounded_of_succ v (fun z => t (z.mul_right _)) (fun z => h.1 (((Int.natCast_dvd.1 z).mul_left _).trans diagonal_twist)) K
          (extend_scalars_submodule_theta_series_lie_algebra (.inl h_infinite_place)) scalar_coefficient_map h.2).choose_spec x' _ m.choose_spec.1)
  obtain ⟨p, p', v, v', pp, h, h', e, le⟩ := two k hk.2.1
  obtain ⟨_, matrix_conjugate, α, ⟨j, hα⟩, rfl, fα⟩ := step p v h
  obtain ⟨_, gamma_symplectic_properties, α', ⟨j', hα'⟩, rfl, step_conclusion⟩ := step p' v' h'
  obtain ⟨γ, hγ, eγ⟩ := (B.sep _ matrix_conjugate.2.1 _ gamma_symplectic_properties.2.1).1 (relation_trans_bounded_dependence_structure (relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric matrix_conjugate.2.2)
    (rel_from_commuting_products (B.model.ne x cm.1) fun i j => e _ (hk.2.2.2 i j))) gamma_symplectic_properties.2.2)
  replace eγ : matrix_degree_bounded.transpose_2 α' x = matrix_degree_bounded.transpose_2 (int_vec_to_rat γ) (matrix_degree_bounded.transpose_2 α x) := eγ.trans (congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) _).symm
  obtain ⟨β, hβ, h_alg_independent⟩ := inv_integral_extension_automorphism hα
  obtain ⟨β', hβ', h_automorphism⟩ := inv_integral_extension_automorphism hα'
  have co := (Nat.coprime_primes v.hp.1 v'.hp.1).2 pp
  have e1 : matrix_degree_bounded.transpose_2 (β' * int_vec_to_rat γ) (matrix_degree_bounded.transpose_2 α x) = x := by rw [hom_composition_action, ← eγ, inverse_action_identity h_automorphism]
  have h_witness_54 : int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 := (gl_int_to_matrix_R_inv γ).2
  replace fα := fα _ _ (by simpa using co.symm.pow_left j') (mul_integral_extension_automorphism_3 hβ' (unit_hom_from_level3 lv hγ)) e1
  replace step_conclusion := step_conclusion _ _ (by simpa using co.pow_left j) (mul_integral_extension_automorphism_3 hβ (unit_hom_from_level3 lv (inv_mem hγ)))
    (by rw [hom_composition_action, eγ, inverse_action_identity h_witness_54, inverse_action_identity h_alg_independent])
  have hη := mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 hβ' (unit_hom_from_level3 lv hγ)) hα
  have product_eq_one : β * int_vec_to_rat γ⁻¹ * α' * (β' * int_vec_to_rat γ * α) = 1 := by
    rw [mul_assoc β', mul_assoc, ← mul_assoc α', mul_eq_one_comm.1 h_automorphism, one_mul, mul_assoc, ← mul_assoc _ (int_vec_to_rat γ), h_witness_54, one_mul, h_alg_independent]
  rw [← hom_composition_action] at e1
  generalize β' * int_vec_to_rat γ * α = η, β * int_vec_to_rat γ⁻¹ * α' = η' at *
  obtain ⟨s, fiber_norm_scaling⟩ := property_N D x cm.1 η hη.2.1 (isUnit_det_of_left_inverse product_eq_one).ne_zero e1
  have bounded_index_implies_property := ad_commutes_with_fixed_hom hη.2.1 e1 (.refl ℂ)
  have ev := fun a (m : a ∈ scaling_factor_existence η) => (eigenvalue_iff_charpoly_root.1 m).elim fun z w => approximation_maps_main_result (ad_complexified_is_idempotent cm.1 _) (commuting_preserves_eigenspace_bounded_degree_galois_centralizer bounded_index_implies_property a) w.2 w.1
  obtain ⟨A, hA⟩ := den_one_iff_int_mul.1 fun i j => (hη.2.2.choose_spec.2.2.2 i j).1
  obtain ⟨E, mu_prime_at_base, A_succ2_E1, E2⟩ := p_adic_norm_bound a2 s fiber_norm_scaling v v' (fun a m => let ⟨u, u1, u0, k, matrix_right_inverse, matrix_left_inverse⟩ := ev a m; norm_le_l1_bound v matrix_right_inverse (fα u k a u0 matrix_left_inverse u1))
    (fun a m => by
      obtain ⟨u, u1 : map_int_poly_to_rat ℂ η *ᵥ u = a • u, u0, k, matrix_right_inverse, matrix_left_inverse⟩ := ev a m
      have t := congrArg (map_int_poly_to_rat ℂ η' *ᵥ ·) u1
      simp only [mulVec_mulVec, ← matrix_map_rat_cast_mul, product_eq_one, matrix_map_rat_cast_one, one_mulVec, mulVec_smul] at t
      have := step_conclusion u k a⁻¹ u0 matrix_left_inverse ((eq_inv_smul_iff₀ (norm_ne_zero_iff.1 ((fiber_norm_scaling a m).trans_ne one_ne_zero))).2 t.symm)
      exact norm_le_l1_bound v' (k := -k) (by rwa [abs_neg]) (by rw [_root_.zpow_neg, ← this, map_inv₀, inv_inv]))
    (j := j + j') (A := (p ^ j' * p' ^ j : ℤ) • A) (Matrix.ext fun i l => by
      have : ((A i l : ℚ) : ℂ) = (((p' ^ j' * 1 * p ^ j : ℕ) * η i l : ℚ) : ℂ) := congrArg _ (congrFun₂ hA i l)
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      rw [this]; ring)
    (κ := fun a => Classical.epsilon fun k : ℤ => v.ν a = v.ν p ^ k) fun a z => wt (ad_complexified_is_idempotent cm.1 (.refl ℂ)) bounded_index_implies_property
      fun u k u0 _ u1 double_submodule_via_product => zpow_right_injective₀ (v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)) (expressible_by_small_shifted_circuit.units_map_uniformizer v).ne
        ((fα u k a u0 double_submodule_via_product u1).symm.trans (Classical.epsilon_spec (p := fun k : ℤ => v.ν a = v.ν p ^ k) ⟨k, fα u k a u0 double_submodule_via_product u1⟩))
  obtain ⟨N', n1, shift_two⟩ := den cm bounded_of_succ (((v.hp.1.coprime_iff_not_dvd.2 fun z => h.1 (z.mul_left _)).mul_left
    (v'.hp.1.coprime_iff_not_dvd.2 fun z => h'.1 (z.mul_left _))).symm) mu_prime_at_base (by rw [adjoin_matrix, ← ad_smul_linear_bilinear_symplectic_bounds]; exact E2)
  have := hk.2.1
  exact nm _ _ _ _ finrank_pos bounded_of_succ.1 ((basis_product N' shift_two).trans n1) A_succ2_E1 le

theorem nonzero_element_existence {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {k y} (h : C.monotone_predicate_le k y) : ∃ η, C.bounded_growth_embeddings k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  obtain ⟨M, M0, e⟩ := uniform_denominator_for_finite_algebraic_set (Set.finite_range fun i => C.θ 3 y i / C.θ 3 y j) (Set.forall_mem_range.2 fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have m := fun i => mul_mem (k.natCast_mem M) (h.2.2.2 i j)
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : (k →ₐ[ℚ] ℂ) × _ => ‖q.1 ⟨_, m q.2⟩‖).bddAbove
  refine ⟨|B|, abs_nonneg B, M / C.θ 3 y j, div_ne_zero (Nat.cast_ne_zero.2 M0.ne') a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨m i, e _ ⟨i, rfl⟩, fun σ => (hB ⟨(σ.toRingHom.toRatAlgHom.comp k.val, i), rfl⟩).trans
    (by linarith [le_abs_self B, Real.add_one_le_exp |B|])⟩
theorem universal_property_transfer (en : Top.reduction_existence) (dg : Top.height_transfer_under_map) (cd : Top.order_bound_under_map) (S : zeta_measure_structure) (h : ∀ D, Top.is_zero_or_monomial D → bounded_degree_growth_bounded_degree_galois_centralizer S D) (D : data_bundle_almost_complex_lattice_automorphic) : bounded_degree_growth_bounded_degree_galois_centralizer S D := by
  obtain ⟨D', α, z, U, l, ⟨-, E, p, s, -⟩, -⟩ := en D
  obtain ⟨a, h⟩ := h D' ⟨E, p, s⟩
  obtain ⟨b, dg⟩ := dg D D' (S.C D) (S.C D') α z l
  obtain ⟨c, cd⟩ := cd D D' α z l
  refine ⟨((b + 1 + 1 + 1) * a + 1 + 1) * c, fun y k i cm => ?_⟩
  obtain ⟨η, hη⟩ := nonzero_element_existence _ i
  obtain ⟨k', -, d, i', -⟩ := dg y k η i hη
  obtain ⟨N', x', n'⟩ := h _ k' i' ⟨i'.1, bot_iff.2 fun φ ψ => by
    have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad D'.L ℚ (ψ ∘ z) *ᵥ α *ᵥ x = 0 := fun ψ x => by
      rw [← ad_map_linear_eq, ← coe_matrix_vecMul_commute, mulVec_mulVec, l.exists_commute.1, zero_mulVec, epsilon_lift_property]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (map_to_real_x α *ᵥ y + z) = α *ᵥ (ψ ∘ y) + ψ ∘ z := fun ψ => by
      rw [← qlinear_map_matrix_vecMul_commute]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, c, ← intertwines_ad.commutator_x l.lie, bot_iff.1 cm.2, bot_iff.1 l.exists_commute.2, ad_antisymmetric_simultaneous_diagonalization_lie, c]
    simp⟩
  obtain ⟨N, x, n⟩ := cd y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have kappa_injective : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have x0 : (2 : ℝ) ≤ finrank ℚ k + 2 := by linarith
  have x1 := x0.trans_eq (pow_one _).symm
  have one_le_y_x : (finrank ℚ k' : ℝ) ≤ _ := (show (finrank ℚ k' : ℝ) ≤ b * finrank ℚ k by exact_mod_cast d).trans
    ((mul_le_mul (nat_cast_le_pow_of_ge_two x0 b) (le_add_of_nonneg_right zero_le_two) kappa_injective (by positivity)).trans_eq (pow_succ _ _).symm)
  have y2 : (N' : ℝ) ≤ _ := (show (N' : ℝ) ≤ (finrank ℚ k' + 2 : ℝ) ^ a by exact_mod_cast n').trans
    (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow x0 one_le_y_x x1) a)
  exact_mod_cast (show (N : ℝ) ≤ (N' + 2 : ℝ) ^ c by exact_mod_cast n).trans (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow x0 y2 x1) c)
end almost_complex_lattice_automorphic.prime_ideal_covering_property
