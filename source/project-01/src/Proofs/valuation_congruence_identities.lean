import Proofs.gauss_sum_multiplicativity
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym main_result_3_2 transcendence_flatness_framework product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action upper_to_real_block)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (IC over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence lattice_reindexing_linear_maps T_structure)
variable {g M m n : ℕ}

section
variable {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem valuation_bound_one_gauss_sum_identities (pu : analytic_growth_rate_existence) (o : conjugate_ring_condition r y u₀ O) (h : analytic_function_algebraic_dependence r y f) : O.valuation (f u₀) ≤ 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  simpa using (o.2.2 _ _ _ _ h (constant_function_satisfies_analytic_and_growth r y).1 a (constant_function_satisfies_analytic_and_growth r y).2).2 hq
theorem valuation_strict_bound_gauss_sum_identities (pu : analytic_growth_rate_existence) (o : conjugate_ring_condition r y u₀ O) (h : analytic_function_algebraic_dependence r y f) (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0)) :
    O.valuation (f u₀) < 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨c, hc, b⟩ := decay_zero_tendsto_nonzero a
    exact absurd (tendsto_nhds_unique b z) hc
  · simpa using (o.2.2 _ _ _ _ (constant_function_satisfies_analytic_and_growth r y).1 h (constant_function_satisfies_analytic_and_growth r y).2 a).not.2 hq.not_ge
theorem valuation_one_on_subring_elements {a b : ℂ} (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) (e : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm h ?_
  have := mul_le_mul' (le_refl (O.valuation a)) h'
  rwa [← map_mul, e, map_one, mul_one] at this
end
theorem exp_power_identity (hM : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← zpow_natCast, ← torus_fourier_theta_series.exp_integer_power]
  refine Eq.trans (congrArg ex ?_) (torus_fourier_theta_series.exp_int_one 1)
  push_cast; field_simp
theorem rep_inverse_mul_self (N : ℕ) (γ : multiplicative_submultiplicative g) : torus_fourier_theta_series.sq_2 N γ.1 * torus_fourier_theta_series.sq_2 N (γ⁻¹).1 = 1 ∧ torus_fourier_theta_series.sq_2 N (γ⁻¹).1 * torus_fourier_theta_series.sq_2 N γ.1 = 1 := by
  constructor <;> rw [← map_mul, ← Submonoid.coe_mul] <;> simp
theorem congruent_inv_preserved {N : ℕ} {γ : multiplicative_submultiplicative g} (h : approx_mod_integer N γ.1 1) : approx_mod_integer N (γ⁻¹).1 1 := torus_fourier_theta_series.congruent_mod_iff_zmod_eq.2 (by
  have := (rep_inverse_mul_self N γ).1
  rwa [torus_fourier_theta_series.congruent_mod_iff_zmod_eq.1 h, map_one, one_mul, ← map_one (torus_fourier_theta_series.sq_2 N)] at this)
theorem divisibility_iff_dvd {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {A B : Matrix ι ι ℤ} :
    derivation_structure_standard_etale_charts l (A - B) ↔ torus_fourier_theta_series.sq_2 l A = torus_fourier_theta_series.sq_2 l B := torus_fourier_theta_series.congruent_mod_iff_zmod_eq
theorem reduction_eq_under_congruence {l : ℕ} {a b : multiplicative_submultiplicative g} (h : approx_mod_integer l a.1 b.1 ∨ approx_mod_integer l a.1 (-b.1)) : torus_fourier_theta_series.sq_2 l (kronecker_conjugation_matrix a) = torus_fourier_theta_series.sq_2 l (kronecker_conjugation_matrix b) := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ZMod l, ε * ε = 1 ∧ torus_fourier_theta_series.sq_2 l a.1 = ε • torus_fourier_theta_series.sq_2 l b.1 := by
    rcases h with h | h
    · exact ⟨1, by simp, by rw [one_smul]; exact torus_fourier_theta_series.congruent_mod_iff_zmod_eq.1 h⟩
    · exact ⟨-1, by simp, by rw [torus_fourier_theta_series.congruent_mod_iff_zmod_eq.1 h]; simp⟩
  have phi_preserves_sum_condition : torus_fourier_theta_series.sq_2 l (b⁻¹).1 = ε • torus_fourier_theta_series.sq_2 l (a⁻¹).1 := by
    rw [← mul_one (torus_fourier_theta_series.sq_2 l (b⁻¹).1), ← (rep_inverse_mul_self l a).1, e2, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      (rep_inverse_mul_self l b).2, one_mul]
  ext p q
  have a1 := congrFun (congrFun e2 p.1) q.1
  have a2 := congrFun (congrFun phi_preserves_sum_condition q.2) p.2
  simp only [Matrix.smul_apply, smul_eq_mul, torus_fourier_theta_series.int_matrix_to_zmod_entrywise] at a1 a2
  simp only [torus_fourier_theta_series.int_matrix_to_zmod_entrywise, kronecker_conjugation_matrix, kroneckerMap_apply, transpose_apply, Int.cast_mul, a1, a2]
  ring
theorem commutator_congruence_transfer {l : ℕ} (hl : l.Prime) {A N : real_matrix g ℤ} {s b : ℤ} {v : indexed_function g ℤ} (hs : ¬ (l : ℤ) ∣ s)
    (h : derivation_structure_standard_etale_charts l (s • A - b • N)) (h' : derivation_structure_standard_etale_charts l (commutator_kronecker N * v - v * commutator_kronecker N)) : derivation_structure_standard_etale_charts l (commutator_kronecker A * v - v * commutator_kronecker A) := by
  have := Fact.mk hl
  have h0 : (s : ZMod l) ≠ 0 := fun e => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  rw [divisibility_iff_dvd, torus_fourier_theta_series.int_matrix_to_zmod_smul, torus_fourier_theta_series.int_matrix_to_zmod_smul] at h
  have e : (s : ZMod l) • torus_fourier_theta_series.sq_2 l (commutator_kronecker A) = (b : ZMod l) • torus_fourier_theta_series.sq_2 l (commutator_kronecker N) := by
    ext p q
    have a1 := congrFun (congrFun h p.1) q.1
    have a2 := congrFun (congrFun h q.2) p.2
    simp only [Matrix.smul_apply, smul_eq_mul, torus_fourier_theta_series.int_matrix_to_zmod_entrywise, commutator_kronecker, Matrix.sub_apply, kroneckerMap_apply,
      transpose_apply, Int.cast_mul, Int.cast_sub] at a1 a2 ⊢
    linear_combination (((1 : real_matrix g ℤ) p.2 q.2 : ℤ) : ZMod l) * a1 - (((1 : real_matrix g ℤ) p.1 q.1 : ℤ) : ZMod l) * a2
  rw [divisibility_iff_dvd, map_mul, map_mul] at h' ⊢
  refine smul_right_injective _ h0 ?_
  change _ • _ = _ • _
  rw [← smul_mul_assoc, ← mul_smul_comm, e, smul_mul_assoc, mul_smul_comm, h']
theorem nilpotent_conjugation_invariant (γ R : multiplicative_submultiplicative g) (h : (R.1 - 1) * (R.1 - 1) = 0) (h' : subring_second_projection_condition (R.1 - 1)) :
    ((γ * R * γ⁻¹).1 - 1) * ((γ * R * γ⁻¹).1 - 1) = 0 ∧ subring_second_projection_condition ((γ * R * γ⁻¹).1 - 1) := by
  have a1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have a2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have e : (γ * R * γ⁻¹).1 - 1 = γ.1 * (R.1 - 1) * (γ⁻¹).1 := by rw [mul_sub, sub_mul, mul_one, a1]; rfl
  have a3 := SymplecticGroup.mem_iff'.1 γ.2
  rw [e]
  generalize R.1 - 1 = N at h h' ⊢
  generalize (γ⁻¹).1 = w at a1 a2 ⊢
  refine ⟨by rw [mul_assoc, mul_assoc γ.1 N w, ← mul_assoc w, a2, one_mul, ← mul_assoc, mul_assoc γ.1, h]; simp, ?_⟩
  have box_power : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * w := by rw [← mul_one (γ.1ᵀ * _), ← a1, ← mul_assoc, a3]
  have box_scalar_multiple : J (Fin g) ℤ * γ.1 = wᵀ * J (Fin g) ℤ := by
    have := congrArg transpose box_power
    simpa [J_transpose] using this
  have : (γ.1 * N * w)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (γ.1 * N * w) = wᵀ * (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) * w := by
    rw [transpose_mul, transpose_mul, mul_assoc wᵀ, mul_assoc Nᵀ, box_power, ← mul_assoc (J _ _), ← mul_assoc (J _ _), box_scalar_multiple]
    simp only [mul_add, add_mul, mul_assoc]
  exact this.trans (by rw [show Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N = 0 from h']; simp)
theorem action_mul (sum_type_cardinality_bound : inductive_hypothesis) (δ γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : H_det_one (δ * γ).1 τ = H_det_one δ.1 (H_det_one γ.1 τ) := by
  rw [(sum_type_cardinality_bound g).1, (sum_type_cardinality_bound g).1, (sum_type_cardinality_bound g).1, Submonoid.coe_mul, torus_fourier_theta_series.int_to_rat_mul,
    (((sum_type_cardinality_bound g).2.2.2 _ ((sum_type_cardinality_bound g).2.1 γ).1).2 τ h).2.2 _ ((sum_type_cardinality_bound g).2.1 δ).1]
theorem evaluation_scaling_under_group_action (hA : galois_height_theory) (lv : growth_parameters g M) (hM : 0 < M) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) {γ : multiplicative_submultiplicative g} (h : γ ∈ stab_u g M ∧ approx_mod_integer 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) : ∃ k : ℕ, ∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → ∀ a,
      unit_is_type_fn l c₀ (H_det_one γ.1 τ) a = ex (1 / (8 * M ^ 2)) ^ k * unit_is_type_fn l c₀ τ ((γ⁻¹).1 *ᵥ a) := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ h.1 h.2
  obtain ⟨e, he⟩ : ∃ e, 8 * M ^ 2 = e + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  refine ⟨e * k, fun τ h1 h2 a => ?_⟩
  rw [((hk τ h1 h2).2.2 l hl).1, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec,
    ← mul_assoc, ← pow_add, ← add_one_mul, ← he, pow_mul, exp_power_identity hM, one_pow, one_mul]
theorem valuation_congruence_equality (fderiv_re_eq_mul_re : odd_prime_quadratic_form_condition) (hM : 0 < M) {l : ℕ} (hl : l.Prime) (ho : Odd l) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g)
    {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {O : ValuationSubring ℂ} (h2 : O.valuation (2 * l : ℂ) = 1) (le : ∀ a, O.valuation (unit_is_type_fn l c₀ τ a) ≤ 1)
    {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (hT : covering_set_property T) (one : ∀ c ∈ T, O.valuation (boltzmann_factor M c₀ τ c) = 1) {U : finite_index_full_lattice g → ℂ} {ω : ℂ}
    (h_root_valuation : O.valuation ω = 1) {a b : multiplicative_submultiplicative g} (pa : matrix_entries_regulated 32 a.1) (pb : matrix_entries_regulated 32 b.1) (addition_is_invariant : root_coefficient_relations ω U (unit_is_type_fn l c₀ τ) O a.1)
    (bool_flag_fin4 : root_coefficient_relations ω U (unit_is_type_fn l c₀ τ) O b.1) : torus_fourier_theta_series.sq_2 l (kronecker_conjugation_matrix a) = torus_fourier_theta_series.sq_2 l (kronecker_conjugation_matrix b) := by
  obtain ⟨k, addition_is_invariant⟩ := addition_is_invariant
  obtain ⟨k', bool_flag_fin4⟩ := bool_flag_fin4
  have exists_derivative_operator : ∀ x, (rational_theta_series M τ c₀)⁻¹ * theta_function_evaluation_at_scaled_point (2 * l) τ x = unit_is_type_fn l c₀ τ x := fun x => by rw [unit_is_type_fn, div_eq_inv_mul]
  have h0 : ω ^ k ≠ 0 := pow_ne_zero k fun h => by simp [h] at h_root_valuation
  have F := fderiv_re_eq_mul_re g l hl ho τ hτ (rational_theta_series M τ c₀)⁻¹ (ω ^ k' / ω ^ k) O a.1 b.1 h2
    (by rw [map_div₀, map_pow, map_pow, h_root_valuation]; simp)
    (fun c => by
      simp only [exists_derivative_operator]
      obtain ⟨c', hc', cl⟩ := hT.2 c
      choose x hx using cl
      refine ⟨le _, x, ?_⟩
      rw [show (l : ℤ) • c + (2 * (l : ℤ)) • x = (l : ℤ) • (c + (2 : ℤ) • x) by module,
        generalized_gauss_sum_identity hM hl.pos (c := c') fun i => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hx i]
      exact one c' hc')
    pa pb (torus_fourier_theta_series.congruent_mod_iff_zmod_eq.2 (congrArg _ (SymplecticGroup.mem_iff'.1 a.2)))
    (torus_fourier_theta_series.congruent_mod_iff_zmod_eq.2 (congrArg _ (SymplecticGroup.mem_iff'.1 b.2))) fun x => by
      have := O.valuation.map_sub_lt (bool_flag_fin4 x) (addition_is_invariant x)
      rw [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ω ^ k') h0, mul_assoc, ← mul_sub, map_mul, map_pow, h_root_valuation, one_pow,
        one_mul] at this
      rwa [exists_derivative_operator, exists_derivative_operator]
  exact reduction_eq_under_congruence (F.imp (fun h => torus_fourier_theta_series.analytic_group_data.val_aeval_dvd h (Dvd.intro_left _ rfl))
    fun h => torus_fourier_theta_series.analytic_group_data.val_aeval_dvd h (Dvd.intro_left _ rfl))
theorem evaluation_tendsto_limit_gauss_sum_identities (theta_norm_determinant_power_holds_unconditionally : analytic_on_symmetric_domain_number_theoretic_transfer) {β : ℂ → upper_triangle_function g} {b : upper_triangle_function g} (h : structure_good_function β b) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} (h0 : rational_theta_series M (sym b) c₀ ≠ 0) (l : ℕ)
    (a : finite_index_full_lattice g) : Tendsto (fun t : ℝ => unit_is_type_fn l c₀ (sym (β (t * I))) a) atTop (𝓝 (unit_is_type_fn l c₀ (sym b) a)) :=
  (sym_tendsto_eval theta_norm_determinant_power_holds_unconditionally h _).div (sym_tendsto_eval theta_norm_determinant_power_holds_unconditionally h _) h0

theorem main_conclusion_gauss_sum_identities (sum_type_cardinality_bound : inductive_hypothesis) (theta_norm_determinant_power_holds_unconditionally : analytic_on_symmetric_domain_number_theoretic_transfer) (pu : analytic_growth_rate_existence) (single_element : transcendence_basis_coefficient_relations) (hA : galois_height_theory) (fderiv_re_eq_mul_re : odd_prime_quadratic_form_condition) (metric_det_is_unit : periodic_coefficient_divisibility) : main_valuation_congruence_result := by
  intro g M m n lv L _ _ _ I c₀ t X T ξ Y J 𝒮 Γ ρ r y β e l R γ κ u₀ O v v' hT hξ ty _ C B o z0 hl rho_edge_bound he affine_transform u1 primrec_snd_unpair hκ
  obtain ⟨A1, A2⟩ := single_element g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y β hT hξ C B
  replace A2 := A2 l hl.pos
  have ⟨pow_k_eq_16, ⟨_, ⟨hM, _⟩, _⟩, _⟩ := lv
  have pt : ∀ u ∈ upper_half_plane_abc_analytic_foundation, tale_point_data I c₀ (analytic_one (β u)) (two_nat_definable (β u)) (β u).2 := fun u hu => (C.matrix_factorization_consequence _ (B.2 u hu)).1
  have i_holds_for_beta : Is I X (β u₀).2 t := by
    obtain ⟨-, φ, -, a2⟩ := C.matrix_factorization_consequence _ (B.2 _ o.1)
    exact (funext a2 : (β u₀).2 = _) ▸ is_relation_preserved_under_ring_hom φ hξ ty
  have log_deriv_fn : ∀ k : ℕ, analytic_function_algebraic_dependence r y fun _ => ex (1 / (8 * M ^ 2)) ^ k := fun k =>
    pred_pow_gauss_sum_identities (pred_congr_gauss_sum_identities (A1 I.ζ) fun u hu => (pt u hu).2.2.2.2.1) k
  obtain ⟨k₁, choice_I2_lower_bound⟩ := evaluation_scaling_under_group_action hA lv hM c₀ (C.st false γ) hl.pos
  obtain ⟨k₂, choice_alpha_exponential_bound⟩ := evaluation_scaling_under_group_action hA lv hM c₀ (C.st true γ) hl.pos
  have subfield_containment_prop : ∀ a, analytic_function_algebraic_dependence r y fun u => unit_is_type_fn l c₀ (H_det_one (ρ false γ).1 (analytic_one (β u))) a := fun a =>
    pred_congr_gauss_sum_identities (mul_analytic_combinatorics (log_deriv_fn k₁) (A2 _).1) fun u hu => (choice_I2_lower_bound _ (pt u hu).1 (pt u hu).2.2.1 a).symm
  have derivation_integrality : ∀ a, analytic_function_algebraic_dependence r y fun u => unit_is_type_fn l c₀ (H_det_one (ρ true γ).1 (two_nat_definable (β u))) a := fun a =>
    pred_congr_gauss_sum_identities (mul_analytic_combinatorics (log_deriv_fn k₂) (A2 _).2) fun u hu => (choice_alpha_exponential_bound _ (pt u hu).2.1 (pt u hu).2.2.2.1 a).symm
  obtain ⟨g1, k₀, aeval_ring_hom_transcendence_composite_result⟩ := hA g M lv c₀ _ (C.st false γ).1 (C.st false γ).2
  obtain ⟨g2, k₃, j_cusp_form_discriminant_decay⟩ := hA g M lv c₀ _ (C.st true γ).1 (C.st true γ).2
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := C.r_equivariance_under_sl2z γ _ (B.2 _ o.1)
  rw [show analytic_one (fiber_action_on_point γ.1 (β u₀)) = _ from field_extension_valuation_closure, show two_nat_definable (fiber_action_on_point γ.1 (β u₀)) = _ from existence_of_t_and_pi, (pt _ o.1).2.2.2.2.1]
  obtain ⟨p1, p2, main_composite_result_height_bounds, primrec2_pair_fst, -, primrec2_const_second⟩ := pt _ o.1
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨h_kappa_witness, witness_b, b, index_three, box_power, box_scalar_multiple⟩ := hκ rfl
    obtain ⟨-, k, h_main_implication⟩ := hA g M lv c₀ κ h_kappa_witness (torus_fourier_theta_series.analytic_group_data.val_aeval_dvd witness_b ⟨8, rfl⟩)
    obtain ⟨commutator_prop_imp, -, h_exponential_bound⟩ := h_main_implication _ box_power.1 index_three
    have pointwise_subset_of_family_eq : sym (extend_action κ b) = H_det_one κ.1 (sym b) := sym_is_symm_inv (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation sum_type_cardinality_bound κ box_power.1).1.1
    have h_thirtytwo_dvd : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 pow_k_eq_16
    have pm : matrix_entries_regulated 32 (ρ true γ * κ * (ρ false γ)⁻¹).1 := Or.inl (torus_fourier_theta_series.congruent_mod_iff_zmod_eq.2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, torus_fourier_theta_series.congruent_mod_iff_zmod_eq.1 (torus_fourier_theta_series.analytic_group_data.val_aeval_dvd g2 h_thirtytwo_dvd), torus_fourier_theta_series.congruent_mod_iff_zmod_eq.1 witness_b,
        torus_fourier_theta_series.congruent_mod_iff_zmod_eq.1 (congruent_inv_preserved (torus_fourier_theta_series.analytic_group_data.val_aeval_dvd g1 h_thirtytwo_dvd))]; simp))
    have h_root_valuation : O.valuation (ex (1 / (8 * M ^ 2))) = 1 := valuation_gauss_sum_transcendence.valuation_of_root_of_unity _ (by positivity) (exp_power_identity hM)
    have rel : ∀ x, O.valuation (unit_is_type_fn l c₀ (H_det_one (ρ false γ).1 (analytic_one (β u₀))) x - ex (1 / (8 * M ^ 2)) ^ (k₁ + k + k₃) *
        unit_is_type_fn l c₀ (H_det_one (ρ true γ).1 (two_nat_definable (β u₀))) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x => by
      rw [choice_I2_lower_bound _ p1 main_composite_result_height_bounds, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, pow_add, mul_assoc,
        ← ((j_cusp_form_discriminant_decay _ p2 primrec2_pair_fst).2.2 l hl.pos).1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, h_root_valuation, one_pow, one_mul]
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a
      have t0 := (evaluation_tendsto_limit_gauss_sum_identities theta_norm_determinant_power_holds_unconditionally box_power index_three l a).sub
        ((evaluation_tendsto_limit_gauss_sum_identities theta_norm_determinant_power_holds_unconditionally box_scalar_multiple (by rw [pointwise_subset_of_family_eq]; exact commutator_prop_imp) l (κ.1 *ᵥ a)).const_mul (ex (1 / (8 * M ^ 2)) ^ k))
      rw [pointwise_subset_of_family_eq, ← (h_exponential_bound l hl.pos).1 a, sub_self] at t0
      have := valuation_strict_bound_gauss_sum_identities pu o (pred_sub_gauss_sum_identities (A2 a).1 (mul_analytic_combinatorics (log_deriv_fn k) (A2 (κ.1 *ᵥ a)).2)) t0
      exact this
    refine ⟨fun _ => ⟨_, pm, _, rel⟩, ?_⟩
    rintro ⟨γ', pm', linearized_difference_wronskian_resultant_transcendence_invariance, adjugate_times_eval⟩
    have le : ∀ i, O.valuation ((β u₀).2 i) ≤ 1 := fun i => by have := valuation_bound_one_gauss_sum_identities pu o (A1 i); exact this
    have h_pow_ne_zero_2 : (2 * l : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl.ne_zero)
    have := valuation_congruence_equality fderiv_re_eq_mul_re hM hl (hl.odd_of_ne_two (by have := Nat.le_of_dvd hM pow_k_eq_16; omega))
      (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation sum_type_cardinality_bound (ρ true γ) p2).1
      (valuation_one_on_subring_elements (by have := valuation_bound_one_gauss_sum_identities pu o (pred_const_gauss_sum_identities (2 * l)); push_cast at this; exact this)
        (by have := valuation_bound_one_gauss_sum_identities pu o (pred_const_gauss_sum_identities (2 * l)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ h_pow_ne_zero_2))
      (fun a => by have := valuation_bound_one_gauss_sum_identities pu o (derivation_integrality a); exact this) i_holds_for_beta.1 (fun c' hc' => by
        have := i_holds_for_beta.2.2.1
        rw [← Finset.mul_prod_erase _ _ hc', mul_left_comm] at this
        rw [(j_cusp_form_discriminant_decay _ p2 primrec2_pair_fst).2.1, ← (primrec2_const_second c').2]
        refine valuation_one_on_subring_elements (le _) ?_ this
        rw [map_mul, map_prod]
        exact mul_le_one' (le _) (Finset.prod_le_one' fun _ _ => le _)) h_root_valuation pm pm' ⟨_, rel⟩ linearized_difference_wronskian_resultant_transcendence_invariance
    refine divisibility_iff_dvd.2 ?_
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; exact divisibility_iff_dvd.1 adjugate_times_eval
  · refine ⟨by simp, ?_⟩
    rintro ⟨N, s, hs, coordinate_cell, ha⟩
    obtain ⟨s₀, -, az⟩ := pu _ r y _ (A1 I.z) ⟨u₀, o.1, z0⟩
    have modular_e6 : ρ false (γ * R * γ⁻¹) = ρ false γ * ρ false R * (ρ false γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c1, c2⟩ := nilpotent_conjugation_invariant (ρ false γ) _ u1 primrec_snd_unpair
    rw [← modular_e6] at c1 c2
    obtain ⟨b, hb⟩ := metric_det_is_unit g M lv c₀ (fun u => H_det_one (ρ false γ).1 (analytic_one (β u))) (fun u => (β u).2 I.z) _ e l s₀ N s hl rho_edge_bound he (C.st false _).1
      (C.st false _).2 c1 c2 (fun u hu => ⟨(torus_fourier_theta_series.integral_conj_preserves_set_and_commutation sum_type_cardinality_bound _ (pt u hu).1).1, (aeval_ring_hom_transcendence_composite_result _ (pt u hu).1 (pt u hu).2.2.1).1, by
        rw [affine_transform u hu, show analytic_one (fiber_action_on_point R.1 (β u)) = _ from (C.r_equivariance_under_sl2z R _ (B.2 u hu)).1, ← action_mul sum_type_cardinality_bound _ _ (pt u hu).1,
          ← action_mul sum_type_cardinality_bound _ _ (pt u hu).1, modular_e6, inv_mul_cancel_right], by rw [affine_transform u hu]; rfl⟩) az coordinate_cell.1 fun a => by
        obtain ⟨η, D, k, ⟨hD, sl⟩, qc⟩ := ha a
        rw [← map_pow, ← map_pow] at sl
        obtain ⟨q, -, val_in_ring_of_int⟩ := pu _ r y _ (subfield_containment_prop ((4 : ℤ) • a + (2 * l : ℤ) • η)) ⟨u₀, o.1, fun h => by
          rw [h, zero_pow hD.ne', map_zero] at sl
          exact pow_ne_zero k z0 ((map_eq_zero _).1 sl.symm)⟩
        exact ⟨η, D, k, q, hD, val_in_ring_of_int, le_antisymm
          ((o.2.2 _ _ _ _ (pred_pow_gauss_sum_identities (A1 _) k) (pred_pow_gauss_sum_identities (subfield_containment_prop _) D) (decay_pow az k) (decay_pow val_in_ring_of_int D)).1 sl.ge)
          ((o.2.2 _ _ _ _ (pred_pow_gauss_sum_identities (subfield_containment_prop _) D) (pred_pow_gauss_sum_identities (A1 _) k) (decay_pow val_in_ring_of_int D) (decay_pow az k)).1 sl.le), qc⟩
    exact commutator_congruence_transfer hl hs hb coordinate_cell.2

end matrix_quadratic_form_bounds.number_theoretic_transfer.R
