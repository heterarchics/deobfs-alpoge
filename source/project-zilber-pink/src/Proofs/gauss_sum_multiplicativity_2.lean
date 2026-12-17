import Proofs.valuation_height_bounds_3
import Proofs.valuation_roots_unity
import Proofs.gauss_sum_root_of_unity
import Proofs.matrix_embedding_linearity

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open Matrix Complex matrix_quadratic_form_bounds.poly_q
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence

theorem main_result_combining_multiple_hypotheses (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) (c0 : eigenvalue_bound_set) (g2 : gaussian_sum_period_domain.scaled_convexity_bound) (eta2_over_eta3_cubed : gaussian_sum_period_domain.ad_cubed_eq_ad)
    (main_hypotheses_implication_lie_lattice_entry_bounds : gaussian_sum_period_domain.derivation_commutator_bounds) : all_subsets_satisfy_property :=
  fun _ _ _ _ _ _ _ mk h4 a p _ triangular_action_conditions _ _ h => almost_complex_identity l1 choice_cp_log_q_bound le_H_plus_one_times_pi galois_gl_finite_fiber_3 lie_algebra_decomp c0 g2 eta2_over_eta3_cubed main_hypotheses_implication_lie_lattice_entry_bounds mk h4 a p triangular_action_conditions h

theorem lin_map_mul_composition (y z : indexed_function g ℤ) (A : matrix_over g ℤ) : primrec_fst_of_tuple (y * z) A = primrec_fst_of_tuple y (primrec_fst_of_tuple z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : fin_g_coproduct g × fin_g_coproduct g => A q.1 q.2) y z).symm (i, j)
theorem action_eq_conjugation (γ : multiplicative_submultiplicative g) (A : matrix_over g ℤ) : primrec_fst_of_tuple (kronecker_conjugation_matrix γ) A = γ.1 * A * (γ⁻¹).1 := by
  ext i j
  simp only [primrec_fst_of_tuple, kronecker_conjugation_matrix, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem linear_map_on_single_entry (y : indexed_function g ℤ) (a b : fin_g_coproduct g × fin_g_coproduct g) : primrec_fst_of_tuple y (single b.1 b.2 1) a.1 a.2 = y a b := by
  simp only [primrec_fst_of_tuple, of_apply]
  rw [Finset.sum_eq_single b (fun q _ h => ?_) (by simp)]
  · simp
  · rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]
theorem congruence_implies_entrywise_divisibility {l : ℕ} {y z : indexed_function g ℤ} (h : ∀ A, approx_mod_integer l (primrec_fst_of_tuple y A) (primrec_fst_of_tuple z A)) : p_adic_valuation_bound_spectral_decomposition_core l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, linear_map_on_single_entry, linear_map_on_single_entry] at this

theorem valuation_unit_divisor (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ a) (h.ge.trans (mul_le_of_le_one_right' (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ c)))
theorem gauss_sum_multiplicative_property (sys : uniform_growth_bound) {M l : ℕ} (p_adic_prime_nonzero : 0 < l) {c₀ : separating_model_data g M} {τ : triplet_structure g} (h : τ ∈ symm_implies g)
    (n0 : rational_theta_series M τ c₀ ≠ 0) : zeta_measure_structure (2 * l) (complex_exponential_at_rational (2 * l)) (pair_well_formed l c₀ τ) ∧ nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * l) (pair_well_formed l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert structure_scale_u S (rational_theta_series M τ c₀)⁻¹ using 2
  rw [pair_well_formed, div_eq_inv_mul]
theorem gauss_sum_nonvanishing_at_2l {l : ℕ} (p_adic_prime_nonzero : 0 < l) : unit_coefficient_in_valuation_ring l (complex_exponential_at_rational (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast p_adic_prime_nonzero.ne'
  refine ((primitive_root_exp_one_over_n p_adic_prime_nonzero).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [complex_exponential_at_rational, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem generalized_gauss_sum_identity {M l : ℕ} (M0 : 0 < M) (p_adic_prime_nonzero : 0 < l) (c₀ c : separating_model_data g M) (τ : triplet_structure g) {e : lie_algebra_basis_structure g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : pair_well_formed l c₀ τ ((l : ℤ) • e) = growth_factor_growth_sequence_moments M c₀ τ c := by
  rw [pair_well_formed, growth_factor_growth_sequence_moments, even_length_avg_formula, coefficient_sum_formula M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem existence_factorization {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (p_adic_prime_nonzero : 0 < l) {c₀ : separating_model_data g M} {τ : triplet_structure g}
    (S : zeta_measure_structure (2 * l) (complex_exponential_at_rational (2 * l)) (pair_well_formed l c₀ τ)) (e : lie_algebra_basis_structure g) :
    ∃ n c, pair_well_formed l c₀ τ ((l : ℤ) • e) = complex_exponential_at_rational (2 * l) n * growth_factor_growth_sequence_moments M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.affine_transform ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [generalized_gauss_sum_identity M0 p_adic_prime_nonzero c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem valuation_bound_from_product {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (p_adic_prime_nonzero : 0 < l) {c₀ : separating_model_data g M} {τ : triplet_structure g}
    (S : zeta_measure_structure (2 * l) (complex_exponential_at_rational (2 * l)) (pair_well_formed l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, growth_factor_growth_sequence_moments M c₀ τ c ∈ O)
    {T : Finset (separating_model_data g M)} (q : covering_set_property T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, growth_factor_growth_sequence_moments M c₀ τ c = 1) :
    good_function_structure_probabilistic_independence_bounds O.valuation l (pair_well_formed l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := existence_factorization M0 d p_adic_prime_nonzero S a
    rw [e, map_mul, valuation_of_zeta_is_one _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      generalized_gauss_sum_identity M0 p_adic_prime_nonzero c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem algebraicity_of_gauss_sum_values {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (p_adic_prime_nonzero : 0 < l) {c₀ : separating_model_data g M} {τ : triplet_structure g}
    (S : zeta_measure_structure (2 * l) (complex_exponential_at_rational (2 * l)) (pair_well_formed l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (growth_factor_growth_sequence_moments M c₀ τ c)) (a : lie_algebra_basis_structure g) :
    IsAlgebraic ℚ (pair_well_formed l c₀ τ a) := by
  have i_two_ge_one : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * pair_well_formed l c₀ τ a) :=
    filtration_element_integral S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := existence_factorization M0 d p_adic_prime_nonzero S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [power_eight_h_sq_is_one S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ i_two_ge_one)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem root_of_unity_fixed_by_ring_aut {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have indicator_index := valuation_of_root_of_unity O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at indicator_index
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 indicator_index.le)
  refine (div_eq_one_iff_eq z0).1 (root_of_unity_close_to_one_is_one O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, indicator_index, div_one]

theorem opaque_main_composition_result (field_automorphism_transfer_instance : field_automorphism_transfer) (eval_shift_hom : all_subsets_satisfy_property) (c0 : eigenvalue_bound_set) (h4 : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (sys : uniform_growth_bound) : algebraic_independence_valuation_existence := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, h_nonzero_cond, derivative_bound, exists_derivative_operator⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have p_adic_prime_nonzero := lp.pos
  obtain ⟨S1, H1⟩ := gauss_sum_multiplicative_property sys p_adic_prime_nonzero hτ n0
  obtain ⟨extended_structure_polynomial_ring_hom_triangulation, H2⟩ := gauss_sum_multiplicative_property sys p_adic_prime_nonzero hτ' h_nonzero_cond
  simp only [fun c => (exists_derivative_operator c).1] at e1
  simp only [fun c => (exists_derivative_operator c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → valuation_ring_contraction O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : multiplicative_submultiplicative g, matrix_entrywise_polynomial_growth_bound 32 γ.1 → projection_pair_data (S I.ζ) (pair_well_formed l c₀ τ) (pair_well_formed l c₀ τ') O γ.1 →
      ∃ u, is_Galois_equivariant_pair σ τ τ' u ∧ approx_mod_integer 4 (u 4) 1 ∧ (gamma_existence_2 l (u l) = gamma_existence_2 l γ.1 ∨ gamma_existence_2 l (u l) = -gamma_existence_2 l γ.1) := by
    rintro O σ v1 hO iterated_f_final_property hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have unit_divisor := valuation_unit_divisor O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := valuation_unit_divisor O (a := 2) (Dvd.dvd.trans (by norm_num) d) unit_divisor
    have power_eight_le_two_pow : 0 < 8 * M ^ 2 := by positivity
    have integer_matrix_one : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (primitive_root_exp_one_over_n power_eight_le_two_pow).pow_eq_one
    have indicator_index := valuation_of_root_of_unity O.valuation power_eight_le_two_pow.ne' integer_matrix_one
    obtain ⟨u, mk, wronskian_growth_bound, k, hk⟩ := field_automorphism_transfer_instance g M lv σ c₀ τ hτ τ' hτ' n0 (root_of_unity_fixed_by_ring_aut iterated_f_final_property (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, unit_divisor]
      simp) integer_matrix_one) fun c => by rw [← (exists_derivative_operator c).1, ← (exists_derivative_operator c).2, hσ]
    have h_is_coprime : approx_mod_integer 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact mod_equiv_trans (mk.galois_equivariant_pair_implies_approx_sequence _ _ (by omega) this) (poly_q.rel_dvd_of_dvd this wronskian_growth_bound)
    have transform_neg_I_smul_composition : 0 < 32 * l ^ 2 := by positivity
    have h_main_conjunction := valuation_bound_from_product M0 d p_adic_prime_nonzero S1 O (fun c => (exists_derivative_operator c).1 ▸ hO _) q (hO _) e1
    have G2 := valuation_bound_from_product M0 d p_adic_prime_nonzero extended_structure_polynomial_ring_hom_triangulation O (fun c => (exists_derivative_operator c).2 ▸ hO _) q (hO _) e2
    have fr := of_card_le_r O.valuation l lo extended_structure_polynomial_ring_hom_triangulation H2 v2 (valuation_unit_divisor O (Dvd.intro_left M rfl) v1) (gauss_sum_nonvanishing_at_2l p_adic_prime_nonzero) G2
      (.inl (mod_equiv_trans (mod_equiv_symm (mk.galois_equivariant_pair_implies_approx_sequence _ _ transform_neg_I_smul_composition (Dvd.intro _ rfl))) h_is_coprime)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, indicator_index]; simp)
      fun x => by
        have h1 := iterated_f_final_property _ (algebraicity_of_gauss_sum_values M0 d p_adic_prime_nonzero S1 (fun c => (exists_derivative_operator c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (ratio_bound_implies_condition _ S1 H1 (by omega) v2 h_main_conjunction x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ transform_neg_I_smul_composition dvd_rfl, derivative_bound, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (complex_exp_ne_zero_torus_fourier_theta_series (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, indicator_index,
          one_pow, one_mul] at h2
    have co := poly_q.equiv_mod_iff_map_eq.1 (mk.galois_equivariant_pair_implies_approx_sequence l _ transform_neg_I_smul_composition ⟨32 * l, by ring⟩)
    exact ⟨u, mk, mod_equiv_trans (mk.galois_equivariant_pair_implies_approx_sequence 4 32 (by norm_num) (by norm_num)) (poly_q.rel_dvd_of_dvd (by norm_num) h_is_coprime),
      fr.imp (fun h => co.trans (poly_q.equiv_mod_iff_map_eq.1 h)) fun h => co.trans ((poly_q.equiv_mod_iff_map_eq.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : multiplicative_submultiplicative g, is_Galois_equivariant_pair σ₀ τ τ' u₀ ∧ approx_mod_integer 4 (u₀ 4) 1 ∧
      (gamma_existence_2 l (u₀ l) = gamma_existence_2 l γ₀.1 ∨ gamma_existence_2 l (u₀ l) = -gamma_existence_2 l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨kronecker_conjugation_matrix γ₀ * v * kronecker_conjugation_matrix γ₀⁻¹, fun O σ v1 hO iterated_f_final_property hσ γ pm rel => congruence_implies_entrywise_divisibility fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO iterated_f_final_property hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := poly_q.equiv_mod_iff_map_eq.1 (hu' l p_adic_prime_nonzero).1
  have i_two_ge_one := congrArg (gamma_existence_2 l) (unit_mul_inv γ₀)
  have inv_gamma_mul_eq_one := congrArg (gamma_existence_2 l) (unit_mul_inv γ)
  have iterate_three_eq_compose := congrArg (gamma_existence_2 l) (unit_inv_mul γ)
  rw [map_mul, map_one] at i0 i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose
  have s' : gamma_existence_2 l (u' l) = gamma_existence_2 l (γ₀⁻¹).1 ∨ gamma_existence_2 l (u' l) = -gamma_existence_2 l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) i_two_ge_one) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, i_two_ge_one])
  have swap_flag : ∀ Y Z : matrix_over g ℤ, approx_mod_integer l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      gamma_existence_2 l (γ₀⁻¹).1 * gamma_existence_2 l γ.1 * gamma_existence_2 l Y = gamma_existence_2 l Z * (gamma_existence_2 l (γ₀⁻¹).1 * gamma_existence_2 l γ.1) := fun Y Z => by
    rw [poly_q.equiv_mod_iff_map_eq]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (swap_flag _ _).1 (eval_shift_hom g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (mod_equiv_trans (matrix_congruence_mul_transitivity (mod_equiv_refl _ _) (mod_equiv_trans f (mod_equiv_symm f₀))) (hu' 4 (by norm_num)).1)) a p l p_adic_prime_nonzero A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((swap_flag _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (gamma_existence_2 l γ₀.1), i_two_ge_one, one_mul, iterate_three_eq_compose, mul_one])))
  simp only [lin_map_mul_composition, action_eq_conjugation, inv_inv]
  rw [poly_q.equiv_mod_iff_map_eq, map_mul, map_mul, map_mul, map_mul, ← one_mul (gamma_existence_2 l γ.1), ← i_two_ge_one, mul_assoc (gamma_existence_2 l γ₀.1),
    mul_assoc (gamma_existence_2 l γ₀.1), this]
  simp only [mul_assoc, inv_gamma_mul_eq_one, mul_one]

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
