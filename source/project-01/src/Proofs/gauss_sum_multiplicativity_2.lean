import Proofs.valuation_height_bounds_7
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

theorem main_result_combining_multiple_hypotheses (l1 : inverse_sq_list) (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) (counting_function_upper_bound_choice_cardinality_bounds : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) (c0 : valuation_etale_compatibility) (g2 : matrix_bound_from_data.scaled_convexity_bound) (eta2_over_eta3_cubed : matrix_bound_from_data.field_torsion_bound)
    (main_hypotheses_implication_lie_lattice_entry_bounds : matrix_bound_from_data.derivation_commutator_bounds) : lie_algebra_commutation_condition :=
  fun _ _ _ _ _ _ _ mk h4 a p _ theta_nonvanishing_bound _ _ h => congruence_transfer_main l1 cp_log_q_times_H1_pi_le_q_times counting_function_upper_bound_choice_cardinality_bounds galois_gl_finite_fiber_3 lie_algebra_decomp c0 g2 eta2_over_eta3_cubed main_hypotheses_implication_lie_lattice_entry_bounds mk h4 a p theta_nonvanishing_bound h

theorem lin_map_mul_composition (y z : indexed_function g ℤ) (A : real_matrix g ℤ) : primrec_fst_of_tuple (y * z) A = primrec_fst_of_tuple y (primrec_fst_of_tuple z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : fin_g_coproduct g × fin_g_coproduct g => A q.1 q.2) y z).symm (i, j)
theorem action_eq_conjugation (γ : multiplicative_submultiplicative g) (A : real_matrix g ℤ) : primrec_fst_of_tuple (kronecker_conjugation_matrix γ) A = γ.1 * A * (γ⁻¹).1 := by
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
theorem congruence_implies_entrywise_divisibility {l : ℕ} {y z : indexed_function g ℤ} (h : ∀ A, approx_mod_integer l (primrec_fst_of_tuple y A) (primrec_fst_of_tuple z A)) : derivation_structure_standard_etale_charts l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, linear_map_on_single_entry, linear_map_on_single_entry] at this

theorem valuation_unit_divisor (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ a) (h.ge.trans (mul_le_of_le_one_right' (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ c)))
theorem gauss_sum_multiplicative_property (sys : transcendence_basis_derivation_transfer) {M l : ℕ} (integral_operator_analytic : 0 < l) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g)
    (n0 : rational_theta_series M τ c₀ ≠ 0) : graded_system (2 * l) (complex_exponential_at_rational (2 * l)) (unit_is_type_fn l c₀ τ) ∧ injective_family_def (2 * l) (unit_is_type_fn l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert structure_scale_u S (rational_theta_series M τ c₀)⁻¹ using 2
  rw [unit_is_type_fn, div_eq_inv_mul]
theorem gauss_sum_nonvanishing_at_2l {l : ℕ} (integral_operator_analytic : 0 < l) : is_primitive_matrix l (complex_exponential_at_rational (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast integral_operator_analytic.ne'
  refine ((primitive_root_exp_one_over_n integral_operator_analytic).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [complex_exponential_at_rational, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem generalized_gauss_sum_identity {M l : ℕ} (M0 : 0 < M) (integral_operator_analytic : 0 < l) (c₀ c : extended_index_type_sieve_bilinear_intersection_axioms g M) (τ : valuation_ring_structure g) {e : finite_index_full_lattice g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : unit_is_type_fn l c₀ τ ((l : ℤ) • e) = boltzmann_factor M c₀ τ c := by
  rw [unit_is_type_fn, boltzmann_factor, even_length_avg_formula, coefficient_sum_formula M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem existence_factorization {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (integral_operator_analytic : 0 < l) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {τ : valuation_ring_structure g}
    (S : graded_system (2 * l) (complex_exponential_at_rational (2 * l)) (unit_is_type_fn l c₀ τ)) (e : finite_index_full_lattice g) :
    ∃ n c, unit_is_type_fn l c₀ τ ((l : ℤ) • e) = complex_exponential_at_rational (2 * l) n * boltzmann_factor M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.affine_transform ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [generalized_gauss_sum_identity M0 integral_operator_analytic c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem valuation_bound_from_product {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (integral_operator_analytic : 0 < l) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {τ : valuation_ring_structure g}
    (S : graded_system (2 * l) (complex_exponential_at_rational (2 * l)) (unit_is_type_fn l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, boltzmann_factor M c₀ τ c ∈ O)
    {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (q : covering_set_property T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, boltzmann_factor M c₀ τ c = 1) :
    good_basis_data O.valuation l (unit_is_type_fn l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := existence_factorization M0 d integral_operator_analytic S a
    rw [e, map_mul, valuation_of_zeta_is_one _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      generalized_gauss_sum_identity M0 integral_operator_analytic c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem algebraicity_of_gauss_sum_values {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (integral_operator_analytic : 0 < l) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {τ : valuation_ring_structure g}
    (S : graded_system (2 * l) (complex_exponential_at_rational (2 * l)) (unit_is_type_fn l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (boltzmann_factor M c₀ τ c)) (a : finite_index_full_lattice g) :
    IsAlgebraic ℚ (unit_is_type_fn l c₀ τ a) := by
  have choice_I2_lower_bound : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * unit_is_type_fn l c₀ τ a) :=
    to_function_integral S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := existence_factorization M0 d integral_operator_analytic S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [power_eight_h_sq_is_one S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ choice_I2_lower_bound)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem root_of_unity_fixed_by_ring_aut {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have mem_zero_locus_iff := valuation_of_root_of_unity O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at mem_zero_locus_iff
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 mem_zero_locus_iff.le)
  refine (div_eq_one_iff_eq z0).1 (root_of_unity_close_to_one_is_one O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, mem_zero_locus_iff, div_one]

theorem opaque_main_composition_result (sum_measurable : automorphism_preserves_coefficients) (eval_shift_hom : lie_algebra_commutation_condition) (c0 : valuation_etale_compatibility) (h4 : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (sys : transcendence_basis_derivation_transfer) : algebraic_independence_valuation_existence := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, h_nonzero_cond, derivative_bound_2, exists_derivative_operator⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have integral_operator_analytic := lp.pos
  obtain ⟨S1, H1⟩ := gauss_sum_multiplicative_property sys integral_operator_analytic hτ n0
  obtain ⟨kth_power_subalgebra_galois_action, H2⟩ := gauss_sum_multiplicative_property sys integral_operator_analytic hτ' h_nonzero_cond
  simp only [fun c => (exists_derivative_operator c).1] at e1
  simp only [fun c => (exists_derivative_operator c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → valuation_ring_contraction O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : multiplicative_submultiplicative g, matrix_entries_regulated 32 γ.1 → root_coefficient_relations (S I.ζ) (unit_is_type_fn l c₀ τ) (unit_is_type_fn l c₀ τ') O γ.1 →
      ∃ u, is_Galois_equivariant_pair σ τ τ' u ∧ approx_mod_integer 4 (u 4) 1 ∧ (decode_index l (u l) = decode_index l γ.1 ∨ decode_index l (u l) = -decode_index l γ.1) := by
    rintro O σ v1 hO main_result_assembly_transcendence_basis_assembly hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have unit_divisor := valuation_unit_divisor O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := valuation_unit_divisor O (a := 2) (Dvd.dvd.trans (by norm_num) d) unit_divisor
    have power_eight_le_two_pow : 0 < 8 * M ^ 2 := by positivity
    have term_one_x : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (primitive_root_exp_one_over_n power_eight_le_two_pow).pow_eq_one
    have mem_zero_locus_iff := valuation_of_root_of_unity O.valuation power_eight_le_two_pow.ne' term_one_x
    obtain ⟨u, mk, curry_pair, k, hk⟩ := sum_measurable g M lv σ c₀ τ hτ τ' hτ' n0 (root_of_unity_fixed_by_ring_aut main_result_assembly_transcendence_basis_assembly (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, unit_divisor]
      simp) term_one_x) fun c => by rw [← (exists_derivative_operator c).1, ← (exists_derivative_operator c).2, hσ]
    have h_is_coprime : approx_mod_integer 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact mod_equiv_trans (mk.zmod_cast_compatibility _ _ (by omega) this) (poly_q.rel_dvd_of_dvd this curry_pair)
    have transform_neg_I_smul_composition : 0 < 32 * l ^ 2 := by positivity
    have ideal_dimension_formula := valuation_bound_from_product M0 d integral_operator_analytic S1 O (fun c => (exists_derivative_operator c).1 ▸ hO _) q (hO _) e1
    have G2 := valuation_bound_from_product M0 d integral_operator_analytic kth_power_subalgebra_galois_action O (fun c => (exists_derivative_operator c).2 ▸ hO _) q (hO _) e2
    have fr := image_of_e_as_finset O.valuation l lo kth_power_subalgebra_galois_action H2 v2 (valuation_unit_divisor O (Dvd.intro_left M rfl) v1) (gauss_sum_nonvanishing_at_2l integral_operator_analytic) G2
      (.inl (mod_equiv_trans (mod_equiv_symm (mk.zmod_cast_compatibility _ _ transform_neg_I_smul_composition (Dvd.intro _ rfl))) h_is_coprime)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, mem_zero_locus_iff]; simp)
      fun x => by
        have h1 := main_result_assembly_transcendence_basis_assembly _ (algebraicity_of_gauss_sum_values M0 d integral_operator_analytic S1 (fun c => (exists_derivative_operator c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (ratio_bound_implies_condition _ S1 H1 (by omega) v2 ideal_dimension_formula x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ transform_neg_I_smul_composition dvd_rfl, derivative_bound_2, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (exp_complex_nonzero (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, mem_zero_locus_iff,
          one_pow, one_mul] at h2
    have co := poly_q.equiv_mod_iff_map_eq.1 (mk.zmod_cast_compatibility l _ transform_neg_I_smul_composition ⟨32 * l, by ring⟩)
    exact ⟨u, mk, mod_equiv_trans (mk.zmod_cast_compatibility 4 32 (by norm_num) (by norm_num)) (poly_q.rel_dvd_of_dvd (by norm_num) h_is_coprime),
      fr.imp (fun h => co.trans (poly_q.equiv_mod_iff_map_eq.1 h)) fun h => co.trans ((poly_q.equiv_mod_iff_map_eq.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : multiplicative_submultiplicative g, is_Galois_equivariant_pair σ₀ τ τ' u₀ ∧ approx_mod_integer 4 (u₀ 4) 1 ∧
      (decode_index l (u₀ l) = decode_index l γ₀.1 ∨ decode_index l (u₀ l) = -decode_index l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨kronecker_conjugation_matrix γ₀ * v * kronecker_conjugation_matrix γ₀⁻¹, fun O σ v1 hO main_result_assembly_transcendence_basis_assembly hσ γ pm rel => congruence_implies_entrywise_divisibility fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO main_result_assembly_transcendence_basis_assembly hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := poly_q.equiv_mod_iff_map_eq.1 (hu' l integral_operator_analytic).1
  have choice_I2_lower_bound := congrArg (decode_index l) (unit_mul_inv γ₀)
  have choice_alpha_exponential_bound := congrArg (decode_index l) (unit_mul_inv γ)
  have choice_lower_bound := congrArg (decode_index l) (unit_inv_mul γ)
  rw [map_mul, map_one] at i0 choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound
  have s' : decode_index l (u' l) = decode_index l (γ₀⁻¹).1 ∨ decode_index l (u' l) = -decode_index l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) choice_I2_lower_bound) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, choice_I2_lower_bound])
  have swap_flag : ∀ Y Z : real_matrix g ℤ, approx_mod_integer l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      decode_index l (γ₀⁻¹).1 * decode_index l γ.1 * decode_index l Y = decode_index l Z * (decode_index l (γ₀⁻¹).1 * decode_index l γ.1) := fun Y Z => by
    rw [poly_q.equiv_mod_iff_map_eq]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (swap_flag _ _).1 (eval_shift_hom g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (mod_equiv_trans (equiv_conj_mul (mod_equiv_refl _ _) (mod_equiv_trans f (mod_equiv_symm f₀))) (hu' 4 (by norm_num)).1)) a p l integral_operator_analytic A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((swap_flag _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (decode_index l γ₀.1), choice_I2_lower_bound, one_mul, choice_lower_bound, mul_one])))
  simp only [lin_map_mul_composition, action_eq_conjugation, inv_inv]
  rw [poly_q.equiv_mod_iff_map_eq, map_mul, map_mul, map_mul, map_mul, ← one_mul (decode_index l γ.1), ← choice_I2_lower_bound, mul_assoc (decode_index l γ₀.1),
    mul_assoc (decode_index l γ₀.1), this]
  simp only [mul_assoc, choice_alpha_exponential_bound, mul_one]

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
