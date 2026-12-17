module
public import Proofs.dual_derivations_valuation
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms
public import Proofs.degree_bound_growth_iterate

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace final_lift_implication

variable {K : Type} [Field K] {n : ℕ}

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : rationals_and_elements_in_valuation_subring O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem valuation_mul_lt_one_mv_poly_coefficient_bounds {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem derivation_option_polynomial_evaluation [CharZero K] {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : dual_derivations_lift_preservation_main_theorems D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem wronskian_in_valuation_ring [CharZero K] {O : ValuationSubring K} (D : Fin n → Derivation ℚ K K) {u : Fin n → K}
    (h : ∀ l j, D j (u l) ∈ O) : wronskian_determinant_valuation_wronskian_derivation_main D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun l j => ⟨D j (u l), h l j⟩
  have hM : wronskian_determinant_valuation_wronskian_derivation_main D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [hM]
  exact M.det.2

theorem monotone_property_in_degree_valuation_subring_preservation [CharZero K] {g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : has_rational_expansion g z) : has_rational_expansion g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => property_monotone_degree_transcendence_basis_existence_3_3 h (hw l), hgen⟩

theorem base_case_size_bound (z : Fin n → K) (l : Fin n) : bounded_dependence_with_constant 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ :=
    bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, bound_add_diophantine_approximation_bounds_7 (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

theorem bound_from_polynomial_evaluation (z : Fin n → K) {b : ℕ} {p : MvPolynomial (Fin n) ℤ} (hp : main_estimates_and_descent b p) :
    bounded_dependence_with_constant (b + 2) z (aeval z p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_8, -⟩ := bounded_poly_closure_properties_holds (Fin n) (Option (Fin n)) b b p 0
  have h1 : main_estimates_and_descent (b + 1) (-rename some p : MvPolynomial (Option (Fin n)) ℤ) :=
    (bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (rename some p) 0).2.2.2.2.1
      (integrality_degree_monotone_polynomial_homogenization_lift (Nat.le_succ b) (h_aeval_eq_8 hp some))
  have h2 : main_estimates_and_descent (b + 1) (X none : MvPolynomial (Option (Fin n)) ℤ) :=
    integrality_degree_monotone_polynomial_homogenization_lift (by omega) ((bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1 none)
  refine ⟨-rename some p + X none, ?_,
    (bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (-rename some p) (X none)).2.2.2.2.2.1 h1 h2,
    by simp [aeval_rename, Function.comp_def]⟩
  intro h0
  have hmem : (none : Option (Fin n)) ∈ (rename some p).vars := by
    rw [neg_add_eq_zero.mp h0, vars_X]
    exact Finset.mem_singleton_self _
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
  exact Option.some_ne_none j hj

theorem aeval_option_elim_eq_eval2_valuation_subring_preservation (z : Fin n → K) (c : K) (H : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim c z) H =
      (optionEquivLeft ℤ (Fin n) H).eval₂ (aeval z).toRingHom c := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, aeval_X]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some]

theorem trailing_coeff_valuation_bound {O : ValuationSubring K} {z : Fin n → K} (hz : rationals_and_elements_in_valuation_subring O z) {c : K}
    (hc : c ≠ 0) (boolean_component_weight : O.valuation c < 1) {Q : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hQ : Q.eval₂ (aeval z).toRingHom c = 0) : O.valuation (aeval z Q.trailingCoeff) < 1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have h0 : Q.trailingCoeff = Q'.coeff 0 := by
    have h := Polynomial.coeff_mul_X_pow Q' k 0
    rw [zero_add] at h
    unfold Polynomial.trailingCoeff
    rw [← hk, hQ', mul_comm, h]
  have h1 : Q'.eval₂ (aeval z).toRingHom c = 0 := by
    rw [hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero _ hc)
  have h3 : Q'.eval₂ (aeval z).toRingHom c =
      (Q'.divX).eval₂ (aeval z).toRingHom c * c + (aeval z).toRingHom (Q'.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add Q']
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have h4 : (aeval z).toRingHom Q.trailingCoeff = -(c * (Q'.divX).eval₂ (aeval z).toRingHom c) := by
    rw [h0]
    linear_combination h1 - h3
  change O.valuation ((aeval z).toRingHom Q.trailingCoeff) < 1
  rw [h4, Valuation.map_neg]
  exact valuation_mul_lt_one_mv_poly_coefficient_bounds boolean_component_weight
    (eval₂_mem _ (fun r => aeval_in_valuation_subring_mv_poly_coefficient_bounds hz r) _ ((O.valuation_le_one_iff c).mp boolean_component_weight.le))

end final_lift_implication

open final_lift_implication in
theorem prop_implication_d_instance : final_lift_implication := by
  intro h_finite_dim_field h_finite_dim G G' h_inj_result _ h_group_cond hSA g K _ _ O n z D c h_deformation hD hz hc hcs h_s_c_ne_zero h_nonzero_points_sum
  have hG : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_nonneg_7⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => h_alg_indep_apply ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent_2, -⟩ := bounded_poly_closure_properties_holds (Fin n) (Fin n) g g 0 0
  have bounded_height_galois : main_estimates_and_descent g Q.trailingCoeff := hQ ▸ (h_alg_independent_2 H h_second_component_11).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp h_log_height_nonneg_2
  have h_trailing_coeff_bound := trailing_coeff_valuation_bound hz hc h_s_c_ne_zero (hQ ▸ (aeval_option_elim_eq_eval2_valuation_subring_preservation z c H).symm.trans h_nonneg_7)
  obtain ⟨p, i, hpb, -, h_selector_def, hpu⟩ := h_finite_dim_field K O n g z Q.trailingCoeff hz hc0 bounded_height_galois h_trailing_coeff_bound
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := bounded_poly_closure_properties_holds (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have det_ratio_eq : wronskian_determinant_valuation_wronskian_derivation_main D z' = aeval z (pderiv i p) := by rw [hz', (h_finite_dim K n D z).1 hD i, derivation_option_polynomial_evaluation hD]
  have wronskian_valuation_eq : O.valuation (wronskian_determinant_valuation_wronskian_derivation_main D z') = 1 := det_ratio_eq ▸ hpu
  have h_wronskian_ne_zero : wronskian_determinant_valuation_wronskian_derivation_main D z' ≠ 0 := fun h => by rw [h, map_zero] at wronskian_valuation_eq; exact zero_ne_one wronskian_valuation_eq
  obtain ⟨w_chain_witness, D', hD', hchain⟩ := (h_finite_dim K n D z').2 h_wronskian_ne_zero
  have hg1 : 2 * (g * g + g) + 3 ≤ G^[4] g := by
    have hB : g * g + g ≤ G^[2] g := hG.c_plus_8_le_C (hG.entropy_subadditive le_rfl le_rfl) (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g)
    have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
    exact hG.c_plus_8_le_C (hG.entropy_subadditive (le_trans (by norm_num) h3) hB) (hG.up h3 (by norm_num))
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have h_iterate_bound_9 : g₁ ≤ G' g := h_inj_result.le (hg₁ ▸ hg1) (by norm_num)
  have h_det_norm_lower_bound : G (G (G g₁)) ≤ G' g := h_inj_result.le (i := 3 + 4) (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 3 (hg₁ ▸ hg1)) (by norm_num)
  have hpz : bounded_dependence_with_constant g₁ z (aeval z p) := property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (bound_from_polynomial_evaluation z hpb)
  have det_nonzero : bounded_dependence_with_constant g₁ z (aeval z (pderiv i p)) := property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (bound_from_polynomial_evaluation z (hpd hpb i))
  have hypothesis_name : ∀ l, bounded_dependence_with_constant g₁ z (z l) := fun l => property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (base_case_size_bound z l)
  have bounded_dependence_4 : ∀ l, bounded_dependence_with_constant g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using hypothesis_name l
  have z_prime_in_o : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aeval_in_valuation_subring_mv_poly_coefficient_bounds hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨h_b_prime, hasFDeriv_re_of_hasDerivAt⟩ := h_group_cond g₁ K n z z' (monotone_property_in_degree_valuation_subring_preservation (by omega) h_deformation) w_chain_witness bounded_dependence_4
  have is_pullback_restricted : ∀ x ∈ O, bounded_dependence_with_constant (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : bounded_dependence_with_constant (G (G (G g₁))) z x := (hasFDeriv_re_of_hasDerivAt (G (G g₁)) (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g₁) x).2 hxs
    have h_p_divides : ∀ l, Function.update z' j x l ∈ O ∧ bounded_dependence_with_constant (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, property_monotone_degree_transcendence_basis_existence_3_3 h_det_norm_lower_bound hxz⟩
      · simpa [Function.update_apply, hl] using ⟨z_prime_in_o l, property_monotone_degree_transcendence_basis_existence_3_3 h_iterate_bound_9 (bounded_dependence_4 l)⟩
    have hmem : wronskian_determinant_valuation_wronskian_derivation_main D (Function.update z' j x) ∈ O := wronskian_in_valuation_ring D fun l k => h_nonzero_points_sum _ (h_p_divides l).1 (h_p_divides l).2 k
    have hinv : (wronskian_determinant_valuation_wronskian_derivation_main D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, wronskian_valuation_eq, inv_one])
    have h3 : D' j x = wronskian_determinant_valuation_wronskian_derivation_main D (Function.update z' j x) * (wronskian_determinant_valuation_wronskian_derivation_main D z')⁻¹ := by
      rw [← (h_finite_dim K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ h_wronskian_ne_zero]
    rw [h3]
    exact mul_mem hmem hinv
  have h_val_lt_one_6 : O.valuation (z' i) < 1 := by simpa [hz'] using h_selector_def
  obtain ⟨O', log_height_division_bound, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i h_b_prime hD' ⟨hz.1, z_prime_in_o⟩ h_val_lt_one_6 is_pullback_restricted
  have hto : ∀ x, bounded_dependence_with_constant g₁ z x → bounded_dependence_with_constant (G g₁) z' x := fun x hx => (hasFDeriv_re_of_hasDerivAt g₁ le_rfl x).1 hx
  refine ⟨O', log_height_division_bound, fun j x hx => ?_, fun x hx => hdom x (hto x (property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hx))⟩
  have h_z_in_o : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (hypothesis_name l))).1 (hz.2 l)
  have h_p_divides : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using h_z_in_o l
  have hmem : wronskian_determinant_valuation_wronskian_derivation_main D' (Function.update z j x) ∈ O' := wronskian_in_valuation_ring D' fun l k => hstab k _ (h_p_divides l)
  have h_wronskian_in_o : wronskian_determinant_valuation_wronskian_derivation_main D z' ∈ O' := by rw [det_ratio_eq]; exact (hdom _ (hto _ det_nonzero)).1 (aeval_in_valuation_subring_mv_poly_coefficient_bounds hz _)
  rw [← (h_finite_dim K n D z).1 hD j x, hchain]
  exact mul_mem hmem h_wronskian_in_o

end bounded_height_framework.height_bound_valuation_framework
