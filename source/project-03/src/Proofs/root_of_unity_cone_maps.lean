module
public import Proofs.gaussian_sum_theta_identities
public import Proofs.cone_poly_representation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra bounded_height_framework.ring_localization_derivation bounded_height_framework.gaussian_theta_transformations Fintype Complex
open scoped Nat

variable {g M : ℕ}

private theorem root_of_unity_power_identity_simultaneous_vanishing_lift {M : ℕ} (hM : 0 < M) : root_of_unity_exponential M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem root_of_unity_periodicity {M : ℕ} (hM : 0 < M) (n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n = exp (2 * Real.pi * I / M) ^ (n % M) := by
  refine pow_eq_pow_mod n ?_
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

private theorem cone_root_maps_to_root_of_unity (T : ConeData g M) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk T.root) =
      algebraMap ℂ (complex_extension_type g) (root_of_unity_exponential M) := by
  rw [ConeData.alg_map_poly_eq_eval, T.rho_root_eq,
    show algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M) =
      algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (algebraMap ℂ (mv_polynomial_over_mv g) (root_of_unity_exponential M)) from rfl,
    of_algebra_map_eq, AlgHom.commutes]

theorem ConeData.cone_power_via_root_modular (T : ConeData g M) (hM : 0 < M) (n : ℕ) :
    algebraMap ℂ (complex_extension_type g) (exp (2 * Real.pi * I / M) ^ n) =
      algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.root ^ (8 * M * (n % M)))) := by
  rw [root_of_unity_periodicity hM, ← root_of_unity_power_identity_simultaneous_vanishing_lift hM, ← pow_mul]
  simp only [map_pow, cone_root_maps_to_root_of_unity]

theorem ConeData.cone_D_evaluation_formula (T : ConeData g M) (E : Fin g → derivation_rank_kernel_structure g M) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.D E)) = T.c * alg_hom_to_extension g (frame_determinant_element M E) := by
  rw [ConeData.alg_map_poly_eq_eval, T.h_rho_eq_scaled_det, algebra_map_nat_mul_eq_smul]

theorem field_update_sum_identity (T : ConeData g M) {N : ℕ} {k : Fin T.r}
    (P : structure_data_graded_localization_algebra (T.localization_away_type N k) (derivation_rank_kernel_structure g M) g (algebra_map_coefficient (g := g) M))
    (hPc : P.grading_map = evaluation_via_monomial_map M) (h_matrix_identity : P.volume = scaled_squared_generator g T.c) (E : Fin g → derivation_rank_kernel_structure g M)
    (j : Fin g) (e : derivation_rank_kernel_structure g M) :
    ∑ l, P.coefficient_def E j l * evaluation_via_monomial_map M e l =
      algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.D (Function.update E j e))) := by
  have h := P.cofactor_minor_expansion E j e
  rw [hPc] at h
  rw [h, P.minor_determinant_eq, h_matrix_identity, hPc, det_of_matrix_family_equals_scalar_product, ConeData.cone_D_evaluation_formula]

theorem field_commutator_expansion (T : ConeData g M) {N : ℕ} {k : Fin T.r}
    (P : structure_data_graded_localization_algebra (T.localization_away_type N k) (derivation_rank_kernel_structure g M) g (algebra_map_coefficient (g := g) M))
    (h_divides_2 : ∀ j f, P.deriv j f = derivation_for_index j f) (E : Fin g → derivation_rank_kernel_structure g M) (j : Fin g)
    (a b : derivation_rank_kernel_structure g M) :
    algebra_map_coefficient M b * P.field E j (algebra_map_coefficient M a) - algebra_map_coefficient M a * P.field E j (algebra_map_coefficient M b) =
      ∑ l, P.coefficient_def E j l * (algebra_map_coefficient M b * derivation_for_index l (algebra_map_coefficient M a) -
        algebra_map_coefficient M a * derivation_for_index l (algebra_map_coefficient M b)) := by
  simp [structure_data_graded_localization_algebra.field, Finset.mul_sum, ← Finset.sum_sub_distrib, h_divides_2]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem commutator_decomposition_existence (T : ConeData g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} {k : Fin T.r}
    (P : structure_data_graded_localization_algebra (T.localization_away_type N k) (derivation_rank_kernel_structure g M) g (algebra_map_coefficient (g := g) M))
    (h_divides_2 : ∀ j f, P.deriv j f = derivation_for_index j f) (hPc : P.grading_map = evaluation_via_monomial_map M)
    (h_matrix_identity : P.volume = scaled_squared_generator g T.c) (E : Fin g → derivation_rank_kernel_structure g M) (j : Fin g) {a b c d : derivation_rank_kernel_structure g M}
    (h : even_sum_of_four_quadruples a b c d) :
    ∃ (q : index_pair_type_simultaneous_vanishing_lift g → quadruple_root_of_unity_type g M) (n : index_pair_type_simultaneous_vanishing_lift g → ℕ),
      (2 : complex_extension_type g) ^ g * alg_hom_to_extension g (scaled_matrix_function M c) * alg_hom_to_extension g (scaled_matrix_function M d) *
          (algebra_map_coefficient M b * P.field E j (algebra_map_coefficient M a) -
            algebra_map_coefficient M a * P.field E j (algebra_map_coefficient M b)) =
        ∑ p, algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.theta_equiv.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            algebra_map_coefficient M (q p).1 * algebra_map_coefficient M (q p).2.1 := by
  obtain ⟨q, n, hw⟩ := bilinear_identity_root_of_unity hM h2 h
  refine ⟨q, n, ?_⟩
  rw [field_commutator_expansion T P h_divides_2, Finset.mul_sum]
  simp_rw [show ∀ l, (2 : complex_extension_type g) ^ g * alg_hom_to_extension g (scaled_matrix_function M c) * alg_hom_to_extension g (scaled_matrix_function M d) *
      (P.coefficient_def E j l * (algebra_map_coefficient M b * derivation_for_index l (algebra_map_coefficient M a) -
        algebra_map_coefficient M a * derivation_for_index l (algebra_map_coefficient M b))) =
      P.coefficient_def E j l * ((2 : complex_extension_type g) ^ g * alg_hom_to_extension g (scaled_matrix_function M c) * alg_hom_to_extension g (scaled_matrix_function M d) *
        (algebra_map_coefficient M b * derivation_for_index l (algebra_map_coefficient M a) -
          algebra_map_coefficient M a * derivation_for_index l (algebra_map_coefficient M b))) from fun l => by ring, hw,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := field_update_sum_identity T P hPc h_matrix_identity E j (q p).2.2.2
  simp only [map_mul, ConeData.aeval_X_generator_image, ← ConeData.cone_power_via_root_modular T hM, ← hs,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

section Bounds

variable {σ : Type}

private theorem mv_poly_height_mono {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : main_estimates_and_descent a P) : main_estimates_and_descent b P :=
  (bounded_poly_closure_properties_holds σ σ a b P P).1 hab h

private theorem isDiv_mul {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (hQ : main_estimates_and_descent b Q) :
    main_estimates_and_descent (a + b) (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem isDiv_pow {a : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (e : ℕ) : main_estimates_and_descent (e * a) (P ^ e) :=
  (bounded_poly_closure_properties_holds σ σ a a P P).2.2.2.2.2.2.2.1 hP e

private theorem valuation_of_variable_simultaneous_vanishing_lift (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem valuation_of_constant_simultaneous_vanishing_lift (m : ℕ) : main_estimates_and_descent m (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)

private theorem isDiv_sum {ι : Type} [Fintype ι] {a : ℕ} (f : ι → MvPolynomial σ ℤ) (h : ∀ i, main_estimates_and_descent a (f i)) :
    main_estimates_and_descent (a + Fintype.card ι) (∑ i, f i) :=
  ((bounded_poly_closure_properties_holds σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => h i).1

private theorem valuation_of_if_then_else {a : ℕ} (p : Prop) [Decidable p] {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent a P) :
    main_estimates_and_descent a (if p then P else 0) := by
  split_ifs
  · exact h
  · exact (bounded_poly_closure_properties_holds σ σ a a P P).2.1

end Bounds

theorem cone_structure_simultaneous_vanishing_lift.cardinality_bound_from_derivation_rank_parameter {T : ConeData g M} {s : ℕ} (hs : cone_structure_simultaneous_vanishing_lift T s) :
    card (derivation_rank_kernel_structure g M) ≤ s := by
  obtain ⟨τ, _, y, hy, weighted_monomial_function⟩ := hs.sized
  have h := weighted_monomial_function.2.1
  have hc : card (derivation_rank_kernel_structure g M) = card T.cone.θ := (Fintype.card_congr T.theta_equiv).symm
  simp only [Fintype.card_sum] at h
  omega

private theorem ring_hom_sum_reindex {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (h_dense : A →+* B) (hv_snd : B →+* R) (c : X → Prop) [DecidablePred c] (pr : X → L)
    (f : X → A) (w : L → R) :
    ∑ p, hv_snd (h_dense (∑ x, if c x ∧ pr x = p then f x else 0)) * w p =
      ∑ x, if c x then hv_snd (h_dense (f x)) * w (pr x) else 0 := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : c x
  · simp only [hc, true_and, apply_ite h_dense, apply_ite hv_snd, map_zero, ite_mul, zero_mul, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hc]

open scoped Classical in
theorem main_polynomial_identity_simultaneous_vanishing_lift {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hA : group_hypotheses_conjunction G) {s : ℕ} {T : ConeData g M}
    (hL : valid_params_simultaneous_vanishing_lift g M) (hs : cone_structure_simultaneous_vanishing_lift T s) {N : ℕ} (k : Fin T.r)
    (P : structure_data_graded_localization_algebra (T.localization_away_type N k) (derivation_rank_kernel_structure g M) g (algebra_map_coefficient (g := g) M))
    (h_divides_2 : ∀ j f, P.deriv j f = derivation_for_index j f) (hPc : P.grading_map = evaluation_via_monomial_map M)
    (h_matrix_identity : P.volume = scaled_squared_generator g T.c) (E : Fin g → derivation_rank_kernel_structure g M) (j : Fin g) (a b : derivation_rank_kernel_structure g M) :
    ∃ Q : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      (∀ p, main_estimates_and_descent (G^[7] s) (Q p)) ∧
      ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : complex_extension_type g) *
          algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.ch k)) ^ 2 *
          (algebra_map_coefficient M b * P.field E j (algebra_map_coefficient M a) -
            algebra_map_coefficient M a * P.field E j (algebra_map_coefficient M b)) =
        ∑ p, algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (Q p)) * algebra_map_coefficient M p.1 *
          algebra_map_coefficient M p.2 := by
  classical
  have hM : 0 < M := hL.2.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hL.2.2.1
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨r₂, hr₂⟩ : ∃ r : derivation_rank_kernel_structure g M, ∀ i, (r.1 i : ℕ) = ((a.1 i : ℕ) + b.1 i + a.1 i) % 2 ∧
      (r.2 i : ℕ) = ((a.2 i : ℕ) + b.2 i + a.2 i) % 2 :=
    ⟨(fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩,
      fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩), fun i => ⟨rfl, rfl⟩⟩
  have hEven : ∀ c d, same_parity_mod_two c a → same_parity_mod_two d r₂ → even_sum_of_four_quadruples a b c d := by
    intro c d hc hd i
    obtain ⟨h1, h_coeff_eq_9⟩ := hc i
    obtain ⟨h3, h_g3_fixed⟩ := hd i
    obtain ⟨h4, h_a4_ne_zero⟩ := hr₂ i
    constructor <;> rw [Nat.even_iff] <;> omega
  have v_le_bound_expr : ∀ c d, ∃ (q : index_pair_type_simultaneous_vanishing_lift g → quadruple_root_of_unity_type g M) (n : index_pair_type_simultaneous_vanishing_lift g → ℕ),
      same_parity_mod_two c a → same_parity_mod_two d r₂ →
      (2 : complex_extension_type g) ^ g * alg_hom_to_extension g (scaled_matrix_function M c) * alg_hom_to_extension g (scaled_matrix_function M d) *
          (algebra_map_coefficient M b * P.field E j (algebra_map_coefficient M a) -
            algebra_map_coefficient M a * P.field E j (algebra_map_coefficient M b)) =
        ∑ p, algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.theta_equiv.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            algebra_map_coefficient M (q p).1 * algebra_map_coefficient M (q p).2.1 := by
    intro c d
    by_cases hcd : same_parity_mod_two c a ∧ same_parity_mod_two d r₂
    · obtain ⟨q, n, h⟩ := commutator_decomposition_existence T hM h2 P h_divides_2 hPc h_matrix_identity E j (hEven c d hcd.1 hcd.2)
      exact ⟨q, n, fun _ _ => h⟩
    · exact ⟨fun _ => (a, a, a, a), fun _ => 0, fun h1 h3 => absurd ⟨h1, h3⟩ hcd⟩
  choose q n hq using v_le_bound_expr
  obtain ⟨N₁, U₁, hN₁, h_poly_bound, hU₁, hch₁⟩ := existence_bounded_polynomial_representation hG hA hs k a
  obtain ⟨N₂, U₂, hN₂, h_bound_116, hU₂, hch₂⟩ := existence_bounded_polynomial_representation hG hA hs k r₂
  obtain ⟨K₁, hK₁⟩ : N₁ ∣ (G^[2] s)! := Nat.dvd_factorial hN₁ h_poly_bound
  obtain ⟨K₂, hK₂⟩ : N₂ ∣ (G^[2] s)! := Nat.dvd_factorial hN₂ h_bound_116
  set term : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × index_pair_type_simultaneous_vanishing_lift g → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ :=
    fun x => C ((K₁ * K₂ : ℕ) : ℤ) * U₁ x.1 * U₂ x.2.1 * (T.root ^ (8 * M * (n x.1 x.2.1 x.2.2 % M)) *
      X (Sum.inl (T.theta_equiv.symm (q x.1 x.2.1 x.2.2).2.2.1)) * T.D (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2))
    with log_height_bound_2
  refine ⟨fun p => ∑ x, if (same_parity_mod_two x.1 a ∧ same_parity_mod_two x.2.1 r₂) ∧
    ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1) = p then term x else 0, fun p => ?_, ?_⟩
  · have hMs : M ≤ s := by have := hs.level; omega
    have hgs : g ≤ s := by have := hs.level; omega
    have hcc := hs.cardinality_bound_from_derivation_rank_parameter
    have h5 : ∀ i, i ≤ 5 → G^[i] s ≤ G^[5] s := fun i hi => good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG hi le_rfl
    have h_finrank_bound_5 : 1000 ≤ G^[2] s := good_function_structure_probabilistic_independence_bounds.thousand_le_double_iterate hG s
    have ext_2 : (G^[2] s)! ≤ G^[3] s := good_function_structure_probabilistic_independence_bounds.factorial_le_iterate_succ_iterate_growth_coefficient hG le_rfl
    have hK : K₁ * K₂ ≤ G^[5] s := by
      have from_membership : K₁ ≤ (G^[2] s)! := hK₁ ▸ Nat.le_mul_of_pos_left K₁ hN₁
      have transfer_prop_a : K₂ ≤ (G^[2] s)! := hK₂ ▸ Nat.le_mul_of_pos_left K₂ hN₂
      exact (Nat.mul_le_mul from_membership transfer_prop_a).trans ((good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG ext_2 ext_2).trans (h5 4 (by norm_num)))
    have z_sub_x_ne_zero : 8 * s * s * s ≤ G^[5] s := by
      have a1 : 8 * s ≤ G^[3] s := good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG (by omega) (good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 2 s)
      have a2 : 8 * s * s ≤ G^[4] s := good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG a1 (good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 3 s)
      exact good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG a2 (good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 4 s)
    have h_degree_triple_prop : s ≤ G^[5] s := good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 5 s
    have hV : 6 * G^[5] s ≤ G^[6] s := by
      have reduction_coordinate_height_dichotomy : 6 ≤ G^[5] s := by have := h5 2 (by norm_num); omega
      exact (Nat.mul_le_mul_right _ reduction_coordinate_height_dichotomy).trans (good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG le_rfl le_rfl)
    have h_bounded_height_7 : ∀ x, main_estimates_and_descent (G^[6] s) (term x) := by
      intro x
      have he : 8 * M * (n x.1 x.2.1 x.2.2 % M) * s ≤ G^[5] s := by
        have hm_root : n x.1 x.2.1 x.2.2 % M ≤ s := (Nat.mod_lt _ hM).le.trans hMs
        refine le_trans ?_ z_sub_x_ne_zero
        gcongr
      have hb := isDiv_mul (isDiv_mul (isDiv_mul (valuation_of_constant_simultaneous_vanishing_lift (σ := T.cone.θ ⊕ T.cone.η) (K₁ * K₂))
        (hU₁ x.1)) (hU₂ x.2.1)) (isDiv_mul (isDiv_mul (isDiv_pow hs.triple_from_pair.2.2.2
          (8 * M * (n x.1 x.2.1 x.2.2 % M))) (valuation_of_variable_simultaneous_vanishing_lift (Sum.inl (T.theta_equiv.symm (q x.1 x.2.1 x.2.2).2.2.1))))
          (hs.triple_from_pair.2.1 (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2)))
      refine mv_poly_height_mono ?_ hb
      have := h5 2 (by norm_num)
      omega
    have hcard : Fintype.card (derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × index_pair_type_simultaneous_vanishing_lift g) ≤ G^[6] s := by
      have h_aeval_eq_submodule : card (index_pair_type_simultaneous_vanishing_lift g) = 2 * (2 ^ g * 2 ^ g) := by simp [index_pair_type_simultaneous_vanishing_lift]
      rw [Fintype.card_prod (derivation_rank_kernel_structure g M), Fintype.card_prod (derivation_rank_kernel_structure g M) (index_pair_type_simultaneous_vanishing_lift g), h_aeval_eq_submodule]
      have exponential_size_bound : 2 ^ g ≤ G^[1] s := (pow_le_pow_right₀ (by norm_num) hgs).trans (good_function_structure_probabilistic_independence_bounds.two_pow_le_next_iterate hG le_rfl)
      have product_le_exponential : 2 ^ g * 2 ^ g ≤ G^[2] s := good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG exponential_size_bound exponential_size_bound
      have card_le_two_pow_threshold : 2 * (2 ^ g * 2 ^ g) ≤ G^[3] s := good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG (by omega) product_le_exponential
      have complex_expression_le_bound : card (derivation_rank_kernel_structure g M) * (2 * (2 ^ g * 2 ^ g)) ≤ G^[4] s :=
        good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG (hcc.trans (good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 3 s)) card_le_two_pow_threshold
      have bound_le_two_pow_threshold : card (derivation_rank_kernel_structure g M) * (card (derivation_rank_kernel_structure g M) * (2 * (2 ^ g * 2 ^ g))) ≤ G^[5] s :=
        good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG (hcc.trans (good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 4 s)) complex_expression_le_bound
      exact bound_le_two_pow_threshold.trans (good_function_structure_probabilistic_independence_bounds.lift_iterate_monotone hG (show 5 ≤ 6 by norm_num) le_rfl)
    exact mv_poly_height_mono (good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG le_rfl hcard) (isDiv_sum _ fun x => valuation_of_if_then_else _ (h_bounded_height_7 x))
  · have hF : ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : complex_extension_type g) = ((K₁ * K₂ : ℕ) : complex_extension_type g) * N₁ * N₂ * 2 ^ g := by
      have h : ((G^[2] s)!) ^ 2 = N₁ * K₁ * (N₂ * K₂) := by rw [sq, ← hK₁, ← hK₂]
      rw [h]
      push_cast
      ring
    have hcd : ∀ c d, ((K₁ * K₂ : ℕ) : complex_extension_type g) *
        (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (U₁ c)) *
          (if same_parity_mod_two c a then alg_hom_to_extension g (scaled_matrix_function M c) else 0)) *
        (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (U₂ d)) *
          (if same_parity_mod_two d r₂ then alg_hom_to_extension g (scaled_matrix_function M d) else 0)) *
        ((2 : complex_extension_type g) ^ g * (algebra_map_coefficient M b * P.field E j (algebra_map_coefficient M a) -
            algebra_map_coefficient M a * P.field E j (algebra_map_coefficient M b))) =
        ∑ i, if same_parity_mod_two c a ∧ same_parity_mod_two d r₂ then
          algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (term (c, d, i))) *
            algebra_map_coefficient M (q c d i).1 * algebra_map_coefficient M (q c d i).2.1 else 0 := by
      intro c d
      by_cases hc : same_parity_mod_two c a
      · by_cases hd : same_parity_mod_two d r₂
        · simp only [hc, hd, and_self, ↓reduceIte]
          have h := hq c d hc hd
          calc _ = ((K₁ * K₂ : ℕ) : complex_extension_type g) *
                algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (U₁ c)) *
                algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (U₂ d)) *
                ((2 : complex_extension_type g) ^ g * alg_hom_to_extension g (scaled_matrix_function M c) * alg_hom_to_extension g (scaled_matrix_function M d) *
                  (algebra_map_coefficient M b * P.field E j (algebra_map_coefficient M a) -
                    algebra_map_coefficient M a * P.field E j (algebra_map_coefficient M b))) := by ring
            _ = _ := by
              rw [h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [log_height_bound_2, map_mul, map_natCast]
              ring
        · simp [hd]
      · simp [hc]
    calc _ = ((K₁ * K₂ : ℕ) : complex_extension_type g) *
          ((N₁ : complex_extension_type g) * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.ch k))) *
          ((N₂ : complex_extension_type g) * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.ch k))) *
          ((2 : complex_extension_type g) ^ g * (algebra_map_coefficient M b * P.field E j (algebra_map_coefficient M a) -
            algebra_map_coefficient M a * P.field E j (algebra_map_coefficient M b))) := by
          rw [hF]
          ring
      _ = ∑ c, ∑ d, ∑ i, if same_parity_mod_two c a ∧ same_parity_mod_two d r₂ then
          algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (term (c, d, i))) *
            algebra_map_coefficient M (q c d i).1 * algebra_map_coefficient M (q c d i).2.1 else 0 := by
          rw [hch₁, hch₂, mul_assoc ((K₁ * K₂ : ℕ) : complex_extension_type g), Finset.sum_mul_sum, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hcd c d]
          ring
      _ = _ := by
          have hl := ring_hom_sum_reindex (Ideal.Quotient.mk T.cone.I) (algebraMap T.cone.quotient_ring_2 (complex_extension_type g))
            (fun x : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M × index_pair_type_simultaneous_vanishing_lift g =>
              same_parity_mod_two x.1 a ∧ same_parity_mod_two x.2.1 r₂)
            (fun x => ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1)) term
            (fun p => algebra_map_coefficient M p.1 * algebra_map_coefficient M p.2)
          beta_reduce at hl
          simp only [mul_assoc] at hl ⊢
          rw [hl, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
