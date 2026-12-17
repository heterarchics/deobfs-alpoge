module
public import Proofs.primitive_element_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.bounded_growth_and_height_estimates
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 MvPolynomial

section House
variable {X s : ℕ}

theorem two_le_X_mul_r_bounded_growth_and_height_estimates (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem zero_bounded_growth_and_height_estimates (hX : 2 ≤ X) (b : ℕ) : bounded_growth_embeddings X b (0 : integral_closure_of_poly_in_alg_closure s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [two_le_X_mul_r_bounded_growth_and_height_estimates hX hr]) b

theorem valuation_bound_of_one (hX : 2 ≤ X) (b : ℕ) : bounded_growth_embeddings X b (1 : integral_closure_of_poly_in_alg_closure s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [two_le_X_mul_r_bounded_growth_and_height_estimates hX hr])

theorem n_2 (hX : 2 ≤ X) (n : ℕ) : bounded_growth_embeddings X n (n : integral_closure_of_poly_in_alg_closure s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (two_le_X_mul_r_bounded_growth_and_height_estimates hX hr) n

theorem bound_nat_abs_le_pow {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : bounded_growth_embeddings X b (c : integral_closure_of_poly_in_alg_closure s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have h1 : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b)

variable (hH : height_axiom_system_algebraic_height_and_house_bound) (hX : 2 ≤ X)
include hH hX

theorem bound_monotone_in_level {a b : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (hab : a ≤ b) : bounded_growth_embeddings X b y :=
  (hH s X a b y y hX).1 h hab

theorem neg_bounded_growth_and_height_estimates {b : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X b y) : bounded_growth_embeddings X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem height_add_le_max_succ {a b : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X b y') :
    bounded_growth_embeddings X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem bound_mul_root_adjoining_and_growth_bounds {a b : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X b y') :
    bounded_growth_embeddings X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem height_val_of_height_bound {b : ℕ} {P : mv_poly_over_int s} (h : choice_admissibility X b P) : bounded_growth_embeddings X b (poly_to_integral_closure_map P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem pow_polynomial_evaluation_and_degree_bounds {b : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X b y) (k : ℕ) : bounded_growth_embeddings X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using valuation_bound_of_one (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact bound_mul_root_adjoining_and_growth_bounds hH hX ih h

theorem valuation_of_power_sum {ι : Type*} (t : Finset ι) (g : ι → integral_closure_of_poly_in_alg_closure s) {a : ℕ} (h : ∀ i ∈ t, bounded_growth_embeddings X a (g i)) :
    bounded_growth_embeddings X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_bounded_growth_and_height_estimates (s := s) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := height_add_le_max_succ hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact bound_monotone_in_level hH hX this (by rw [Nat.succ_mul]; omega)

end House

section Fraction
variable {X s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s}

theorem height_le_implies_isHeighty (hX : 2 ≤ X) {b : ℕ} (y : integral_closure_of_poly_in_alg_closure s) (hy : (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ K) (h : bounded_growth_embeddings X b y) :
    has_bounded_ratio_representation X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, valuation_bound_of_one hX b, one_ne_zero, by simp⟩

theorem isHeighty_zero (hX : 2 ≤ X) (b : ℕ) : has_bounded_ratio_representation X b (0 : K) :=
  ⟨0, 1, by simp, by simp, zero_bounded_growth_and_height_estimates hX b, valuation_bound_of_one hX b, one_ne_zero,
    by simp⟩

theorem isHeighty_one (hX : 2 ≤ X) (b : ℕ) : has_bounded_ratio_representation X b (1 : K) :=
  ⟨1, 1, by simp, by simp, valuation_bound_of_one hX b, valuation_bound_of_one hX b, one_ne_zero,
    by simp⟩

theorem isHeighty_int_bounded (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : has_bounded_ratio_representation X b (c : K) :=
  ⟨(c : integral_closure_of_poly_in_alg_closure s), 1, by simp, by simp, bound_nat_abs_le_pow c hc,
    valuation_bound_of_one hX b, one_ne_zero, by simp⟩

variable (hH : height_axiom_system_algebraic_height_and_house_bound) (hX : 2 ≤ X)
include hH hX

theorem isHeighty_mono {a b : ℕ} {f : K} (h : has_bounded_ratio_representation X a f) (hab : a ≤ b) : has_bounded_ratio_representation X b f := by
  obtain ⟨y, z, hy, hz, h_witness_14, h_mem_12, norm_nonneg_z, he⟩ := h
  exact ⟨y, z, hy, hz, bound_monotone_in_level hH hX h_witness_14 hab, bound_monotone_in_level hH hX h_mem_12 hab, norm_nonneg_z, he⟩

theorem isHeighty_neg {b : ℕ} {f : K} (h : has_bounded_ratio_representation X b f) : has_bounded_ratio_representation X b (-f) := by
  obtain ⟨y, z, hy, hz, h_witness_14, h_mem_12, norm_nonneg_z, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, neg_bounded_growth_and_height_estimates hH hX h_witness_14, h_mem_12, norm_nonneg_z, ?_⟩
  push_cast
  linear_combination -he

theorem isHeighty_mul {a c : ℕ} {f g : K} (h : has_bounded_ratio_representation X a f) (h' : has_bounded_ratio_representation X c g) : has_bounded_ratio_representation X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, h_witness_14, h_mem_12, norm_nonneg_z, he⟩ := h
  obtain ⟨y', z', hy', hz', h_witness_9, h_satisfiability_le, h_z_ne_zero_2, coroot_commutes_with_other_e⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    bound_mul_root_adjoining_and_growth_bounds hH hX h_witness_14 h_witness_9, bound_mul_root_adjoining_and_growth_bounds hH hX h_mem_12 h_satisfiability_le, mul_ne_zero norm_nonneg_z h_z_ne_zero_2, ?_⟩
  push_cast
  linear_combination ((g : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * (z' : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) * he + (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * coroot_commutes_with_other_e

theorem isHeighty_add {a c : ℕ} {f g : K} (h : has_bounded_ratio_representation X a f) (h' : has_bounded_ratio_representation X c g) : has_bounded_ratio_representation X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, h_witness_14, h_mem_12, norm_nonneg_z, he⟩ := h
  obtain ⟨y', z', hy', hz', h_witness_9, h_satisfiability_le, h_z_ne_zero_2, coroot_commutes_with_other_e⟩ := h'
  have h1 : bounded_growth_embeddings X (a + c) (y * z') := bound_mul_root_adjoining_and_growth_bounds hH hX h_witness_14 h_satisfiability_le
  have h2 : bounded_growth_embeddings X (a + c) (y' * z) := by rw [add_comm]; exact bound_mul_root_adjoining_and_growth_bounds hH hX h_witness_9 h_mem_12
  have h3 := height_add_le_max_succ hH hX h1 h2
  rw [max_self] at h3
  refine ⟨y * z' + y' * z, z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hy' hz),
    by simpa using K.mul_mem hz hz', h3, bound_monotone_in_level hH hX (bound_mul_root_adjoining_and_growth_bounds hH hX h_mem_12 h_satisfiability_le) (by omega),
    mul_ne_zero norm_nonneg_z h_z_ne_zero_2, ?_⟩
  push_cast
  linear_combination (z' : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * he + (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * coroot_commutes_with_other_e

omit hH in
theorem isHeighty_inv {b : ℕ} {f : K} (h : has_bounded_ratio_representation X b f) : has_bounded_ratio_representation X b f⁻¹ := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]; exact isHeighty_zero hX b
  obtain ⟨y, z, hy, hz, h_witness_14, h_mem_12, norm_nonneg_z, he⟩ := h
  have hf' : (f : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := by simpa using hf
  have hz' : (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := by simpa using norm_nonneg_z
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0] at he
    simp only [ZeroMemClass.coe_zero] at he
    exact mul_ne_zero hf' hz' he
  refine ⟨z, y, hz, hy, h_mem_12, h_witness_14, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, ← mul_assoc, inv_mul_cancel₀ hf', one_mul]

theorem isHeighty_finset_sum {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, has_bounded_ratio_representation X a (g i)) :
    has_bounded_ratio_representation X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isHeighty_zero (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := isHeighty_add hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact isHeighty_mono hH hX this (le_of_eq (by ring))

theorem isHeighty_finset_prod {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, has_bounded_ratio_representation X a (g i)) :
    has_bounded_ratio_representation X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isHeighty_one (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := isHeighty_mul hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact isHeighty_mono hH hX this (le_of_eq (by ring))

theorem integral_power_bounded_growth_and_height_estimates {a : ℕ} {f : K} (h : has_bounded_ratio_representation X a f) (k : ℕ) : has_bounded_ratio_representation X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using isHeighty_one (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isHeighty_mul hH hX ih h

theorem integral_unit_smul {a : ℕ} {f : K} (h : has_bounded_ratio_representation X a f) (u : ℤˣ) : has_bounded_ratio_representation X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using isHeighty_neg hH hX h

end Fraction

section Deriv
variable {s : ℕ}

abbrev alg_map_composite_bounded_growth_and_height_estimates (K : intermediate_field_algebraic_height_bounds_5 s) : mv_poly_over_int s →+* K :=
  (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K).comp (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))

theorem alg_map_composite_compat (K : intermediate_field_algebraic_height_bounds_5 s) (c : mv_poly_over_int s) :
    ((alg_map_composite_bounded_growth_and_height_estimates K c : K) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = ((poly_to_integral_closure_map c : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := rfl

theorem derivation_alg_map_pderiv (cone_element_from_finset : laurent_series_derivative) {K : intermediate_field_algebraic_height_bounds_5 s} (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K) (i : Fin s) (c : mv_poly_over_int s) :
    𝒟.D i (alg_map_composite_bounded_growth_and_height_estimates K c) = alg_map_composite_bounded_growth_and_height_estimates K (pderiv i c) := by
  have hψ : ∀ c : mv_poly_over_int s, aeval (variable_in_intermediate_field K) c = alg_map_composite_bounded_growth_and_height_estimates K c := by
    intro c
    have : (aeval (variable_in_intermediate_field K) : mv_poly_over_int s →ₐ[ℤ] K).toRingHom = alg_map_composite_bounded_growth_and_height_estimates K := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun
          (RingHom.ext_int ((aeval (variable_in_intermediate_field K) : mv_poly_over_int s →ₐ[ℤ] K).toRingHom.comp C) ((alg_map_composite_bounded_growth_and_height_estimates K).comp C)) r
      · show aeval (variable_in_intermediate_field K) (MvPolynomial.X j) = alg_map_composite_bounded_growth_and_height_estimates K (MvPolynomial.X j)
        rw [aeval_X]
        rfl
    exact RingHom.congr_fun this c
  rw [← hψ, ← hψ, cone_element_from_finset K (Fin s) (𝒟.D i) (variable_in_intermediate_field K) c]
  simp [𝒟.coord]

def integral_bound_deriv (N b s : ℕ) : ℕ := (N + 1) * (2 * ((s + 1) * (N * b + N)) + N * b + N + 1)

theorem deriv_integral_bound (hH : height_axiom_system_algebraic_height_and_house_bound) (hS : mv_polynomial_height_axioms) (hM : number_field_height_bounds_algebraic_height_bounds_5) (cone_element_from_finset : laurent_series_derivative)
    {X b N : ℕ} (hX : 2 ≤ X) {K : intermediate_field_algebraic_height_bounds_5 s} [FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K] (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K) (i : Fin s)
    (hN : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K ≤ N) (y : integral_closure_of_poly_in_alg_closure s) (hy : (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ K) (h_witness_14 : bounded_growth_embeddings X b y) :
    has_bounded_ratio_representation X (integral_bound_deriv N b s) (𝒟.D i ⟨y, hy⟩) := by
  classical
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, total_coeff_degree, -⟩ := hM X b N s K y hy hX hN h_witness_14
  obtain ⟨m, hm⟩ : ∃ m, m = minpoly (mv_poly_over_int s) y := ⟨_, rfl⟩
  rw [← hm] at aeval_homogeneous_scaling_span_integrality_transcendence total_coeff_degree
  obtain ⟨n, hn⟩ : ∃ n, n = m.natDegree := ⟨_, rfl⟩
  rw [← hn] at total_coeff_degree
  obtain ⟨e, he⟩ : ∃ e, e = (s + 1) * (N * b + N) := ⟨_, rfl⟩
  rw [← he] at aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨Y, h_continuous_ext⟩ : ∃ Y : K, (Y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = y := ⟨⟨y, hy⟩, rfl⟩
  have term_lukpuw : (⟨y, hy⟩ : K) = Y := Subtype.ext h_continuous_ext.symm
  rw [term_lukpuw]
  have hv1 : ∀ c : mv_poly_over_int s, K.val (alg_map_composite_bounded_growth_and_height_estimates K c) = (integral_closure_of_poly_in_alg_closure s).val (poly_to_integral_closure_map c) := fun _ => rfl
  have global_presentation_existence_conjecture_trivial : K.val Y = (integral_closure_of_poly_in_alg_closure s).val y := h_continuous_ext
  have hint : IsIntegral (mv_poly_over_int s) y := integralClosure.isIntegral y
  have bounded_integral_power_and_root : Polynomial.aeval y m = 0 := hm ▸ minpoly.aeval (mv_poly_over_int s) y
  have hnpos : n ≠ 0 := by rw [hn, hm]; exact (minpoly.natDegree_pos hint).ne'
  have homogeneous_poly_deriv_at_zero : Polynomial.aeval y (Polynomial.derivative m) ≠ 0 := by
    have h_structure_instance : IsIntegral (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := y.2
    have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) h_structure_instance
    have heq : minpoly (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = m := by
      rw [hm]; exact minpoly.algebraMap_eq Subtype.val_injective y
    have hsep : (minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).Separable :=
      (minpoly.irreducible h_structure_instance.tower_top).separable
    have kernel_nonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))
    rw [hF, heq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at kernel_nonzero
    intro h0
    apply kernel_nonzero
    have := Polynomial.aeval_algebraMap_apply (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) y (Polynomial.derivative m)
    rw [h0, map_zero] at this
    exact this
  have sum_abs_nonneg : ∑ k ∈ Finset.range (n + 1), alg_map_composite_bounded_growth_and_height_estimates K (m.coeff k) * Y ^ k = 0 := by
    apply Subtype.ext
    show K.val _ = K.val 0
    have h := congrArg (integral_closure_of_poly_in_alg_closure s).val bounded_integral_power_and_root
    rw [Polynomial.aeval_eq_sum_range, ← hn] at h
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero] at h ⊢
    simp only [hv1, global_presentation_existence_conjecture_trivial]
    exact h
  have hD : 𝒟.D i (∑ k ∈ Finset.range (n + 1), alg_map_composite_bounded_growth_and_height_estimates K (m.coeff k) * Y ^ k) =
      (∑ k ∈ Finset.range (n + 1), alg_map_composite_bounded_growth_and_height_estimates K (m.coeff k) * ((k : K) * Y ^ (k - 1))) * 𝒟.D i Y +
        ∑ k ∈ Finset.range (n + 1), Y ^ k * alg_map_composite_bounded_growth_and_height_estimates K (pderiv i (m.coeff k)) := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, derivation_alg_map_pderiv cone_element_from_finset]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [sum_abs_nonneg, map_zero] at hD
  have h_a_exists : Polynomial.aeval y (Polynomial.derivative m) =
      ∑ k ∈ Finset.range n, poly_to_integral_closure_map (m.coeff (k + 1)) * ((k + 1 : ℕ) : integral_closure_of_poly_in_alg_closure s) * y ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := n)
      (by rw [hn]; exact Polynomial.natDegree_derivative_lt (hn ▸ hnpos))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul, map_add (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s)),
      map_natCast (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s)), map_one (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s)), Nat.cast_succ]
  have hA : (integral_closure_of_poly_in_alg_closure s).val (Polynomial.aeval y (Polynomial.derivative m)) =
      K.val (∑ k ∈ Finset.range (n + 1), alg_map_composite_bounded_growth_and_height_estimates K (m.coeff k) * ((k : K) * Y ^ (k - 1))) := by
    rw [h_a_exists, Finset.sum_range_succ']
    simp only [map_sum, map_mul, map_pow, map_natCast, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, hv1, global_presentation_existence_conjecture_trivial]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨B, hB⟩ : ∃ B : integral_closure_of_poly_in_alg_closure s, B = ∑ k ∈ Finset.range (n + 1), poly_to_integral_closure_map (pderiv i (m.coeff k)) * y ^ k :=
    ⟨_, rfl⟩
  have hBc : (integral_closure_of_poly_in_alg_closure s).val B = K.val (∑ k ∈ Finset.range (n + 1), Y ^ k * alg_map_composite_bounded_growth_and_height_estimates K (pderiv i (m.coeff k))) := by
    rw [hB]
    simp only [map_sum, map_mul, map_pow, hv1, global_presentation_existence_conjecture_trivial]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hk : ∀ k ∈ Finset.range (n + 1), k ≤ N := fun k hk => by
    have := Finset.mem_range.mp hk; omega
  have h_subgroup_le : bounded_growth_embeddings X (integral_bound_deriv N b s) (Polynomial.aeval y (Polynomial.derivative m)) := by
    rw [h_a_exists]
    have log_height_bound : ∀ k ∈ Finset.range n,
        bounded_growth_embeddings X (e + N + N * b) (poly_to_integral_closure_map (m.coeff (k + 1)) * ((k + 1 : ℕ) : integral_closure_of_poly_in_alg_closure s) * y ^ k) := by
      intro k main_result_q_submodule_and_formal_series
      have transition_bound : k + 1 ≤ N := by have := Finset.mem_range.mp main_result_q_submodule_and_formal_series; omega
      have h1 := height_val_of_height_bound hH hX (aeval_homogeneous_scaling_span_integrality_transcendence.2 (k + 1))
      have h2 : bounded_growth_embeddings X N ((k + 1 : ℕ) : integral_closure_of_poly_in_alg_closure s) := bound_monotone_in_level hH hX (n_2 hX (k + 1)) transition_bound
      have h3 : bounded_growth_embeddings X (N * b) (y ^ k) :=
        bound_monotone_in_level hH hX (pow_polynomial_evaluation_and_degree_bounds hH hX h_witness_14 k) (Nat.mul_le_mul_right b (by omega))
      exact bound_mul_root_adjoining_and_growth_bounds hH hX (bound_mul_root_adjoining_and_growth_bounds hH hX h1 h2) h3
    have := valuation_of_power_sum hH hX _ _ log_height_bound
    refine bound_monotone_in_level hH hX this ?_
    rw [Finset.card_range, integral_bound_deriv, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  have b_lt_h : bounded_growth_embeddings X (integral_bound_deriv N b s) (-B) := by
    refine neg_bounded_growth_and_height_estimates hH hX ?_
    rw [hB]
    have log_height_bound : ∀ k ∈ Finset.range (n + 1),
        bounded_growth_embeddings X (2 * e + N * b) (poly_to_integral_closure_map (pderiv i (m.coeff k)) * y ^ k) := by
      intro k main_result_q_submodule_and_formal_series
      have h1 := height_val_of_height_bound hH hX ((hS (Fin s) X e e (m.coeff k) (m.coeff k) hX).2.2.2.2.1 i (aeval_homogeneous_scaling_span_integrality_transcendence.2 k))
      have h3 : bounded_growth_embeddings X (N * b) (y ^ k) :=
        bound_monotone_in_level hH hX (pow_polynomial_evaluation_and_degree_bounds hH hX h_witness_14 k) (Nat.mul_le_mul_right b (hk k main_result_q_submodule_and_formal_series))
      exact bound_mul_root_adjoining_and_growth_bounds hH hX h1 h3
    have := valuation_of_power_sum hH hX _ _ log_height_bound
    refine bound_monotone_in_level hH hX this ?_
    rw [Finset.card_range, integral_bound_deriv, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨-B, Polynomial.aeval y (Polynomial.derivative m), ?_, ?_, b_lt_h, h_subgroup_le, homogeneous_poly_deriv_at_zero, ?_⟩
  · show (integral_closure_of_poly_in_alg_closure s).val (-B) ∈ K
    rw [map_neg, hBc]; exact K.neg_mem (Subtype.prop _)
  · show (integral_closure_of_poly_in_alg_closure s).val _ ∈ K
    rw [hA]; exact Subtype.prop _
  · show K.val (𝒟.D i Y) * (integral_closure_of_poly_in_alg_closure s).val _ = (integral_closure_of_poly_in_alg_closure s).val (-B)
    rw [hA, map_neg, hBc, ← map_mul, ← map_neg]
    exact congrArg K.val (by linear_combination -hD)

def integral_bound_deriv2 (b : ℕ) : ℕ := 4 * b + 2 * integral_bound_deriv b b b + 1

theorem deriv_integral_explicit (hH : height_axiom_system_algebraic_height_and_house_bound) (hS : mv_polynomial_height_axioms) (hM : number_field_height_bounds_algebraic_height_bounds_5) (cone_element_from_finset : laurent_series_derivative)
    {X b : ℕ} (hX : 2 ≤ X) {K : intermediate_field_algebraic_height_bounds_5 s} [FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K] (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K) (i : Fin s)
    (hs : s ≤ b) (hK : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K ≤ b) {f : K} (h : has_bounded_ratio_representation X b f) :
    has_bounded_ratio_representation X (integral_bound_deriv2 b) (𝒟.D i f) := by
  obtain ⟨y, z, hy, hz, h_witness_14, h_mem_12, norm_nonneg_z, he⟩ := h
  have hz' : (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := by simpa using norm_nonneg_z
  have hf : f = ⟨y, hy⟩ * (⟨z, hz⟩ : K)⁻¹ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
    show (f : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ hz', he]
  have hY := height_le_implies_isHeighty (K := K) hX y hy h_witness_14
  have h_char_eval := isHeighty_inv hX (height_le_implies_isHeighty (K := K) hX z hz h_mem_12)
  have h_d_le_pow := deriv_integral_bound hH hS hM cone_element_from_finset hX 𝒟 i hK y hy h_witness_14
  have analytic_const_impl := deriv_integral_bound hH hS hM cone_element_from_finset hX 𝒟 i hK z hz h_mem_12
  rw [hf, Derivation.leibniz, Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  have t1 := isHeighty_mul hH hX hY (isHeighty_mul hH hX (isHeighty_neg hH hX (integral_power_bounded_growth_and_height_estimates hH hX h_char_eval 2)) analytic_const_impl)
  have t2 := isHeighty_mul hH hX h_char_eval h_d_le_pow
  refine isHeighty_mono hH hX (isHeighty_add hH hX t1 t2) ?_
  have : integral_bound_deriv b b s ≤ integral_bound_deriv b b b := by unfold integral_bound_deriv; gcongr
  rw [integral_bound_deriv2]
  omega

end Deriv

section finsupp_weight_filtration
variable {s : ℕ}

def integral_bound_det (b : ℕ) : ℕ := b.factorial * (b * integral_bound_deriv2 b + 1)

theorem det_integral_bound (hH : height_axiom_system_algebraic_height_and_house_bound) (hS : mv_polynomial_height_axioms) (hM : number_field_height_bounds_algebraic_height_bounds_5) (cone_element_from_finset : laurent_series_derivative)
    {X b : ℕ} (hX : 2 ≤ X) {K : intermediate_field_algebraic_height_bounds_5 s} [FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K] (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K)
    (hs : s ≤ b) (hK : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K ≤ b) (v : Fin s → K) (boolean_component_weight : ∀ a, has_bounded_ratio_representation X b (v a)) :
    has_bounded_ratio_representation X (integral_bound_det b) (𝒟.det v) := by
  classical
  rw [dual_basis_derivations_algebraic_height_bounds_5.det, Matrix.det_apply]
  have log_height_bound : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      has_bounded_ratio_representation X (b * integral_bound_deriv2 b) (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i) := by
    intro σ _
    refine integral_unit_smul hH hX ?_ _
    have := isHeighty_finset_prod hH hX Finset.univ (fun i => (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i)
      (a := integral_bound_deriv2 b) (fun i _ => by simpa using deriv_integral_explicit hH hS hM cone_element_from_finset hX 𝒟 i hs hK (boolean_component_weight (σ i)))
    refine isHeighty_mono hH hX this ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hs
  have := isHeighty_finset_sum hH hX _ _ log_height_bound
  refine isHeighty_mono hH hX this ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, integral_bound_det]
  exact Nat.mul_le_mul (Nat.factorial_le hs) le_rfl

def integral_bound_aeval (b : ℕ) : ℕ := (b + 1) ^ b * (b + b * (b * b) + 1)

theorem aeval_integral_bound (hH : height_axiom_system_algebraic_height_and_house_bound) {X b : ℕ} (hX : 2 ≤ X) {K : intermediate_field_algebraic_height_bounds_5 s} {ι : Type} [Fintype ι]
    (v : ι → K) (P : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ b) (boolean_component_weight : ∀ i, has_bounded_ratio_representation X b (v i))
    (hP : choice_admissibility X b P) : has_bounded_ratio_representation X (integral_bound_aeval b) (aeval v P) := by
  classical
  rw [aeval_def, eval₂_eq']
  have total_coeff_degree : ∀ d ∈ P.support, ∀ i, d i ≤ b := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP.1
  have hcard : P.support.card ≤ (b + 1) ^ b := by
    calc P.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (b + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun d => ⇑d) ?_ ?_
          · intro d hd
            exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (total_coeff_degree d hd i))
          · intro d _ d' _ h
            exact DFunLike.coe_injective h
      _ = (b + 1) ^ Fintype.card ι := by simp
      _ ≤ (b + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos b) hι
  have log_height_bound : ∀ d ∈ P.support,
      has_bounded_ratio_representation X (b + b * (b * b)) (algebraMap ℤ K (P.coeff d) * ∏ i, v i ^ d i) := by
    intro d hd
    have hc : has_bounded_ratio_representation X b (algebraMap ℤ K (P.coeff d)) := by
      rw [eq_intCast]
      refine isHeighty_int_bounded hX _ (le_trans ?_ hP.2)
      exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd
    have hm : has_bounded_ratio_representation X (b * (b * b)) (∏ i, v i ^ d i) := by
      have := isHeighty_finset_prod hH hX Finset.univ (fun i => v i ^ d i) (a := b * b)
        (fun i _ => isHeighty_mono hH hX (integral_power_bounded_growth_and_height_estimates hH hX (boolean_component_weight i) (d i)) (Nat.mul_le_mul_right b (total_coeff_degree d hd i)))
      refine isHeighty_mono hH hX this ?_
      rw [Finset.card_univ]
      exact Nat.mul_le_mul_right _ hι
    exact isHeighty_mul hH hX hc hm
  have := isHeighty_finset_sum hH hX _ _ log_height_bound
  refine isHeighty_mono hH hX this ?_
  rw [integral_bound_aeval]
  exact Nat.mul_le_mul hcard le_rfl

def integral_bound_combined (b : ℕ) : ℕ := integral_bound_deriv2 b + integral_bound_det b + integral_bound_aeval b

end finsupp_weight_filtration

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.bounded_growth_and_height_estimates

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

theorem main_integrality_result : congruence_condition_a := by
  intro hS hH hM cone_element_from_finset
  refine ⟨bounded_growth_and_height_estimates.integral_bound_combined, fun G _ hG => ?_⟩
  intro X b s K _ 𝒟 hX hs hK
  have hle : ∀ {c : ℕ}, c ≤ bounded_growth_and_height_estimates.integral_bound_combined b → c ≤ G b := fun h => h.trans (hG b)
  refine ⟨fun f hf => ⟨bounded_growth_and_height_estimates.isHeighty_inv hX hf, fun i => ?_⟩, fun v boolean_component_weight => ?_, fun ι _ v P hι boolean_component_weight hP => ?_⟩
  · exact bounded_growth_and_height_estimates.isHeighty_mono hH hX (bounded_growth_and_height_estimates.deriv_integral_explicit hH hS hM cone_element_from_finset hX 𝒟 i hs hK hf)
      (hle (by unfold bounded_growth_and_height_estimates.integral_bound_combined; omega))
  · exact bounded_growth_and_height_estimates.isHeighty_mono hH hX (bounded_growth_and_height_estimates.det_integral_bound hH hS hM cone_element_from_finset hX 𝒟 hs hK v boolean_component_weight)
      (hle (by unfold bounded_growth_and_height_estimates.integral_bound_combined; omega))
  · exact bounded_growth_and_height_estimates.isHeighty_mono hH hX (bounded_growth_and_height_estimates.aeval_integral_bound hH hX v P hι boolean_component_weight hP)
      (hle (by unfold bounded_growth_and_height_estimates.integral_bound_combined; omega))

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
