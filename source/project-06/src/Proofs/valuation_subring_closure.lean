module
public import Proofs.dual_derivations_valuation
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms
public import Proofs.degree_bound_growth_iterate

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace main_lift_implication

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : rationals_and_elements_in_valuation_subring O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem ring_elements_in_valuation_subring {O : ValuationSubring K} {z : Fin n → K} (hz : rationals_and_elements_in_valuation_subring O z) {s : K} (hs : s ∈ ring z) :
    s ∈ O := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz.2 j
  | algebraMap q => rw [eq_ratCast]; exact hz.1 q
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem monic_poly_root_in_valuation_subring_valuation_subring_closure_2 {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    {p : Polynomial R} (hp : p.Monic) {b : K} (he : p.eval₂ φ b = 0) : b ∈ O := by
  let f : R →+* O := φ.codRestrict O hφ
  have hf : (algebraMap O K).comp f = φ := RingHom.ext fun _ => rfl
  have hint : IsIntegral O b := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact he⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

theorem integral_element_in_valuation_subring_valuation_subring_closure_2 {O : ValuationSubring K} {z : Fin n → K} (hz : rationals_and_elements_in_valuation_subring O z) {b : K}
    (hb : IsIntegral (ring z) b) : b ∈ O := by
  obtain ⟨p, hp, he⟩ := hb
  exact monic_poly_root_in_valuation_subring_valuation_subring_closure_2 (algebraMap (ring z) K) (fun r => ring_elements_in_valuation_subring hz r.2) hp he

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem valuation_mul_lt_one_mv_poly_coefficient_bounds {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem derivation_option_polynomial_evaluation {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : dual_derivations_lift_preservation_main_theorems D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [pderiv_X_self]
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem modMonomial_preserves_degree_bound {h : ℕ} {c : MvPolynomial (Fin n) ℤ} (i : Fin n) (hc : main_estimates_and_descent h c) :
    main_estimates_and_descent h (modMonomial c (Finsupp.single i 1)) := by
  have hcoeff : ∀ m ∈ (modMonomial c (Finsupp.single i 1)).support,
      (modMonomial c (Finsupp.single i 1)).coeff m = c.coeff m := by
    intro m hm
    rw [mem_support_iff] at hm
    by_cases hle : Finsupp.single i 1 ≤ m
    · exact absurd (coeff_modMonomial_of_le _ hle) hm
    · exact coeff_modMonomial_of_not_le _ hle
  have hsub : (modMonomial c (Finsupp.single i 1)).support ⊆ c.support := by
    intro m hm
    have := hcoeff m hm
    rw [mem_support_iff] at hm ⊢
    rwa [← this]
  refine ⟨(Finset.sup_mono hsub).trans hc.1, le_trans ?_ hc.2⟩
  rw [Finset.sum_congr rfl fun m hm => congrArg Int.natAbs (hcoeff m hm)]
  exact Finset.sum_le_sum_of_subset hsub

theorem modMonomial_removes_variable (c : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    i ∉ (modMonomial c (Finsupp.single i 1)).vars := by
  rw [mem_vars]
  rintro ⟨d, hd, hi⟩
  rw [mem_support_iff] at hd
  apply hd
  apply coeff_modMonomial_of_le
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

def pair_to_indep_data (z : Fin n → K) (hz : AlgebraicIndependent ℚ z) : alg_indep_data_algebraic_independence_bounding :=
  { K := K, τ := Fin n, y := z, indep := hz }

theorem base_case_size_bound (z : Fin n → K) (l : Fin n) : bounded_dependence_with_constant 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ :=
    bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, bound_add_diophantine_approximation_bounds_7 (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

variable {G : ℕ → ℕ}

theorem bound_from_polynomial_evaluation (hL : size_bound_class.entropy_admissibility G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {b : ℕ} (hb : 2 ≤ b)
    {c : MvPolynomial (Fin n) ℤ} (hc : main_estimates_and_descent b c) : bounded_dependence_with_constant (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := bounded_poly_closure_properties_holds (Fin n) (Fin n) b b 0 0
  have h1 : main_estimates_and_descent b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  exact (hL.2.1 (pair_to_indep_data z hz) b (Fin n)).1 z (aeval z c) (fun l => property_monotone_degree_transcendence_basis_existence_3_3 hb (base_case_size_bound z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩

theorem height_composition_bound (hL : size_bound_class.entropy_admissibility G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {B : ℕ} (hB : 2 ≤ B) {y x : K}
    (hy : bounded_dependence_with_constant B z y) (hx : bounded_rational_expression B (fun o : Option (Fin n) => o.elim y z) x) : bounded_dependence_with_constant (G B) z x := by
  refine (hL.2.1 (pair_to_indep_data z hz) B (Option (Fin n))).1 _ x (fun l => ?_) hx
  cases l with
  | none => exact hy
  | some j => exact property_monotone_degree_transcendence_basis_existence_3_3 hB (base_case_size_bound z j)

theorem bound_division_by_tuple_element (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n)
    {b : ℕ} {x : K} (hx : bounded_dependence_with_constant b z x) : bounded_dependence_with_constant (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, unique_derivation_implies_homogeneous_irreducibility, -⟩ := hL.1 (pair_to_indep_data z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hL.1 (pair_to_indep_data z hz) (G b) (z i) (z i) (unique_derivation_implies_homogeneous_irreducibility i) (unique_derivation_implies_homogeneous_irreducibility i)
  have hb : b ≤ G (G b) := (hG.lower_tail_sup b).le.trans (hG.1 (hG.lower_tail_sup b).le)
  obtain ⟨-, hmul, -⟩ := hL.1 (pair_to_indep_data z hz) (G (G b)) x (z i)⁻¹ (property_monotone_degree_transcendence_basis_existence_3_3 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem iterate_three_divides_ratio (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z)
    (i : Fin n) {b : ℕ} {x : K} (hx : bounded_dependence_with_constant b z x) : bounded_dependence_with_constant (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, unique_derivation_implies_homogeneous_irreducibility, -⟩ := hL.1 (pair_to_indep_data z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hL.1 (pair_to_indep_data z hz) (G b) (z i) x⁻¹ (unique_derivation_implies_homogeneous_irreducibility i) hinv
  rw [div_eq_mul_inv]
  exact property_monotone_degree_transcendence_basis_existence_3_3 (hG.1 (hG.lower_tail_sup (G b)).le) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem division_by_tuple_element_in_subring (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hz : AlgebraicIndependent ℚ z) (hD : dual_derivations_lift_preservation_main_theorems D z) {b : ℕ}
    (h_nonzero_points_sum : ∀ x ∈ O, bounded_dependence_with_constant (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : bounded_dependence_with_constant b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have h_x_ne_zero : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _ (valuation_mul_lt_one_mv_poly_coefficient_bounds hxv (h_nonzero_points_sum _ hu (iterate_three_divides_ratio hG hL hz i hx) i))
      (valuation_mul_lt_one_mv_poly_coefficient_bounds hu1 (h_nonzero_points_sum x h_x_ne_zero (property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem main_conclusion_at_iterate (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (h_finite_dim_field : mv_poly_coefficient_bounds) (hz : AlgebraicIndependent ℚ z)
    (hD : dual_derivations_lift_preservation_main_theorems D z) (hc : rationals_and_elements_in_valuation_subring O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (h_nonzero_points_sum : ∀ x ∈ O, bounded_dependence_with_constant (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : uniformly_small_element h O z i := by
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra kernel_nonzero
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aeval_in_valuation_subring_mv_poly_coefficient_bounds hc (modMonomial c (Finsupp.single i 1)))) kernel_nonzero
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, h_selector_def, hpd⟩ := h_finite_dim_field K O n h z _ hc hr0 (modMonomial_preserves_degree_bound i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact modMonomial_removes_variable c j hj
    have hx : bounded_dependence_with_constant (G (h * h + h + 2)) z (aeval z p) :=
      bound_from_polynomial_evaluation hL hz (by omega) (integrality_degree_monotone_polynomial_homogenization_lift (by omega) hp)
    have hq := division_by_tuple_element_in_subring (i := i) hG hL hz hD h_nonzero_points_sum h_selector_def hx
    have hd := h_nonzero_points_sum _ hq (bound_division_by_tuple_element hG hL hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← derivation_option_polynomial_evaluation hD j p, heq] at hpd
    exact (valuation_mul_lt_one_mv_poly_coefficient_bounds hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by rw [hr1]; exact valuation_mul_lt_one_mv_poly_coefficient_bounds hi (aeval_in_valuation_subring_mv_poly_coefficient_bounds hc _)), hr1]

theorem valuation_subring_comparison (h_extra_hypothesis_2 : integral_criterion_valuation) {O' : ValuationSubring K} (hz : AlgebraicIndependent ℚ z) {h : ℕ}
    (h_second_5 : uniformly_small_element h O z i) (hc' : rationals_and_elements_in_valuation_subring O' z)
    (h_comap_bound : ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1) {a : K} (ha : a ∈ O)
    (hsize : bounded_dependence_with_constant h z a) : a ∈ O' := by
  obtain ⟨b, hb, hba, hb1⟩ := h_extra_hypothesis_2 K O n h z i a hz h_second_5 hsize ha
  have h_eq_3 := h_comap_bound b hb hb1
  have corollary_Q : b ≠ 0 := by rintro rfl; simp at hb1
  have h_valuation_subring_4 : b⁻¹ ∈ O' := by rw [← O'.valuation_le_one_iff, map_inv₀, h_eq_3, inv_one]
  have hab : a = b * a * b⁻¹ := by field_simp
  rw [hab]
  exact mul_mem (integral_element_in_valuation_subring_valuation_subring_closure_2 hc' hba) h_valuation_subring_4

end main_lift_implication

open main_lift_implication in
theorem seven_hypotheses_prop_chain : main_lift_implication := by
  intro h_intro_88 h_finite_dim_field h_extra_hypothesis_2 witness_exists_2 h_weight_le_submodule hAD intro_hypothesis_5 comp_matrix_eq G G' h_inj_result hL symplectic_faithful g K _ _ O n z D i h_deformation hD hc hi h_nonzero_points_sum
  have hG : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  have hz : AlgebraicIndependent ℚ z := h_deformation.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have card_le_pow_self : ∀ {c m : ℕ}, c ≤ 1000 → 2 ≤ m → c ≤ G^[m] g := fun hc hm =>
    hG.up (hc.trans (hG.thousand_le_double_iterate g)) hm
  have A_triple_iterated_Ackermann : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.iterate_monotone_in_exponent_height_bounds_transfer hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, bounded_dependence_with_constant (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => h_nonzero_points_sum x hx (property_monotone_degree_transcendence_basis_existence_3_3 (h_inj_result.le le_rfl hm) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := symplectic_faithful g K n z h_deformation
  have h_main_4 := fun k => comp_matrix_eq K n (G g) k z D i y W hD hgen hW
  have term_chslfo : 2 ≤ G g := (hG.g_lower_bound_linear g).trans' (by omega)
  have h4 : 4 * G g ≤ G^[5] g := hG.entropy_subadditive (card_le_pow_self (by norm_num) (by norm_num)) (A_triple_iterated_Ackermann (m := 1) (m' := 4) (by norm_num))
  have hN : G (4 * G g) ≤ G^[6] g := hG.iterate_bound_apply_g h4
  have hde : bounded_dependence_with_constant (G (4 * G g)) z (eval_rational_function z y W.derivative) :=
    height_composition_bound hL hz (by omega) (property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hy) (h_main_4 0).2
  have homogeneous_poly_deriv_at_zero : ∀ k ≤ G (4 * G g) + 1, bounded_dependence_with_constant (G^[11] g) z ((D i)^[k] y) := by
    intro k hk
    have h2 : G (4 * G g) + 2 ≤ G^[7] g := hG.c_plus_8_le_C hN (card_le_pow_self (by norm_num) (by norm_num))
    have ha : G g + (k + 1) ≤ G^[8] g := hG.c_plus_8_le_C (A_triple_iterated_Ackermann (m := 1) (m' := 7) (by norm_num)) (by omega)
    have analytic_equiv_property_implication : (G g + k + 1) ^ 3 ≤ G^[9] g := hG.two_pow_q_le_C (by omega) (card_le_pow_self (by norm_num) (by norm_num))
    have hB : 30 * (G g + k + 1) ^ 3 ≤ G^[10] g := hG.entropy_subadditive (card_le_pow_self (by norm_num) (by norm_num)) analytic_equiv_property_implication
    have hle : G g + k + 1 ≤ (G g + k + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_bound_apply_g hB)
      (height_composition_bound hL hz (by omega) (property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hy) (h_main_4 k).1)
  have h_pos_zero_two : G^[3] (G (G^[11] g * G^[11] g + G^[11] g + 2)) ≤ G^[17] g := by
    have h1 : G^[11] g * G^[11] g ≤ G^[12] g := hG.entropy_subadditive le_rfl le_rfl
    have h2 : G^[11] g + 2 ≤ G^[12] g := hG.c_plus_8_le_C le_rfl (card_le_pow_self (by norm_num) (by norm_num))
    have h3 : G^[11] g * G^[11] g + (G^[11] g + 2) ≤ G^[13] g := hG.c_plus_8_le_C h1 h2
    have h5 : G^[11] g * G^[11] g + G^[11] g + 2 ≤ G^[13] g := by omega
    exact hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 3 (hG.iterate_bound_apply_g h5)
  have h_uniformly_small : uniformly_small_element (G^[11] g) O z i :=
    main_conclusion_at_iterate hG hL h_finite_dim_field hz hD hc hi fun x hx hs => star 17 (by norm_num) x hx (property_monotone_degree_transcendence_basis_existence_3_3 h_pos_zero_two hs)
  obtain ⟨O', term_vfbrbt, hunit⟩ := h_weight_le_submodule K O n z i hz hc hi
  have hc' : rationals_and_elements_in_valuation_subring O' z := (term_vfbrbt 0).1
  have step : ∀ a ∈ O, bounded_dependence_with_constant (G^[11] g) z a → a ∈ O' := fun a ha hs =>
    valuation_subring_comparison h_extra_hypothesis_2 hz h_uniformly_small hc' hunit ha hs
  have h_key_input : y ∈ O := monic_poly_root_in_valuation_subring_valuation_subring_closure_2 (aeval z).toRingHom (fun r => aeval_in_valuation_subring_mv_poly_coefficient_bounds hc r) hgen.1
    (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have iterate_mem_o : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact h_key_input
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 11 (by norm_num) _ (ih (by omega)) (homogeneous_poly_deriv_at_zero k (by omega)) i
  have h_y_in : y ∈ O' := step y h_key_input (property_monotone_degree_transcendence_basis_existence_3_3 (A_triple_iterated_Ackermann (m := 1) (by norm_num)) hy)
  have h_deriv_eval_mem : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    main_lift_implication.eval₂_mem (aeval z).toRingHom (fun r => aeval_in_valuation_subring_mv_poly_coefficient_bounds hc' r) W.derivative h_y_in
  have hquot := (witness_exists_2 K O' n (G (4 * G g)) z i _ hz (term_vfbrbt _) hde hgen.2.2.1).1 h_deriv_eval_mem
  refine ⟨O', hAD K O' n z i hzi term_vfbrbt,
    intro_hypothesis_5 K O' n (G (4 * G g)) z D i y W ((h_intro_88 K n z).1 g h_deformation) hD term_vfbrbt hgen hquot
      (fun k hk => step _ (iterate_mem_o k hk) (homogeneous_poly_deriv_at_zero k hk)),
    fun x hx => ⟨fun h_x_ne_zero => step x h_x_ne_zero (property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 11 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := division_by_tuple_element_in_subring hG hL hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (property_monotone_degree_transcendence_basis_existence_3_3 (A_triple_iterated_Ackermann (by norm_num)) (bound_division_by_tuple_element hG hL hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact valuation_mul_lt_one_mv_poly_coefficient_bounds (term_vfbrbt 0).2.1 hq'

end bounded_height_framework.height_bound_valuation_framework
