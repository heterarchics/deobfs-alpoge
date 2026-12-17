module
public import Proofs.valuation_height_framework
import Proofs.product_formula_instance
import Proofs.degree_bound_growth_iterate
import Proofs.fast_growing_iterate_bounds
import Proofs.wronskian_divisibility_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (property_monotone_degree_transcendence_basis_existence_3_3 field_val_agrees_with_phi valuation_val_mul pair_bound_monotone)

namespace valuation_monomial_integrality

theorem bound_monotone_down {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main c) = 1) : w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial_as_positive_nat_valuation_wronskian_derivation_main c = factorial_as_positive_nat_valuation_wronskian_derivation_main a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (product_formula_axioms_instance_valuation_wronskian_derivation_main F).2.1 w
  rw [he, (hl (factorial_as_positive_nat_valuation_wronskian_derivation_main a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (factorial_as_positive_nat_valuation_wronskian_derivation_main a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem valuation_preserves_power {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a : K} (ha : a ∈ z.A) (k : ℕ) :
    z.val (a ^ k) = z.val a ^ k := by
  rw [field_val_agrees_with_phi z ha, field_val_agrees_with_phi z (z.A.pow_mem ha k), ← map_pow]
  exact congrArg z.φ (Subtype.ext (by simp))

theorem finite_place_norm_bound_valuation_monomial_integrality {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {x : F} (h : v x < 1) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hN : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have complex_sign_to_zmod2 : v.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  have key : v x = (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ (WithZero.unzero complex_sign_to_zmod2).toAdd : NNReal) : ℝ) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ complex_sign_to_zmod2]
  set k := (WithZero.unzero complex_sign_to_zmod2).toAdd
  set N : NNReal := (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) with card_def_2
  have hN' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) = (N : ℝ) := by simp [card_def_2]
  rw [key, hN']
  rw [key] at h
  have h' : N ^ k < 1 := by exact_mod_cast h
  have hk : k < 0 := by
    by_contra hk
    push_neg at hk
    exact absurd h' (not_lt.mpr (one_le_zpow₀ hN.le hk))
  have hle : N * N ^ k ≤ 1 := by
    rw [← zpow_one_add₀ (ne_of_gt (zero_lt_one.trans hN))]
    exact zpow_le_one_of_nonpos₀ hN.le (by omega)
  exact_mod_cast hle

theorem condition_monotone_in_degree_degree_monotonicity_conditions {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : matrix_submodule_retraction g P T u) : matrix_submodule_retraction g' P T u :=
  ⟨fun l => property_monotone_degree_transcendence_basis_existence_3_3 h (hu.1 l), hu.2⟩

theorem monomial_is_integral_resultant_integrality_valuation {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : main_estimates_and_descent g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end valuation_monomial_integrality

open valuation_monomial_integrality in
theorem lift_preserves_property_c_height_bound_valuation_framework_2 : valuation_monomial_integrality := by
  intro G G' h_inj_result hL h_intro_87 h_subset_closure g L P T e s t b u hQ _ hreg hu F _ _ z w hz hw h_const_apply hu1
  subst hQ
  have hG := h_inj_result.1
  have hP : pair_good_condition g P T := hreg.1
  have hT : height_bound_implication_chain.pair_orthogonality_condition P T := hreg.2.1
  have he : e ≤ g := hreg.2.2.2.1
  have ht : ∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hb : bounded_dependence_with_constant g (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have hn : P.n ≤ g := germ_implication_e.pair_size_bounded_by_degree hP
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  set g₂ := G^[6] g
  have bound_monotone_exponent : ∀ i, i ≤ 6 → G^[i] g ≤ g₂ := fun i hi => hG.iterate_monotone_in_exponent_height_bounds_transfer hi le_rfl
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, i ≤ 6 → ∀ x, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) x → bounded_dependence_with_constant g₂ E.y x :=
    fun i hi x hx => property_monotone_degree_transcendence_basis_existence_3_3 (bound_monotone_exponent i hi) hx
  have h_mono_bound_2 : G g₂ ≤ G' g := h_inj_result.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hA : ∀ i, i ≤ 6 → ∀ x, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (property_monotone_degree_transcendence_basis_existence_3_3 (h_inj_result.le (i := i) le_rfl (by omega)) hx)
  have left_kernel_of_one_minus_eps : bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (P.determinant_ratio u) :=
    (germ_implication_e.divisibility_product_and_multiple hG hL hP hT hb hu.1).1
  have hc : bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (b * P.determinant_ratio u ^ e) := by
    have hw' : ∀ l, bounded_dependence_with_constant (G^[3] g) E.y (![b, P.determinant_ratio u] l) := by
      intro l
      fin_cases l
      · exact property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 g) hb
      · exact left_kernel_of_one_minus_eps
    have h_nat_degree_bound_2 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, P.determinant_ratio u] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.determinant_ratio u ^ e) =
        aeval ![b, P.determinant_ratio u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hL.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw' ⟨X 0 * X 1 ^ e, 1, monomial_is_integral_resultant_integrality_valuation _ h_nat_degree_bound_2 ?_,
      monomial_is_integral_resultant_integrality_valuation 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hG.iterate_g_sum_bound 3 g
    omega
  obtain ⟨O, h_o_exists_2, hO⟩ := h_intro_87 E g₂ F z w (show Fintype.card (Fin P.n) ≤ g₂ by simpa using hn.trans (bound_monotone_exponent 0 (by norm_num)))
    (fun f hf => hz f (property_monotone_degree_transcendence_basis_existence_3_3 h_mono_bound_2 hf)) (bound_monotone_down _ h_mono_bound_2 hw)
  have hunit : ∀ x, bounded_dependence_with_constant g₂ E.y x → w (z.val x) = 1 → O.valuation x = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)
  have coeff_zero_nonzero : ∀ x, bounded_dependence_with_constant g₂ E.y x → O.valuation x = 1 → w (z.val x) = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  have h_nonvanish_2 : rationals_and_elements_in_valuation_subring O t := ⟨h_o_exists_2, fun j => (hO (t j) (log_height_upper_bound_height_bounds_and_monotonicity 0 (by norm_num) _ (ht j))).1.mpr (h_const_apply j)⟩
  rcases h_subset_closure g P T e s t b O u hreg h_nonvanish_2 hu fun l => hunit _ (log_height_upper_bound_height_bounds_and_monotonicity 0 (by norm_num) _ (hu.1 l)) (hu1 l) with
    h_det_norm_lower_bound | ⟨u', hu', h_lt_bound, hlt⟩
  ·
    refine ⟨u, condition_monotone_in_degree_degree_monotonicity_conditions (h_inj_result.le (i := 0) le_rfl (by norm_num)) hu, hu1, Or.inl ?_⟩
    have h1 : 1 ≤ w (z.val (b * P.determinant_ratio u ^ e)) :=
      not_lt.mp fun h => not_lt.mpr h_det_norm_lower_bound ((hO _ (log_height_upper_bound_height_bounds_and_monotonicity 4 (by norm_num) _ hc)).2.mpr h)
    have bound_le_t := hA 0 (by norm_num) b hb
    have comap_eq_p := hA 3 (by norm_num) _ left_kernel_of_one_minus_eps
    rwa [valuation_val_mul z bound_le_t (z.A.pow_mem comap_eq_p e), valuation_preserves_power z comap_eq_p, map_mul, map_pow] at h1
  ·
    have hJ' : bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio u') :=
      (germ_implication_e.divisibility_product_and_multiple hG hL (pair_bound_monotone (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g) hP) hT
        (property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g) hb) hu'.1).1
    have h_j_ne_zero : P.determinant_ratio u' ≠ 0 := hu'.2
    set q := P.determinant_ratio u / P.determinant_ratio u' with hq
    have h_bounded_dependence_7 : bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) q := by
      have hinv : bounded_dependence_with_constant (G^[5] g) E.y (P.determinant_ratio u')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (hL.1 E (G^[4] g) _ _ hJ' hJ').2.2.2.1
      have h_pow_ineq_2 : bounded_dependence_with_constant (G^[5] g) E.y (P.determinant_ratio u) := property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) left_kernel_of_one_minus_eps
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (hL.1 E (G^[5] g) _ _ h_pow_ineq_2 hinv).2.1
    have h_val_pos : O.valuation q < 1 := by
      by_contra h
      push_neg at h
      have h2 : O.valuation (P.determinant_ratio u') ≤ O.valuation q * O.valuation (P.determinant_ratio u') :=
        le_mul_of_one_le_left' h
      rw [← map_mul, hq, div_mul_cancel₀ _ h_j_ne_zero] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hO q (log_height_upper_bound_height_bounds_and_monotonicity 6 le_rfl _ h_bounded_dependence_7)).2).mp h_val_pos
    have complex_sign_to_zmod2 : z.val (P.determinant_ratio u) = z.val q * z.val (P.determinant_ratio u') := by
      rw [← valuation_val_mul z (hA 6 le_rfl _ h_bounded_dependence_7) (hA 4 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ h_j_ne_zero]
    refine ⟨u', condition_monotone_in_degree_degree_monotonicity_conditions (h_inj_result.le (i := 1) le_rfl (by norm_num)) hu',
      fun l => coeff_zero_nonzero _ (log_height_upper_bound_height_bounds_and_monotonicity 1 (by norm_num) _ (hu'.1 l)) (h_lt_bound l), Or.inr ?_⟩
    have hN := finite_place_norm_bound_valuation_monomial_integrality w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show theory_with_continuous_lub.local_height_weight (Sum.inr w : theory_with_continuous_lub F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Nat.cast_one, one_mul, Real.exp_log hpos, complex_sign_to_zmod2, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end bounded_height_framework.height_bound_valuation_framework
