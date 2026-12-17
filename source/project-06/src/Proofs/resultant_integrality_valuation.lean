module
public import Proofs.valuation_height_framework
import Proofs.fast_growing_iterate_bounds
import Proofs.degree_bound_growth_iterate
import Proofs.wronskian_divisibility_bound
import Proofs.wronskian_divisibility

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (property_monotone_degree_transcendence_basis_existence_3_3)

namespace prop_chain_with_one_hypothesis

theorem pair_product_inverse (P : Pair) (u : Fin P.n → P.K) : P.determinant_ratio u = wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u / ∏ i, u i := by
  unfold Pair.determinant_ratio wronskian_determinant_valuation_wronskian_derivation_main
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem resultant_valuation_eq_determinant_valuation (P : Pair) (O : ValuationSubring P.K) {u : Fin P.n → P.K}
    (hu : ∀ l, O.valuation (u l) = 1) : O.valuation (P.determinant_ratio u) = O.valuation (wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u) := by
  rw [pair_product_inverse, map_div₀, map_prod]
  simp [hu]

theorem wronskian_in_valuation_ring {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K) (D : Fin n → Derivation ℚ K K)
    {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O) (hu : ∀ l, u l ∈ O) : wronskian_determinant_valuation_wronskian_derivation_main D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : wronskian_determinant_valuation_wronskian_derivation_main D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem monotone_property_in_degree_valuation_subring_preservation {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : has_rational_expansion g z) :
    has_rational_expansion g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => property_monotone_degree_transcendence_basis_existence_3_3 h (hw l), hgen⟩

theorem pair_composition_gives_integrality {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : pair_good_condition g P T) :
    has_rational_expansion (g + 1) (P.x ∘ T) :=
  ⟨h.2.1, (germ_implication_e.pair_size_bounded_by_degree h).trans (Nat.le_succ g), P.M + 1, by have := h.1; omega, P.x,
    fun b => property_monotone_degree_transcendence_basis_existence_3_3 (Nat.le_succ g) (h.2.2.1 b), P.adjoin_eq_top⟩

theorem monomial_is_integral_resultant_integrality_valuation {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : main_estimates_and_descent g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end prop_chain_with_one_hypothesis

open prop_chain_with_one_hypothesis in
theorem namespace_alias : prop_chain_with_one_hypothesis := by
  intro h_finite_dim G G' hG hS hRb hSt g P T e s t b O u hR h_nonvanish_2 hu hunit
  obtain ⟨theta_in_nonunits, h_dual_derivations, -, he, ht, hb, corollary_Q, hreg⟩ := hR
  obtain ⟨h_witness_52, j_squared_eq_neg_one⟩ := hu
  have cone_satisfaction := hG.1
  have bound_monotone_exponent : ∀ i, g ≤ G^[i] g := fun i => cone_satisfaction.iterate_growth_lower_bound_field_lifting_and_implicit_function i g
  have hg1 : ∀ i, 1 ≤ i → g + 1 ≤ G^[i] g := fun i hi => by have := cone_satisfaction.iterate_g_sum_bound i g; omega
  have hn : P.n ≤ g := germ_implication_e.pair_size_bounded_by_degree theta_in_nonunits
  let E := lift_preserves_property_5.pair_to_indep_data P T theta_in_nonunits.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have h_wronskian_ne_zero : wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u ≠ 0 := fun h => j_squared_eq_neg_one (by rw [pair_product_inverse, h, zero_div])
  obtain ⟨hind, D, h_norm_bound_4, hchain⟩ := (h_finite_dim P.K P.n P.shift_deriv u).2 h_wronskian_ne_zero
  have h_update_col := (h_finite_dim P.K P.n D u).1 h_norm_bound_4
  obtain ⟨h_pred_trace_2, pred_trace⟩ := hRb (g + 1) P.K P.n (P.x ∘ T) u (pair_composition_gives_integrality theta_in_nonunits) hind
    fun l => property_monotone_degree_transcendence_basis_existence_3_3 (Nat.le_succ g) (h_witness_52 l)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (hS.1 E g b b hb hb).2.2.2.2.2 m hm
  have weighted_monomial_function : ∀ l, E.good_tuple_structure_truncated_gauge_approximation (G g) fun i => P.shift_deriv l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn.trans (cone_satisfaction.lower_tail_sup g).le, by rw [hcard]; exact hn.trans (cone_satisfaction.lower_tail_sup g).le,
      fun i => ?_⟩
    change bounded_dependence_with_constant (G g) (P.x ∘ T) (P.shift_deriv l (P.x (T i)))
    rw [h_dual_derivations i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have left_kernel_of_one_minus_eps : bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u) :=
    (hS.2.1 E (G (G g)) (Fin P.n)).2 (Matrix.of fun i j => P.shift_deriv j (u i))
      (by rw [Fintype.card_fin]; exact hn.trans (bound_monotone_exponent 2))
      fun i l => hS.2.2.2.2.2.2.2.1 E (G g) (P.shift_deriv l) (u i) (weighted_monomial_function l) (property_monotone_degree_transcendence_basis_existence_3_3 (cone_satisfaction.lower_tail_sup g).le (h_witness_52 i))
  have hc : bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (b * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u ^ e) := by
    have hw : ∀ l, bounded_dependence_with_constant (G^[3] g) E.y (![b, wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u] l) := by
      intro l
      fin_cases l
      · exact property_monotone_degree_transcendence_basis_existence_3_3 (bound_monotone_exponent 3) hb
      · exact left_kernel_of_one_minus_eps
    have h_nat_degree_bound_2 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u] (1 : MvPolynomial (Fin 2) ℤ) * (b * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u ^ e) =
        aeval ![b, wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hS.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw ⟨X 0 * X 1 ^ e, 1, monomial_is_integral_resultant_integrality_valuation _ h_nat_degree_bound_2 ?_,
      monomial_is_integral_resultant_integrality_valuation 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := cone_satisfaction.iterate_g_sum_bound 3 g
    omega
  have g_succ_le_iterate : G (g + 1) ≤ G^[5] g :=
    (cone_satisfaction.1 (hg1 4 (by norm_num))).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have hcu : bounded_dependence_with_constant (G^[5] g) u (b * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (pred_trace (G^[4] g) (hg1 4 (by norm_num)) _).1 hc
  have htu : ∀ j, bounded_dependence_with_constant (G^[5] g) u (t j) := fun j =>
    property_monotone_degree_transcendence_basis_existence_3_3 g_succ_le_iterate ((pred_trace (g + 1) le_rfl (t j)).1 (property_monotone_degree_transcendence_basis_existence_3_3 (Nat.le_succ g) (ht j)))
  by_cases p_j_eq_two_false : ∃ x ∈ O, bounded_dependence_with_constant (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_x_ne_zero, hxs, j, hxj⟩ := p_j_eq_two_false
    right
    have hxb : bounded_dependence_with_constant (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (pred_trace _ ((hg1 6 (by norm_num)).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, h_approx_growth, unique_derivation_implies_homogeneous_irreducibility⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ bounded_dependence_with_constant (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, property_monotone_degree_transcendence_basis_existence_3_3 (cone_satisfaction.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) hxb⟩
      · have h_lt_one : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_x_ne_zero) hx1
        have hA := hS.1 E (G^[7] g) x x hxb hxb
        have h1 : bounded_dependence_with_constant (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have h_coeff_eq_8 := hA.2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at h_coeff_eq_8
          exact h_coeff_eq_8
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_lt_one, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (hS.1 E (G^[8] g) 1 x h1 (property_monotone_degree_transcendence_basis_existence_3_3 (cone_satisfaction.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) hxb)).1
    have coeff_zero_nonzero : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have h_wronskian_update : wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv (Function.update u j y) = D j x * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u := by
      rw [hchain (Function.update u j y), h_update_col j y, h_approx_growth]
    have rep_zero_witness : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.determinant_ratio u) < O.valuation (P.determinant_ratio (Function.update u j y)) := by
      rw [resultant_valuation_eq_determinant_valuation P O hunit, resultant_valuation_eq_determinant_valuation P O coeff_zero_nonzero, h_wronskian_update, map_mul]
      have hpos : 0 < O.valuation (wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_wronskian_ne_zero
      simpa using mul_lt_mul_of_pos_right rep_zero_witness hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, coeff_zero_nonzero, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using property_monotone_degree_transcendence_basis_existence_3_3 (hG.le le_rfl (by norm_num : 9 ≤ 99)) unique_derivation_implies_homogeneous_irreducibility
      · simpa [hl] using property_monotone_degree_transcendence_basis_existence_3_3 (hG.le (bound_monotone_exponent 0) (by norm_num)) (h_witness_52 l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at p_j_eq_two_false
    by_cases boolean_component_weight : 1 ≤ O.valuation (b * P.determinant_ratio u ^ e)
    · exact Or.inl boolean_component_weight
    exfalso
    push_neg at boolean_component_weight
    have hvc : O.valuation (b * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← resultant_valuation_eq_determinant_valuation P O hunit, ← map_pow, ← map_mul]
    have hOu : rationals_and_elements_in_valuation_subring O u := ⟨h_nonvanish_2.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', log_height_division_bound, h_kahler_in_span, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u ^ e)
      (monotone_property_in_degree_valuation_subring_preservation g_succ_le_iterate h_pred_trace_2) h_norm_bound_4 hOu (mul_ne_zero corollary_Q (pow_ne_zero _ h_wronskian_ne_zero)) hcu hvc p_j_eq_two_false
    have h_val_subring : rationals_and_elements_in_valuation_subring O' t := ⟨fun q => by simpa using log_height_division_bound.1 q, fun j => (hdom _ (htu j)).1 (h_nonvanish_2.2 j)⟩
    obtain ⟨u', h_lt_bound, hu'v⟩ := hreg O' log_height_division_bound h_val_subring
    have hc' := (hdom _ hcu).2 hvc
    have scaled_result : O'.valuation (wronskian_determinant_valuation_wronskian_derivation_main D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (wronskian_in_valuation_ring O' D h_kahler_in_span fun l => (O'.valuation_le_one_iff _).1 (h_lt_bound l).le)
    have heq : O'.valuation (b * P.determinant_ratio u' ^ e) =
        O'.valuation (b * wronskian_determinant_valuation_wronskian_derivation_main P.shift_deriv u ^ e) * O'.valuation (wronskian_determinant_valuation_wronskian_derivation_main D u') ^ e := by
      rw [map_mul, map_pow, resultant_valuation_eq_determinant_valuation P O' h_lt_bound, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.determinant_ratio u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' scaled_result e)) hc'
    exact absurd hu'v (not_le.2 hlt)


end bounded_height_framework.height_bound_valuation_framework
