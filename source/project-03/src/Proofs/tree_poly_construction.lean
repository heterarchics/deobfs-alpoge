module
public import Proofs.cone_polynomial_divisibility
public import Proofs.valuation_polynomial_bounds

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, transcendental_extension_class_valuation_derivation_degree (k o) (K o)] {σ : hyperbolic_graph_data}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.poly_degree_bound_structure → B[X][Y]}

namespace tower_data_linear_recurrence_and_polynomial_bounds

structure tree_data_validity (β : tower_data_linear_recurrence_and_polynomial_bounds σ) : Prop where
  main_hypothesis_basic_bounds : β.r * β.d ≤ β.m
  le_top : ∀ i e, 4 * β.d + 2 ≤ σ.wt (β.top i e)
  h_weight_lower_bound : ∀ i e, 4 * β.d + 4 ≤ σ.wt (β.poly_degree_bound_2 i e)

def separated_polynomial_condition {r : ℕ} (ev : ∀ o, B →+* k o) (ξ : ∀ o, K o) (π : B[X]) (a : Fin r → B) : Prop :=
  ∀ o, (Function.Injective fun i => ev o (a i)) ∧ ∀ P : place_type_measure_minkowski_constructions (k o) (K o), P.1 (ξ o) ≤ 1 →
    (∀ i, P.ev (aeval (ξ o) (π.map (ev o))) ≠ ev o (a i)) →
      P.valuation_log_val (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (P.ev (aeval (ξ o) (π.map (ev o))))) = 1

section Helpers

omit [∀ o, CharZero (k o)]

variable (h : σ.cone_specialization_condition ev ξ υ G N) (o : Ω)
include h

omit [∀ o, IsAlgClosed (k o)] [∀ o, transcendental_extension_class_valuation_derivation_degree (k o) (K o)] in
private theorem derivative_nonvanishing :
    aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ≠ 0 :=
  (h o).core_evaluation_step.consequences_map_ring_hom_group.2.2

omit [∀ o, IsAlgClosed (k o)] [∀ o, transcendental_extension_class_valuation_derivation_degree (k o) (K o)] in
private theorem divisibility_implies_vanishing_tree_polynomial_construction {p : B[X][Y]} (hp : G σ.base_point_of_sigma ∣ p) :
    aevalAeval (ξ o) (υ o) (p.map (mapRingHom (ev o))) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.map_mul, map_mul, (h o).core_evaluation_step.consequences_map_ring_hom_group.1.aeval_eq_zero, zero_mul]

omit [∀ o, IsAlgClosed (k o)] [∀ o, transcendental_extension_class_valuation_derivation_degree (k o) (K o)] in
private theorem evaluation_factorization_formula_tree_polynomial_construction (w : ℕ) (u : B[X][Y]) :
    aevalAeval (ξ o) (υ o) (u.map (mapRingHom (ev o))) = σ.cone_evaluation_at_point ev ξ υ G o w u *
      (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ w := by
  rw [hyperbolic_graph_data.cone_evaluation_at_point, hyperbolic_graph_data.specialized_aeval_ratio, aeval_ratio_derivative_power, ← pow_mul',
    div_mul_cancel₀ _ (pow_ne_zero _ (derivative_nonvanishing h o))]

private theorem base_case_separation {β : tower_data_linear_recurrence_and_polynomial_bounds σ} {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d)
    {a : Fin β.r → B} (ha : separated_polynomial_condition ev ξ π a) :
    branch_point_valuation_structure (ξ o) (σ.cone_evaluation_at_point ev ξ υ G o 4 (N (σ.s σ.base_point_of_sigma 0))) (π.map (ev o)) β.d
      (fun i => ev o (a i)) := by
  have hA := h o
  have hc : (π.map (ev o)).coeff β.d = 1 := by rw [coeff_map, hπ, map_one]
  have heq : (π.map (ev o)).natDegree = β.d :=
    le_antisymm (natDegree_map_le.trans hd) (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have every_mv_polynomial_is_bounded := (hA.adjoin_subalgebra σ.base_point_of_sigma).divisor_identity
  have hx : ratio_first_second (σ.triple_section_aeval_ratio (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) σ.base_point_of_sigma) = ξ o := hA.eval_at_gamma_eq
  rw [hx] at every_mv_polynomial_is_bounded
  exact { degree_at_least_two := hA.different_exponent_formula ▸ σ.two_le
          coordinate_field_transcendental_separable := hA.core_evaluation_step.consequences_map_ring_hom_group.2.1
          ne_zero := (hA.adjoin_subalgebra σ.base_point_of_sigma).ne_zero_of_equiv.1
          divisor_identity := every_mv_polynomial_is_bounded
          valuation_extension_implies_opaque_prop := hA.valuation_extension_implies_opaque_prop
          monic := by rw [Monic, leadingCoeff, heq, hc]
          natDegree_eq := heq
          pos := β.d_pos
          injective := (ha o).1
          branch := (ha o).2 }

end Helpers

theorem tree_construction_main (β : tower_data_linear_recurrence_and_polynomial_bounds σ) (hβ : β.tree_data_validity) (h : σ.cone_specialization_condition ev ξ υ G N) (hB : has_effective_solution_property ev)
    {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : separated_polynomial_condition ev ξ π a) :
    ∃ (η : B[X][Y]) (T D E : Fin β.r → Fin (σ.degree_param_map_ring_hom_group * β.d) → B[X][Y]) (A : Fin β.r → B[X][Y]),
      σ.cone_weight_membership ev ξ υ G (σ.wt β.eta) η ∧
      (∀ i e, σ.cone_weight_membership ev ξ υ G (σ.wt (β.top i e)) (T i e)) ∧
      (∀ i e, σ.cone_weight_membership ev ξ υ G (σ.wt (β.bot i e)) (D i e)) ∧
      (∀ i e, σ.cone_weight_membership ev ξ υ G (σ.wt (β.poly_degree_bound_2 i e)) (E i e)) ∧
      (∀ i, σ.cone_weight_membership ev ξ υ G (σ.wt (β.poly_degree_bound_3 i)) (A i)) ∧
      G σ.base_point_of_sigma ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.base_point_of_sigma 0) ^ β.m -
        η * (C (derivative π) * derivative (G σ.base_point_of_sigma) ^ σ.degree_param_map_ring_hom_group) ∧
      (∀ i e, G σ.base_point_of_sigma ∣ C (π - C (a i)) * D i e - T i e * η ^ (e.val + 1)) ∧
      ∀ i, G σ.base_point_of_sigma ∣ N (σ.s σ.base_point_of_sigma 0) ^ β.M -
        (C (π - C (a i)) * A i + ∑ e, E i e * (T i e * D i e)) := by
  classical
  have hy := fun o => derivative_nonvanishing h o
  have hz : ∀ o, aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group ≠ 0 :=
    fun o => pow_ne_zero _ (hy o)
  have hS := fun o => base_case_separation h o (β := β) hπ hd ha
  have cone_witt_cond := fun o w u => evaluation_factorization_formula_tree_polynomial_construction h o w u
  have house_pow_le_pow_house : ∀ o (w : ℕ), aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^
      (w * σ.degree_param_map_ring_hom_group) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^
        σ.degree_param_map_ring_hom_group) ^ w := fun o w => pow_mul' _ _ _
  have degree_upper_bound : ∀ o i, aevalAeval (ξ o) (υ o) ((C (π - C (a i))).map (mapRingHom (ev o))) =
      aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)) := by
    intro o i
    simp [Polynomial.map_C]
  have h_finrank_bound_3 : ∀ o, aevalAeval (ξ o) (υ o) ((C (derivative π)).map (mapRingHom (ev o))) =
      aeval (ξ o) (derivative (π.map (ev o))) := by
    intro o
    simp [Polynomial.map_C, Polynomial.derivative_map]
  have h_log_height_bound_17 : ∀ o, aevalAeval (ξ o) (υ o) ((derivative (G σ.base_point_of_sigma) ^ σ.degree_param_map_ring_hom_group).map (mapRingHom (ev o))) =
      aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group := by
    intro o
    rw [Polynomial.map_pow, map_pow, Polynomial.derivative_map]
  have hP : ∀ o, aevalAeval (ξ o) (υ o) ((∏ i, C (π - C (a i))).map (mapRingHom (ev o))) =
      ∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) := by
    intro o
    rw [Polynomial.map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => degree_upper_bound o i
  obtain ⟨realization, h_divided_power_module, h_cond_4⟩ := h.divided_power_module_end_realization hB (J := Unit) (w := fun _ => σ.wt β.eta) (fun _ => σ.conditional_weight_pos _)
    ((∏ i, C (π - C (a i))) * N (σ.s σ.base_point_of_sigma 0) ^ β.m)
    (fun _ => C (derivative π) * derivative (G σ.base_point_of_sigma) ^ σ.degree_param_map_ring_hom_group) (fun o => by
      have moller_character_formula := (hS o).nonvanishing_derivative_under_seminormative_condition
      have he := div_mul_cancel₀ ((∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.cone_evaluation_at_point ev ξ υ G o 4 (N (σ.s σ.base_point_of_sigma 0)) ^ β.m) moller_character_formula
      refine ⟨fun _ => (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.cone_evaluation_at_point ev ξ υ G o 4 (N (σ.s σ.base_point_of_sigma 0)) ^ β.m / aeval (ξ o) (derivative (π.map (ev o))),
        fun _ => ((hS o).eta_valuation_bound_under_branch_structure hβ.main_hypothesis_basic_bounds β.wt_eta_eq he).2.1, ?_⟩
      have e1 := β.wt_eta_eq
      have h_z_support : (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^
          (4 * β.m) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^
            σ.degree_param_map_ring_hom_group) ^ σ.wt β.eta * aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^
            σ.degree_param_map_ring_hom_group := by rw [← e1, pow_succ]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, cone_witt_cond o 4, Polynomial.map_mul, map_mul, h_finrank_bound_3,
        h_log_height_bound_17, house_pow_le_pow_house, mul_pow, ← pow_mul, h_z_support]
      linear_combination (-((aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group))) * he)
  have h_cone_eval_product : ∀ o, σ.cone_evaluation_at_point ev ξ υ G o (σ.wt β.eta) (realization ()) * aeval (ξ o) (derivative (π.map (ev o))) = (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) * σ.cone_evaluation_at_point ev ξ υ G o 4 (N (σ.s σ.base_point_of_sigma 0)) ^ β.m := by
    intro o
    have h0 := divisibility_implies_vanishing_tree_polynomial_construction h o h_cond_4
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
    rw [Polynomial.map_sub, map_sub, Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, cone_witt_cond o 4,
      Polynomial.map_mul, map_mul, Polynomial.map_mul, map_mul, h_finrank_bound_3, h_log_height_bound_17, cone_witt_cond o (σ.wt β.eta), mul_pow, ← pow_mul,
      ← β.wt_eta_eq, pow_succ] at h0
    have kernel_nonzero : (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz o)) (hz o)
    refine mul_right_cancel₀ kernel_nonzero ?_
    linear_combination -h0
  have hE := fun o => (hS o).eta_valuation_bound_under_branch_structure hβ.main_hypothesis_basic_bounds β.wt_eta_eq (h_cone_eval_product o)
  have hfac : ∀ i (e : Fin (σ.degree_param_map_ring_hom_group * β.d)), ∃ u : Bool → B[X][Y],
      (∀ j, σ.cone_weight_membership ev ξ υ G (bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (u j)) ∧
      G σ.base_point_of_sigma ∣ ∑ j, (bif j then -realization () ^ (e.val + 1) else C (π - C (a i))) * u j ∧
      ∀ o, ∀ Q ∈ {Q : place_type_measure_minkowski_constructions (k o) (K o) | Q.valuation_log_val (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1},
        valuation_exponential_condition ((σ.wt (β.top i e) : ℤ) • finsupp_valuation (k o) (ξ o)) (σ.cone_evaluation_at_point ev ξ υ G o (σ.wt (β.top i e)) (u true))
          Q := by
    intro i e
    refine h.approximation_with_vanishing_conditions hB (J := Bool)
      (w := fun j => bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (fun j => by cases j <;> exact σ.conditional_weight_pos _)
      (fun j => bif j then -realization () ^ (e.val + 1) else C (π - C (a i))) true (σ.degree_param_map_ring_hom_group * β.d)
      (fun o => {Q : place_type_measure_minkowski_constructions (k o) (K o) | Q.valuation_log_val (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1}) (fun o => ?_) (fun o Q hQ => ?_)
    · obtain ⟨kernel_nonzero, -, -, hfin, hcard⟩ := (hS o).lead_from_matrix (ev o (a i))
      rw [(h o).different_exponent_formula] at hcard
      let f : {Q : place_type_measure_minkowski_constructions (k o) (K o) | Q.valuation_log_val (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1} →
          {P : place_type_measure_minkowski_constructions (k o) (K o) // P.1 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) < 1} :=
        fun Q => ⟨Q.1, (place_type_measure_minkowski_constructions.valuation_of_over_prime_positive _ kernel_nonzero).1 (by rw [Q.2]; positivity)⟩
      have hf : Function.Injective f := fun Q Q' h_transpose_mul_inv => Subtype.ext (by have := congrArg Subtype.val h_transpose_mul_inv; exact this)
      exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hcard⟩
    · have hQ' : Q.valuation_log_val (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = ((e.val + 1 : ℕ) : ℤ) := by push_cast; exact hQ
      obtain ⟨T, hT, D, hD, rank_bound_inequality, alg_dep_implication⟩ := (hS o).evaluation_of_sl2_at_point (hE o).1 (hE o).2.1 i
        (fun P hP => (hE o).2.2 P i hP) (hβ.le_top i e) hQ' (Nat.succ_pos _)
      refine ⟨fun j => bif j then T else D, fun j => ?_, ?_, alg_dep_implication⟩
      · cases j
        · simp only [Bool.cond_false]
          rw [β.weight_zero_below_threshold]
          exact hD
        · exact hT
      · rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        rw [Polynomial.map_neg, map_neg, Polynomial.map_pow, map_pow, cone_witt_cond o (σ.wt β.eta), degree_upper_bound, house_pow_le_pow_house, house_pow_le_pow_house,
          β.weight_zero_below_threshold]
        linear_combination ((aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group)        ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ σ.wt β.eta) ^ (e.val + 1)) * rank_bound_inequality
  choose block_determinant_construction huF h_g_bound_2 h_fac_component using hfac
  have h_cone_eval_product_2 : ∀ o i e, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) * σ.cone_evaluation_at_point ev ξ υ G o (σ.wt (β.bot i e)) (block_determinant_construction i e false) = σ.cone_evaluation_at_point ev ξ υ G o (σ.wt (β.top i e)) (block_determinant_construction i e true) * σ.cone_evaluation_at_point ev ξ υ G o (σ.wt β.eta) (realization ()) ^ (e.val + 1) := by
    intro o i e
    have h0 := divisibility_implies_vanishing_tree_polynomial_construction h o (h_g_bound_2 i e)
    rw [Fintype.sum_bool] at h0
    simp only [Bool.cond_true, Bool.cond_false, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_pow, map_add, map_mul, map_neg, map_pow] at h0
    rw [cone_witt_cond o (σ.wt β.eta) (realization ()), cone_witt_cond o (σ.wt (β.top i e)) (block_determinant_construction i e true),
      cone_witt_cond o (σ.wt (β.bot i e)) (block_determinant_construction i e false), degree_upper_bound] at h0
    have hb' : (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ σ.wt (β.bot i e) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ σ.wt β.eta) ^ (e.val + 1) := by
      rw [β.weight_zero_below_threshold]
      ring
    rw [hb'] at h0
    have hK : (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ σ.wt β.eta) ^ (e.val + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hz o)) (pow_ne_zero _ (pow_ne_zero _ (hz o)))
    refine mul_right_cancel₀ hK ?_
    linear_combination h0
  have h_bezout : ∀ i, ∃ u : Option (Fin (σ.degree_param_map_ring_hom_group * β.d)) → B[X][Y],
      (∀ j, σ.cone_weight_membership ev ξ υ G (Option.elim j (σ.wt (β.poly_degree_bound_3 i)) fun e => σ.wt (β.poly_degree_bound_2 i e)) (u j)) ∧
      G σ.base_point_of_sigma ∣ N (σ.s σ.base_point_of_sigma 0) ^ β.M -
        ∑ j, (Option.elim j (C (π - C (a i))) fun e => block_determinant_construction i e true * block_determinant_construction i e false) * u j := by
    intro i
    refine h.divided_power_module_end_realization hB (w := fun j => Option.elim j (σ.wt (β.poly_degree_bound_3 i)) fun e => σ.wt (β.poly_degree_bound_2 i e))
      (fun j => by cases j <;> exact σ.conditional_weight_pos _) _ _ (fun o => ?_)
    obtain ⟨α, hα, b, hb, hbz⟩ := (hS o).bezout_identity_for_irreducible_monic (hE o).1 i (fun P hP => (hE o).2.2 P i hP)
      (c := σ.degree_param_map_ring_hom_group * β.d) (M := β.M) (by rw [(h o).different_exponent_formula]; rfl)
      (v := fun e => σ.wt (β.top i e)) (b := fun e => σ.wt (β.poly_degree_bound_2 i e))
      (T := fun e => σ.cone_evaluation_at_point ev ξ υ G o (σ.wt (β.top i e)) (block_determinant_construction i e true)) (D := fun e => σ.cone_evaluation_at_point ev ξ υ G o (σ.wt (β.bot i e)) (block_determinant_construction i e false))
      (fun e => (huF i e true).2 o) (fun e => by rw [← β.weight_zero_below_threshold]; exact (huF i e false).2 o)
      (fun e => h_cone_eval_product_2 o i e) (fun e Q hQ => h_fac_component i e o Q hQ) (fun e => hβ.h_weight_lower_bound i e)
      (fun e => by rw [← β.weight_zero_below_threshold]; exact β.weight_sum_eq i e)
    refine ⟨fun j => Option.elim j α b, fun j => ?_, ?_⟩
    · cases j
      · simp only [Option.elim]
        rw [β.weight_eq_four_m]
        exact hα
      · exact hb _
    · have hsum : ∀ e : Fin (σ.degree_param_map_ring_hom_group * β.d),
          aevalAeval (ξ o) (υ o) ((block_determinant_construction i e true * block_determinant_construction i e false).map (mapRingHom (ev o))) *
            (b e * aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^
              (σ.wt (β.poly_degree_bound_2 i e) * σ.degree_param_map_ring_hom_group)) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ (4 * β.M) * (b e * (σ.cone_evaluation_at_point ev ξ υ G o (σ.wt (β.top i e)) (block_determinant_construction i e true) * σ.cone_evaluation_at_point ev ξ υ G o (σ.wt (β.bot i e)) (block_determinant_construction i e false))) := by
        intro e
        rw [Polynomial.map_mul, map_mul, cone_witt_cond o (σ.wt (β.top i e)), cone_witt_cond o (σ.wt (β.bot i e)), house_pow_le_pow_house,
          ← β.weight_sum_eq i e]
        ring
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [Finset.sum_congr rfl fun e _ => hsum e, ← Finset.mul_sum, Polynomial.map_pow, map_pow,
        cone_witt_cond o 4, degree_upper_bound, house_pow_le_pow_house, β.weight_eq_four_m]
      linear_combination (aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ σ.degree_param_map_ring_hom_group) ^ (4 * β.M) * hbz
  choose h_prob_indep_4 huB d_le_b using h_bezout
  refine ⟨realization (), fun i e => block_determinant_construction i e true, fun i e => block_determinant_construction i e false, fun i e => h_prob_indep_4 i (some e), fun i => h_prob_indep_4 i none,
    h_divided_power_module (), fun i e => huF i e true, fun i e => huF i e false, fun i e => huB i (some e), fun i => huB i none,
    ?_, fun i e => ?_, fun i => ?_⟩
  · convert h_cond_4 using 2
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · convert h_g_bound_2 i e using 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    ring
  · have h1 := d_le_b i
    rw [Fintype.sum_option] at h1
    simp only [Option.elim] at h1
    convert h1 using 3
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end tower_data_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
