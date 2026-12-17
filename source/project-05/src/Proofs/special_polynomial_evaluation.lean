module
public import Proofs.good_points_derivations
public import Proofs.fin_trichotomy_partition
public import Proofs.fraction_ring_kahler

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial fin_embedding_partition_and_solution_construction bounded_height_framework.V.homogeneous_aeval_and_localization

namespace special_polynomials_evaluation
variable {t : ℕ}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

variable (t) in
def variable_as_unit (a : Fin t) : (mv_poly_fraction_ring_homogeneous_aeval_and_localization t)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin t) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization t) (X a))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero a))

theorem variable_as_unit_coeq (a : Fin t) :
    (variable_as_unit t a : mv_poly_fraction_ring_homogeneous_aeval_and_localization t) = algebraMap (MvPolynomial (Fin t) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization t) (X a) := rfl

variable (t) in
def evaluation_vector_special_polynomials_evaluation : Fin (t + t + 1) → mv_poly_fraction_ring_homogeneous_aeval_and_localization t := pad_with_one (variable_as_unit t)

variable (t) in
def special_polynomials : Fin (t + t + 1) → MvPolynomial (Fin t) ℚ :=
  Fin.cons (∏ i, X i) (Fin.append (fun i => X i * ∏ j, X j) fun i => ∏ j ∈ Finset.univ.erase i, X j)

theorem aeval_special_polynomials {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    (fun l => aeval (fun i => (w i : L)) (special_polynomials t l)) = (∏ i, (w i : L)) • pad_with_one w := by
  refine fin_function_equality_by_cases ?_ (fun i => ?_) fun i => ?_
  · simp [special_polynomials, map_prod]
  · rw [Pi.smul_apply, cons_one_append_at_upper, smul_eq_mul]
    simp [special_polynomials, upper_embedding, map_prod, mul_comm]
  · rw [Pi.smul_apply, w_of_eq_inv, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [special_polynomials, lower_embedding, Fin.cons_succ, Fin.append_right, map_prod, aeval_X]
    field_simp

theorem homogeneous_vanishing_transfer_special_polynomials_evaluation {q : MvPolynomial (Fin (t + t + 1)) ℚ} {m : ℕ} (hq : q.IsHomogeneous m)
    (h : aeval (evaluation_vector_special_polynomials_evaluation t) q = 0) {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    aeval (pad_with_one w) q = 0 := by
  have hM : aeval (special_polynomials t) q = 0 := by
    refine (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin t) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization t))).1 ?_
    have h1 := comp_aeval_apply (special_polynomials t) (IsScalarTower.toAlgHom ℚ _ (mv_poly_fraction_ring_homogeneous_aeval_and_localization t)) q
    have h2 : ∀ p, IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin t) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization t) p =
        aeval (fun i => (variable_as_unit t i : mv_poly_fraction_ring_homogeneous_aeval_and_localization t)) p := fun p => by
      conv_lhs => rw [← aeval_X_left_apply p]
      exact comp_aeval_apply X _ p
    simp only [IsScalarTower.coe_toAlgHom'] at h1 h2
    rw [h1]
    simp only [h2]
    rw [aeval_special_polynomials, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, ← evaluation_vector_special_polynomials_evaluation, h, mul_zero]
  have h3 := comp_aeval_apply (special_polynomials t) (aeval fun i => (w i : L)) q
  rw [hM, map_zero, aeval_special_polynomials, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (w i).ne_zero))

private theorem adjoin_contains_range (p : MvPolynomial (Fin t) ℚ) :
    algebraMap (MvPolynomial (Fin t) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization t) p ∈
      IntermediateField.adjoin ℚ (Set.range (evaluation_vector_special_polynomials_evaluation t)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨upper_embedding i, by simp [evaluation_vector_special_polynomials_evaluation, variable_as_unit_coeq]⟩)

variable (t) in
theorem evaluation_vector_satisfies_good_point : (triple_from_pair ℚ t).good_point_condition_good_points_derivations 0 (evaluation_vector_special_polynomials_evaluation t) := by
  refine ⟨(solution_set_characterization (k := ℚ)).2 ⟨rfl, coordinate_of_zero _, aeval_equations_at_unit_vector _⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin t) ℚ) z
    exact div_mem (adjoin_contains_range p) (adjoin_contains_range q)
  · intro L _ _ P q m hq h
    obtain ⟨u, _, hu⟩ := (solution_satisfies P).kernel_eq_image_pi_smul (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
    rw [hu, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, homogeneous_vanishing_transfer_special_polynomials_evaluation hq h, mul_zero]

variable (t) in
def linear_relation_poly_special_polynomials_evaluation (a : Fin t) : MvPolynomial (Fin (t + t + 1)) ℚ := X (upper_embedding a) + X (lower_embedding a) - X 0 - X 0

theorem linear_relation_poly_homogeneous (a : Fin t) : (linear_relation_poly_special_polynomials_evaluation t a).IsHomogeneous 1 :=
  (((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)

theorem vanishing_implies_unit_one {L : Type} [Field L] [Algebra ℚ L] {w : Fin t → Lˣ}
    (h : ∀ a, aeval (pad_with_one w) (linear_relation_poly_special_polynomials_evaluation t a) = 0) (a : Fin t) : (w a : L) = 1 := by
  have key : ((w a : L) - 1) ^ 2 = (w a : L) * aeval (pad_with_one w) (linear_relation_poly_special_polynomials_evaluation t a) := by
    simp only [linear_relation_poly_special_polynomials_evaluation, map_add, map_sub, aeval_X, cons_one_append_at_upper, w_of_eq_inv, coordinate_of_zero]
    rw [mul_sub, mul_sub, mul_add, mul_inv_cancel₀ (w a).ne_zero]
    ring
  rw [h a, mul_zero] at key
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 key)

theorem transcendence_degree_bound_t2 : (triple_from_pair ℚ 2).transcendence_degree_bound_good_points_derivations (mv_poly_fraction_ring_homogeneous_aeval_and_localization 2) (linear_relation_poly_special_polynomials_evaluation 2) := by
  intro L _ _ b x hx hσ
  obtain ⟨rfl, h0, he⟩ := (solution_set_characterization (k := ℚ)).1 hx
  obtain ⟨w, rfl⟩ := solution_from_equations he h0
  have hw := vanishing_implies_unit_one hσ
  have hbot : IntermediateField.adjoin ℚ (Set.range (pad_with_one w)) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : pad_with_one w l = 1 := by
      rcases fin_trichotomy_partition l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hw]
    rw [hl]
    exact one_mem _
  letI : Algebra ℚ (IntermediateField.adjoin ℚ (Set.range (pad_with_one w))) :=
    (IntermediateField.adjoin ℚ (Set.range (pad_with_one w))).algebra'
  have halg : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ (Set.range (pad_with_one w))) := by
    refine ⟨fun y => ?_⟩
    have hy : (y : L) ∈ (⊥ : IntermediateField ℚ L) := hbot ▸ y.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hy
    have fr_implies_property : y = algebraMap ℚ _ q := Subtype.ext (by rw [← hq]; rfl)
    rw [fr_implies_property]
    exact isAlgebraic_algebraMap q
  rw [trdeg_eq_zero_iff.2 halg, zero_add]
  have hind : AlgebraicIndependent ℚ (fun i : Fin 2 => (variable_as_unit 2 i : mv_poly_fraction_ring_homogeneous_aeval_and_localization 2)) :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (mv_poly_fraction_ring_homogeneous_aeval_and_localization 2)) (IsFractionRing.injective _ _)
  simpa using hind.cardinalMk_le_trdeg

variable (t) in
def scaled_partial_derivative_special_polynomials_evaluation (a : Fin t) : Derivation ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization t) (mv_poly_fraction_ring_homogeneous_aeval_and_localization t) :=
  (variable_as_unit t a : mv_poly_fraction_ring_homogeneous_aeval_and_localization t) • derivation_module_result t a

theorem scaled_deriv_on_unit (a : Fin t) : scaled_partial_derivative_special_polynomials_evaluation t a (variable_as_unit t a) = variable_as_unit t a := by
  rw [scaled_partial_derivative_special_polynomials_evaluation, Derivation.smul_apply, variable_as_unit_coeq, derivation_evaluates_on_variable, if_pos rfl, smul_eq_mul, mul_one]

theorem scaled_deriv_on_inverse (a : Fin t) :
    scaled_partial_derivative_special_polynomials_evaluation t a (variable_as_unit t a : mv_poly_fraction_ring_homogeneous_aeval_and_localization t)⁻¹ = -(variable_as_unit t a : mv_poly_fraction_ring_homogeneous_aeval_and_localization t)⁻¹ := by
  have h0 := (variable_as_unit t a).ne_zero
  rw [Derivation.leibniz_inv, scaled_deriv_on_unit, smul_eq_mul]
  field_simp

theorem value_in_algebra_map_range (a a' : Fin t) :
    (triple_from_pair ℚ t).gen_element_of_index_schanuel_main_existence a' 0 (evaluation_vector_special_polynomials_evaluation t) (scaled_partial_derivative_special_polynomials_evaluation t a) ∈ (algebraMap ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization t)).range := by
  rw [evaluation_vector_special_polynomials_evaluation, derivation_on_solution, scaled_partial_derivative_special_polynomials_evaluation, Derivation.smul_apply]
  simp only [variable_as_unit_coeq, derivation_evaluates_on_variable, smul_eq_mul]
  split_ifs with h
  · subst h
    exact ⟨1, by rw [map_one, mul_one, ← variable_as_unit_coeq, inv_mul_cancel₀ (variable_as_unit t a').ne_zero]⟩
  · exact ⟨0, by simp⟩

private theorem iterated_derivation_valuation_bound {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  have log_height_bound : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := log_height_bound c₀ f (kernel_nonzero 0)
  have h1 := log_height_bound c₁ (D f) (kernel_nonzero 1)
  have h2 := log_height_bound c₂ (D (D f)) (kernel_nonzero 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuation_positive_on_aeval (O : ValuationSubring (mv_poly_fraction_ring_homogeneous_aeval_and_localization t)) (hO : ∀ c : ℚ, algebraMap ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization t) c ∈ O)
    (a : Fin t) {b : Fin (t + t + 1)} (hb : b = 0 ∨ b = upper_embedding a ∨ b = lower_embedding a) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (scaled_partial_derivative_special_polynomials_evaluation t a)).foldr (fun D g => D g)
      (aeval (fun l => evaluation_vector_special_polynomials_evaluation t l / evaluation_vector_special_polynomials_evaluation t b) (linear_relation_poly_special_polynomials_evaluation t a))) := by
  set P := (variable_as_unit t a : mv_poly_fraction_ring_homogeneous_aeval_and_localization t)
  have hP0 : P ≠ 0 := (variable_as_unit t a).ne_zero
  have hP : scaled_partial_derivative_special_polynomials_evaluation t a P = P := scaled_deriv_on_unit a
  have hQ : scaled_partial_derivative_special_polynomials_evaluation t a P⁻¹ = -P⁻¹ := scaled_deriv_on_inverse a
  have hf : aeval (fun l => evaluation_vector_special_polynomials_evaluation t l / evaluation_vector_special_polynomials_evaluation t b) (linear_relation_poly_special_polynomials_evaluation t a) =
      P / evaluation_vector_special_polynomials_evaluation t b + P⁻¹ / evaluation_vector_special_polynomials_evaluation t b - 1 / evaluation_vector_special_polynomials_evaluation t b - 1 / evaluation_vector_special_polynomials_evaluation t b := by
    simp only [linear_relation_poly_special_polynomials_evaluation, map_add, map_sub, aeval_X, evaluation_vector_special_polynomials_evaluation, cons_one_append_at_upper, w_of_eq_inv, coordinate_of_zero]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => evaluation_vector_special_polynomials_evaluation t l / evaluation_vector_special_polynomials_evaluation t 0) (linear_relation_poly_special_polynomials_evaluation t a) = P + P⁻¹ - 1 - 1 := by
      rw [hf, evaluation_vector_special_polynomials_evaluation, coordinate_of_zero, div_one, div_one, div_one]
    rw [hf']
    refine iterated_derivation_valuation_bound O hO _ _ (-1 / 2) 0 (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, Derivation.map_one_eq_zero, map_div₀, map_one, map_zero,
      map_ofNat]
    ring
  · have hf' : aeval (fun l => evaluation_vector_special_polynomials_evaluation t l / evaluation_vector_special_polynomials_evaluation t (upper_embedding a)) (linear_relation_poly_special_polynomials_evaluation t a) =
        1 + P⁻¹ * P⁻¹ - P⁻¹ - P⁻¹ := by
      rw [hf, evaluation_vector_special_polynomials_evaluation, cons_one_append_at_upper, div_self hP0]
      simp only [div_eq_mul_inv, one_mul]
      rfl
    rw [hf']
    refine iterated_derivation_valuation_bound O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => evaluation_vector_special_polynomials_evaluation t l / evaluation_vector_special_polynomials_evaluation t (lower_embedding a)) (linear_relation_poly_special_polynomials_evaluation t a) =
        P * P + 1 - P - P := by
      rw [hf, evaluation_vector_special_polynomials_evaluation, w_of_eq_inv, div_self (inv_ne_zero hP0)]
      simp only [div_inv_eq_mul, one_mul]
      rfl
    rw [hf']
    refine iterated_derivation_valuation_bound O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem holds_for_zero_special_polynomials_evaluation [NeZero t] : (triple_from_pair ℚ t).derivation_valuation_condition_good_points_derivations 0 (evaluation_vector_special_polynomials_evaluation t) (linear_relation_poly_special_polynomials_evaluation t) := by
  intro O b hO _ _
  obtain ⟨a, hb⟩ : ∃ a, b = 0 ∨ b = upper_embedding a ∨ b = lower_embedding a := by
    rcases fin_trichotomy_partition b with h | ⟨a, h⟩ | ⟨a, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨a, Or.inr (Or.inl h)⟩, ⟨a, Or.inr (Or.inr h)⟩]
  obtain ⟨n, hn⟩ := valuation_positive_on_aeval O hO a hb
  exact ⟨a, List.replicate n (scaled_partial_derivative_special_polynomials_evaluation t a), fun D hD a' => (List.eq_of_mem_replicate hD) ▸ value_in_algebra_map_range a a', hn⟩

end special_polynomials_evaluation

open special_polynomials_evaluation in
theorem main_existence_for_t_equals_two : ∃ ξ : Fin (2 + 2 + 1) → mv_poly_fraction_ring_homogeneous_aeval_and_localization 2, (triple_from_pair ℚ 2).good_point_condition_good_points_derivations 0 ξ ∧
    (∀ a, (linear_relation_poly_special_polynomials_evaluation 2 a).IsHomogeneous 1) ∧ (triple_from_pair ℚ 2).transcendence_degree_bound_good_points_derivations (mv_poly_fraction_ring_homogeneous_aeval_and_localization 2) (linear_relation_poly_special_polynomials_evaluation 2) ∧
    (triple_from_pair ℚ 2).derivation_valuation_condition_good_points_derivations 0 ξ (linear_relation_poly_special_polynomials_evaluation 2) :=
  ⟨evaluation_vector_special_polynomials_evaluation 2, evaluation_vector_satisfies_good_point 2, linear_relation_poly_homogeneous, transcendence_degree_bound_t2, holds_for_zero_special_polynomials_evaluation⟩

end valuation_height_bounds_4.derivation_height_main
