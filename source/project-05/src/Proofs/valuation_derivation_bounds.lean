module
public import Proofs.holomorphic_injectivity
public import Proofs.special_polynomial_evaluation
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial fin_embedding_partition_and_solution_construction special_polynomials_evaluation bounded_height_framework.V.homogeneous_aeval_and_localization

namespace homogeneous_polynomials_valuations

section countable_intersection_nonempty
variable {t : ℕ}

theorem valuation_subring_root_of_power {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem unit_vector_power_componentwise {L : Type} [Field L] (w : Fin t → Lˣ) (n : ℕ) : pad_with_one (w ^ n) = fun l => pad_with_one w l ^ n :=
  fin_function_equality_by_cases (by simp) (fun i => by simp) fun i => by simp [inv_pow]

theorem scalar_mul_ratio_cancels {L : Type} [Field L] {c : L} (hc : c ≠ 0) (x : Fin (t + t + 1) → L) (hx : x 0 = 1)
    (l : Fin (t + t + 1)) : (c • x) l / (c • x) 0 = x l := by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx, mul_one, mul_div_cancel_left₀ _ hc]

end countable_intersection_nonempty

section divisor

def homogeneous_poly_x_plus_y_minus_3z : MvPolynomial (Fin (1 + 1 + 1)) ℚ := X (upper_embedding 0) + X (lower_embedding 0) - C 3 * X 0

theorem homogeneous_poly_is_homogeneous_homogeneous_polynomials_valuations : homogeneous_poly_x_plus_y_minus_3z.IsHomogeneous 1 :=
  ((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_C_mul_X _ _)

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

theorem valuation_positive_on_aeval (O : ValuationSubring (mv_poly_fraction_ring_homogeneous_aeval_and_localization 1)) (hO : ∀ c : ℚ, algebraMap ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization 1) c ∈ O)
    {b : Fin (1 + 1 + 1)} (hb : b = 0 ∨ b = upper_embedding 0 ∨ b = lower_embedding 0) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (scaled_partial_derivative_special_polynomials_evaluation 1 0)).foldr (fun D g => D g)
      (aeval (fun l => evaluation_vector_special_polynomials_evaluation 1 l / evaluation_vector_special_polynomials_evaluation 1 b) homogeneous_poly_x_plus_y_minus_3z)) := by
  set P := (variable_as_unit 1 0 : mv_poly_fraction_ring_homogeneous_aeval_and_localization 1)
  have hP0 : P ≠ 0 := (variable_as_unit 1 0).ne_zero
  have hP : scaled_partial_derivative_special_polynomials_evaluation 1 0 P = P := scaled_deriv_on_unit 0
  have hQ : scaled_partial_derivative_special_polynomials_evaluation 1 0 P⁻¹ = -P⁻¹ := scaled_deriv_on_inverse 0
  have h3 : scaled_partial_derivative_special_polynomials_evaluation 1 0 (3 : mv_poly_fraction_ring_homogeneous_aeval_and_localization 1) = 0 := by
    simpa using (scaled_partial_derivative_special_polynomials_evaluation 1 0).map_natCast 3
  have hf : aeval (fun l => evaluation_vector_special_polynomials_evaluation 1 l / evaluation_vector_special_polynomials_evaluation 1 b) homogeneous_poly_x_plus_y_minus_3z =
      P / evaluation_vector_special_polynomials_evaluation 1 b + P⁻¹ / evaluation_vector_special_polynomials_evaluation 1 b - 3 * (1 / evaluation_vector_special_polynomials_evaluation 1 b) := by
    simp only [homogeneous_poly_x_plus_y_minus_3z, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, evaluation_vector_special_polynomials_evaluation,
      cons_one_append_at_upper, w_of_eq_inv, coordinate_of_zero]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => evaluation_vector_special_polynomials_evaluation 1 l / evaluation_vector_special_polynomials_evaluation 1 0) homogeneous_poly_x_plus_y_minus_3z = P + P⁻¹ - 3 := by
      rw [hf, show evaluation_vector_special_polynomials_evaluation 1 0 = 1 from coordinate_of_zero _]
      ring
    rw [hf']
    refine iterated_derivation_valuation_bound O hO _ _ (-1 / 3) 0 (1 / 3) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, h3, map_div₀, map_one, map_zero, map_ofNat]
    ring
  · have hf' : aeval (fun l => evaluation_vector_special_polynomials_evaluation 1 l / evaluation_vector_special_polynomials_evaluation 1 (upper_embedding 0)) homogeneous_poly_x_plus_y_minus_3z =
        1 + P⁻¹ * P⁻¹ - 3 * P⁻¹ := by
      rw [hf, show evaluation_vector_special_polynomials_evaluation 1 (upper_embedding 0) = P from cons_one_append_at_upper _ _, div_self hP0]
      ring
    rw [hf']
    refine iterated_derivation_valuation_bound O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => evaluation_vector_special_polynomials_evaluation 1 l / evaluation_vector_special_polynomials_evaluation 1 (lower_embedding 0)) homogeneous_poly_x_plus_y_minus_3z =
        P * P + 1 - 3 * P := by
      rw [hf, show evaluation_vector_special_polynomials_evaluation 1 (lower_embedding 0) = P⁻¹ from w_of_eq_inv _ _, div_self (inv_ne_zero hP0)]
      field_simp
    rw [hf']
    refine iterated_derivation_valuation_bound O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem homogeneous_poly_x_plus_y_minus_3z_vanishing_coefficient : (triple_from_pair ℚ 1).derivation_valuation_condition_good_points_derivations 0 (evaluation_vector_special_polynomials_evaluation 1) (fun _ : Unit => homogeneous_poly_x_plus_y_minus_3z) := by
  intro O b hO _ _
  have hb : b = 0 ∨ b = upper_embedding 0 ∨ b = lower_embedding 0 := by
    rcases fin_trichotomy_partition b with h | ⟨a, h⟩ | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h, Fin.fin_one_eq_zero a]))
    · exact Or.inr (Or.inr (by rw [h, Fin.fin_one_eq_zero a]))
  obtain ⟨n, hn⟩ := valuation_positive_on_aeval O hO hb
  exact ⟨(), List.replicate n (scaled_partial_derivative_special_polynomials_evaluation 1 0), fun D hD a' =>
    (List.eq_of_mem_replicate hD) ▸ value_in_algebra_map_range 0 a', hn⟩

def poly_x2_minus_3x_plus_1 : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1

theorem poly_x2_minus_3x_plus_1_irreducible : Irreducible poly_x2_minus_3x_plus_1 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : poly_x2_minus_3x_plus_1.natDegree = 2 := by unfold poly_x2_minus_3x_plus_1; compute_degree!
    rw [h]
    decide
  · have h : x ^ 2 - 3 * x + 1 = 0 := by simpa [poly_x2_minus_3x_plus_1] using hx
    have hsq : IsSquare (5 : ℚ) := ⟨2 * x - 3, by linear_combination (-4) * h⟩
    have h5 : IsSquare (5 : ℤ) := by simpa using (Rat.isSquare_iff.1 hsq).1
    obtain ⟨r, hr⟩ := h5
    have h1 : r ≤ 2 := by nlinarith
    have h2 : -2 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr

instance : Fact (Irreducible poly_x2_minus_3x_plus_1) := ⟨poly_x2_minus_3x_plus_1_irreducible⟩

theorem root_times_three_minus_root_eq_one : AdjoinRoot.root poly_x2_minus_3x_plus_1 * (3 - AdjoinRoot.root poly_x2_minus_3x_plus_1) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of poly_x2_minus_3x_plus_1) (AdjoinRoot.root poly_x2_minus_3x_plus_1)
      (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root poly_x2_minus_3x_plus_1
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  rw [map_ofNat] at h
  linear_combination -h

def three_minus_root_is_unit : (AdjoinRoot poly_x2_minus_3x_plus_1)ˣ := Units.mkOfMulEqOne _ _ root_times_three_minus_root_eq_one

def constant_unit_vector_in_adjoin_root : Fin (1 + 1 + 1) → AdjoinRoot poly_x2_minus_3x_plus_1 := pad_with_one fun _ => three_minus_root_is_unit

theorem constant_unit_vector_at_zero_is_one : constant_unit_vector_in_adjoin_root 0 = 1 := coordinate_of_zero _

theorem eval_at_zero_is_root : constant_unit_vector_in_adjoin_root (upper_embedding 0) = AdjoinRoot.root poly_x2_minus_3x_plus_1 := cons_one_append_at_upper _ _

theorem eval_at_zero_is_three_minus_root : constant_unit_vector_in_adjoin_root (lower_embedding 0) = 3 - AdjoinRoot.root poly_x2_minus_3x_plus_1 := by
  rw [constant_unit_vector_in_adjoin_root, w_of_eq_inv]
  exact inv_eq_of_mul_eq_one_right root_times_three_minus_root_eq_one

def weighted_homogenize (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : MvPolynomial (Fin (1 + 1 + 1)) ℚ :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X 0 ^ (p.totalDegree - d) * homogeneousComponent d p

theorem homogenize_is_homogeneous_root_height_bounds_3_2 (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) :
    (weighted_homogenize p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h := ((isHomogeneous_X ℚ (0 : Fin (1 + 1 + 1))).pow (p.totalDegree - d)).mul
    (homogeneousComponent_isHomogeneous d p)
  rwa [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))] at h

theorem aeval_homogenize_preserved {L : Type} [CommRing L] [Algebra ℚ L] {x : Fin (1 + 1 + 1) → L} (hx : x 0 = 1)
    (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : aeval x (weighted_homogenize p) = aeval x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [weighted_homogenize, map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]

theorem eval_zero_implies_eval_at_zero {p : MvPolynomial (Fin (1 + 1 + 1)) ℚ} (hp : aeval (evaluation_vector_special_polynomials_evaluation 1) p = 0) :
    aeval constant_unit_vector_in_adjoin_root p = 0 := by
  have h : aeval (evaluation_vector_special_polynomials_evaluation 1) (weighted_homogenize p) = 0 := by
    rw [aeval_homogenize_preserved (x := evaluation_vector_special_polynomials_evaluation 1) (coordinate_of_zero _), hp]
  rw [← aeval_homogenize_preserved (x := constant_unit_vector_in_adjoin_root) constant_unit_vector_at_zero_is_one]
  exact homogeneous_vanishing_transfer_special_polynomials_evaluation (homogenize_is_homogeneous_root_height_bounds_3_2 p) h _

theorem vanishes_under_eval : aeval constant_unit_vector_in_adjoin_root homogeneous_poly_x_plus_y_minus_3z = 0 := by
  simp only [homogeneous_poly_x_plus_y_minus_3z, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, constant_unit_vector_at_zero_is_one,
    eval_at_zero_is_root, eval_at_zero_is_three_minus_root]
  ring

abbrev target_ideal : Ideal (MvPolynomial (Fin (1 + 1 + 1)) ℚ) :=
  RingHom.ker (aeval (R := ℚ) (evaluation_vector_special_polynomials_evaluation 1)) ⊔ Ideal.span {homogeneous_poly_x_plus_y_minus_3z}

theorem target_ideal_le_kernel : target_ideal ≤ RingHom.ker (aeval (R := ℚ) constant_unit_vector_in_adjoin_root) :=
  sup_le (fun _ hp => RingHom.mem_ker.2 (eval_zero_implies_eval_at_zero (RingHom.mem_ker.1 hp)))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 vanishes_under_eval)))

def variable_polynomial_map (l : Fin (1 + 1 + 1)) : Polynomial ℚ :=
  if l = upper_embedding 0 then Polynomial.X else if l = lower_embedding 0 then 3 - Polynomial.X else 1

theorem kernel_le_target_ideal : RingHom.ker (aeval (R := ℚ) constant_unit_vector_in_adjoin_root) ≤ target_ideal := by
  intro p hp
  rw [RingHom.mem_ker] at hp
  let σ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (1 + 1 + 1)) ℚ := Polynomial.aeval (X (upper_embedding 0))
  let m := Ideal.Quotient.mk target_ideal
  have existence_of_differentiable_determinant_function : ∀ q, aeval (evaluation_vector_special_polynomials_evaluation 1) q = 0 → m q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (RingHom.mem_ker.2 hq))
  have hg0 : evaluation_vector_special_polynomials_evaluation 1 0 = 1 := coordinate_of_zero _
  have hgu : evaluation_vector_special_polynomials_evaluation 1 (upper_embedding 0) = variable_as_unit 1 0 := cons_one_append_at_upper _ _
  have coeff_eval_eq : evaluation_vector_special_polynomials_evaluation 1 (lower_embedding 0) = (variable_as_unit 1 0 : mv_poly_fraction_ring_homogeneous_aeval_and_localization 1)⁻¹ := w_of_eq_inv _ _
  have h0 : m (X 0) = 1 := by
    have := existence_of_differentiable_determinant_function (X 0 - 1) (by simp [hg0])
    rwa [map_sub, map_one, sub_eq_zero] at this
  have huv : m (X (upper_embedding 0)) * m (X (lower_embedding 0)) = 1 := by
    have := existence_of_differentiable_determinant_function (X (upper_embedding 0) * X (lower_embedding 0) - 1) (by simp [hgu, coeff_eval_eq, (variable_as_unit 1 0).ne_zero])
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have hs : m (X (upper_embedding 0)) + m (X (lower_embedding 0)) - 3 * m (X 0) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl) : homogeneous_poly_x_plus_y_minus_3z ∈ target_ideal)
    rwa [homogeneous_poly_x_plus_y_minus_3z, show (C 3 : MvPolynomial (Fin (1 + 1 + 1)) ℚ) = 3 from map_ofNat C 3, map_sub, map_add,
      map_mul, map_ofNat] at this
  have group_morphism_eq_of_hom_eq : (Ideal.Quotient.mkₐ ℚ target_ideal).comp (σ.comp (aeval variable_polynomial_map)) = Ideal.Quotient.mkₐ ℚ target_ideal := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hvu : lower_embedding (0 : Fin 1) ≠ upper_embedding 0 := by decide
    rcases fin_trichotomy_partition l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [AlgHom.comp_apply, aeval_X, variable_polynomial_map, if_neg (upper_embedding_ne_zero 0).symm,
        if_neg (lower_embedding_ne_zero 0).symm, map_one, Ideal.Quotient.mkₐ_eq_mk]
      exact h0.symm
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [σ, variable_polynomial_map]
    · obtain rfl := Fin.fin_one_eq_zero i
      have hc : variable_polynomial_map (lower_embedding 0) = 3 - Polynomial.X := by simp [variable_polynomial_map, hvu]
      simp only [AlgHom.comp_apply, aeval_X, hc, Ideal.Quotient.mkₐ_eq_mk, σ, map_sub, map_ofNat, Polynomial.aeval_X]
      linear_combination -hs - 3 * h0
  have hp' : m p = m (σ (aeval variable_polynomial_map p)) := by
    have := congrArg (fun f => f p) group_morphism_eq_of_hom_eq
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this.symm
  have hσ : ∀ q, aeval constant_unit_vector_in_adjoin_root (σ q) = AdjoinRoot.mk poly_x2_minus_3x_plus_1 q := fun q => by
    change aeval constant_unit_vector_in_adjoin_root (Polynomial.aeval (X (upper_embedding 0)) q) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X, eval_at_zero_is_root]
    exact AdjoinRoot.aeval_eq q
  have hdiff : aeval constant_unit_vector_in_adjoin_root (p - σ (aeval variable_polynomial_map p)) = 0 :=
    RingHom.mem_ker.1 (target_ideal_le_kernel (Ideal.Quotient.eq.1 hp'))
  rw [map_sub, hp, zero_sub, neg_eq_zero, hσ, AdjoinRoot.mk_eq_zero] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hq : m (σ poly_x2_minus_3x_plus_1) = 0 := by
    simp only [poly_x2_minus_3x_plus_1, σ, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      map_one]
    linear_combination m (X (upper_embedding 0)) * hs - huv + 3 * m (X (upper_embedding 0)) * h0
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [hp', hr, map_mul, map_mul, hq, zero_mul]

theorem satisfies_condition_homogeneous_polynomials_valuations : (triple_from_pair ℚ 1).hermite_reduction_conditions (evaluation_vector_special_polynomials_evaluation 1) homogeneous_poly_x_plus_y_minus_3z := by
  intro b hb _
  obtain rfl := nonzero_index_set_empty_iff.1 hb
  have hξ : (fun l => evaluation_vector_special_polynomials_evaluation 1 l / evaluation_vector_special_polynomials_evaluation 1 0) = evaluation_vector_special_polynomials_evaluation 1 := by
    funext l
    rw [show evaluation_vector_special_polynomials_evaluation 1 0 = 1 from coordinate_of_zero _, div_one]
  rw [hξ]
  change target_ideal.IsRadical
  rw [le_antisymm target_ideal_le_kernel kernel_le_target_ideal]
  exact (RingHom.ker_isPrime _).isRadical

end divisor

end homogeneous_polynomials_valuations

open homogeneous_polynomials_valuations in
theorem galois_group_characterization (k : Type) [Field k] (t : ℕ) (G : (triple_from_pair k t).group_structure_data)
    (hG : ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.pointed_stalk_hom L ≃+ Additive (Fin t → Lˣ),
      ∀ P w, e P = .ofMul w ↔ P.compatibility_condition_extension_data_boundedness (pad_with_one w)) : G.valuation_transfer_property_derivation_height_main_3 := by
  refine ⟨∅, fun L _ _ O _ n P x y hn hx hy ⟨o, ho, _, h_key_input⟩ => ?_⟩
  obtain rfl := nonzero_index_set_empty_iff.1 ho
  obtain ⟨e, he⟩ := hG L
  have hP : P.compatibility_condition_extension_data_boundedness (pad_with_one (Additive.toMul (e P))) := (he P _).1 rfl
  have h_remaining_assumption : (n • P).compatibility_condition_extension_data_boundedness (pad_with_one (Additive.toMul (e P) ^ n)) :=
    (he _ _).1 (by rw [map_nsmul, ofMul_pow, ofMul_toMul])
  obtain ⟨c, hc, rfl⟩ := hP.kernel_eq_image_pi_smul hx
  obtain ⟨d, hd, rfl⟩ := h_remaining_assumption.kernel_eq_image_pi_smul hy
  refine ⟨0, nonzero_index_set_empty_iff.2 rfl, by simpa using hc, fun l => ?_⟩
  have hl := h_key_input l
  rw [scalar_mul_ratio_cancels hd _ (coordinate_of_zero _), unit_vector_power_componentwise] at hl
  rw [scalar_mul_ratio_cancels hc _ (coordinate_of_zero _)]
  exact valuation_subring_root_of_power O hn hl

open homogeneous_polynomials_valuations in
theorem existence_of_witness_tuple_derivation_height_main : ∃ ξ : Fin (1 + 1 + 1) → mv_poly_fraction_ring_homogeneous_aeval_and_localization 1, (triple_from_pair ℚ 1).good_point_condition_good_points_derivations 0 ξ ∧
    homogeneous_poly_x_plus_y_minus_3z.IsHomogeneous 1 ∧ (triple_from_pair ℚ 1).hermite_reduction_conditions ξ homogeneous_poly_x_plus_y_minus_3z ∧
    (triple_from_pair ℚ 1).derivation_valuation_condition_good_points_derivations 0 ξ (fun _ : Unit => homogeneous_poly_x_plus_y_minus_3z) :=
  ⟨evaluation_vector_special_polynomials_evaluation 1, evaluation_vector_satisfies_good_point 1, homogeneous_poly_is_homogeneous_homogeneous_polynomials_valuations, satisfies_condition_homogeneous_polynomials_valuations, homogeneous_poly_x_plus_y_minus_3z_vanishing_coefficient⟩

end valuation_height_bounds_4.derivation_height_main
