module
public import Proofs.iterated_derivation_integrality
public import Proofs.polynomial_substitution_height
public import Proofs.poly_substitution_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

namespace growth_function_hypothesis

section Bounds
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem height_bound_from_reciprocal {t t₀ y : K} {e b : ℕ} {J : ℝ} (hte : t * (t₀ - algebraMap F K e) = 1)
    (hb : 1 ≤ b) (boolean_component_weight : ∀ m : ℕ, m ≤ e + 1 → ht (m : F) ≤ J) : homogeneous_eval_membership_relation F t y b J t₀ := by
  have h1 : (C (e : F) * X + 1 : F[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  refine ⟨(C (C (e : F) * X + 1 : F[X]) : F[X][X]), (X : F[X]), X_ne_zero,
    ⟨by rw [natDegree_C]; exact Nat.zero_le _, fun i => ?_⟩,
    by rw [natDegree_X]; exact hb, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]
    split_ifs
    · exact h1.trans hb
    · simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_add, coeff_C_mul_X, coeff_one]
      split_ifs
      · omega
      · simpa using boolean_component_weight e (by omega)
      · simpa using boolean_component_weight 1 (by omega)
      · simpa using boolean_component_weight 0 (by omega)
    · simpa using boolean_component_weight 0 (by omega)
  · rw [coeff_X]
    split_ifs
    · simpa using boolean_component_weight 1 (by omega)
    · simpa using boolean_component_weight 0 (by omega)
  · rw [eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_add, map_mul, aeval_C,
      map_one]
    linear_combination hte

private theorem height_bound_polynomial_eval_polynomial_substitution_height {t t₀ y₀ : K} {e : F} {a : F[X]} {g b : ℕ} {J : ℝ}
    (hte : t * (t₀ - algebraMap F K e) = 1) (ha : a.natDegree ≤ g) (hgb : 1 ≤ b ∧ g ≤ b)
    (hα : aeval t₀ a ≠ 0) (boolean_component_weight : ∀ m : ℕ, m ≤ 1 → ht (m : F) ≤ J)
    (hB : ∀ j, ht ((substitution_transform g e a).coeff j) ≤ J) : homogeneous_eval_membership_relation F t (aeval t₀ a * y₀ * t ^ g) b J y₀ := by
  have hx : t * t₀ = algebraMap F K e * t + 1 := by linear_combination hte
  have height_of_finite_family_nonneg : t ≠ 0 := left_ne_zero_of_mul_eq_one hte
  have homogeneous_form_eval_diophantine_approximation_main_2 := substitution_transform_eval hx ha
  refine ⟨(X : F[X][X]), substitution_transform g e a, fun h => ?_, ⟨natDegree_X_le.trans hgb.1, fun i => ?_⟩,
    (substitution_transform_degree_bound _ ha).trans hgb.2, fun i j => ?_, hB, ?_⟩
  · rw [h, map_zero] at homogeneous_form_eval_diophantine_approximation_main_2
    exact mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) hα homogeneous_form_eval_diophantine_approximation_main_2.symm
  · rw [coeff_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs
    · rw [coeff_one]
      split_ifs
      · simpa using boolean_component_weight 1 le_rfl
      · simpa using boolean_component_weight 0 (by omega)
    · simpa using boolean_component_weight 0 (by omega)
  · rw [homogeneous_form_eval_diophantine_approximation_main_2, eval₂_X]
    ring

private theorem iterated_height_growth_bound (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) {P₀ : F[X][X]} {g e : ℕ}
    {H : ℝ} (hg : 1 ≤ g) (total_coeff_degree : bounded_bivariate_polynomial P₀ g) (hH : max_coeff_nat_abs P₀ ≤ H) (he : e ≤ G^[2] g) :
    max_coeff_nat_abs (monic_lift_polynomial_substitution_height P₀ g (e : F)) ≤ G^[3] g * (1 + H) ∧
      ∀ j, ht ((substitution_transform g (e : F) P₀.leadingCoeff).coeff j) ≤ G^[3] g * (1 + H) := by
  have h_alg_indep_apply : 0 ≤ H := (poly_height_nonneg_iterate_growth_and_height_nonneg P₀).trans hH
  have identity_in_h : (0 : ℝ) ≤ 1 + H := by linarith
  set x := G^[2] g + 2 with h_x_def
  have hw : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : G^[2] g = G (G g) := Function.iterate_succ_apply' G 1 g
  have hx2 : (G g + 2) ^ 2 ≤ G^[2] g := by
    rw [h2]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 (G g))
  have hxx : x ^ x ≤ G^[3] g := by
    rw [Function.iterate_succ_apply' G 2 g]; exact hG.2 _
  have h_det_norm_lower_bound : 3 * g * g + 2 * g + 7 ≤ x := by nlinarith
  have hx3 : 3 ≤ x := by omega
  have hD : 2 * (g * g) + 1 ≤ x := by nlinarith
  have hex : e ≤ x := by omega
  have hgg : g ≤ g * g := Nat.le_mul_of_pos_left g hg
  have hfin : ∀ k, k ≤ x → ((x : ℝ) ^ k) * (1 + H) ≤ G^[3] g * (1 + H) := fun k hk => by
    refine mul_le_mul_of_nonneg_right ?_ identity_in_h
    exact_mod_cast (Nat.pow_le_pow_right (by omega) hk).trans hxx
  have hbase : ∀ i, poly_coeff_bound_closure_properties (P₀.coeff i) ((x : ℝ) ^ 0 * (1 + H)) := fun i j => by
    simpa using (coeff_height_le_bound P₀ i j).trans (by linarith)
  have hlead : poly_coeff_bound_closure_properties P₀.leadingCoeff ((x : ℝ) ^ 0 * (1 + H)) := hbase _
  set E := 3 * g * g + 2 * g + 5 with hE
  have hcoeff : ∀ i, poly_coeff_bound_closure_properties ((monic_lift_polynomial_substitution_height P₀ g (e : F)).coeff i) ((x : ℝ) ^ E * (1 + H)) := by
    intro i
    have h0 : (0 : ℝ) ≤ (x : ℝ) ^ E * (1 + H) := by positivity
    simp only [monic_lift_polynomial_substitution_height, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h1 h2
    · omega
    · intro j; rw [add_zero, coeff_one]
      split_ifs
      · simpa [ht] using h0
      · simpa [ht] using h0
    · rw [zero_add]
      have hm : P₀.natDegree - 1 - i ≤ g := by have := total_coeff_degree.1; omega
      have house_pow_le_pow_house := small_pow_of_small h_alg_indep_apply hx3 hD hlead (total_coeff_degree.2 _) (P₀.natDegree - 1 - i)
        (Nat.mul_le_mul_right _ hm) hgg
      have hr := small_product_of_small h_alg_indep_apply hx3 hD (hbase i) house_pow_le_pow_house ((total_coeff_degree.2 i).trans hgg)
        (natDegree_pow_le.trans (Nat.mul_le_mul hm (total_coeff_degree.2 _)))
      have hN : g * (P₀.natDegree - i) ≤ g * g := Nat.mul_le_mul_left _ (by have := total_coeff_degree.1; omega)
      have hN1 : 1 ≤ g * (P₀.natDegree - i) := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))
      have hs := small_transformed_polynomial h_alg_indep_apply hx3 (by omega) hex hN1 hr (lift_coeff_degree_bound P₀ total_coeff_degree ‹_›)
      refine small_monotone_exponent h_alg_indep_apply (by omega) ?_ hs
      generalize g * (P₀.natDegree - i) = N at hN hN1
      generalize P₀.natDegree - 1 - i = M at hm
      nlinarith
    · intro j; simpa [ht] using h0
  refine ⟨?_, fun j => ?_⟩
  · have hsupp : ∀ {R : Type} [Semiring R] (p : R[X]), p.support.card ≤ p.natDegree + 1 := fun p =>
      (Finset.card_le_card (supp_subset_range_natDegree_succ)).trans (by simp)
    have hcard : (monic_lift_polynomial_substitution_height P₀ g (e : F)).support.card ≤ x := by
      have := hsupp (monic_lift_polynomial_substitution_height P₀ g (e : F))
      rw [(monic_lift_properties P₀ g (e : F)).2] at this
      have := total_coeff_degree.1
      omega
    have h_antidiag_card_bound : ∀ i, ((monic_lift_polynomial_substitution_height P₀ g (e : F)).coeff i).support.card ≤ x := fun i =>
      (hsupp _).trans (by have := lift_coeff_degree_squared_bound total_coeff_degree (e : F) i; omega)
    unfold max_coeff_nat_abs
    calc _ ≤ ∑ i ∈ (monic_lift_polynomial_substitution_height P₀ g (e : F)).support, (x : ℝ) * ((x : ℝ) ^ E * (1 + H)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.sum_le_sum fun j _ => hcoeff i j).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_antidiag_card_bound i) (by positivity)
      _ ≤ (x : ℝ) * ((x : ℝ) * ((x : ℝ) ^ E * (1 + H))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (x : ℝ) ^ (E + 2) * (1 + H) := by ring
      _ ≤ G^[3] g * (1 + H) := hfin _ (by omega)
  · have hs := small_transformed_polynomial h_alg_indep_apply hx3 (by nlinarith) hex hg hlead (total_coeff_degree.2 _) j
    exact hs.trans (hfin _ (by nlinarith))

omit [NumberField F] in
private theorem integrality_from_adjoin {P₀ : F[X][X]} {t₀ y₀ u : K} (hP₀ : entropy_axioms_full P₀ t₀ y₀)
    (hmem : t₀ ∈ Algebra.adjoin F {u}) :
    IsIntegral (Algebra.adjoin F {u}) (aeval t₀ P₀.leadingCoeff * y₀) := by
  set R := Algebra.adjoin F {u}
  let φ : F[X] →ₐ[F] R := aeval (⟨t₀, hmem⟩ : R)
  have hφ : ∀ r : F[X], algebraMap R K (φ r) = aeval t₀ r := fun r => by
    simp only [φ, ← aeval_algebraMap_apply]
    rfl
  have hP0 : P₀ ≠ 0 := fun h => by simpa [h] using hP₀.natDegree_pos
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  have hφa : φ P₀.leadingCoeff ≠ 0 := fun h => hα (by rw [← hφ, h, map_zero])
  have bounded_integral_power_and_root : aeval y₀ (P₀.map φ.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map]
    convert hP₀.root using 2
    ext r
    · exact hφ (C r)
    · exact hφ X
  have h := isIntegral_leadingCoeff_smul (P₀.map φ.toRingHom) y₀ bounded_integral_power_and_root
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hφa, Algebra.smul_def] at h
  rwa [show algebraMap R K (φ.toRingHom P₀.leadingCoeff) = aeval t₀ P₀.leadingCoeff from hφ _] at h

end Bounds

end growth_function_hypothesis

open growth_function_hypothesis

theorem growth_function_hypothesis_instance : growth_function_hypothesis := by
  intro G hG F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ total_coeff_degree hH
  have hlt : ∀ b, b < G b := fun b =>
    (Nat.lt_succ_self b).trans_le
      ((Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b)))
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    hG.1.monotone_iterate_of_le_map (hlt g).le hij
  obtain ⟨e, he, hloc⟩ := bounded_integral_representation G hG hP₀ total_coeff_degree
  obtain ⟨height_growth_bound_2, h_height_growth_2⟩ := iterated_height_growth_bound G hG
    (by have := hP₀.natDegree_pos; have := total_coeff_degree.1; omega) total_coeff_degree hH he
  have h_alg_indep_apply : 0 ≤ H := (poly_height_nonneg_iterate_growth_and_height_nonneg P₀).trans hH
  have hn := hP₀.natDegree_pos
  have hng : P₀.natDegree ≤ g := total_coeff_degree.1
  have hg3 : g ≤ G^[3] g := hmono 0 3 (by norm_num)
  have hgg : g * g ≤ G^[3] g := by
    have h1 : g * g ≤ (g + 2) ^ (g + 2) :=
      (Nat.mul_le_mul (Nat.le_add_right g 2) (Nat.le_add_right g 2)).trans
        (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega))
    exact h1.trans ((hG.2 g).trans (hmono 1 3 (by norm_num)))
  have h_ratio_bound_2 : e + 1 ≤ G^[3] g := by
    have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
    have := hlt (G^[2] g)
    omega
  have left_kernel_of_one_minus_eps : ((G^[3] g : ℕ) : ℝ) ≤ G^[3] g * (1 + H) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have boolean_component_weight : ∀ m : ℕ, m ≤ e + 1 → ht (m : F) ≤ G^[3] g * (1 + H) := fun m hm =>
    (ht_le_log_bound m).trans ((by exact_mod_cast hm.trans h_ratio_bound_2 : (m : ℝ) ≤ G^[3] g).trans left_kernel_of_one_minus_eps)
  have kernel_nonzero : t₀ - algebraMap F K e ≠ 0 := fun h =>
    hP₀.transcendental (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap _)
  set t := (t₀ - algebraMap F K e)⁻¹ with h_t_def
  have hte : t * (t₀ - algebraMap F K e) = 1 := inv_mul_cancel₀ kernel_nonzero
  have height_of_finite_family_nonneg : t ≠ 0 := inv_ne_zero kernel_nonzero
  have hP0 : P₀ ≠ 0 := fun h => by simp [h] at hn
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  have h_smooth_scale_invariant : t⁻¹ = t₀ - algebraMap F K e := inv_inv _
  have specialization_transfer_preservation_polynomial_evaluation_and_n : aeval t₀ P₀.leadingCoeff * y₀ * t ^ g / t ^ g = aeval t₀ P₀.leadingCoeff * y₀ := by
    field_simp
  obtain ⟨h_nat_degree_bound, h_degree_eq_4⟩ := monic_lift_properties P₀ g (e : F)
  refine ⟨t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g, monic_lift_polynomial_substitution_height P₀ g e, g,
    root_pair_transfer hP₀ total_coeff_degree hte, h_nat_degree_bound,
    ⟨h_degree_eq_4.le.trans (hng.trans hg3),
      fun i => (lift_coeff_degree_squared_bound total_coeff_degree _ i).trans hgg⟩,
    height_growth_bound_2, hg3, height_bound_from_reciprocal hte (by omega) boolean_component_weight,
    height_bound_polynomial_eval_polynomial_substitution_height hte (total_coeff_degree.2 _) (by omega) hα (fun m hm => boolean_component_weight m (by omega)) h_height_growth_2, ?_, ?_⟩
  · rw [specialization_transfer_preservation_polynomial_evaluation_and_n, h_smooth_scale_invariant]
    refine integrality_from_adjoin hP₀ ?_
    have h := add_mem (Algebra.self_mem_adjoin_singleton F (t₀ - algebraMap F K e))
      (Subalgebra.algebraMap_mem (Algebra.adjoin F {t₀ - algebraMap F K e}) (e : F))
    rwa [sub_add_cancel] at h
  · intro f hf
    rw [h_smooth_scale_invariant] at hf ⊢
    obtain ⟨q, c, hq, hqf⟩ := hloc f hf
    refine ⟨q, c, hq, ?_⟩
    rw [hqf, h_degree_eq_4, specialization_transfer_preservation_polynomial_evaluation_and_n]

end valuation_height_bounds_4.heights_valuations_kahler
