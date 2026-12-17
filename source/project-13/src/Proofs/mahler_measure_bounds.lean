import Proofs.diophantine_factorization_bounds
import Proofs.log_regulator_mahler_bounds

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k)

namespace mahler_measure_degree_bounds

section section_name_15
variable {F : Type} [Field F] [NumberField F]

theorem mahler_measure_vanishes_at_small_house {x : 𝓞 F} (hx : house (x : F) ≤ 1) : log_house x = 0 := by
  simp [log_house, max_eq_left hx]

theorem mahler_measure_vanishes_at_zero_and_unit {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : log_house x = 0 := by
  apply mahler_measure_vanishes_at_small_house
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem mahler_measure_nonneg (x : 𝓞 F) : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)

end section_name_15

section Weights
variable {ι : Type}

theorem weight_bound_n_plus_one_times_k_sq (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : sum_lo_sq_times n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold sum_lo_sq_times count_bound_formula
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem finsupp_weight_bounded_by_K_times_total (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section bounded_degree_algebraic_independence_prop
variable {ι : Type} {s : ℕ}

def extend_finsupp_with_extra_exponent (a : ι →₀ ℕ) (e : ℕ) : index_type_v1 ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι Unit s) e

theorem extend_finsupp_preserves_original (a : ι →₀ ℕ) (e : ℕ) (l : ι) : extend_finsupp_with_extra_exponent (s := s) a e (Sum.inl l) = a l := by
  simp [extend_finsupp_with_extra_exponent, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, zero_label]

theorem extend_finsupp_sum_adds_extra_exponent (a : ι →₀ ℕ) (e : ℕ) :
    ((extend_finsupp_with_extra_exponent (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold extend_finsupp_with_extra_exponent
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem weight_complement_injective (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : extend_finsupp_with_extra_exponent (s := s) a (E - Finsupp.weight w a) = extend_finsupp_with_extra_exponent (s := s) b (E - Finsupp.weight w b)) :
        a = b := by
  ext l
  rw [← extend_finsupp_preserves_original (s := s) a (E - Finsupp.weight w a) l, h, extend_finsupp_preserves_original]

theorem transformed_poly_coeff_dichotomy {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R)
    (b : index_type_v1 ι Unit s →₀ ℕ) :
    (weighted_homogenization_diophantine_approximation_main_9 (s := s) w E U).coeff b = 0 ∨ ∃ a, (weighted_homogenization_diophantine_approximation_main_9 (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (weighted_homogenization_diophantine_approximation_main_9 (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if extend_finsupp_with_extra_exponent (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold weighted_homogenization_diophantine_approximation_main_9
    rw [coeff_sum]
    simp only [coeff_monomial, extend_finsupp_with_extra_exponent]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, extend_finsupp_with_extra_exponent (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ kernel_nonzero => by
      rw [ite_eq_right_iff]
      intro h'
      exact (kernel_nonzero (weight_complement_injective w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem total_degree_weighted_transform_bound {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (weighted_homogenization_diophantine_approximation_main_9 (s := s) w E U).totalDegree ≤ D + E := by
  unfold weighted_homogenization_diophantine_approximation_main_9
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((extend_finsupp_with_extra_exponent (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [extend_finsupp_sum_adds_extra_exponent]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end bounded_degree_algebraic_independence_prop

section Small
variable {σ R : Type} [CommRing R]

theorem variable_total_degree_le_one_mahler_measure_degree_bounds (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem product_two_vars_total_degree_le_two_mahler_measure_degree_bounds (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (variable_total_degree_le_one_mahler_measure_degree_bounds a) (variable_total_degree_le_one_mahler_measure_degree_bounds b))

theorem product_two_vars_as_monomial (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem coeff_of_linear_minus_product (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨
        (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have kernel_nonzero : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [product_two_vars_as_monomial, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) kernel_nonzero
  · simp
  · simp
  · simp

theorem coeff_of_product_plus_product_minus_one (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [product_two_vars_as_monomial, product_two_vars_as_monomial, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial,
      coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 eval_rename_sum_inr_eq_aeval_map eval_rename_sum_inr_eq_aeval_map e2 eval_rename_sum_inr_eq_aeval_map eval_rename_sum_inr_eq_aeval_map
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans eval_rename_sum_inr_eq_aeval_map.symm) h1
  · simp
  · exact absurd (e2.trans eval_rename_sum_inr_eq_aeval_map.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem main_estimate_degree_two (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) :
        bounded_polynomial_condition_algebraic_number_theory_minkowski_3 K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [mahler_measure_vanishes_at_zero_and_unit (hc m), mul_zero]
  exact left_kernel_of_one_minus_eps

end Slow

theorem polynomial_inequality (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ scaled_k_pow8 k := by
  unfold scaled_k_pow8
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end mahler_measure_degree_bounds

open mahler_measure_degree_bounds in
theorem multivariate_polynomial_size_bound_holds : multivariate_polynomial_bound_diophantine_approximation_main_9 := by
  intro F _ _ ι κ n s k hn hnk diophantine_condition Q' J ρ u τ left_kernel_of_one_minus_eps hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (1 : ℝ) ≤ (four_times_k k : ℝ) := by
    unfold four_times_k
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (four_times_k k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) left_kernel_of_one_minus_eps.le
  have hK : 2 ≤ scaled_k_pow8 k := by
    unfold scaled_k_pow8
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show bounded_polynomial_condition_algebraic_number_theory_minkowski_3 (scaled_k_pow8 k) Q' (four_times_k k * J) (weighted_homogenization_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (left_weight_function n k τ ρ i) (ρ i))
    have hE : left_weight_function n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold left_weight_function
      refine Finset.sup_le fun b hb => ?_
      exact (finsupp_weight_bounded_by_K_times_total _ _ (weight_bound_n_plus_one_times_k_sq n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(total_degree_weighted_transform_bound _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (polynomial_inequality n k hk hnk)
    · rcases transformed_poly_coeff_dichotomy (s := s) (sum_lo_sq_times n k τ) (left_weight_function n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, mahler_measure_vanishes_at_zero_and_unit (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have one_minus_eps_commutes_with_ad : (Q' : ℝ) ≤ diophantine_condition := by exact_mod_cast (by omega : Q' ≤ diophantine_condition)
        calc (Q' : ℝ) * log_house ((ρ i).coeff c) ≤ diophantine_condition * log_house ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right one_minus_eps_commutes_with_ad (mahler_measure_nonneg _)
          _ ≤ J := (hρ i).2 c
          _ ≤ four_times_k k * J := le_mul_of_one_le_left left_kernel_of_one_minus_eps.le eval2_homogeneous_scaling_compatible_embedding_lifting
  · fin_cases a
    · show bounded_polynomial_condition_algebraic_number_theory_minkowski_3 (scaled_k_pow8 k) Q' (four_times_k k * J) (X (Sum.inl (u j)) - X (nonzero_label j f 0) * X (nonzero_label j f 1))
      refine main_estimate_degree_two _ _ _ _ hK hJ' ?_
          (coeff_of_linear_minus_product _ _ _ (by simp [nonzero_label]) (by simp [nonzero_label]))
      exact (totalDegree_sub _ _).trans (max_le ((variable_total_degree_le_one_mahler_measure_degree_bounds _).trans (by norm_num))
        (product_two_vars_total_degree_le_two_mahler_measure_degree_bounds _ _))
    · show bounded_polynomial_condition_algebraic_number_theory_minkowski_3 (scaled_k_pow8 k) Q' (four_times_k k * J) (X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1)
      refine main_estimate_degree_two _ _ _ _ hK hJ' ?_
        (coeff_of_product_plus_product_minus_one _ _ _ _ (by simp [nonzero_label]) (by simp [nonzero_label]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (product_two_vars_total_degree_le_two_mahler_measure_degree_bounds _ _) (product_two_vars_total_degree_le_two_mahler_measure_degree_bounds _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)

namespace normalized_cone_evaluation

section Hom
variable {ι : Type} {s : ℕ}

theorem aeval_monomial_scaling {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
        aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem expansion_normalized_cone_evaluation {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    weighted_homogenization_diophantine_approximation_main_9 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X
          (zero_label : index_type_v1 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold weighted_homogenization_diophantine_approximation_main_9
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aeval_evaluation_normalized_cone_evaluation {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : index_type_v1 ι Unit s → A) (y : ι → A)
    (hx : ∀ i, x (Sum.inl i) = y i * x zero_label ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (weighted_homogenization_diophantine_approximation_main_9 (s := s) w E U) = x zero_label ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x zero_label ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [expansion_normalized_cone_evaluation, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_scaling, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aeval_coeval_compatibility (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def lift_to_away_den (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    index_type_v1 ι Unit s → F :=
  fun l => (algebraic_value_assignment n k q J z u c l : F) / (q : F) ^ degree_weight_assignment n k q J τ z u l

theorem normalized_cone_evaluation_at_distinguished (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    lift_to_away_den (s := s) n k q J τ z u c zero_label = 1 / (q : F) ^ log_scaled_ceil_bound n k q J := by
  simp [lift_to_away_den, algebraic_value_assignment, degree_weight_assignment, zero_label]

theorem normalized_recurrence_at_inl (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    lift_to_away_den (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * lift_to_away_den (s := s) n k q J τ z u c zero_label ^ sum_lo_sq_times n k τ l := by
  rw [normalized_cone_evaluation_at_distinguished, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem vanishing_under_normalized_map {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (lift_to_away_den (s := s) n k q J τ z u c)
        (weighted_homogenization_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (left_weight_function n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ left_weight_function n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (sum_lo_sq_times n k τ) a) ha
  rw [aeval_evaluation_normalized_cone_evaluation (sum_lo_sq_times n k τ) (left_weight_function n k τ ρ i) (ρ i) _ (fun l => (z l : F))
      (normalized_recurrence_at_inl n k q J τ z u c) hE,
    aeval_coeval_compatibility, hρ i]
  simp

theorem bilinear_relation_vanishes {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (lift_to_away_den (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (nonzero_label j () 0) * X (nonzero_label j () 1) :
          MvPolynomial (index_type_v1 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [lift_to_away_den, algebraic_value_assignment, degree_weight_assignment, nonzero_label]
  field_simp
  ring

theorem linear_relation_vanishes {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (lift_to_away_den (s := s) n k q J τ z u c)
      (X (nonzero_label j () 2) * X zero_label + X (nonzero_label j () 3) * X (nonzero_label j () 0) - 1 :
          MvPolynomial (index_type_v1 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, normalized_cone_evaluation_at_distinguished]
  simp [lift_to_away_den, algebraic_value_assignment, degree_weight_assignment, nonzero_label]
  field_simp
  ring

end Field

end normalized_cone_evaluation

open normalized_cone_evaluation in
theorem trivial_proposition_algebraic_vanishing : aeval_vanishing_and_recovery := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have zero_character_bounded_denominator : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (lift_to_away_den n k q J τ z u c) (generator_assignment n k τ (left_weight_function n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact vanishing_under_normalized_map hρ i
    · cases f
      fin_cases a
      · exact bilinear_relation_vanishes zero_character_bounded_denominator j
      · exact linear_relation_vanishes zero_character_bounded_denominator j
  · simp only [index_injection, variable_index_mapping, hj, ↓reduceDIte]
    rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.E.diophantine_approximation_main_5 (count_bound_formula sum_lo_sq_times)

namespace finsupp_weight_bounds

theorem weight_bound_n_plus_one_times_k_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold sum_lo_sq_times count_bound_formula
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem finsupp_weight_bounded_by_max_coeff {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end finsupp_weight_bounds

open finsupp_weight_bounds in
theorem total_degree_weight_bounds_holds : total_degree_and_weight_bounds := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ total_coeff_degree i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (total_coeff_degree i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (sum_lo_sq_times n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (sum_lo_sq_times n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          finsupp_weight_bounded_by_max_coeff _ _ (weight_bound_n_plus_one_times_k_sq n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (total_coeff_degree i))
      _ = (n + 1) * k ^ 3 := by ring

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

theorem diophantine_approximation_main_result_diophantine_approximation_main_9 : valuation_degree_coefficient_bounds := main_theorem_assembly_diophantine_approximation_main_9 height_function_axioms_number_field_p_adic_transfer_3 main_theorem_diophantine_approximation_main_9 main_factorization_bound_diophantine_approximation_main_9_3

theorem polynomial_evaluation_main_result : parametrization_helper_property := valuation_subring_result multivariate_polynomial_size_bound_holds trivial_proposition_algebraic_vanishing

theorem ring_homomorphism_degree_bound_main_result : ring_homomorphism_compatibility_property := module_weight_result Tag_map_monotone total_degree_weight_bounds_holds

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
