import Proofs.witt_vector_valuation_level

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def weighted_degree_map_diophantine_approximation_bounds_3 (v : tree_node_tree_pullback_submodule (const_dep_two n)) : ℤ := (p : ℤ) ^ v.1.2

def weighted_homogeneous_submodule_add_subgroup : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) where
  F N := (weightedHomogeneousSubmodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weighted_degree_map_diophantine_approximation_bounds_3 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (weighted_degree_map_diophantine_approximation_bounds_3 p n) (1 : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem mem_weighted_homogeneous_iff_diophantine_approximation_bounds_3 {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)} {N : ℤ} :
    P ∈ (weighted_homogeneous_submodule_add_subgroup p n).F N ↔ IsWeightedHomogeneous (weighted_degree_map_diophantine_approximation_bounds_3 p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem monomial_weight_scaling_liouville_witt_cardinality (a : grid_index_type (const_dep_two n)) :
    field_extension_degree p 1 a = (Finsupp.weight (weighted_degree_map_diophantine_approximation_bounds_3 p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [field_extension_degree, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [monomial_weight, weighted_degree_map_diophantine_approximation_bounds_3, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, const_dep_two]
  ring

theorem mem_filtration_from_scaled_ball {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)} {N : ℤ}
    (hP : P ∈ (weighted_homogeneous_submodule_add_subgroup p n).F N) :
    P ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {a | field_extension_degree p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show field_extension_degree p 1 a = _
  rw [monomial_weight_scaling_liouville_witt_cardinality, (mem_weighted_homogeneous_iff_diophantine_approximation_bounds_3 p n).1 hP (mem_support_iff.1 ha)]

theorem algebraMap_in_filtration_zero_diophantine_approximation_bounds_3 (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) c ∈ (weighted_homogeneous_submodule_add_subgroup p n).F 0 := by
  rw [mem_weighted_homogeneous_iff_diophantine_approximation_bounds_3, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem generator_is_integral (l : Fin 2) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_submodule_add_subgroup p n) 1 m (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (mem_weighted_homogeneous_iff_diophantine_approximation_bounds_3 p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = 0 := by
      simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def algHom_of_matrix (B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) :=
  aeval fun v => (valuation_weight_filtration.base_tag_true B (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) v.1.1).coeff v.1.2

variable {p n}

theorem matrix_action_coeff_extraction (B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (v : tree_node_tree_pullback_submodule (const_dep_two n)) :
    algHom_of_matrix p n B (X v) = (valuation_weight_filtration.base_tag_true B (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) v.1.1).coeff v.1.2 := by
  rw [algHom_of_matrix, aeval_X]

theorem generator_coeff_at_j (l : Fin 2) {j : ℕ} (h : j < n) :
    (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dif_pos h

theorem matrix_action_comp_mul (B C : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    (algHom_of_matrix p n B).comp (algHom_of_matrix p n C) = algHom_of_matrix p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, matrix_action_coeff_extraction, matrix_action_coeff_extraction, ← valuation_weight_filtration.matrix_apply_mul]
  have is_unit_preserved_under_ring_map : algHom_of_matrix p n B ((valuation_weight_filtration.base_tag_true C (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (algHom_of_matrix p n B : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))
        (valuation_weight_filtration.base_tag_true C (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [is_unit_preserved_under_ring_map, valuation_weight_filtration.matrix_apply_map_commute]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
          (algHom_of_matrix p n B : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))
        (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i)) =
      WittVector.truncate n (valuation_weight_filtration.base_tag_true B (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        generator_coeff_at_j i j.2]
    exact matrix_action_coeff_extraction B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
      (valuation_weight_filtration.matrix_apply_truncate_congruence C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem algHom_of_matrix_one : algHom_of_matrix p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
    AlgHom.id (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [matrix_action_coeff_extraction, valuation_weight_filtration.mulVec_one_x, AlgHom.id_apply, generator_coeff_at_j v.1.1 v.2]
  rfl

theorem matrix_action_injective {B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))}
    (hB : IsUnit B.det) :
    Function.Injective (algHom_of_matrix p n B) := by
  have h : (algHom_of_matrix p n B⁻¹).comp (algHom_of_matrix p n B) =
      AlgHom.id (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) := by
    rw [matrix_action_comp_mul, Matrix.mul_nonsing_inv _ hB, algHom_of_matrix_one]
  exact Function.LeftInverse.injective (g := algHom_of_matrix p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem matrix_action_preserves_filter (B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (v : tree_node_tree_pullback_submodule (const_dep_two n)) :
    (valuation_weight_filtration.base_tag_true B (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) v.1.1).coeff v.1.2 ∈
      (weighted_homogeneous_submodule_add_subgroup p n).F (weighted_degree_map_diophantine_approximation_bounds_3 p n v) := by
  have h := valuation_weight_filtration.coeff_in_filter_scaled.base_tag_true (algebraMap_in_filtration_zero_diophantine_approximation_bounds_3 p n) B
    (fun i => generator_is_integral p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem monomial_weighted_homogeneous_liouville_witt_cardinality
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (a : grid_index_type (const_dep_two n)) (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    IsWeightedHomogeneous (weighted_degree_map_diophantine_approximation_bounds_3 p n) (algHom_of_matrix p n B (monomial a c))
      (Finsupp.weight (weighted_degree_map_diophantine_approximation_bounds_3 p n) a) := by
  have H_product_rule := IsWeightedHomogeneous.prod a.support
    (fun v => (valuation_weight_filtration.base_tag_true B (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • weighted_degree_map_diophantine_approximation_bounds_3 p n v)
    fun v _ => ((mem_weighted_homogeneous_iff_diophantine_approximation_bounds_3 p n).1 (matrix_action_preserves_filter B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (weighted_degree_map_diophantine_approximation_bounds_3 p n) c).mul H_product_rule
  rw [zero_add] at h
  rw [algHom_of_matrix, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem matrix_action_preserves_ball (B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) {γ : ℝ}
    {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)} (hQ : Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) :
    algHom_of_matrix p n B Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have total_coeff_degree : field_extension_degree p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := mem_filtration_from_scaled_ball p n
    ((mem_weighted_homogeneous_iff_diophantine_approximation_bounds_3 p n).2 (monomial_weighted_homogeneous_liouville_witt_cardinality B a (Q.coeff a)))
  rwa [← monomial_weight_scaling_liouville_witt_cardinality, total_coeff_degree] at h

theorem matrix_action_eval_commutes (B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    (algHom_of_matrix p n B).comp
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0)) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n)
          (fun _ => valuation_weight_filtration.base_tag_true B (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [generator_coeff_at_j 0 w.2]
  exact matrix_action_coeff_extraction B _

theorem matrix_action_on_zero_generator (B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    valuation_weight_filtration.base_tag_true B (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 0 = witt_vector_pair_product p n (B 0 0) (B 0 1) := by
  simp only [valuation_weight_filtration.base_tag_true, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, valuation_weight_filtration.card_le_pow_self, witt_vector_pair_product]

theorem matrix_action_preserves_norm_bound (B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) {t : ℝ}
    {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)}
    (hQ : Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0) t) :
    algHom_of_matrix p n B Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n (B 0 0) (B 0 1)) t := by
  have hle : ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0) t ≤
      (ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n (B 0 0) (B 0 1)) t).comap
          (algHom_of_matrix p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (matrix_action_eval_commutes (n := n) B) P
    rw [AlgHom.comp_apply, matrix_action_on_zero_generator] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem witt_frobenius_extension_property_theorem : injective_automorphism_existence := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨algHom_of_matrix p n B, matrix_action_injective hB, fun γ Q hQ => matrix_action_preserves_ball B hQ,
    fun t Q hQ => matrix_action_preserves_norm_bound B hQ⟩

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
