import Proofs.polynomial_lift_evaluation
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results.growth_function_lower_bounds
open bounded_height_framework witt_vector_height_assembly.step_finite_decomposition

theorem normalized_log_height_nonneg_number_field_log_height_bounds {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem iterate_lower_bound_growth_function_lower_bounds_2 {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem nonstrict_growth {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (iterate_lower_bound_growth_function_lower_bounds_2 hG b)

theorem bound_sq {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (iterate_lower_bound_growth_function_lower_bounds_2 hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_monotone_growth_function_lower_bounds_2 {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (nonstrict_growth hG _))

theorem parameter_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem real_scaling_inequality {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have boolean_component_weight : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results.growth_function_lower_bounds

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.auxiliary_vanishing_and_main_results witt_vector_height_assembly.auxiliary_vanishing_and_main_results.growth_function_lower_bounds
  witt_vector_height_assembly.auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds _root_.diophantine_approximation_height_bounds
open Fintype (card)

theorem relation_derivative_factor_implies_conclusion (relation : auxiliary_vanishing_and_main_results.inductive_step_property_auxiliary_vanishing_and_main_results) (derivative : auxiliary_vanishing_and_main_results.auxiliary_divisor_statement)
    (factor : auxiliary_vanishing_and_main_results.irreducible_factor_evaluation) :
    intermediate_field_evaluation := by
  intro a G G' reduce_polynomial_identity_to_S hquot h_jacobian_val_bounds eval_depth_eq g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := reduce_polynomial_identity_to_S.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have size_bound : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu boolean_component_weight => (hB i).symm ▸ auxiliary_vanishing_and_main_results.growth_function_lower_bounds.bound_sq hG hu boolean_component_weight
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g :=
      fun h => auxiliary_vanishing_and_main_results.growth_function_lower_bounds.iterate_monotone_growth_function_lower_bounds_2 hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => auxiliary_vanishing_and_main_results.growth_function_lower_bounds.normalized_log_height_nonneg_number_field_log_height_bounds (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG h_jacobian_val_bounds g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, h_derivative, hxl⟩ :=
      derivative s F K ι (height_bound_framework_3.recursive_height_bound_chain.subst c P) x (x ∘ e) hP0 hind hPx
  have w_integral_x : (height_bound_framework_3.recursive_height_bound_chain.subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.total_degree_bound_under_linear_substitution _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have h_total_degree_le : V.totalDegree ≤ G^[2] g := (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.divisor_total_degree_leq hP0
      hVW).trans w_integral_x
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have h_coeff_bound_5 : ∀ α, ht ((height_bound_framework_3.recursive_height_bound_chain.subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.subst_eq_eval_tau_hom,
        auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.coeff_of_eval_tau_hom]
    exact hquot _ F γ c _ ⟨_, 1, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_equiv_coeff_preserves_property
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves hPb Sum.swap) α,
        auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.degree_one_is_any _, by simp,
      by simp⟩
  have h_result_2 := eval_depth_eq (G^[2] g) F (ι ⊕ Option (Fin s)) (height_bound_framework_3.recursive_height_bound_chain.subst c P) V _ hcard
      hP0 w_integral_x h_coeff_bound_5 hVW hV1
  set h_total_degree_bound_2 : K := ∑ l, (μ l : K) * x l with h_nonneg_13
  have h_aeval_eval_elim : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim h_total_degree_bound_2 (x ∘ e)) (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_eliminate_index_vars_field μ R) =
          aeval (auxiliary_vanishing_and_main_results.evaluation_map_with_auxiliary μ x (x ∘ e)) R := by
    intro R
    rw [auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_eliminate_index_vars_field, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [auxiliary_vanishing_and_main_results.evaluation_map_with_auxiliary, h_nonneg_13]
  set V₁ := auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_eliminate_index_vars_field μ V with hV₁
  have h_aeval_zero : aeval (fun o : Option (Fin s) => o.elim h_total_degree_bound_2 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, h_aeval_eval_elim]; exact hVx
  have h_v1_ne_zero : V₁ ≠ 0 := by
    intro h0
    apply h_derivative
    rw [← h_aeval_eval_elim, ← auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.pderiv_none_commutes_with_substitution, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, h_v2, h_v2_prop, factor_result_4, moller_character_formula, exists_orthogonal_nilpotent_element⟩ := factor s F K V₁ h_total_degree_bound_2 (x ∘ e) h_v1_ne_zero hind h_aeval_zero
  have h_total_degree_2 : V₁.totalDegree ≤ G^[2] g := (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.total_degree_nonincreasing_under_substitution μ
      V).trans h_total_degree_le
  have h_degree_bound_4 : V₂.totalDegree ≤ G^[2] g := (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.divisor_total_degree_leq h_v1_ne_zero
      h_v2).trans h_total_degree_2
  have h2 : 2 ≤ G^[2] g :=
      by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (auxiliary_vanishing_and_main_results.growth_function_lower_bounds.nonstrict_growth hG _)
  have h_witness_29 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), main_estimates_and_descent (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
        (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
            MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)
    · refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height ?_
      simpa using (hμ l).trans (w_integral_x.trans Nat.lt_two_pow_self.le)
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)
  have h_bounded_height_number_field : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, main_estimates_and_descent m R →
      main_estimates_and_descent (m + m * G^[2] g) (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.aeval_substitution_alg_hom μ R) :=
          fun hR => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.aeval_polynomial_norm_height_bounds hR _ h_witness_29
  have coeff_degree_bound : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have h_v_eq_subst : V₁ = auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom
        (fun α : V.support => V.coeff α)
            (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.aeval_substitution_alg_hom μ (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.lift_poly_with_tau_coefficients V id)) := by
      rw [auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_elim_commutes_with_substitution,
          auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_lift_recovers_Q V id _ (fun _ => rfl)]
    rw [h_v_eq_subst, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.coeff_of_eval_tau_hom]
    exact hquot _ F V.support _ _ ⟨_, 1, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_equiv_coeff_preserves_property
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (h_bounded_height_number_field
          (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.lift_poly_degree_bound V id)) Sum.swap) β,
              auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.degree_one_is_any _, by simp, by simp⟩
  have h_antidiag_card_bound : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at moller_character_formula exists_orthogonal_nilpotent_element
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero moller_character_formula.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨h_poly, poly_exists, mv_poly_existence⟩ : ∃ h_poly : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
          auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c' h_poly = V ∧
          main_estimates_and_descent (V.totalDegree + 1 + V.support.card) h_poly :=
    ⟨auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.lift_poly_with_tau_coefficients V
        fun α => Sum.inr (Sum.inl α), auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_lift_recovers_Q _ _ _
            fun _ => rfl,
        auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.lift_poly_degree_bound _ _⟩
  obtain ⟨W₂, h_poly_exists, h_poly_exists_2⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), W₂.map
          (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c').toRingHom =
        optionEquivLeft F (Fin s) V₂ ∧ bounded_univariate_poly_of_mv (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.mv_to_poly_equiv (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.lift_poly_with_tau_coefficients V₂
        fun β => Sum.inr (Sum.inr β)), by
        rw [auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.option_poly_map_commutes, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_lift_recovers_Q
            V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.option_poly_degree_preservation (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.lift_poly_degree_bound _
          _)⟩
  have hℓ : auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin
      s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← h_poly_exists, Polynomial.coeff_map]; rfl
  have nonneg_l : auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨germ_at_zero, h_poly_exists_3, h_extra_bound_2⟩ : ∃ germ_at_zero : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), germ_at_zero.map
          (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c').toRingHom =
        optionEquivLeft F (Fin s) (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_eliminate_index_vars_field μ (pderiv (Sum.inr none) V)) ∧
          bounded_univariate_poly_of_mv (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) germ_at_zero :=
    ⟨auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.mv_to_poly_equiv (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.aeval_substitution_alg_hom μ (pderiv (Sum.inr
        (Sum.inr none)) h_poly)),
      by rw [auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.option_poly_map_commutes, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_elim_commutes_with_substitution,
           ← auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.pderiv_commutes_with_substitution_polynomial_lift_degree_substitution_bounds, poly_exists],
      auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.option_poly_degree_preservation (h_bounded_height_number_field
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.degree_pderiv mv_poly_existence _))⟩
  have hA : ∀ l, ∃ poly_map_def : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      poly_map_def.map (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c').toRingHom =
        optionEquivLeft F (Fin s) (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_eliminate_index_vars_field μ (-pderiv (Sum.inl l) V)) ∧
          bounded_univariate_poly_of_mv (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) poly_map_def := fun l =>
    ⟨auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.mv_to_poly_equiv (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.aeval_substitution_alg_hom μ (-pderiv (Sum.inr
        (Sum.inl l)) h_poly)),
      by rw [auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.option_poly_map_commutes, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_elim_commutes_with_substitution,
           map_neg, ← auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.pderiv_commutes_with_substitution_polynomial_lift_degree_substitution_bounds, poly_exists],
      auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.option_poly_degree_preservation (h_bounded_height_number_field
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.neg_preserves_height_bound
              (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.degree_pderiv mv_poly_existence _)))⟩
  choose poly_map_def h_choice_6 prod_in_weight_submodule using hA
  have he := auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.witt_poly_eval_factorization c' (x ∘ e)
  have bounded_integral_power_and_root : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      polynomial_eval_via_hom (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c').toRingHom).eval₂ (aeval (x ∘
            e)).toRingHom y := by
    intro q y
    rw [polynomial_eval_via_hom, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ), (q.map (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k
            =
          polynomial_eval_via_hom (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [bounded_integral_power_and_root, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have h_split_eval_ne_zero : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => nonneg_l (hind (h.trans (map_zero _).symm))
  have homogeneous_scaling_identity : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ), (q.map (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c').toRingHom).natDegree ≤ D →
        polynomial_eval_via_hom (algebraMap F K ∘ c') (x ∘ e)
            (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_total_degree_bound_2)
          (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.loc_scale (W₂.coeff (d + 1)) D q) =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * polynomial_eval_via_hom
            (algebraMap F K ∘ c')
            (x ∘ e) h_total_degree_bound_2 q := by
    intro q D hD
    rw [polynomial_eval_via_hom, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval2_scaled_polynomial_expansion, hsum q h_total_degree_bound_2 D hD]
  have h_special_eigvec : polynomial_eval_via_hom (algebraMap F K ∘ c') (x ∘ e) h_total_degree_bound_2 germ_at_zero =
      aeval (auxiliary_vanishing_and_main_results.evaluation_map_with_auxiliary μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [bounded_integral_power_and_root, h_poly_exists_3, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval2_option_equiv_left_aeval, h_aeval_eval_elim]
  have hAv : ∀ l, polynomial_eval_via_hom (algebraMap F K ∘ c') (x ∘ e) h_total_degree_bound_2 (poly_map_def l) =
      -aeval (auxiliary_vanishing_and_main_results.evaluation_map_with_auxiliary μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [bounded_integral_power_and_root, h_choice_6, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval2_option_equiv_left_aeval, h_aeval_eval_elim, map_neg]
  have eval_composed_eq_zero : polynomial_eval_via_hom (algebraMap F K ∘ c') (x ∘ e) h_total_degree_bound_2 W₂ = 0 := by
    rw [bounded_integral_power_and_root, h_poly_exists, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval2_option_equiv_left_aeval]
    exact factor_result_4
  have scale_step_degree : (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.loc_scale (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le
              (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.scaled_polynomial_degree_bound _ d W₂))
  have degree_eq_d1 : (Polynomial.X ^ (d + 1) + auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.loc_scale (W₂.coeff (d + 1)) d
      W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have aeval_sum_elim_eq : polynomial_eval_via_hom (algebraMap F K ∘ c') (x ∘ e)
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_total_degree_bound_2)
      (Polynomial.X ^ (d + 1) + auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.loc_scale (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ h_total_degree_bound_2 (d + 1) (by rw [h_poly_exists, hQ₂])
    rw [eval_composed_eq_zero, Finset.sum_range_succ] at h1
    rw [polynomial_eval_via_hom, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval2_scaled_polynomial_expansion]
    linear_combination (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_total_degree_bound_2 := by
    rw [map_mul, map_sum, h_nonneg_13]
    congr 1
    · simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, eval₂_rename, Sum.elim_comp_map]
    · simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  have hBD : (germ_at_zero.map (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (h_extra_bound_2.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((poly_map_def l).map (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.eval_tau_vars_as_algebra_hom c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((prod_in_weight_submodule l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu boolean_component_weight => hij ▸ (hB _).symm ▸ auxiliary_vanishing_and_main_results.growth_function_lower_bounds.bound_sq hG hu boolean_component_weight
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (reduce_polynomial_identity_to_S.2 g)
  have h_in_span : V.support.card ≤ G^[3] g := by
    refine (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.support_card_bound_substitution_evaluation_and_degree_bounds V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (auxiliary_vanishing_and_main_results.growth_function_lower_bounds.iterate_lower_bound_growth_function_lower_bounds_2 hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_support_card_bound : V₂.support.card ≤ G^[3] g := by
    refine (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.support_card_bound_substitution_evaluation_and_degree_bounds V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (auxiliary_vanishing_and_main_results.growth_function_lower_bounds.iterate_lower_bound_growth_function_lower_bounds_2 hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have h_sq_le_pow4 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h_total_degree_le.trans h23) h_in_span
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h_degree_bound_4.trans h23) h_support_card_bound
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with n_one_def
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with r_le_a_n
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have reduction_coordinate_height_dichotomy := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with hd_def
  have h_sum_bound_13 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have h_coeff_bound_8 : main_estimates_and_descent D (W₂.coeff (d + 1)) := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
      (by omega) (h_poly_exists_2.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.loc_scale (W₂.coeff (d + 1)) d W₂,
    auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.loc_scale (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) germ_at_zero,
    fun l => auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.loc_scale (W₂.coeff (d + 1))
        (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) (poly_map_def l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add scale_step_degree, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨aeval_sum_elim_eq, auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.nonvanishing_criterion c' (x ∘ e) h_total_degree_bound_2 _ (d + 1) _ degree_eq_d1 nonneg_l exists_orthogonal_nilpotent_element,
        ?_, fun l => ?_⟩
    · rw [homogeneous_scaling_identity germ_at_zero _ hBD, h_special_eigvec]
      exact mul_ne_zero (pow_ne_zero _ h_split_eval_ne_zero) h_derivative
    · rw [homogeneous_scaling_identity germ_at_zero _ hBD, homogeneous_scaling_identity (poly_map_def l) _ (hAD l), h_special_eigvec, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) h_in_span h_support_card_bound
    have h_g4_le_a : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans h_g4_le_a) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (h_result_2 α).trans ((auxiliary_vanishing_and_main_results.growth_function_lower_bounds.real_scaling_inequality (u := G (G^[2] g)) (v := G (G^[2] g)) hX
          le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have h_coeff_sum_bound : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have h_coeff_bound_11 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (coeff_degree_bound β).trans ((auxiliary_vanishing_and_main_results.growth_function_lower_bounds.real_scaling_inequality hX h_coeff_sum_bound).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ h_sq_le_pow4
        omega
      have boolean_component_weight : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (h_in_span.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu boolean_component_weight
    have h_coeff_bound_3 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (eval_depth_eq (G^[2] g) F (Option (Fin s)) V₁ V₂ _ h_antidiag_card_bound h_v1_ne_zero h_total_degree_2 h_coeff_bound_11 h_v2 h_v2_prop
          β).trans
        ((auxiliary_vanishing_and_main_results.growth_function_lower_bounds.real_scaling_inequality (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have h_iterate_mono : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (reduce_polynomial_identity_to_S.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => auxiliary_vanishing_and_main_results.growth_function_lower_bounds.normalized_log_height_nonneg_number_field_log_height_bounds (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (auxiliary_vanishing_and_main_results.growth_function_lower_bounds.nonstrict_growth hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ h_iterate_mono
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans h_iterate_mono)
    · exact (h_coeff_bound_3 β).trans h_iterate_mono
  · have log_height_bound : ∀ l ∈ (Finset.univ : Finset ι), main_estimates_and_descent (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height
          (by simpa using (hμ l).trans (w_integral_x.trans Nat.lt_two_pow_self.le)))
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)
    refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 ?_ (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (h_poly_exists_2.2 (d + 1)) (Sum.map id e))
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds Finset.univ _ log_height_bound))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((auxiliary_vanishing_and_main_results.growth_function_lower_bounds.parameter_lower_bound hG g).trans (hmono (i := 1)
        (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) h_sq_le_pow4 ha4
    have reduction_coordinate_height_dichotomy := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) reduction_coordinate_height_dichotomy) (by norm_num)
  · have iterated_deriv_eq : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans h_degree_bound_4
    refine auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.poly_height_le_mono
        (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.degree_bound_add_monomial
      (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.degree_bound_composition_polynomial_lift_degree_substitution_bounds (D := d) h_poly_exists_2 (h_poly_exists_2.2 (d + 1))) (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.poly_height_le_mono
      (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.degree_bound_composition_polynomial_lift_degree_substitution_bounds
          (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.poly_height_le_mono h_extra_bound_2 (by omega)) h_coeff_bound_8) h_sum_bound_13
  · exact fun l => auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.poly_height_le_mono
        (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.degree_bound_composition_polynomial_lift_degree_substitution_bounds
        (auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds.poly_height_le_mono (prod_in_weight_submodule l) (by omega)) h_coeff_bound_8) h_sum_bound_13

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
