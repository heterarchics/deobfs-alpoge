import Proofs.valuation_eval_homomorphism
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial NumberField _root_.diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
  witt_vector_height_assembly.auxiliary_vanishing_and_main_results witt_vector_height_assembly.auxiliary_vanishing_and_main_results.valuation_evaluation_growth
open Fintype (card)

theorem model_existence_from_structure (lift_poly_with_tau_coefficients : auxiliary_vanishing_and_main_results.algebraic_independence_extension_property) (relation : auxiliary_vanishing_and_main_results.polynomial_nonvanishing_bound_algebraic_independence_height_bounds_2)
    (model : auxiliary_vanishing_and_main_results.schanuel_consequence_from_transfer) :
    main_implication_statement_witt_vector_approximation_2 := by
  intro hlift h_generic hcover a G G' reduce_polynomial_identity_to_S hquot h_jacobian_val_bounds hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι h_rho hρ
    het hx0 hnd
  obtain ⟨h_growth_axioms, h_sub_ne_zero⟩ := reduce_polynomial_identity_to_S
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_lifted_bound, hind⟩ := lift_poly_with_tau_coefficients hlift F γ ι s c e ρ x het
  have subst_commute := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.vanishes_under_algebra_map_substitution _ c ρ x' h_lifted_bound
  obtain ⟨γ', _, c', j, θ, W, B, A, h_sym, hθ, hW, hB, hA, h_nat_degree_bound, h_prod_bound_2⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ subst_commute hind
  dsimp only at h_prod_bound_2
  obtain ⟨eval_nonzero, exists_orthogonal_nilpotent_element, h_orthogonal, hBA⟩ := h_prod_bound_2
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_comp_eq_2 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x' P) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P := by
    intro P
    have h := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.mixed_eval_in_A_and_val_commutes z hF c x' hxA P
    rwa [hvx] at h
  have h_aeval_eq_4 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x' P := by
    intro P
    rw [auxiliary_vanishing_and_main_results.valuation_evaluation_growth.eval_rename_composition_valuation_evaluation_growth, Function.comp_assoc, h_sym.1]
  have kernel_nonzero : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P ≠ 0 →
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_aeval_eq_4] at h0
    apply hP
    rw [← (hspec P).2, h0, auxiliary_vanishing_and_main_results.valuation_evaluation_growth.val_zero_gray_code_binary_enumeration_2]
  have h_log_height_nonneg : ∀ l, x' l ≠ 0 :=
      fun l h0 => hx0 l (by rw [← (hx l).2, h0, auxiliary_vanishing_and_main_results.valuation_evaluation_growth.val_zero_gray_code_binary_enumeration_2])
  set g₁ := G g + a + g with hg₁
  have h_thousand_le := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.nonstrict_growth h_growth_axioms g
  have h_iterate_bound_6 : g₁ ≤ G^[2] g := by
    have h := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.grow_cubic_lower_bound h_growth_axioms (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h_sym.2.1
    omega
  obtain ⟨Φ, _, 𝓜, injective_power_product_identity, co, sym, model_condition, -, existence_special_eigenvector, h_eigenvector, huniv⟩ :=
      model h_generic hcover a G h_growth_axioms hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by omega) hθ) (auxiliary_vanishing_and_main_results.valuation_evaluation_growth.poly_height_le_mono (by omega) hW)
            (auxiliary_vanishing_and_main_results.valuation_evaluation_growth.poly_height_le_mono (by omega) hB)
    (fun l => auxiliary_vanishing_and_main_results.valuation_evaluation_growth.poly_height_le_mono (by omega) (hA l)) h_nat_degree_bound hind h_log_height_nonneg
    (fun f => ⟨height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (hnd f).1 _),
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
          (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (hnd f).2.1 _),
              kernel_nonzero _ (hnd f).2.2.1,
          kernel_nonzero _ (hnd f).2.2.2⟩)
    eval_nonzero exists_orthogonal_nilpotent_element h_orthogonal hBA
  set N := G^[4] g₁ with hN
  have n_le_iterate : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact auxiliary_vanishing_and_main_results.valuation_evaluation_growth.iterate_monotone_in_index h_growth_axioms le_rfl h_iterate_bound_6
  have is_match_at : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (auxiliary_vanishing_and_main_results.valuation_evaluation_growth.iterate_monotone_in_index h_growth_axioms hi le_rfl).trans (h_sub_ne_zero g)
  have g_le_n : G g ≤ N := by
    have h := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.iterate_monotone_in_index h_growth_axioms (i := 1) (j := 4)
        (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have h_derivation_bounds : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact is_match_at 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg
      fun k _ => auxiliary_vanishing_and_main_results.valuation_evaluation_growth.height_nonneg_valuation_evaluation_and_growth_bounds (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h_sym.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_sym.2.1) (by positivity)
  by_cases h_analytic_2 : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : height_bound_framework_3.recursive_height_bound_chain.subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply existence_special_eigenvector.1.ne_zero
      rw [← auxiliary_vanishing_and_main_results.valuation_evaluation_growth.subst_then_aeval_eq_eval, h0, map_zero]
    have h_homogeneous_in_set : aeval (x ∘ e) (height_bound_framework_3.recursive_height_bound_chain.subst c' 𝓜.dl) = 0 := by
      rw [auxiliary_vanishing_and_main_results.valuation_evaluation_growth.aeval_subst_equals_eval_same_field]
      exact h_analytic_2
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) model_condition.2.2.2.1 hsub h_homogeneous_in_set
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (auxiliary_vanishing_and_main_results.valuation_evaluation_growth.growth_function_lower_bound_valuation_evaluation_growth h_growth_axioms (by omega) (g_le_n.trans n_le_iterate)).trans h_derivation_bounds
    refine auxiliary_vanishing_and_main_results.valuation_evaluation_growth.rational_predicate_monotone hrel (n_le_iterate.trans (is_match_at 6 (by omega))) ?_
    have := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.real_inequality_growth (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_g_le_g_prime_2 : G g ≤ G' g := by
    have h := is_match_at 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_exists_split : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, main_estimates_and_descent g h ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x h = 0 ∧
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, height_bound_with_discriminant_height_and_lattice_definitions, hh'⟩ := h_exists_split
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, laurent_bound⟩ := h_jacobian_val_bounds g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh subst_commute
    rw [auxiliary_vanishing_and_main_results.valuation_evaluation_growth.subst_then_aeval_eq_eval c x' h] at laurent_bound
    have hrel := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.approximation_from_vanishing_polynomial relation z hF e c P hP hP0 x' x hx
        (hspec h).1 hh'
      (by rw [(hspec h).2, height_bound_with_discriminant_height_and_lattice_definitions]) laurent_bound
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.nonstrict_growth h_growth_axioms (G g); omega)
      (is_match_at 2 (by omega))
    refine auxiliary_vanishing_and_main_results.valuation_evaluation_growth.rational_predicate_monotone hrel h_g_le_g_prime_2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h_exists_split
    obtain ⟨h_eval_in_a_3, h_eval_sum_in_a⟩ := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.mixed_eval_in_A_and_val_commutes z hF c' (x' ∘ e)
        (fun i => hxA _) 𝓜.dl
    rw [h_comp_eq_2] at h_eval_sum_in_a
    obtain ⟨h_embed_in_ring, h_eval_in_a⟩ := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.mixed_eval_in_A_and_val_commutes z hF c' x' hxA θ
    rw [hvx] at h_eval_in_a
    have injective_power_product : ∀ f, injective_power_product_identity f ∈ z.A ∧
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' (x ∘ e) 𝓜.dl * z.val (injective_power_product_identity f) = polynomial_eval_via_hom c' (x ∘ e)
            (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_eval_in_a_2, h_intro_19⟩ := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.poly_eval_in_A_and_val_commutes z hF c' (x' ∘ e)
          (fun i => hxA _) h_embed_in_ring (𝓜.el f)
      rw [h_comp_eq_2, h_eval_in_a] at h_intro_19
      have hinv : (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_eval_in_a_3 (by rw [h_eval_sum_in_a]; exact h_analytic_2)
      have hmem : injective_power_product_identity f ∈ z.A := by
        have h := existence_special_eigenvector.2.2 f
        have hq : injective_power_product_identity f = (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            polynomial_eval_via_hom (algebraMap F K ∘ c') (x' ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c')
                x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ existence_special_eigenvector.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_eval_in_a_2
      refine ⟨hmem, ?_⟩
      rw [← h_eval_sum_in_a, ← auxiliary_vanishing_and_main_results.valuation_evaluation_growth.val_mul_degree_bound z h_eval_in_a_3 hmem, existence_special_eigenvector.2.2 f, h_intro_19]
    have hWx : polynomial_eval_via_hom c' (x ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_poly_eval_in_a⟩ := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.poly_eval_in_A_and_val_commutes z hF c' (x' ∘ e)
          (fun i => hxA _) h_embed_in_ring 𝓜.W
      rw [h_comp_eq_2, h_eval_in_a, existence_special_eigenvector.2.1, auxiliary_vanishing_and_main_results.valuation_evaluation_growth.val_zero_gray_code_binary_enumeration_2] at h_poly_eval_in_a
      exact h_poly_eval_in_a.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x θ,
        fun f => z.val (injective_power_product_identity f),
      co, sym, ⟨h_sym.1, h_sym.2.1.trans h_g_le_g_prime_2, fun k => (h_sym.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_g_le_g_prime_2) (by positivity))⟩,
      auxiliary_vanishing_and_main_results.valuation_evaluation_growth.ideal_bound_monotone (n_le_iterate.trans (is_match_at 6 (by omega))) model_condition,
          ⟨isUnit_iff_ne_zero.mpr h_analytic_2, hWx, fun f => (injective_power_product f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show injective_power_product_identity (co l) = x' l from congrFun h_eigenvector l, (hx l).2]
    · intro f
      have hq := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.algebraic_independence_bound_valuation_evaluation_growth c' x e θ (𝓜.el f) 𝓜.dl
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 g_le_n hθ)
          (model_condition.2.2.2.2.2.1 f)
        model_condition.2.2.2.1 h_analytic_2 (injective_power_product f).2
      have h_approx_bound_7 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_approx_bound_7
      simp only [Sum.elim_inl, Sum.elim_inr] at h_approx_bound_7
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (auxiliary_vanishing_and_main_results.valuation_evaluation_growth.grow_cubic_lower_bound h_growth_axioms N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.iterate_monotone_in_index h_growth_axioms (i := 2) (j := 2) le_rfl n_le_iterate
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_growth_axioms.1 hsq) h
      have h_quadratic_form_lattice_bounds : G g ≤ G^[8] g := by
        have h := auxiliary_vanishing_and_main_results.valuation_evaluation_growth.iterate_monotone_in_index h_growth_axioms (i := 1) (j := 8)
            (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have filtered_filtration : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_sub_ne_zero g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (auxiliary_vanishing_and_main_results.valuation_evaluation_growth.growth_function_lower_bound_valuation_evaluation_growth h_growth_axioms (by omega) h_quadratic_form_lattice_bounds).trans filtered_filtration
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg
          fun l _ => auxiliary_vanishing_and_main_results.valuation_evaluation_growth.height_nonneg_valuation_evaluation_and_growth_bounds _
      rw [← add_assoc] at h_approx_bound_7
      exact h_approx_bound_7.trans (auxiliary_vanishing_and_main_results.valuation_evaluation_growth.real_inequality_growth hS hX hC hM)
    · intro S _ c'' T Θ v' h_t_mem_invariant h_witt_cond
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_t_mem_invariant h_witt_cond
      refine ⟨h1, fun f => ?_, fun h hh height_bound_with_discriminant_height_and_lattice_definitions => ?_⟩
      · simpa only [auxiliary_vanishing_and_main_results.valuation_evaluation_growth.eval_rename_composition_valuation_evaluation_growth] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_aeval_eq_4]; exact h_exists_split h hh height_bound_with_discriminant_height_and_lattice_definitions)
        rwa [auxiliary_vanishing_and_main_results.valuation_evaluation_growth.eval_rename_composition_valuation_evaluation_growth] at h4

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
