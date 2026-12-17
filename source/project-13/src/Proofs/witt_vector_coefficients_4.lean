import Proofs.teichmuller_witt_eval
import Proofs.finsupp_weight_frobenius
import Proofs.witt_vector_weight
import Proofs.witt_ideal_membership

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 zero_label sum_lo_sq_times def_witt_binomial_series modified_weight_function_witt_vector_weight_filtration specialized_aeval witt_vector_indeterminate def_witt_algebra_eval_map constant_degree_element teichmuller_lift_inl_eq_constant witt_poly_at_twisted_zeta_equals_one_plus_frobenius witt_poly_agrees_on_inr_inr
  truncate_witt_product_eq_one
  witt_poly_at_constant_bound_variable_is_one witt_poly_at_other_variable_is_identity witt_frobenius_zeroth_coeff_zero)

namespace witt_vector_eval_scaling

variable {ι : Type} {s : ℕ}

theorem eval2_weighted_scaling_identity {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S)
    (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : index_type_v1 ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt zero_label ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (weighted_homogenization_diophantine_approximation_main_9 (s := s) w E U) := by
  classical
  have h1 : pt zero_label * b 1 = 1 := by rw [mul_comm, ← pow_one (pt zero_label), hb]
  have hu : IsUnit (pt zero_label) := ⟨⟨pt zero_label, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [weighted_homogenization_diophantine_approximation_main_9, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt zero_label ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt zero_label ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt zero_label ^ (E - Finsupp.weight w a) * pt zero_label ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt zero_label ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X,
      eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem witt_vector_map_C_comp (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _

end witt_vector_eval_scaling

open witt_vector_eval_scaling in
theorem witt_coefficient_formula_via_eval2 : witt_vector_eval_scaling := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have pred_trace : ∀ x y : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply pred_trace
    have h_sum_elim_eq : ∀ l : ι, WittVector.truncate n
        (WittVector.map (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
        (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l)) =
        WittVector.truncate n (modified_weight_function_witt_vector_weight_filtration (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl l)) *
          WittVector.truncate n (def_witt_binomial_series (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (sum_lo_sq_times n k τ l)) := by
      intro l
      rw [← map_mul, teichmuller_lift_inl_eq_constant]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [teichm_ller_lift, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, def_witt_algebra_eval_map, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map
          (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
          (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n
                (modified_weight_function_witt_vector_weight_filtration (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl l)) *
              WittVector.truncate n (def_witt_binomial_series (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (sum_lo_sq_times n k τ l)))
                  (ρ i) := by
          rw [eval_witt_polynomial_diophantine_approximation_main_9, eval₂_comp_left, eval₂_comp_left, witt_vector_map_C_comp]
          simp only [Function.comp_def, h_sum_elim_eq]
      _ = WittVector.truncate n (def_witt_binomial_series (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ modified_weight_function_witt_vector_weight_filtration (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
              (weighted_homogenization_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (E i) (ρ i)) :=
          eval2_weighted_scaling_identity _ (sum_lo_sq_times n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
            (fun ceil_t_pow => WittVector.truncate n (def_witt_binomial_series p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ceil_t_pow))
            (fun ceil_t_pow => by
              simp only [Function.comp_apply, witt_poly_at_twisted_zeta_equals_one_plus_frobenius]
              exact truncate_witt_product_eq_one p n hn ceil_t_pow)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n))).coeff
        m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n))).coeff m = 0 ∨
        (witt_vector_indeterminate (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (witt_frobenius_zeroth_coeff_zero p _ n)
      · exact Or.inl (h1 m h)
    have is_unit_preserved_under_ring_map : ∀ l : index_type_v1 ι Unit s, WittVector.map (specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom
        (teichm_ller_lift p (fun _ : index_type_v1 ι Unit s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) = modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [teichmuller_lift_inl_eq_constant]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [teichm_ller_lift, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact witt_poly_at_other_variable_is_identity _ n hn _ (fun h => by
            have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n) => v.1.1) h
            simp [zero_label, constant_degree_element] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + witt_vector_indeterminate p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd),
            AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [teichm_ller_lift, witt_vector_indeterminate, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact witt_poly_at_constant_bound_variable_is_one _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact witt_poly_at_other_variable_is_identity _ n hn _ (fun h => by
              have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n) => v.1.2) h
              simp [constant_degree_element] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [witt_poly_agrees_on_inr_inr]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [teichm_ller_lift, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact witt_poly_at_other_variable_is_identity _ n hn _ (fun h => by
            have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n) => v.1.1) h
            simp [zero_label, constant_degree_element] at this)
        · rw [dif_neg hm, map_zero]
    have hr : eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : index_type_v1 ι Unit s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (weighted_homogenization_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (E i) (ρ i)) := rfl
    have hc : specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn
        ((eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom
          (eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_vector_map_C_comp]
    simp only [Function.comp_def, is_unit_preserved_under_ring_map]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5.graded_weight_subalgebra

namespace Witt_coefficient_divisibility_bound

theorem witt_vector_coefficient_identity_witt_vector_teichmuller_coefficients {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_subalgebra_def (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ) 0 m
      (WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (fun _ : bounded_height_framework.E.diophantine_approximation_main_5.index_type_v1 ι Unit s => n)) c) := by
  have hk : ∀ x : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (fun _ : bounded_height_framework.E.diophantine_approximation_main_5.index_type_v1 ι Unit s => n)) x ∈
      (filtered_subalgebra_def (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact valuation_weight_filtration.coeff_in_filter_scaled.card_le_pow_self hk c

end Witt_coefficient_divisibility_bound

open Witt_coefficient_divisibility_bound in
theorem witt_coefficient_divisibility_bound : Witt_coefficient_divisibility_bound := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply weighted_homogeneous_mem_submodule
  have key : valuation_weight_filtration.coeff_in_filter_scaled (filtered_subalgebra_def (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ) (E i : ℤ) j
      (eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [eval_witt_polynomial_diophantine_approximation_main_9, generator_assignment, weighted_homogenization_diophantine_approximation_main_9]
    rw [← coe_eval₂Hom, map_sum]
    refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((witt_vector_coefficient_identity_witt_vector_teichmuller_coefficients p n k τ j _).mul (filtration_mul_prod _ _ _ (fun v => (bounded_height_framework.E.diophantine_approximation_main_5.nat_weight_function n k τ v : ℤ))
      fun v _ => generator_filtration_membership p _ n k τ v j)).approx_eq_gamma ?_
    rw [zero_add, weight_as_sum_over_support, extended_weight_equals_E (φ := Unit) (s := s) n k τ _ a
        (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core hilbert_nullstellensatz_core.submodule_weight_bounds bounded_height_framework.E.diophantine_approximation_main_5.witt_vector_ideal_membership
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 zero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 real_weight_function_witt_vector_weight_filtration def_witt_frobenius_twist_scaled def_witt_algebra_eval_map support_exact_submodule support_bounded_submodule specialized_aeval prop_witt_twist_properties prop_witt_eval_map_properties prop_witt_binomial_coeff_bound prop_witt_mul_support degree_bound_coefficient_witt_vector_weight_filtration
  def_witt_binomial_series modified_weight_function_witt_vector_weight_filtration)

theorem main_proposition_implication_chain_diophantine_approximation_main_9_3 : main_proposition_implication_chain_diophantine_approximation_main_9_2 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn four_element_fin_vector τ u p _ ρ E hτ hρ
  rintro _ ⟨B, b_le_approximation, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  have h_tau_coeff_bound := fun l => bounded_height_framework.E.diophantine_approximation_main_5.valuation_degree_coefficient_bounds.weight_bound_n_plus_one_times_k_sq (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times (m + 1) k τ) a ≤ E i :=
      fun i => (hρ i).2.1
  obtain ⟨dA, da_exists⟩ := (hΦ ι Unit (m + 1) s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A).2.2.1 k
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_closed_sublevel_iff.2 fun a ha => (weighted_sum_monotone_in_weights (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_tau_coeff_bound l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha)
            (Nat.cast_nonneg _))
        simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply,
            nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := evaluation_of_sl2_at_point (r := eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (generator_assignment (s := s) (m + 1) k τ E ρ u))
      (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have lemma_nat_inequality : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k := by
    have power_2 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := power_2 4 (by norm_num)
    have h3 := power_2 3 (by norm_num)
    have h4 := power_2 1 (by norm_num)
    rw [degree_bound_coefficient_witt_vector_weight_filtration, count_bound_formula]
    nlinarith
  have lam_ge_100 : 2 * k ≤ scaled_k_pow8 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [scaled_k_pow8]
    omega
  generalize def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k τ = Φ at dA da_exists phi ⊢
  generalize hz : (Sum.elim (fun i => def_witt_binomial_series (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (m + 1) (E i))
    fun i => WittVector.map (specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) m.succ_pos).toRingHom
      (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (generator_assignment (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) ρ) B) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i) *
        teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr i)) B) := by
    rw [ev_map_commute, ev_map_commute]
    refine DFunLike.congr_fun (ev_congr_of_coeff_eq fun i => ?_) B
    have t := fun y => truncate_n_map_ghostComp_eq (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1))
          (weighted_homogenization_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times (m + 1) k τ) (E i) (ρ i))) :=
      valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [tree_lift_data.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) ∧
          def_witt_frobenius_twist_scaled p _ (m + 1) k hn τ (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) (X * Φ A) ∈
        evaluation_submodule_bounded_height_framework p _ (m + 1) (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (generator_assignment (s := s) (m + 1) k τ E ρ u)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k : ℝ)) :=
    ⟨(weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) ⊓
      (evaluation_submodule_bounded_height_framework p _ (m + 1) (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p (m + 1) (generator_assignment (s := s) (m + 1) k τ E ρ u)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k : ℝ))).comap ({
          toFun := def_witt_frobenius_twist_scaled p _ (m + 1) k hn τ (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← morphism_evaluation_at_points, e]
  refine submodule_weight_bounds.alg_hom_preserves_submodule_membership _ fun a ha => ?_
  have lo := mem_closed_superlevel_iff.1 (ev_mul_coeff_bound b_le_approximation).1 a ha
  have hi := mem_closed_sublevel_iff.1 (ev_mul_coeff_bound b_le_approximation).2 a ha
  obtain ⟨N, β, a', e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have drop_first_var_aeval : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 bounded_rational_projection_from_linear_map).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have shift_two := mul_le_mul_of_nonneg_left hi m0
  have param_constraints := (Nat.cast_le (α := ℝ)).2 lemma_nat_inequality
  have q_bracket_bound : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have pm_identity : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 shift_two param_constraints dA da_exists hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have degree_triple : (N' : ℝ) / (p : ℝ) ^ m = degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have period_matrix_col0 := Frobenius_preserves_ideal_membership e2
  have between_points_inequality : β * Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
      monotone_submodule_weight_bounds (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 bounded_height_and_index_main_implication dA)
  rw [morphism_evaluation_at_points, e1, mul_assoc]
  refine ⟨monotone_submodule_weight_bounds (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equiv_scaled_bound.1 period_matrix_col0) between_points_inequality), ?_⟩
  rw [def_witt_frobenius_twist_scaled, Nat.add_sub_cancel, hN', (law N N' _ _).1 period_matrix_col0 (membership_equiv_scaled_bound.2 between_points_inequality),
      (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1,
      ⟨mem_closed_superlevel_iff.2 fun x hx => ?_, mem_closed_sublevel_iff.2 fun x hx => ?_⟩, rfl⟩
    (monotone_submodule_weight_bounds ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 nonzero_weight_existence_main_implication_chains_2 da_exists)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), eval_rename_sum_inr_eq_aeval_map]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), eval_rename_sum_inr_eq_aeval_map]
    refine ((weighted_sum_monotone_in_weights (fun l => ?_) a).trans hi).trans (by exact_mod_cast lam_ge_100)
    unfold indicator_function_graded_ideal_witt_constructions
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end
