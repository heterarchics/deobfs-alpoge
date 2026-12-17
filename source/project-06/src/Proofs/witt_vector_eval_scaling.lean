import Proofs.witt_vector_approximation_4
import Proofs.witt_vector_polynomial_identities

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 zero_label sum_lo_sq_times witt_frobenius_correction_poly modified_weight_function_witt_vector_weight_filtration specialized_aeval witt_vector_indeterminate witt_algebra_map constant_degree_element witt_poly_agrees_on_inl witt_poly_at_twisted_zeta_equals_one_plus_frobenius witt_poly_agrees_on_inr_inr witt_truncate_product_power_identity
  witt_poly_at_constant_bound_variable_is_one witt_poly_at_other_variable_is_identity witt_frobenius_zeroth_coeff_zero)

namespace witt_vector_eval_scaling

variable {ι : Type} {s : ℕ}

theorem eval2_weighted_scaling {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S) (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : index_type_v1 ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt zero_label ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (weighted_degree_shift_diophantine_approximation_main_9 (s := s) w E U) := by
  classical
  have h1 : pt zero_label * b 1 = 1 := by rw [mul_comm, ← pow_one (pt zero_label), hb]
  have hu : IsUnit (pt zero_label) := ⟨⟨pt zero_label, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [weighted_degree_shift_diophantine_approximation_main_9, eval₂_sum, eval₂_sum, Finset.mul_sum]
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
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X, eval₂_monomial,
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
theorem witt_vector_coefficient_decomposition_diophantine_approximation_main_9 : witt_vector_eval_scaling := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have pred_trace : ∀ x y : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply pred_trace
    have h_sum_elim_eq : ∀ l : ι, WittVector.truncate n (WittVector.map (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
        (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l)) =
        WittVector.truncate n (modified_weight_function_witt_vector_weight_filtration (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl l)) *
          WittVector.truncate n (witt_frobenius_correction_poly (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (sum_lo_sq_times n k τ l)) := by
      intro l
      rw [← map_mul, witt_poly_agrees_on_inl]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [teichm_ller_lift, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, witt_algebra_map, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
          (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n (modified_weight_function_witt_vector_weight_filtration (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl l)) *
              WittVector.truncate n (witt_frobenius_correction_poly (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (sum_lo_sq_times n k τ l))) (ρ i) := by
          rw [eval_witt_polynomial_diophantine_approximation_main_9, eval₂_comp_left, eval₂_comp_left, witt_vector_map_C_comp]
          simp only [Function.comp_def, h_sum_elim_eq]
      _ = WittVector.truncate n (witt_frobenius_correction_poly (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ modified_weight_function_witt_vector_weight_filtration (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
              (weighted_degree_shift_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (E i) (ρ i)) :=
          eval2_weighted_scaling _ (sum_lo_sq_times n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
            (fun ceil_t_pow => WittVector.truncate n (witt_frobenius_correction_poly p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ceil_t_pow))
            (fun ceil_t_pow => by
              simp only [Function.comp_apply, witt_poly_at_twisted_zeta_equals_one_plus_frobenius]
              exact witt_truncate_product_power_identity p n hn ceil_t_pow)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n))).coeff m = 0 := by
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
      · rw [witt_poly_agrees_on_inl]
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
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe,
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
    have hr : eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : index_type_v1 ι Unit s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (weighted_degree_shift_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (E i) (ρ i)) := rfl
    have hc : specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn ((eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn).toRingHom
          (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_vector_map_C_comp]
    simp only [Function.comp_def, is_unit_preserved_under_ring_map]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
