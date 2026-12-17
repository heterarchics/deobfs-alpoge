import Mathlib
import Proofs.monomial_span_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.monomial_eval_cardinality_lemma

open Finset

noncomputable abbrev monomial_to_poly : MonomialOrder (Fin 8) := MonomialOrder.lex

theorem monomial_map_additive (v : Fin 8 → ℤ) (a b : Fin 8 → ℕ) : monomial_product_monomial_span_quadratic_relation v (a + b) = monomial_product_monomial_span_quadratic_relation v a * monomial_product_monomial_span_quadratic_relation v b := by
  simp only [monomial_product_monomial_span_quadratic_relation, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mv_poly_eval_as_sum (G : MvPolynomial (Fin 8) ℂ) (v : Fin 8 → ℤ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) G = ∑ d ∈ G.support, G.coeff d * monomial_product_monomial_span_quadratic_relation v ⇑d := by
  rw [MvPolynomial.eval_eq']; rfl

theorem monomial_in_span (pure_shimura_bounds_composite_structure : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ)
    (hS : galois_descent_data_galois_descent_heights z δ (pure_shimura_bounds_composite_structure : Set ℂ) x) (β : Fin 8 → ℕ) (hβ : ∑ j, β j = D) :
    (fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) β) ∈ Submodule.span ℂ
      (((approximable_by_witness z δ D).image (fun γ => fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) γ) : Finset (pure_shimura_bounds_composite_structure → ℂ)) :
        Set (pure_shimura_bounds_composite_structure → ℂ)) := by
  set V := Submodule.span ℂ
    (((approximable_by_witness z δ D).image (fun γ => fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) γ) : Finset (pure_shimura_bounds_composite_structure → ℂ)) :
      Set (pure_shimura_bounds_composite_structure → ℂ)) with hV
  suffices main : ∀ s : monomial_to_poly.syn, ∀ b : Fin 8 →₀ ℕ, monomial_to_poly.toSyn b = s → ∑ j, b j = D →
      (fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) ⇑b) ∈ V by
    have := main _ (Finsupp.equivFunOnFinite.symm β) rfl (by simpa using hβ)
    simpa using this
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro b hbs hb
  by_cases hR : (⇑b) ∈ approximable_by_witness z δ D
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨_, hR, rfl⟩
  · have h_det_norm_lower_bound : z + 1 ≤ (univ.filter (fun j => δ ≤ b j)).card := by
      simp only [approximable_by_witness, mem_filter, Finset.Nat.mem_antidiagonalTuple, not_and, not_le] at hR
      exact hR hb
    obtain ⟨J, h_indep_subset, left_kernel_of_one_minus_eps⟩ := Finset.exists_subset_card_eq h_det_norm_lower_bound
    obtain ⟨G, h_min_spec, h_extra_prop_2, h_q_2, h_group⟩ := hS J left_kernel_of_one_minus_eps
    set γ := monomial_to_poly.degree G with h_gcd_def
    have hγ : γ ∈ G.support := (monomial_to_poly.degree_mem_support_iff G).mpr h_min_spec
    have total_coeff_degree : ∀ d ∈ G.support, ∑ j, d j = δ := by
      intro d hd
      have := h_extra_prop_2 (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsupp : ∀ d ∈ G.support, ∀ j, j ∉ J → d j = 0 := by
      intro d hd j hj
      by_contra kernel_nonzero
      have : j ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr kernel_nonzero⟩
      exact hj (MvPolynomial.mem_supported.mp h_q_2 this)
    have h_gamma_le_b : γ ≤ b := by
      rw [Finsupp.le_def]
      intro j
      by_cases hj : j ∈ J
      · have h1 : γ j ≤ δ := total_coeff_degree γ hγ ▸
          Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (mem_univ j)
        have h2 := h_indep_subset hj
        simp only [mem_filter, mem_univ, true_and] at h2
        omega
      · rw [hsupp γ hγ j hj]; exact Nat.zero_le _
    set b₁ := b - γ with h_b1_def
    have hb₁ : b₁ + γ = b := tsub_add_cancel_of_le h_gamma_le_b
    have h_sum_bound_21 : ∑ j, b₁ j + δ = D := by
      have := congrArg (fun c : Fin 8 →₀ ℕ => ∑ j, c j) hb₁
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at this
      rw [total_coeff_degree γ hγ] at this
      omega
    have h_bounded_growth_3 : ∀ d ∈ G.support.erase γ, (fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) ⇑(b₁ + d)) ∈ V := by
      intro d hd
      have h_d_card_le : d ≠ γ := ne_of_mem_erase hd
      have hd' := mem_of_mem_erase hd
      have hlt : monomial_to_poly.toSyn d < monomial_to_poly.toSyn γ :=
        lt_of_le_of_ne (monomial_to_poly.le_degree hd') (fun h => h_d_card_le (monomial_to_poly.toSyn.injective h))
      refine ih (monomial_to_poly.toSyn (b₁ + d)) ?_ (b₁ + d) rfl ?_
      · rw [← hbs, ← hb₁, map_add, map_add]; exact add_lt_add_of_le_of_lt le_rfl hlt
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]; rw [total_coeff_degree d hd']; omega
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ d ∈ G.support, G.coeff d • (fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) ⇑(b₁ + d)) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.coe_add,
        monomial_map_additive]
      have := h_group u u.2
      rw [mv_poly_eval_as_sum] at this
      calc ∑ d ∈ G.support, G.coeff d * (monomial_product_monomial_span_quadratic_relation (x u) ⇑b₁ * monomial_product_monomial_span_quadratic_relation (x u) ⇑d)
          = monomial_product_monomial_span_quadratic_relation (x u) ⇑b₁ * ∑ d ∈ G.support, G.coeff d * monomial_product_monomial_span_quadratic_relation (x u) ⇑d := by
            rw [Finset.mul_sum]; exact sum_congr rfl (fun d _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    rw [← Finset.add_sum_erase _ _ hγ, hb₁] at house_zero_eq_zero_house_function_and_theta_polynomials
    have hc : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have key : G.coeff γ • (fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) ⇑b) ∈ V := by
      rw [eq_neg_of_add_eq_zero_left house_zero_eq_zero_house_function_and_theta_polynomials]
      exact neg_mem (sum_mem (fun d hd => Submodule.smul_mem _ _ (h_bounded_growth_3 d hd)))
    exact (Submodule.smul_mem_iff V hc).mp key

end abc_analytic_foundation.H.monomial_eval_cardinality_lemma

namespace abc_analytic_foundation.H

theorem main_result_44 : ad_intertwining_condition := by
  intro n τ pure_shimura_bounds_composite_structure x z δ D _ hS
  have hle : span_of_monomials τ pure_shimura_bounds_composite_structure x D 0 ∅ ≤ Submodule.span ℂ
      (((approximable_by_witness z δ D).image (fun γ => fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) γ) : Finset (pure_shimura_bounds_composite_structure → ℂ)) :
        Set (pure_shimura_bounds_composite_structure → ℂ)) := by
    rw [span_of_monomials, Submodule.span_le]
    rintro f ⟨β, hβ, a, _, ha, rfl⟩
    have ha0 : a = 0 := funext fun k => Nat.le_zero.mp (ha k)
    subst ha0
    have : (fun u : pure_shimura_bounds_composite_structure => mono τ x β 0 (u : ℂ)) = fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) β := by
      funext u; simp [mono]
    rw [this]
    exact monomial_eval_cardinality_lemma.monomial_in_span pure_shimura_bounds_composite_structure x z δ D hS β (Finset.Nat.mem_antidiagonalTuple.mp hβ)
  calc Module.finrank ℂ (span_of_monomials τ pure_shimura_bounds_composite_structure x D 0 ∅) ≤ _ := Submodule.finrank_mono hle
    _ ≤ ((approximable_by_witness z δ D).image (fun γ => fun u : pure_shimura_bounds_composite_structure => monomial_product_monomial_span_quadratic_relation (x u) γ)).card :=
        finrank_span_finset_le_card _
    _ ≤ (approximable_by_witness z δ D).card := Finset.card_image_le

end abc_analytic_foundation.H
