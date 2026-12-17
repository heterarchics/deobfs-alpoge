import Proofs.valuation_integral_transfer

section

noncomputable section

namespace multivariate_polynomial_homogeneous.recursive_system_structure

open _root_.MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

private def is_integral_over (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S)
    (x : ι → S) (Θ : S) (v : Φ → S), (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x dl * v f = polynomial_eval_via_hom c x Θ
        (el f)) →
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x dl ^ N * aeval (sum_elim_selector c x Θ v) g = polynomial_eval_via_hom c x Θ a

private theorem constant_is_integral (n : ℤ) : is_integral_over dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun _ _ _ _ _ _ _ => by
    rw [polynomial_eval_via_hom, Polynomial.eval₂_C]; simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]⟩

private theorem integral_over_polynomial_variable (n : (γ ⊕ ι) ⊕ Option Φ) : is_integral_over dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m),
      fun _ _ _ _ _ _ _ => by simp [sum_elim_selector, polynomial_eval_via_hom, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]⟩
  · exact ⟨0, Polynomial.X, fun _ _ _ _ _ _ _ => by simp [sum_elim_selector, polynomial_eval_via_hom]⟩
  · exact ⟨1, el f, fun _ _ _ _ _ _ boolean_component_weight => by simpa [sum_elim_selector] using boolean_component_weight f⟩

private theorem eval_preserved_on_addition {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : is_integral_over dl el g)
    (hh : is_integral_over dl el h) : is_integral_over dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v boolean_component_weight => ?_⟩
  have h1 := ha S c x Θ v boolean_component_weight
  have h2 := hb S c x Θ v boolean_component_weight
  simp only [polynomial_eval_via_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, map_pow, map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem eval_preserved_on_multiplication {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : is_integral_over dl el g)
    (hh : is_integral_over dl el h) : is_integral_over dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v boolean_component_weight => ?_⟩
  have h1 := ha S c x Θ v boolean_component_weight
  have h2 := hb S c x Θ v boolean_component_weight
  simp only [polynomial_eval_via_hom, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem eval_preserved_on_all_polynomials (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : is_integral_over dl el g :=
  g.induction_on (constant_is_integral dl el) (fun _ _ => eval_preserved_on_addition dl el)
    fun _ n hp => eval_preserved_on_multiplication dl el hp (integral_over_polynomial_variable dl el n)

private theorem eval_respects_modulo_by_vanishing_poly {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : polynomial_eval_via_hom c x Θ W = 0) :
    polynomial_eval_via_hom c x Θ (a %ₘ W) = polynomial_eval_via_hom c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [polynomial_eval_via_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

private theorem eval_zero_if_coefficients_vanish {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (r.coeff k) = 0) :
    polynomial_eval_via_hom c x Θ r = 0 := by
  have is_unit_preserved_under_ring_map : r.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) = 0 := Polynomial.ext fun k => by simp [hr k]
  rw [polynomial_eval_via_hom, ← Polynomial.eval_map, is_unit_preserved_under_ring_map, Polynomial.eval_zero]

theorem valuation_transfer_property_holds_integral_over_ideal : valuation_transfer_property_integral_over_ideal := by
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW exists_orthogonal_nilpotent_element h_threshold_pos boolean_component_weight hrel hunit hΘ hv' g hg
  rw [ideal_of_evaluation_map, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := eval_preserved_on_all_polynomials dl el g
  have hK := ha K c x ϑ v boolean_component_weight
  rw [hg, mul_zero, ← eval_respects_modulo_by_vanishing_poly c x ϑ a W h_threshold_pos] at hK
  have h_deg := exists_orthogonal_nilpotent_element (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hK.symm
  have hr := eval_zero_if_coefficients_vanish c' x' Θ _ fun k => hrel _ (h_deg k)
  rw [eval_respects_modulo_by_vanishing_poly c' x' Θ a W hΘ, ← ha S c' x' Θ v' hv'] at hr
  exact (hunit.pow N).mul_right_eq_zero.mp hr

end multivariate_polynomial_homogeneous.recursive_system_structure
