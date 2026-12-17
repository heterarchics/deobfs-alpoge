module
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.integral_over_ideal
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def almost_integral_element (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, ring_hom_from_pq c x dl * v f = poly_eval_via_split_hom c x Θ (el f)) →
      ring_hom_from_pq c x dl ^ N * aeval (combine_evaluation_data c x Θ v) g = poly_eval_via_split_hom c x Θ a

theorem eliminable_constant (n : ℤ) : almost_integral_element dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [poly_eval_via_split_hom, Polynomial.eval₂_C]; simp [ring_hom_from_pq]⟩

theorem eliminable_variable (n : (γ ⊕ ι) ⊕ Option Φ) : almost_integral_element dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [combine_evaluation_data, poly_eval_via_split_hom, ring_hom_from_pq]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [combine_evaluation_data, poly_eval_via_split_hom]⟩
  · exact ⟨1, el f, fun S _ c x Θ v ratio_le_sum_cross => by simpa [combine_evaluation_data] using ratio_le_sum_cross f⟩

theorem eliminable_add {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : almost_integral_element dl el g) (hh : almost_integral_element dl el h) :
    almost_integral_element dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v ratio_le_sum_cross => ?_⟩
  have h1 := ha S c x Θ v ratio_le_sum_cross
  have h2 := hb S c x Θ v ratio_le_sum_cross
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem eliminable_mul {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : almost_integral_element dl el g) (hh : almost_integral_element dl el h) :
    almost_integral_element dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v ratio_le_sum_cross => ?_⟩
  have h1 := ha S c x Θ v ratio_le_sum_cross
  have h2 := hb S c x Θ v ratio_le_sum_cross
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem eliminable_all (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : almost_integral_element dl el g :=
  MvPolynomial.induction_on g (eliminable_constant dl el) (fun _ _ => eliminable_add dl el)
    (fun _ n hp => eliminable_mul dl el hp (eliminable_variable dl el n))

theorem eval_mod_by_vanishing {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : poly_eval_via_split_hom c x Θ W = 0) :
    poly_eval_via_split_hom c x Θ (a %ₘ W) = poly_eval_via_split_hom c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem eval_zero_from_coefficients {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, ring_hom_from_pq c x (r.coeff k) = 0) : poly_eval_via_split_hom c x Θ r = 0 := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : r.map (ring_hom_from_pq c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [poly_eval_via_split_hom, ← Polynomial.eval_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Polynomial.eval_zero]

theorem valuation_transfer_property_main : valuation_transfer_property_polynomial_eliminability := by
  unfold valuation_transfer_property_polynomial_eliminability ideal_vanishes_at_point_diophantine_approximation_framework_2_2
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW exists_orthogonal_nilpotent_element h_threshold_pos ratio_le_sum_cross hrel hunit hΘ hv' g hg
  rw [kernel_eval_hom, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := eliminable_all dl el g
  have hK := ha K c x ϑ v ratio_le_sum_cross
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : poly_eval_via_split_hom c x ϑ (a %ₘ W) = 0 := (eval_mod_by_vanishing c x ϑ a W h_threshold_pos).trans hK.symm
  have h_deg := exists_orthogonal_nilpotent_element (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : poly_eval_via_split_hom c' x' Θ (a %ₘ W) = 0 := eval_zero_from_coefficients c' x' Θ _ fun k => hrel _ (h_deg k)
  rw [eval_mod_by_vanishing c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end bounded_height_framework_2.V.integral_over_ideal
