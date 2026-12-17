import Proofs.aux_data_witt_evaluation

section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal
open MvPolynomial
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)

def kernel_eval_map {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def sum_elim_selector {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def separable_polynomial_condition {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → poly_eval_via_split_hom c x ϑ a = 0 → ∀ k, eval_split_vars_hom c x (a.coeff k) = 0

def specialization_preserves_relation : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
      ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    ideal_vanishes_at_point_diophantine_approximation_framework_2_3 (kernel_eval_map c) c' → ∀ f, eval_split_vars_hom c x f = 0 → eval_split_vars_hom c' x' f = 0

def specialization_transfer_property_polynomial_eliminability : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S]
    (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
  (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → separable_polynomial_condition c x ϑ W →
  poly_eval_via_split_hom c x ϑ W = 0 → (∀ f, eval_split_vars_hom c x dl * v f = poly_eval_via_split_hom c x ϑ (el f)) →
  (∀ f, eval_split_vars_hom c x f = 0 → eval_split_vars_hom c' x' f = 0) → IsUnit (eval_split_vars_hom c' x' dl) → poly_eval_via_split_hom c' x' Θ W = 0 →
  (∀ f, eval_split_vars_hom c' x' dl * v' f = poly_eval_via_split_hom c' x' Θ (el f)) →
    ideal_vanishes_at_point_diophantine_approximation_framework_2_3 (kernel_eval_map (sum_elim_selector c x ϑ v)) (sum_elim_selector c' x' Θ v')

end bounded_height_framework.V.integral_over_ideal

end

end

section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal
open MvPolynomial

theorem mv_polynomial_ring_hom_ext_polynomial_eliminability_3 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def aeval_split_vars (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι
    (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem aeval_factors_through_split {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_split_vars_hom c x f = (aeval_split_vars γ ι f).eval₂
        (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : eval_split_vars_hom c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (aeval_split_vars γ ι).toRingHom := by
    apply mv_polynomial_ring_hom_ext_polynomial_eliminability_3
    intro i
    cases i <;> simp [eval_split_vars_hom, aeval_split_vars]
  exact RingHom.congr_fun h f

theorem specialization_preservation_property : specialization_preserves_relation := by
  unfold specialization_preserves_relation
  intro K _ _ κ γ ι c x hc hx S _ c' x' h_t_mem_invariant f hf
  set F := aeval_split_vars γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom =
      (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply mv_polynomial_ring_hom_ext_polynomial_eliminability_3
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← aeval_factors_through_split]
    exact hf
  have is_unit_preserved_under_ring_map : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) is_unit_preserved_under_ring_map
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [aeval_factors_through_split, eval₂_eq_eval_map, ← hF]
  have house_zero_eq_zero_house_function_and_theta_polynomials : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using h_t_mem_invariant _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]

end bounded_height_framework.V.integral_over_ideal

end

end

section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def integral_over_condition (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, eval_split_vars_hom c x dl * v f = poly_eval_via_split_hom c x Θ (el f)) →
      eval_split_vars_hom c x dl ^ N * aeval (sum_elim_selector c x Θ v) g = poly_eval_via_split_hom c x Θ a

theorem eliminable_constant (n : ℤ) : integral_over_condition dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [poly_eval_via_split_hom, Polynomial.eval₂_C]; simp [eval_split_vars_hom]⟩

theorem eliminable_variable (n : (γ ⊕ ι) ⊕ Option Φ) : integral_over_condition dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [sum_elim_selector, poly_eval_via_split_hom, eval_split_vars_hom]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [sum_elim_selector, poly_eval_via_split_hom]⟩
  · exact ⟨1, el f, fun S _ c x Θ v boolean_component_weight => by simpa [sum_elim_selector] using boolean_component_weight f⟩

theorem integral_over_condition_add {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : integral_over_condition dl el g)
    (hh : integral_over_condition dl el h) :
    integral_over_condition dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v boolean_component_weight => ?_⟩
  have h1 := ha S c x Θ v boolean_component_weight
  have h2 := hb S c x Θ v boolean_component_weight
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem integral_over_condition_mul {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : integral_over_condition dl el g)
    (hh : integral_over_condition dl el h) :
    integral_over_condition dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v boolean_component_weight => ?_⟩
  have h1 := ha S c x Θ v boolean_component_weight
  have h2 := hb S c x Θ v boolean_component_weight
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem eliminable_all (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : integral_over_condition dl el g :=
  MvPolynomial.induction_on g (eliminable_constant dl el) (fun _ _ => integral_over_condition_add dl el)
    (fun _ n hp => integral_over_condition_mul dl el hp (eliminable_variable dl el n))

theorem eval_mod_by_vanishing {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : poly_eval_via_split_hom c x Θ W = 0) :
    poly_eval_via_split_hom c x Θ (a %ₘ W) = poly_eval_via_split_hom c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem polynomial_eval_vanishes {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, eval_split_vars_hom c x (r.coeff k) = 0) :
        poly_eval_via_split_hom c x Θ r = 0 := by
  have is_unit_preserved_under_ring_map : r.map (eval_split_vars_hom c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [poly_eval_via_split_hom, ← Polynomial.eval_map, is_unit_preserved_under_ring_map, Polynomial.eval_zero]

theorem valuation_transfer_property_main : specialization_transfer_property_polynomial_eliminability := by
  unfold specialization_transfer_property_polynomial_eliminability ideal_vanishes_at_point_diophantine_approximation_framework_2_3
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW exists_orthogonal_nilpotent_element h_threshold_pos boolean_component_weight hrel hunit hΘ hv' g hg
  rw [kernel_eval_map, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := eliminable_all dl el g
  have hK := ha K c x ϑ v boolean_component_weight
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : poly_eval_via_split_hom c x ϑ (a %ₘ W) = 0 := (eval_mod_by_vanishing c x ϑ a W h_threshold_pos).trans hK.symm
  have h_deg := exists_orthogonal_nilpotent_element (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : poly_eval_via_split_hom c' x' Θ (a %ₘ W) = 0 := polynomial_eval_vanishes c' x' Θ _ fun k => hrel _ (h_deg k)
  rw [eval_mod_by_vanishing c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end bounded_height_framework.V.integral_over_ideal

end

end
