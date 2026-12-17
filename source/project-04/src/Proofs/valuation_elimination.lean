module

public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal
open MvPolynomial
open bounded_height_framework.height_bound_implications.Core (presentation_data_descent_data_frobenius_lifting)

variable {A R : Type} [CommRing A] [CommRing R]

private theorem mv_eval_map_commutes (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    g (ring_hom_from_pq c x f) = ring_hom_from_pq (g ∘ c) (g ∘ x) f := by
  unfold ring_hom_from_pq
  rw [MvPolynomial.map_eval₂Hom, show g.comp (Int.castRingHom A) = Int.castRingHom R from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom R) y f) (funext fun i => by cases i <;> rfl)

private theorem poly_eval_map_commutes (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (Θ : A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : g (poly_eval_via_split_hom c x Θ a) = poly_eval_via_split_hom (g ∘ c) (g ∘ x) (g Θ) a := by
  unfold poly_eval_via_split_hom
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (mv_eval_map_commutes g c x)

private theorem arg_commutes_with_map {γ Φ B : Type} {s : ℕ} (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (g : A → R) (v : Φ → A) (β : B) :
    𝓜.arg (g ∘ v) β = g ∘ 𝓜.arg v β := by
  funext o
  cases o <;> rfl

private theorem property_forward {γ Φ B : Type} {s : ℕ} (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (e : Φ) (g : A →+* R) {c : γ → A}
    {T : Fin s → A} {Θ : A} {v : Φ → A} (h : valuation_extension_condition_polynomial_eliminability 𝓜 e c T Θ v) :
    valuation_extension_condition_polynomial_eliminability 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun f => ?_, fun i => ?_, ?_, fun β hβ => ?_⟩
  · simpa [poly_eval_map_commutes] using congrArg g h₁
  · simpa using congrArg g (h₂ f)
  · simpa using congrArg g (h₃ i)
  · simpa using congrArg g h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [arg_commutes_with_map, mv_eval_map_commutes] using congrArg g k₁
    · simpa [arg_commutes_with_map, mv_eval_map_commutes] using congrArg g k₂
    · simpa [arg_commutes_with_map, mv_eval_map_commutes] using congrArg g k₃
    · simpa using congrArg g k₄

private theorem property_backward {γ Φ B : Type} {s : ℕ} (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (e : Φ) (g : A →+* R)
    (hg : Function.Injective g) {c : γ → A} {T : Fin s → A} {Θ : A} {v : Φ → A}
    (h : valuation_extension_condition_polynomial_eliminability 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v)) : valuation_extension_condition_polynomial_eliminability 𝓜 e c T Θ v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hg ?_, fun f => hg ?_, fun i => hg ?_, hg ?_, fun β hβ => ?_⟩
  · simpa [poly_eval_map_commutes] using h₁
  · simpa using h₂ f
  · simpa using h₃ i
  · simpa [map_prod] using h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨hg ?_, hg ?_, hg ?_, hg ?_⟩
    · simpa [arg_commutes_with_map, mv_eval_map_commutes] using k₁
    · simpa [arg_commutes_with_map, mv_eval_map_commutes] using k₂
    · simpa [arg_commutes_with_map, mv_eval_map_commutes] using k₃
    · simpa using k₄

theorem valuation_structure_transfer_polynomial_eliminability_2 : valuation_structure_transfer_polynomial_eliminability_3 := by
  intro K S γ Φ B _ _ s 𝓜 e c T ϑ v c' T' Θ v' h_t_mem_invariant fiber_product_construction
  let φ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* K := (aeval (combine_evaluation_data c T ϑ v)).toRingHom
  let ψ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* S := (aeval (combine_evaluation_data c' T' Θ v')).toRingHom
  let φ' := RingHom.kerLift φ
  let ψ' := Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp => h_t_mem_invariant p hp
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  let box_theta_transform : γ → _ := fun g => q (X (.inl (.inl g)))
  let uniform_bound_to_conclusion_3_transcendence_main_conjectures : Fin s → _ := fun i => q (X (.inl (.inr i)))
  let q_inr_none := q (X (.inr none))
  let term_dnrbul : Φ → _ := fun f => q (X (.inr (some f)))
  have h_valuation_ctrl : ∀ p, φ' (q p) = φ p := fun p => RingHom.kerLift_mk φ p
  have h_ideal_4 : ∀ p, ψ' (q p) = ψ p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hQ : valuation_extension_condition_polynomial_eliminability 𝓜 e box_theta_transform uniform_bound_to_conclusion_3_transcendence_main_conjectures q_inr_none term_dnrbul := by
    refine property_backward 𝓜 e φ' (RingHom.kerLift_injective φ) ?_
    have hc : φ' ∘ box_theta_transform = c := funext fun g => by
      show φ' (q (X (.inl (.inl g)))) = c g
      rw [h_valuation_ctrl]
      exact aeval_X _ _
    have hT : φ' ∘ uniform_bound_to_conclusion_3_transcendence_main_conjectures = T := funext fun i => by
      show φ' (q (X (.inl (.inr i)))) = T i
      rw [h_valuation_ctrl]
      exact aeval_X _ _
    have hΘ : φ' q_inr_none = ϑ := by
      show φ' (q (X (.inr none))) = ϑ
      rw [h_valuation_ctrl]
      exact aeval_X _ _
    have fatou_component : φ' ∘ term_dnrbul = v := funext fun f => by
      show φ' (q (X (.inr (some f)))) = v f
      rw [h_valuation_ctrl]
      exact aeval_X _ _
    rw [hc, hT, hΘ, fatou_component]
    exact fiber_product_construction
  have hc : ψ' ∘ box_theta_transform = c' := funext fun g => by
    show ψ' (q (X (.inl (.inl g)))) = c' g
    rw [h_ideal_4]
    exact aeval_X _ _
  have hT : ψ' ∘ uniform_bound_to_conclusion_3_transcendence_main_conjectures = T' := funext fun i => by
    show ψ' (q (X (.inl (.inr i)))) = T' i
    rw [h_ideal_4]
    exact aeval_X _ _
  have hΘ : ψ' q_inr_none = Θ := by
    show ψ' (q (X (.inr none))) = Θ
    rw [h_ideal_4]
    exact aeval_X _ _
  have fatou_component : ψ' ∘ term_dnrbul = v' := funext fun f => by
    show ψ' (q (X (.inr (some f)))) = v' f
    rw [h_ideal_4]
    exact aeval_X _ _
  have := property_forward 𝓜 e ψ' hQ
  rwa [hc, hT, hΘ, fatou_component] at this

end bounded_height_framework.V.integral_over_ideal
