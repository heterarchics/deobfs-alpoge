module
public import Proofs.tree_structure_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.functional_relations_and_evaluation_identities
open bounded_height_framework.height_bound_implications.Core MvPolynomial

section
variable {K S ι : Type} [CommRing K] [CommRing S] {Γ : Subring (K × S)}

theorem relation_functionality (h : trivial_second_component Γ) {a : K} {c c' : S} (h₁ : (a, c) ∈ Γ) (h₂ : (a, c') ∈ Γ) : c = c' :=
  sub_eq_zero.1 (h _ (by simpa using Γ.sub_mem h₁ h₂))

theorem relation_closed_under_polynomial_evaluation {x : ι → K} {y : ι → S} (h : ∀ i, (x i, y i) ∈ Γ) (P : MvPolynomial ι ℤ) :
    (aeval x P, aeval y P) ∈ Γ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eq_intCast, map_intCast, map_intCast]
    exact intCast_mem Γ a
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Γ.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact Γ.mul_mem hP (h i)

theorem exists_linear_map_factoring_through_box {A : Type} [CommRing A] (e : A →+* K) (he : Function.Injective e) (ρ : A →+* S) :
    ∃ Γ : Subring (K × S), trivial_second_component Γ ∧ ∀ a, (e a, ρ a) ∈ Γ := by
  refine ⟨(e.prod ρ).range, ?_, fun a => ⟨a, rfl⟩⟩
  rintro c ⟨a, ha⟩
  obtain rfl : a = 0 := he ((congrArg Prod.fst ha).trans (map_zero e).symm)
  exact (congrArg Prod.snd ha).symm.trans (map_zero ρ)

theorem aeval_empty_elim_comp_eq_aeval (T : ι → S) :
    (mv_eval_with_integer_and_ring_vars Empty.elim T).comp (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom = (aeval T).toRingHom :=
  MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by simp [mv_eval_with_integer_and_ring_vars]

theorem eval_rename_pointwise_identity (T : ι → S) (P : MvPolynomial ι ℤ) : mv_eval_with_integer_and_ring_vars Empty.elim T (rename .inr P) = aeval T P :=
  DFunLike.congr_fun (aeval_empty_elim_comp_eq_aeval T) P

theorem eval_rename_map_eq_eval (T : ι → S) (Θ : S) (q : Polynomial (MvPolynomial ι ℤ)) :
    eval_mod_p Empty.elim T Θ (q.map (rename .inr).toRingHom) = q.eval₂ (aeval T).toRingHom Θ := by
  rw [eval_mod_p, Polynomial.eval₂_map, aeval_empty_elim_comp_eq_aeval]
end

theorem subring_existence_from_resultant {X b s : ℕ} {Φ : Type} {Θ : integral_closure_of_poly_in_alg_closure s} {f : Φ → generated_subring_abbrev Θ}
    (R : integral_lift_structure X b Θ f) {S : Type} [CommRing S] {T : Fin s → S} {ϑ : S} {v : Φ → S}
    (h₁ : IsUnit (aeval T R.dl)) (h₂ : (minpoly (mv_poly_over_int s) Θ).eval₂ (aeval T).toRingHom ϑ = 0)
    (h₃ : ∀ φ, aeval T R.dl * v φ = (R.el φ).eval₂ (aeval T).toRingHom ϑ) :
    ∃ Γ : Subring (generated_subring_abbrev Θ × S), trivial_second_component Γ ∧ (∀ i, (variable_in_intermediate_field _ i, T i) ∈ Γ) ∧ ∀ φ, (f φ, v φ) ∈ Γ := by
  obtain ⟨-, -, ρ, hT, boolean_component_weight⟩ := R.spec S T ϑ v h₁ h₂ h₃
  obtain ⟨Γ, h, hΓ⟩ := @exists_linear_map_factoring_through_box _ _ _ _ R.A R.ring R.ι R.inj ρ
  exact ⟨Γ, h, fun i => R.lift.1 i ▸ hT i ▸ hΓ _, fun φ => R.lift.2 φ ▸ boolean_component_weight φ ▸ hΓ _⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.functional_relations_and_evaluation_identities
