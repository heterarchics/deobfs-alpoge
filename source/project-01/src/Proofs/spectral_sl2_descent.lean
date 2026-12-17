import Proofs.equiv_polynomial_axioms
import Proofs.saturation_descent
import Proofs.alg_closed_specialization
import Proofs.ring_lifting_and_integrality
set_option autoImplicit false

open MvPolynomial

namespace ideal_saturation_main_theorems.E
open homogeneous_comap_ideal

theorem implication_chain_main_implication_chain_5_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → ring_injection_descent_property := fun o _ N n d a b e e' A L J _ _ _ ι Z G i morphism_evaluation_at_points _ => by
  refine ⟨fun ⟨P, P', q, h⟩ k _ _ φ => ?_, fun γ nN ⟨c1, c2⟩ => ?_⟩
  · let _ := ι.toAlgebra
    obtain ⟨ψ, hψ⟩ := alg_closed_specialization_extension.ext (B := integralClosure A L) (fun x y u => i (congrArg Subtype.val u)) φ
    exact finite_rank_spanning_set q (fun m => ⟨(h m).1, fun j => ⟨int morphism_evaluation_at_points ((h m).2 j).1, int morphism_evaluation_at_points ((h m).2 j).2⟩⟩) ψ hψ
  have power_sum_product_bound : ∀ {k : Type} [Field k] (φ : A →+* k) {x : Fin N → k} {l : Fin N} (m : ℕ), x l ≠ 0 →
      eval₂ φ x (X l ^ m : exponential_map_posdef N A) ≠ 0 := fun φ x l m h => by
    rw [eval₂_pow, eval₂_X]
    exact pow_ne_zero m h
  have sum_is_type_fn : strong_effective_nullstellensatz_c (N - (n + 1)) G := fun k _ φ x on => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
    obtain ⟨h, h1, m, -, h2⟩ := (c2 l).1
    choose h₀ e₀ using fun u => lift morphism_evaluation_at_points (h1 u).1.2
    have z := on.2 _ (alg_indep_elim i morphism_evaluation_at_points h2 (H₀ := G) (f₀ := X l ^ m - ∑ u, h₀ u * det_update_col_def G u.1 u.2) (fun _ => rfl)
      (by simp only [map_sub, map_pow, map_X, map_sum, map_mul, e₀, map_commutes_with_selection]))
    rw [eval₂_sub, sub_eq_zero, eval₂_sum] at z
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (z ▸ power_sum_product_bound φ m hl)
    exact ⟨u.1, u.2, h₀ u, fun j => alg_indep_elim i morphism_evaluation_at_points ((h1 u).2 j) (fun _ => rfl) (by rw [map_mul, e₀]; rfl), hu⟩
  choose γ₀ e₀ using fun l S => lift morphism_evaluation_at_points (c1 l S).2.2
  refine ⟨sum_is_type_fn, γ₀, e₀, (o.ideal_char_result N n a b e' A J G γ₀ sum_is_type_fn nN fun l S => IsHomogeneous.of_map i
    ((e₀ l S).symm ▸ (c1 l S).1)).2 fun k _ φ x on => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
  refine ⟨by_contra fun z => ?_, fun s κ μ l₁ l₂ S S' => ?_⟩
  · obtain ⟨m, -, h⟩ := (c2 l).2.1
    refine power_sum_product_bound φ m hl (vanishing_lifting (H := Sum.elim G fun u : Fin N × _ => γ₀ u.1 u.2) ?_ _ (alg_indep_elim i morphism_evaluation_at_points h ?_ (by rw [map_pow, map_X])))
    · rintro (j | u)
      · exact on.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      · exact by_contra fun w => z ⟨u.1, u.2, w⟩
    · rintro (j | u)
      exacts [rfl, e₀ _ _]
  · obtain ⟨m, -, h⟩ := (c2 l).2.2 s κ μ l₁ l₂ S S'
    have z := on.2 _ (alg_indep_elim i morphism_evaluation_at_points h (H₀ := G) (f₀ := X l ^ m * rel e' γ₀ (G ∘ s) κ μ l₁ l₂ S S') (fun _ => rfl) (by
      rw [map_mul, map_pow, map_X, uniform_lifting_and_separation.rel_map_commutes o.cramer]
      simp only [e₀]
      rfl))
    rw [eval₂_mul] at z
    exact (mul_eq_zero.1 z).resolve_left (power_sum_product_bound φ m hl)

end ideal_saturation_main_theorems.E
