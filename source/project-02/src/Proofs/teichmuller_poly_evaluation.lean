import Proofs.hensel_dvr_implications
import Proofs.taylor_expansion_ideal
import Proofs.taylor_shift_polynomial
import Proofs.discriminant_ring_map_commute
import Proofs.hensel_setup_polynomials

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open weight_filtration taylor_shift_polynomial discriminant_ring_map_commute hensel_setup_definitions

namespace teichmuller_shift_evaluation

abbrev field_setup : Type := MvPolynomial (Option variable_index_type_hensel_setup_definitions) ℤ

def homogeneous_poly_def (i : Fin 3) (δ : ℕ) : quotient_etale_pderiv_vanishing field_setup :=
  map (rename (some : variable_index_type_hensel_setup_definitions → Option variable_index_type_hensel_setup_definitions)).toRingHom (homogeneous_generating_polynomial δ - trunc_lt i δ (homogeneous_generating_polynomial δ) (teichmuller_lift_inl i))

def linear_substitution_def (i : Fin 3) (u : Fin 3 → ℤ) : Fin 3 → field_setup :=
  fun j => rename some (teichmuller_lift_inl i j) + X none * (u j : field_setup)

def normalized_aeval (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) : hahn_series_coefficient_bounds →+* field_setup :=
  eval₂Hom (Int.castRingHom field_setup) (Sum.elim (fun j => X (some (Sum.inl j)))
    fun m => rename some (curry_pair_fn i δ (X (Sum.inr m))) - (trunc_lt i δ (homogeneous_poly_def i δ) (linear_substitution_def i u)).coeff m)

private lemma eval_commutes_with_ring_hom_hensel_setup_definitions {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]

private lemma coeff_of_degree_delta_poly (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (homogeneous_generating_polynomial δ).coeff m = if m ∈ Finset.finsuppAntidiag Finset.univ δ then X (Sum.inr m) else 0 := by
  simp [homogeneous_generating_polynomial, coeff_monomial]

private lemma homogeneous_coeff_outside_antidiag_zero {A : Type} [CommRing A] {δ : ℕ} {p : MvPolynomial (Fin 3) A}
    (hp : p.IsHomogeneous δ) {m : Fin 3 →₀ ℕ} (hm : m ∉ Finset.finsuppAntidiag Finset.univ δ) :
    p.coeff m = 0 := by
  apply hp.coeff_eq_zero
  intro h
  apply hm
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, by simp⟩
  rw [← h, Finsupp.degree_eq_sum]

private lemma eval_hom_composes_with_rename (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) :
    (normalized_aeval i δ u : hahn_series_coefficient_bounds → field_setup) ∘ teichmuller_lift_inl i = fun j => rename some (teichmuller_lift_inl i j) := by
  funext j
  by_cases h : j = i <;> simp [teichmuller_lift_inl, h, normalized_aeval]

private lemma substitution_at_zero_is_one {i : Fin 3} {u : Fin 3 → ℤ} (hu : u i = 0) : linear_substitution_def i u i = 1 := by
  simp [linear_substitution_def, teichmuller_lift_inl, hu]

private lemma substitution_decomposition_teichmuller_shift_evaluation (i : Fin 3) (u : Fin 3 → ℤ) :
    linear_substitution_def i u = (fun j => rename some (teichmuller_lift_inl i j)) + (X none : field_setup) • fun j => (u j : field_setup) := by
  funext j
  simp [linear_substitution_def]

private lemma eval_homogeneous_poly_at_rename_zero (i : Fin 3) (δ : ℕ) :
    eval (fun j => rename some (teichmuller_lift_inl i j)) (homogeneous_poly_def i δ) = 0 := by
  have h := eval_commutes_with_ring_hom_hensel_setup_definitions (rename (some : variable_index_type_hensel_setup_definitions → Option variable_index_type_hensel_setup_definitions)).toRingHom (teichmuller_lift_inl i)
    (homogeneous_generating_polynomial δ - trunc_lt i δ (homogeneous_generating_polynomial δ) (teichmuller_lift_inl i))
  rw [eval_taylor_truncation_vanishes δ (homogeneous_generating_polynomial δ) (by simp [teichmuller_lift_inl]), map_zero] at h
  exact h.symm

private lemma pderiv_eval_at_rename_zero {i k : Fin 3} (δ : ℕ) (hk : k ≠ i) :
    eval (fun j => rename some (teichmuller_lift_inl i j)) (pderiv k (homogeneous_poly_def i δ)) = 0 := by
  have h := eval_commutes_with_ring_hom_hensel_setup_definitions (rename (some : variable_index_type_hensel_setup_definitions → Option variable_index_type_hensel_setup_definitions)).toRingHom (teichmuller_lift_inl i)
    (pderiv k (homogeneous_generating_polynomial δ - trunc_lt i δ (homogeneous_generating_polynomial δ) (teichmuller_lift_inl i)))
  rw [eval_pderiv_taylor_truncation_vanishes δ (homogeneous_generating_polynomial δ) (by simp [teichmuller_lift_inl]) hk, map_zero, ← pderiv_map] at h
  exact h.symm

private lemma homogeneous_poly_is_homogeneous_teichmuller_shift_evaluation (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) : (homogeneous_poly_def i δ).IsHomogeneous δ :=
  ((poly_is_homogeneous δ).sub (taylor_shift_is_homogeneous i _ _ hδ)).map _

theorem map_shift_eq_difference {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) :
    map (normalized_aeval i δ u) (homogeneous_generating_polynomial δ) =
      homogeneous_poly_def i δ - trunc_lt i δ (homogeneous_poly_def i δ) (linear_substitution_def i u) := by
  ext m
  have hB : (homogeneous_poly_def i δ).coeff m = rename some ((homogeneous_generating_polynomial δ).coeff m -
      (trunc_lt i δ (homogeneous_generating_polynomial δ) (teichmuller_lift_inl i)).coeff m) := by
    simp [homogeneous_poly_def, coeff_map]
  rw [coeff_map, coeff_sub, hB, coeff_of_degree_delta_poly]
  split_ifs with hm
  · simp [normalized_aeval, curry_pair_fn]
  · rw [homogeneous_coeff_outside_antidiag_zero (taylor_shift_is_homogeneous _ _ _ hδ) hm,
      homogeneous_coeff_outside_antidiag_zero (taylor_shift_is_homogeneous _ _ _ hδ) hm]
    simp

theorem shift_vanishes_at_zero {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) {u : Fin 3 → ℤ} (hu : u i = 0) : normalized_aeval i δ u (gen_element_of_index_schanuel_main_existence Δ (homogeneous_generating_polynomial δ)) = 0 := by
  rw [← inverse_series_map_injective, map_shift_eq_difference hδ]
  exact discriminant_vanishing_under_degenerate_eval hΔ _ (linear_substitution_def i u) i
    ((homogeneous_poly_is_homogeneous_teichmuller_shift_evaluation i hδ).sub (taylor_shift_is_homogeneous i _ _ hδ)) (substitution_at_zero_is_one hu)
    (eval_taylor_truncation_vanishes δ _ (substitution_at_zero_is_one hu)) fun k hk => eval_pderiv_taylor_truncation_vanishes δ _ (substitution_at_zero_is_one hu) hk

private lemma eval_in_ideal_span {i : Fin 3} (u : Fin 3 → ℤ) (p : quotient_etale_pderiv_vanishing field_setup)
    (hp : eval (fun j => rename some (teichmuller_lift_inl i j)) p = 0) :
    eval (linear_substitution_def i u) p ∈ Ideal.span {(X none : field_setup)} := by
  have h := eval_linear_approx_mod_s p (fun j => rename some (teichmuller_lift_inl i j)) (fun j => (u j : field_setup)) (X none)
  rwa [← substitution_decomposition_teichmuller_shift_evaluation, hp, sub_zero] at h

theorem shift_minus_rename_in_ideal (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) (p : hahn_series_coefficient_bounds) :
    normalized_aeval i δ u p - rename some (curry_pair_fn i δ p) ∈ Ideal.span {(X none : field_setup)} := by
  set J : Ideal field_setup := Ideal.span {(X none : field_setup)}
  have hcoeff : ∀ m, (trunc_lt i δ (homogeneous_poly_def i δ) (linear_substitution_def i u)).coeff m ∈ J := by
    intro m
    rw [trunc_lt, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_C_mul]
    refine J.add_mem (J.mul_mem_right _ (eval_in_ideal_span u _ (eval_homogeneous_poly_at_rename_zero i δ)))
      (J.sum_mem fun j hj => J.mul_mem_right _ (eval_in_ideal_span u _ ?_))
    exact pderiv_eval_at_rename_zero δ (by simpa using hj)
  have key : (Ideal.Quotient.mk J).comp (normalized_aeval i δ u) =
      (Ideal.Quotient.mk J).comp (((rename (some : variable_index_type_hensel_setup_definitions → Option variable_index_type_hensel_setup_definitions)).toRingHom).comp (curry_pair_fn i δ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (j | m)
      · simp [normalized_aeval, curry_pair_fn]
      · simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq]
        simpa [normalized_aeval, curry_pair_fn] using J.neg_mem (hcoeff m)
  have := congrArg (fun f => f p) key
  simp only [RingHom.comp_apply] at this
  rw [← Ideal.Quotient.eq]
  simpa using this

theorem shift_eval_expansion {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    normalized_aeval i δ u (eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ)) = - eval (linear_substitution_def i u) (homogeneous_poly_def i δ) +
      X none * ∑ j, (u j : field_setup) * eval (linear_substitution_def i u) (pderiv j (homogeneous_poly_def i δ)) := by
  rw [eval_commutes_with_ring_hom_hensel_setup_definitions, eval_hom_composes_with_rename, map_shift_eq_difference hδ, map_sub, eval_homogeneous_poly_at_rename_zero, eval_taylor_shift_expanded,
    ← Finset.sum_compl_add_sum {i}]
  simp only [Finset.sum_singleton, hu, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  have h1 : rename some (teichmuller_lift_inl i i) = (1 : field_setup) := by simp [teichmuller_lift_inl]
  rw [h1, one_pow, mul_one]
  have h2 : ∀ j, rename some (teichmuller_lift_inl i j) - linear_substitution_def i u j * 1 = -(X none * (u j : field_setup)) := by
    intro j; simp [linear_substitution_def]
  simp only [one_pow, one_mul, h2]
  rw [zero_sub, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem shift_eval_partial_deriv {i k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) (hk : k ≠ i) :
    normalized_aeval i δ u (eval (teichmuller_lift_inl i) (pderiv k (homogeneous_generating_polynomial δ))) =
      - eval (linear_substitution_def i u) (pderiv k (homogeneous_poly_def i δ)) := by
  rw [eval_commutes_with_ring_hom_hensel_setup_definitions, eval_hom_composes_with_rename, ← pderiv_map, map_shift_eq_difference hδ, map_sub, map_sub,
    pderiv_eval_at_rename_zero δ hk, eval_partial_deriv_taylor_shift δ _ _ _ hk]
  simp [teichmuller_lift_inl]

end teichmuller_shift_evaluation

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
