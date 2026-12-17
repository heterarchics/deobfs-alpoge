import Proofs.hensel_dvr_implications
import Proofs.taylor_shift_polynomial
import Proofs.discriminant_ring_map_commute

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open taylor_shift_polynomial discriminant_ring_map_commute

namespace hensel_setup_definitions

abbrev variable_index_type_hensel_setup_definitions : Type := Fin 3 ⊕ (Fin 3 →₀ ℕ)

abbrev hahn_series_coefficient_bounds : Type := MvPolynomial variable_index_type_hensel_setup_definitions ℤ

def teichmuller_lift_inl (i : Fin 3) : Fin 3 → hahn_series_coefficient_bounds := fun j => if j = i then 1 else X (Sum.inl j)

def homogeneous_generating_polynomial (δ : ℕ) : quotient_etale_pderiv_vanishing hahn_series_coefficient_bounds :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (X (Sum.inr m))

def specialized_ideal (i : Fin 3) (δ : ℕ) : Ideal hahn_series_coefficient_bounds :=
  Ideal.span (insert (eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ))
    (Set.range fun j => eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ))))

def specialize {R : Type} [CommRing R] (G : quotient_etale_pderiv_vanishing R) (x : Fin 3 → R) : hahn_series_coefficient_bounds →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim x fun m => G.coeff m)

private theorem finsupp_antidiag_degree_iff_hensel_setup_definitions {δ : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Finset.finsuppAntidiag Finset.univ δ ↔ m.degree = δ := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem homogeneous_polynomial_sum_decomposition {R : Type} [CommRing R] {δ : ℕ} {P : quotient_etale_pderiv_vanishing R}
    (hP : P.IsHomogeneous δ) :
    ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (P.coeff m) = P := by
  conv_rhs => rw [P.as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [finsupp_antidiag_degree_iff_hensel_setup_definitions]
    by_contra h
    exact (mem_support_iff.mp hm) (hP.coeff_eq_zero h)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, monomial_zero]

private theorem map_generating_polynomial_gives_homogeneous {R : Type} [CommRing R] {δ : ℕ} (φ : hahn_series_coefficient_bounds →+* R) {P : quotient_etale_pderiv_vanishing R}
    (hP : P.IsHomogeneous δ) (hφ : ∀ m, m.degree = δ → φ (X (Sum.inr m)) = P.coeff m) :
    map φ (homogeneous_generating_polynomial δ) = P := by
  conv_rhs => rw [← homogeneous_polynomial_sum_decomposition hP]
  simp only [homogeneous_generating_polynomial, map_sum, map_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ m (finsupp_antidiag_degree_iff_hensel_setup_definitions.mp hm)]

private theorem coeff_of_degree_delta_poly {δ : ℕ} {m : Fin 3 →₀ ℕ} (hm : m.degree = δ) :
    (homogeneous_generating_polynomial δ).coeff m = X (Sum.inr m) := by
  classical
  rw [homogeneous_generating_polynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [finsupp_antidiag_degree_iff_hensel_setup_definitions.mpr hm]

private theorem eval_commutes_with_ring_hom_hensel_setup_definitions {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : quotient_etale_pderiv_vanishing R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem specialize_maps_generating_to_G {R : Type} [CommRing R] {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} (x : Fin 3 → R)
    (hG : G.IsHomogeneous δ) : map (specialize G x) (homogeneous_generating_polynomial δ) = G :=
  map_generating_polynomial_gives_homogeneous _ hG fun m _ => by simp [specialize]

theorem specialize_commutes_with_eval_substitution {R : Type} [CommRing R] {i : Fin 3} (G : quotient_etale_pderiv_vanishing R) {x : Fin 3 → R}
    (hx : x i = 1) (p : quotient_etale_pderiv_vanishing hahn_series_coefficient_bounds) :
    specialize G x (eval (teichmuller_lift_inl i) p) = eval x (map (specialize G x) p) := by
  have hc : specialize G x ∘ teichmuller_lift_inl i = x := by
    funext j
    by_cases h : j = i
    · subst h; simp [teichmuller_lift_inl, hx]
    · simp [teichmuller_lift_inl, h, specialize]
  rw [eval_commutes_with_ring_hom_hensel_setup_definitions, hc]

def curry_pair_fn (i : Fin 3) (δ : ℕ) : hahn_series_coefficient_bounds →+* hahn_series_coefficient_bounds :=
  eval₂Hom (Int.castRingHom hahn_series_coefficient_bounds) (Sum.elim (fun j => X (Sum.inl j))
    fun m => X (Sum.inr m) - (trunc_lt i δ (homogeneous_generating_polynomial δ) (teichmuller_lift_inl i)).coeff m)

theorem poly_is_homogeneous (δ : ℕ) : (homogeneous_generating_polynomial δ).IsHomogeneous δ :=
  IsHomogeneous.sum _ _ _ fun _ hm => isHomogeneous_monomial _ (finsupp_antidiag_degree_iff_hensel_setup_definitions.mp hm)

theorem map_poly_decomposition (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) :
    map (curry_pair_fn i δ) (homogeneous_generating_polynomial δ) = homogeneous_generating_polynomial δ - trunc_lt i δ (homogeneous_generating_polynomial δ) (teichmuller_lift_inl i) :=
  map_generating_polynomial_gives_homogeneous _ ((poly_is_homogeneous δ).sub (taylor_shift_is_homogeneous i _ _ hδ)) fun m hm => by
    simp [curry_pair_fn, coeff_of_degree_delta_poly hm]

theorem ring_hom_fixes_substitution (i j : Fin 3) (δ : ℕ) : curry_pair_fn i δ (teichmuller_lift_inl i j) = teichmuller_lift_inl i j := by
  by_cases h : j = i
  · simp [teichmuller_lift_inl, h]
  · simp only [teichmuller_lift_inl, h, ↓reduceIte, curry_pair_fn, coe_eval₂Hom, eval₂_X, Sum.elim_inl]

private theorem ring_hom_compose_substitution (i : Fin 3) (δ : ℕ) : curry_pair_fn i δ ∘ teichmuller_lift_inl i = teichmuller_lift_inl i := by
  funext j
  exact ring_hom_fixes_substitution i j δ

private theorem coeff_in_ideal_hensel_setup_definitions (i : Fin 3) (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (trunc_lt i δ (homogeneous_generating_polynomial δ) (teichmuller_lift_inl i)).coeff m ∈ specialized_ideal i δ := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ p q : quotient_etale_pderiv_vanishing hahn_series_coefficient_bounds, (p + q).coeff m = p.coeff m + q.coeff m := fun p q => by simp
  rw [trunc_lt, bound_add_diophantine_approximation_bounds_7, coeff_sum]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j _ => ?_)
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem difference_in_ideal_hensel_setup_definitions (i : Fin 3) (δ : ℕ) (p : hahn_series_coefficient_bounds) : p - curry_pair_fn i δ p ∈ specialized_ideal i δ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [curry_pair_fn]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, show p * X v - curry_pair_fn i δ p * curry_pair_fn i δ (X v) =
      (p - curry_pair_fn i δ p) * X v + curry_pair_fn i δ p * (X v - curry_pair_fn i δ (X v)) by ring]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases v with j | m
    · simp [curry_pair_fn]
    · simpa [curry_pair_fn] using coeff_in_ideal_hensel_setup_definitions i δ m

theorem eval_pderiv_fixed {i j k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (hj : j ≠ i) (hk : k ≠ i) :
    curry_pair_fn i δ (eval (teichmuller_lift_inl i) (pderiv j (pderiv k (homogeneous_generating_polynomial δ)))) =
      eval (teichmuller_lift_inl i) (pderiv j (pderiv k (homogeneous_generating_polynomial δ))) := by
  rw [eval_commutes_with_ring_hom_hensel_setup_definitions, ring_hom_compose_substitution, ← pderiv_map, ← pderiv_map, map_poly_decomposition i hδ, map_sub, map_sub,
    double_partial_deriv_taylor_shift_vanishes δ _ _ hj hk, sub_zero]

theorem homomorphism_vanishes_on_ideal_element {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) : curry_pair_fn i δ (gen_element_of_index_schanuel_main_existence Δ (homogeneous_generating_polynomial δ)) = 0 := by
  rw [← inverse_series_map_injective, map_poly_decomposition i hδ]
  have hp : teichmuller_lift_inl i i = 1 := by simp [teichmuller_lift_inl]
  exact discriminant_vanishing_under_degenerate_eval hΔ _ (teichmuller_lift_inl i) i
    ((poly_is_homogeneous δ).sub (taylor_shift_is_homogeneous i _ _ hδ)) hp
    (eval_taylor_truncation_vanishes δ _ hp) fun k hk => eval_pderiv_taylor_truncation_vanishes δ _ hp hk

private def quadratic_form_def_hensel_setup_definitions (i : Fin 3) (δ : ℕ) : quotient_etale_pderiv_vanishing ℤ := X i ^ (δ - 2) * (X (i + 1) ^ 2 + X (i + 2) ^ 2)

theorem hessian_minor_nonzero (i : Fin 3) {δ : ℕ} (hδ : 2 ≤ δ) :
    eval (teichmuller_lift_inl i) (pderiv (i + 1) (pderiv (i + 1) (homogeneous_generating_polynomial δ))) *
        eval (teichmuller_lift_inl i) (pderiv (i + 2) (pderiv (i + 2) (homogeneous_generating_polynomial δ))) -
      eval (teichmuller_lift_inl i) (pderiv (i + 1) (pderiv (i + 2) (homogeneous_generating_polynomial δ))) *
        eval (teichmuller_lift_inl i) (pderiv (i + 2) (pderiv (i + 1) (homogeneous_generating_polynomial δ))) ≠ 0 := by
  intro h
  let ψ : hahn_series_coefficient_bounds →+* ℤ := eval₂Hom (RingHom.id ℤ)
    (Sum.elim (fun _ => 0) fun m => (quadratic_form_def_hensel_setup_definitions i δ).coeff m)
  have hT : (quadratic_form_def_hensel_setup_definitions i δ).IsHomogeneous δ := by
    have h2 : δ = (δ - 2) + 2 := by omega
    rw [quadratic_form_def_hensel_setup_definitions]; conv_rhs => rw [h2]
    exact ((isHomogeneous_X_pow _ _).mul
      (((isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)))
  have is_unit_preserved_under_ring_map : map ψ (homogeneous_generating_polynomial δ) = quadratic_form_def_hensel_setup_definitions i δ := map_generating_polynomial_gives_homogeneous ψ hT fun m _ => by simp [ψ]
  have existence_special_eigenvector : ψ ∘ teichmuller_lift_inl i = fun j => if j = i then 1 else 0 := by
    funext j; by_cases hj : j = i
    · simp [teichmuller_lift_inl, hj]
    · simp [teichmuller_lift_inl, hj, ψ]
  have key : ∀ j k, ψ (eval (teichmuller_lift_inl i) (pderiv j (pderiv k (homogeneous_generating_polynomial δ)))) =
      eval (fun l => if l = i then 1 else 0) (pderiv j (pderiv k (quadratic_form_def_hensel_setup_definitions i δ))) := by
    intro j k
    rw [eval_commutes_with_ring_hom_hensel_setup_definitions, existence_special_eigenvector, ← pderiv_map, ← pderiv_map, is_unit_preserved_under_ring_map]
  have e := congrArg ψ h
  rw [map_sub, map_mul, map_mul, key, key, key, key, map_zero] at e
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp [quadratic_form_def_hensel_setup_definitions, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h1, h2, h12,
    h1.symm, h2.symm, h12.symm] at e

theorem ideal_element_decomposition_hensel_setup_definitions {i : Fin 3} {δ : ℕ} {p : hahn_series_coefficient_bounds} (hp : p ∈ specialized_ideal i δ) :
    ∃ (a : hahn_series_coefficient_bounds) (b : Fin 3 → hahn_series_coefficient_bounds), p = eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ) * a +
      ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ)) * b j := by
  obtain ⟨a, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  have hi : teichmuller_lift_inl i i = 1 := by simp [teichmuller_lift_inl]
  have euler : eval (teichmuller_lift_inl i) (pderiv i (homogeneous_generating_polynomial δ)) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      teichmuller_lift_inl i j * eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ)) = δ * eval (teichmuller_lift_inl i) (homogeneous_generating_polynomial δ) := by
    have e := congrArg (eval (teichmuller_lift_inl i)) (poly_is_homogeneous δ).sum_X_mul_pderiv
    rw [map_sum, Fintype.sum_eq_add_sum_compl i, map_nsmul, nsmul_eq_mul] at e
    simp only [map_mul, eval_X, hi, one_mul] at e
    exact e
  refine ⟨a + c i * δ, fun j => c j - c i * teichmuller_lift_inl i j, ?_⟩
  have hs : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ)) *
      (c j - c i * teichmuller_lift_inl i j) = ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ)) -
      c i * ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), teichmuller_lift_inl i j * eval (teichmuller_lift_inl i) (pderiv j (homogeneous_generating_polynomial δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_eq_add_sum_compl i, hs]
  linear_combination (c i) * euler

end hensel_setup_definitions

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
