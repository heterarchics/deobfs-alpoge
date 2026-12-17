module
public import Proofs.cone_bound_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

structure Cone.cone_extension_data (𝒞 : Cone) where
  I : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  le : 𝒞.I ≤ I
  cohomology_at_zero : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent 𝒞.action_2 m G ∈ I
  Δ : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous 𝒞.action_2 m
  dvd : ∀ α, 𝒞.Δ α ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (𝒞.eqn α))

def Cone.cone_extension_data.span_set {𝒞 : Cone} (E : 𝒞.cone_extension_data) : Cone :=
  { 𝒞 with
    I := E.I
    cohomology_at_zero := E.cohomology_at_zero
    integral := fun y => (𝒞.integral y).imp fun _ h => ⟨h.1, E.le h.2⟩
    in_ring := fun α i => E.le (𝒞.in_ring α i)
    Δ := E.Δ
    weighted_homogeneous := E.homogeneous
    det_divides_delta := fun α => (𝒞.det_divides_delta α).trans (E.dvd α)
    span := E.span }

def Cone.cone_scaling_extension (𝒞 : Cone) (N : ℤ) : 𝒞.cone_extension_data where
  I := 𝒞.I
  le := le_rfl
  cohomology_at_zero := 𝒞.cohomology_at_zero
  Δ α := C N * 𝒞.Δ α
  homogeneous α := (𝒞.weighted_homogeneous α).imp fun _ h => h.C_mul N
  dvd _ := dvd_mul_left _ _
  span α G hG := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (𝒞.span α G hG)

namespace equal_sums_powers_main

theorem witt_vector_unit_of_coprime_graded_kernel_cone {p : ℕ} [Fact p.Prime] (k S : Type) [Field k] [CharP k p]
    [CommRing S] [Algebra k S] {N : ℕ} (hN : ¬ p ∣ N) : IsUnit (N : WittVector p S) := by
  have h : IsUnit (N : WittVector p k) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_natCast]
    exact mt (CharP.cast_eq_zero_iff k p N).mp hN
  simpa using h.map (WittVector.map (algebraMap k S))

theorem aeval_vanishing_mod_prime_power {p : ℕ} [Fact p.Prime] (k : Type) {S σ : Type} [Field k]
    [CharP k p] [CommRing S] [Algebra k S] {N n : ℕ} (hN : ¬ p ∣ N)
    {J : Ideal (MvPolynomial σ ℤ)} {y : tree_truncation_data p σ S} (hy : ∀ G ∈ J, aeval y G = 0)
    {G : MvPolynomial σ ℤ} (hG : (N : MvPolynomial σ ℤ) ^ n * G ∈ J) : aeval y G = 0 := by
  have h := hy _ hG
  rw [map_mul, map_pow, map_natCast] at h
  exact ((witt_vector_unit_of_coprime_graded_kernel_cone k S hN).pow n).mul_right_eq_zero.mp h

theorem cone_subcone_inherits_property {𝒞 : Cone} (E : 𝒞.cone_extension_data) {c : ℕ}
    (h : 𝒞.cone_bounded_degree_monic_family c) : E.span_set.cone_bounded_degree_monic_family c := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, fun y hy => ⟨(hq y hy).1, E.le (hq y hy).2⟩, hsum⟩

theorem cone_subcone_bound_upgrade {𝒞 : Cone} (E : 𝒞.cone_extension_data) {N : ℕ} (hN : 0 < N)
    (h_t_mem_invariant : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n) {g e b : ℕ}
    {p₀ : ℕ → ℕ} (h : E.span_set.cone_witt_vector_condition g e b p₀) :
    𝒞.cone_witt_vector_condition g e b fun d => max (p₀ d) N := by
  intro d p _ hp x hx
  have h_prime_contains : ¬ p ∣ N := fun hdvd =>
    absurd (Nat.le_of_dvd hN hdvd) ((le_max_right _ _).trans_lt hp).not_ge
  have h_point_eq : ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
      (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.cone_good_point y → E.span_set.cone_good_point y := by
    intro S _ _ y ⟨hI, α, hα⟩
    refine ⟨fun G hG => (h_t_mem_invariant G hG).elim fun _ hn =>
      aeval_vanishing_mod_prime_power (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h_prime_contains hI hn, α, ?_⟩
    obtain ⟨n, hn⟩ := hΔ α
    have hdvd := map_dvd WittVector.constantCoeff (map_dvd (aeval y) hn)
    rw [map_pow, map_mul, map_natCast, map_pow, map_mul] at hdvd
    exact isUnit_of_dvd_unit hdvd
      ((((witt_vector_unit_of_coprime_graded_kernel_cone (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S h_prime_contains).map _).mul hα).pow n)
  obtain ⟨P, total_coeff_degree, kernel_nonzero, analyticity_hyp_2⟩ := h d p ((le_max_left _ _).trans_lt hp) x
    fun j => h_point_eq _ _ (hx j)
  exact ⟨P, total_coeff_degree, kernel_nonzero, fun S _ _ y hy => analyticity_hyp_2 S y (h_point_eq S y hy)⟩

end equal_sums_powers_main

end bounded_height_framework.gaussian_theta_transformations
