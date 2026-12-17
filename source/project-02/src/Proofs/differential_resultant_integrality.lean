import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.integrality_resultants.differential_resultant_integrality

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

private lemma aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {σ R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : B) (x : σ → B) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    total_coeff_degree]
  ring

private lemma inverse_series_map_injective {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : quotient_etale_pderiv_vanishing B) : gen_element_of_index_schanuel_main_existence Δ (map f G) = f (gen_element_of_index_schanuel_main_existence Δ G) := by
  simp only [gen_element_of_index_schanuel_main_existence, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ B)) (algebraMap ℤ C)]

private lemma aeval_map_homogeneous_scaling {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    {P : MvPolynomial (Fin 3) B} {n : ℕ} (h : P.IsHomogeneous n) (c : C) (Y : Fin 3 → B) :
    aeval (c • fun k => f (Y k)) (map f P) = c ^ n * f (eval Y P) := by
  rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (h.map f)]
  congr 1
  rw [aeval_def, eval₂_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem ideal_factorization_identity (hsq : gradient_vanishing_mod_ideal) {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) {A K : Type} [CommRing A] [Field K] (ι : A →+* K) {G : quotient_etale_pderiv_vanishing A}
    (hG : G.IsHomogeneous δ) {Y : Fin 3 → A} (hY : eval Y G = 0) {t : K}
    (ht : ∀ k, t * ι (eval Y (pderiv k G)) ∈ ι.range) (j : Fin 3) :
    (∃ (n : ℕ) (a : A), t ^ 2 * ι (gen_element_of_index_schanuel_main_existence Δ G) * ι (Y j) ^ n = ι a) ∧
      ∃ (n : ℕ) (a : A), t * ι (gen_element_of_index_schanuel_main_existence Δ G) * ι (Y j) ^ n = ι a := by
  by_cases h0 : ι (Y j) = 0
  · exact ⟨⟨1, 0, by simp [h0]⟩, ⟨1, 0, by simp [h0]⟩⟩
  have hu : IsUnit (ι (Y j)) := isUnit_iff_ne_zero.mpr h0
  let R := Localization.Away (Y j)
  let φ : R →+* K := IsLocalization.Away.lift (Y j) hu
  have hφ : ∀ a : A, φ (algebraMap A R a) = ι a := IsLocalization.Away.lift_eq (Y j) hu
  let u : R := IsLocalization.Away.invSelf (Y j)
  let x : Fin 3 → R := u • fun k => algebraMap A R (Y k)
  let algebraic_group_decomposition : quotient_etale_pderiv_vanishing R := map (algebraMap A R) G
  let S : Subring K := φ.range
  have h_iota_mem : ∀ a : A, ι a ∈ S := fun a => ⟨algebraMap A R a, hφ a⟩
  have quasiconvex_descendant : ∀ r : R, φ r ∈ S := fun r => ⟨r, rfl⟩
  have hx : x j = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, u]
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (Y j)
  have log_height_eq_2 : ∀ k, braid_vector algebraic_group_decomposition x k = u ^ (δ - 1) * algebraMap A R (eval Y (pderiv k G)) := by
    intro k
    simp only [braid_vector, algebraic_group_decomposition, x]
    rw [pderiv_map, aeval_map_homogeneous_scaling (algebraMap A R) hG.pderiv u Y]
  have house_zero_eq_zero_house_function_and_theta_polynomials : eval x algebraic_group_decomposition = 0 := by
    have h := aeval_map_homogeneous_scaling (algebraMap A R) hG u Y
    change (aeval x) algebraic_group_decomposition = 0
    simp only [algebraic_group_decomposition, x]
    rw [h, hY, map_zero, mul_zero]
  let I : Ideal R := Ideal.span (Set.range (braid_vector algebraic_group_decomposition x))
  have h_house_zero := (hsq δ Δ hδ hΔ R algebraic_group_decomposition x j I (hG.map _) hx (fun k => Ideal.subset_span ⟨k, rfl⟩)).1 house_zero_eq_zero_house_function_and_theta_polynomials
  have complex_sign_to_zmod2 : φ (gen_element_of_index_schanuel_main_existence Δ algebraic_group_decomposition) = ι (gen_element_of_index_schanuel_main_existence Δ G) := by
    simp only [algebraic_group_decomposition]
    rw [inverse_series_map_injective, hφ]
  let T : Ideal R :=
    { carrier := {z | t * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (quasiconvex_descendant c) hz }
  let iterated_tower_bounds : Ideal R :=
    { carrier := {z | t ^ 2 * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (quasiconvex_descendant c) hz }
  have h_subset_2 : I ≤ T := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show t * φ (braid_vector algebraic_group_decomposition x k) ∈ S
    rw [log_height_eq_2, map_mul, map_pow, hφ, mul_left_comm]
    obtain ⟨a, ha⟩ := ht k
    refine S.mul_mem (S.pow_mem (quasiconvex_descendant u) _) ?_
    rw [← ha]
    exact h_iota_mem a
  have h_sq_le_tower : I ^ 2 ≤ iterated_tower_bounds := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    show t ^ 2 * φ (a * b) ∈ S
    have h1 : t * φ a ∈ S := h_subset_2 ha
    have h2 : t * φ b ∈ S := h_subset_2 hb
    rw [map_mul, show t ^ 2 * (φ a * φ b) = (t * φ a) * (t * φ b) by ring]
    exact S.mul_mem h1 h2
  have h_pair_in_s_2 : t * φ (gen_element_of_index_schanuel_main_existence Δ algebraic_group_decomposition) ∈ S := h_subset_2 (Ideal.pow_le_self two_ne_zero h_house_zero)
  have pair_in_set : t ^ 2 * φ (gen_element_of_index_schanuel_main_existence Δ algebraic_group_decomposition) ∈ S := h_sq_le_tower h_house_zero
  rw [complex_sign_to_zmod2] at h_pair_in_s_2 pair_in_set
  have h_eval_lift_zero : ∀ s ∈ S, ∃ (n : ℕ) (a : A), s * ι (Y j) ^ n = ι a := by
    rintro s ⟨r, rfl⟩
    obtain ⟨⟨a, ⟨y, hy⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Y j)) r
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hy
    refine ⟨n, a, ?_⟩
    have := congrArg φ (IsLocalization.mk'_spec R a (⟨Y j ^ n, hy⟩ : Submonoid.powers (Y j)))
    rw [map_mul, hφ, hφ, map_pow] at this
    exact this
  exact ⟨h_eval_lift_zero _ pair_in_set, h_eval_lift_zero _ h_pair_in_s_2⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.integrality_resultants.differential_resultant_integrality
