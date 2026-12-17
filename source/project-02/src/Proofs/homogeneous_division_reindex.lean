import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_division_reindexing

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

variable {R : Type} [CommRing R]

private def three_to_two_var_equiv : quotient_etale_pderiv_vanishing R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
  (renameEquiv R (Equiv.swap (0 : Fin 3) 2)).trans (finSuccEquiv R 2)

private lemma natDegree_of_reindexed_poly (P : quotient_etale_pderiv_vanishing R) :
    (three_to_two_var_equiv P).natDegree = degreeOf 2 P := by
  simp only [three_to_two_var_equiv, AlgEquiv.trans_apply, renameEquiv_apply]
  rw [natDegree_finSuccEquiv]
  have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 3) 2).injective 2
  rwa [Equiv.swap_apply_right] at h

private lemma coeff_of_reindexed_poly (P : quotient_etale_pderiv_vanishing R) (i : ℕ) :
    ((three_to_two_var_equiv P).coeff i).coeff 0 = P.coeff (Finsupp.single 2 i) := by
  simp only [three_to_two_var_equiv, AlgEquiv.trans_apply, renameEquiv_apply]
  rw [finSuccEquiv_coeff_coeff]
  have hs : (0 : Fin 2 →₀ ℕ).cons i = (Finsupp.single 2 i).mapDomain (Equiv.swap (0 : Fin 3) 2) := by
    rw [Finsupp.mapDomain_single, Equiv.swap_apply_right]
    ext j
    cases j using Fin.cases <;> simp
  rw [hs, coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 3) 2).injective]

private lemma monic_homogeneous_reindexed_coeff_le {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) :
    (three_to_two_var_equiv G).coeff δ = 1 ∧ (three_to_two_var_equiv G).natDegree ≤ δ := by
  refine ⟨?_, ?_⟩
  · have hh : ((three_to_two_var_equiv G).coeff δ).IsHomogeneous 0 := by
      simp only [three_to_two_var_equiv, AlgEquiv.trans_apply, renameEquiv_apply]
      exact hG.rename_isHomogeneous.finSuccEquiv_coeff_isHomogeneous δ 0 (add_zero δ)
    ext m
    by_cases hm : m = 0
    · subst hm
      rw [coeff_of_reindexed_poly, h1]
      simp
    · have h0 : (1 : MvPolynomial (Fin 2) R).coeff m = 0 := by
        rw [coeff_one]
        simp [Ne.symm hm]
      rw [h0]
      by_contra kernel_nonzero
      apply hm
      have hw := hh kernel_nonzero
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
      ext j
      have hj : m j ≤ m.sum fun _ e => e := by
        by_cases hj : j ∈ m.support
        · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
        · simp [Finsupp.notMem_support_iff.mp hj]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  · rw [natDegree_of_reindexed_poly]
    exact (degreeOf_le_totalDegree G 2).trans hG.totalDegree_le

private lemma division_by_monic_homogeneous_homogeneous_division_reindexing {δ : ℕ} (hδ : 0 < δ) {G : quotient_etale_pderiv_vanishing R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (H : quotient_etale_pderiv_vanishing R) :
    ∃ Q H₀ : quotient_etale_pderiv_vanishing R, degreeOf 2 H₀ < δ ∧ H = G * Q + H₀ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, 0, by simpa using hδ, Subsingleton.elim _ _⟩
  obtain ⟨hc, hle⟩ := monic_homogeneous_reindexed_coeff_le hG h1
  have hm : (three_to_two_var_equiv G).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one δ hle hc
  have total_coeff_degree : (three_to_two_var_equiv G).natDegree = δ :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have kernel_nonzero : three_to_two_var_equiv G ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at total_coeff_degree
    omega
  set P := three_to_two_var_equiv H
  refine ⟨three_to_two_var_equiv.symm (P /ₘ three_to_two_var_equiv G), three_to_two_var_equiv.symm (P %ₘ three_to_two_var_equiv G), ?_, ?_⟩
  · rw [← natDegree_of_reindexed_poly, AlgEquiv.apply_symm_apply, ← total_coeff_degree]
    exact Polynomial.natDegree_modByMonic_lt P hm kernel_nonzero
  · apply three_to_two_var_equiv.injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, add_comm]
    exact (Polynomial.modByMonic_add_div P (three_to_two_var_equiv G)).symm

private lemma homogeneous_component_mul_monic {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} (hG : G.IsHomogeneous δ)
    (Q : quotient_etale_pderiv_vanishing R) (k : ℕ) :
    homogeneousComponent (δ + k) (G * Q) = G * homogeneousComponent k Q := by
  conv_lhs => rw [← sum_homogeneousComponent Q, Finset.mul_sum, map_sum]
  by_cases hk : k ∈ Finset.range (Q.totalDegree + 1)
  · rw [Finset.sum_eq_single k]
    · rw [homogeneousComponent_of_mem
        ((mem_homogeneousSubmodule _ _).2 (hG.mul (homogeneousComponent_isHomogeneous k Q)))]
      simp
    · intro j _ hj
      rw [homogeneousComponent_of_mem
        ((mem_homogeneousSubmodule _ _).2 (hG.mul (homogeneousComponent_isHomogeneous j Q)))]
      simp only [ite_eq_right_iff]
      intro h
      omega
    · intro h
      exact absurd hk h
  · rw [Finset.mem_range, not_lt] at hk
    rw [homogeneousComponent_eq_zero k Q (by omega), mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).2 (hG.mul (homogeneousComponent_isHomogeneous j Q)))]
    simp only [ite_eq_right_iff]
    intro h
    omega

private lemma homogeneous_component_preserves_degree_bound_homogeneous_division_reindexing {δ n : ℕ} (hδ : 0 < δ) {P : quotient_etale_pderiv_vanishing R}
    (hP : degreeOf 2 P < δ) : degreeOf 2 (homogeneousComponent n P) < δ := by
  rw [degreeOf_lt_iff hδ] at hP ⊢
  intro m hm
  apply hP m
  rw [mem_support_iff] at hm ⊢
  rw [coeff_homogeneousComponent] at hm
  intro h
  simp [h] at hm

theorem matrix_poly_decomposition {δ n : ℕ} (hδ : 0 < δ) {G H : quotient_etale_pderiv_vanishing R} (hG : G.IsHomogeneous δ)
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (hH : H.IsHomogeneous n) :
    ∃ Q H₀ : quotient_etale_pderiv_vanishing R, H₀.IsHomogeneous n ∧ degreeOf 2 H₀ < δ ∧ H = G * Q + H₀ := by
  rcases lt_or_ge n δ with hn | hn
  · exact ⟨0, H, hH, ((degreeOf_le_totalDegree H 2).trans hH.totalDegree_le).trans_lt hn,
      by simp⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨Q, H₀, hd, hQ⟩ := division_by_monic_homogeneous_homogeneous_division_reindexing hδ hG h1 H
  refine ⟨homogeneousComponent k Q, homogeneousComponent (δ + k) H₀,
    homogeneousComponent_isHomogeneous _ _, homogeneous_component_preserves_degree_bound_homogeneous_division_reindexing hδ hd, ?_⟩
  rw [← homogeneous_component_mul_monic hG, ← map_add, ← hQ, homogeneousComponent_eq_self hH]

theorem uniqueness_mod_monic_homogeneous [IsDomain R] {δ : ℕ} {G H₀ H₁ : quotient_etale_pderiv_vanishing R}
    (h1 : G.coeff (Finsupp.single 2 δ) = 1) (h₀ : degreeOf 2 H₀ < δ) (h₁ : degreeOf 2 H₁ < δ)
    (hd : G ∣ H₀ - H₁) : H₀ = H₁ := by
  obtain ⟨Q, hQ⟩ := hd
  by_cases h_log_height_nonneg_2 : Q = 0
  · rw [h_log_height_nonneg_2, mul_zero] at hQ
    exact sub_eq_zero.mp hQ
  have h_min_spec : G ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, h1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  have hle := degreeOf_sub_le 2 H₀ H₁
  rw [hQ, degreeOf_mul_eq h_min_spec h_log_height_nonneg_2] at hle
  have := max_lt h₀ h₁
  omega

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_division_reindexing
