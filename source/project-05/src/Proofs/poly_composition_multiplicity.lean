module
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

private lemma root_multiplicity_derivative_comp {P Q : ℂ[X]} (hQ : Q.Separable)
    (hP : derivative P ≠ 0) {z : ℂ} (hz : (Q.comp P).IsRoot z) :
    (derivative P).rootMultiplicity z = (Q.comp P).rootMultiplicity z - 1 := by
  set α := P.eval z
  have hα : Q.IsRoot α := by simpa [IsRoot, eval_comp, α] using hz
  set g₁ := Q /ₘ (X - C α)
  have coeff_eq_one : (X - C α) * g₁ = Q := mul_divByMonic_eq_iff_isRoot.mpr hα
  have hg₁ : g₁.eval α ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h
    have hsq : (X - C α) * (X - C α) ∣ Q := ⟨q, by rw [← coeff_eq_one, hq]; ring⟩
    exact not_isUnit_X_sub_C α (hQ.squarefree _ hsq)
  have hPα : derivative (P - C α) = derivative P := by simp
  have h_poly_nonzero : P - C α ≠ 0 := fun h ↦ hP (by rw [← hPα, h, derivative_zero])
  have not_root : ¬ (g₁.comp P).IsRoot z := by simpa [IsRoot, eval_comp] using hg₁
  have h_comp_ne_zero : g₁.comp P ≠ 0 := fun h ↦ not_root (by rw [h]; simp [IsRoot])
  have hF : Q.comp P = (P - C α) * g₁.comp P := by
    rw [← coeff_eq_one, mul_comp, sub_comp, X_comp, C_comp]
  have bounded_integral_power_and_root : (P - C α).IsRoot z := by simp [IsRoot, α]
  rw [← hPα, derivative_rootMultiplicity_of_root bounded_integral_power_and_root, hF,
    rootMultiplicity_mul (mul_ne_zero h_poly_nonzero h_comp_ne_zero), rootMultiplicity_eq_zero not_root, add_zero]

theorem composition_factorization_instance : composition_factorization := by
  intro p g hp hg asymptotic_coefficient_limit
  set φ := algebraMap ℚ ℂ
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [Ne, comp_eq_zero_iff, not_or, not_and]
    refine ⟨hg.ne_zero, fun _ h ↦ ?_⟩
    have := congrArg natDegree h
    rw [natDegree_C] at this
    omega
  set P := p.map φ
  set Q := g.map φ
  have lift_zmod_deriv_eq_map : (g.comp p).map φ = Q.comp P := Polynomial.map_comp _ _ _
  have h_map_rho_eq : (derivative p).map φ = derivative P := (derivative_map _ _).symm
  have h_deriv_root_implies : ∀ z, (derivative P).IsRoot z → (Q.comp P).IsRoot z := by
    intro z hz
    have := asymptotic_coefficient_limit z (by rwa [aeval_def, eval₂_eq_eval_map, h_map_rho_eq])
    simpa [IsRoot, eval_comp, P, Q, φ, eval_map_algebraMap] using this
  have hP' : derivative P ≠ 0 := by rw [← h_map_rho_eq]; exact Polynomial.map_ne_zero hp'
  have hQ : Q.Separable := hg.map
  have h_comp_ne_zero_2 : Q.comp P ≠ 0 := by rw [← lift_zmod_deriv_eq_map]; exact Polynomial.map_ne_zero hF0
  have key := fun z hz ↦ root_multiplicity_derivative_comp hQ hP' (z := z) hz
  have hdvd : derivative P ∣ Q.comp P := by
    classical
    rw [IsAlgClosed.dvd_iff_roots_le_roots hP' h_comp_ne_zero_2, Multiset.le_iff_count]
    intro z
    simp only [count_roots]
    by_cases hz : (derivative P).IsRoot z
    · rw [key z (h_deriv_root_implies z hz)]
      omega
    · rw [rootMultiplicity_eq_zero hz]
      omega
  obtain ⟨G, hG⟩ := (map_dvd_map' φ (x := derivative p) (y := g.comp p)).mp
    (by rw [h_map_rho_eq, lift_zmod_deriv_eq_map]; exact hdvd)
  have hFG : Q.comp P = derivative P * G.map φ := by rw [← lift_zmod_deriv_eq_map, hG, Polynomial.map_mul, h_map_rho_eq]
  have h_min_spec : G.map φ ≠ 0 := fun h ↦ h_comp_ne_zero_2 (by rw [hFG, h, mul_zero])
  have h_nonzero_conductor : ∀ z, (G.map φ).rootMultiplicity z = if (Q.comp P).IsRoot z then 1 else 0 := by
    intro z
    have hm := rootMultiplicity_mul (x := z) (hFG ▸ h_comp_ne_zero_2)
    rw [← hFG] at hm
    split_ifs with hz
    · have h1 := key z hz
      have h2 : 0 < (Q.comp P).rootMultiplicity z := (rootMultiplicity_pos h_comp_ne_zero_2).2 hz
      omega
    · rw [rootMultiplicity_eq_zero hz] at hm
      omega
  refine ⟨G, hG, ?_, (g.comp p).natDegree, ?_⟩
  · classical
    rw [← separable_map φ, ← nodup_roots_iff_of_splits h_min_spec (IsAlgClosed.splits _),
      Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots, h_nonzero_conductor]
    split_ifs <;> omega
  · classical
    rw [← map_dvd_map' φ, Polynomial.map_pow, lift_zmod_deriv_eq_map,
      IsAlgClosed.dvd_iff_roots_le_roots h_comp_ne_zero_2 (pow_ne_zero _ h_min_spec), Multiset.le_iff_count]
    intro z
    rw [roots_pow, Multiset.count_nsmul, count_roots (G.map φ), h_nonzero_conductor]
    split_ifs with hz
    · calc _ ≤ Multiset.card (Q.comp P).roots := Multiset.count_le_card _ _
        _ ≤ (Q.comp P).natDegree := card_roots' _
        _ = _ := by rw [← lift_zmod_deriv_eq_map, natDegree_map, mul_one]
    · rw [count_roots, rootMultiplicity_eq_zero hz]
      simp

end valuation_height_bounds_4
