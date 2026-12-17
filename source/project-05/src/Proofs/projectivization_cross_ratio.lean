module
public import Proofs.spectrum_conjecture_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

variable {F : Type} [Field F]

private theorem projectivization_mk_eq_of_vanishing {x y : Fin 2 → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : differential_resultant_numerator x y = 0) : Projectivization.mk F x hx = Projectivization.mk F y hy := by
  unfold differential_resultant_numerator at h
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨x 1 / y 1, funext fun i => ?_⟩
    fin_cases i
    · have : x 0 = 0 := by
        rw [h0, mul_zero, sub_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h1
      simp [h0, this]
    · simp [h1]
  · refine ⟨x 0 / y 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      field_simp
      linear_combination h

private theorem projectivization_ne_implies_vanishing_nonzero {P Q : Projectivization F (Fin 2 → F)} (hPQ : P ≠ Q) :
    differential_resultant_numerator P.rep Q.rep ≠ 0 := fun h => hPQ <| by
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q]
  exact projectivization_mk_eq_of_vanishing _ _ h

theorem main_conjecture_chain_height_conjectures_and_cross_ratio_3 : main_conjecture_chain_height_conjectures_and_cross_ratio_2 := by
  intro h_log_house_bound_12 h_analytic_cond h_valuation_filtration F _ _ δ f hf
  have hlt : (2 : ℕ∞) < {P : Projectivization F (Fin 2 → F) | f.has_degenerate_orbit P.rep}.encard :=
    lt_of_not_ge hf
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := Set.encard_eq_three.mp ht
  have hP : f.has_degenerate_orbit P.rep := height_one_spectrum_of_maximal (by simp)
  have hQ : f.has_degenerate_orbit Q.rep := height_one_spectrum_of_maximal (by simp)
  have hR : f.has_degenerate_orbit R.rep := height_one_spectrum_of_maximal (by simp)
  obtain ⟨g₀, M₀, hg₀, h_approx_bound_15⟩ := h_analytic_cond F δ f P.rep Q.rep R.rep hP hQ hR
    (projectivization_ne_implies_vanishing_nonzero hPQ) (projectivization_ne_implies_vanishing_nonzero hPR) (projectivization_ne_implies_vanishing_nonzero hQR)
  set V : Set ℝ := {s | s ≤ g₀.size ∧ ∃ (g : homogeneous_form_data F δ) (M : GL (Fin 2) F), f.frobenius_data_unitary_approximation_setup g M ∧ g.gaussian_space_structure ∧ g.size = s}
  have hV : V.Finite := (h_log_house_bound_12 F δ g₀.size).subset fun s ⟨hs, g, _, _, _, hgs⟩ => ⟨hs, g, hgs⟩
  have kernel_nonzero : V.Nonempty := ⟨g₀.size, le_rfl, g₀, M₀, hg₀, h_approx_bound_15, rfl⟩
  obtain ⟨s, ⟨hs, g, M, hg, hgf, rfl⟩, exists_orthogonal_nilpotent_element⟩ := Set.exists_min_image V id hV kernel_nonzero
  refine ⟨g, M, hg, hgf, fun g' N hN h_minimality => ?_⟩
  by_cases hle : g'.size ≤ g₀.size
  · exact exists_orthogonal_nilpotent_element _ ⟨hle, g', N * M, h_valuation_filtration F δ f g g' M N hg hN, h_minimality, rfl⟩
  · exact hs.trans (le_of_not_ge hle)

end bounded_height_framework.height_conjectures_and_cross_ratio
