import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_ring_order_comparability

theorem rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) (x : Γ.V) :
    Γ.ρ x = 0 ↔ Γ.V.valuation x.1 < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal Γ.ρ Γ.surjective_cover]
  exact Γ.V.valuation_lt_one_iff x

theorem valuation_lt_one_iff_maximal_ideal_valuation_ring_order_comparability {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal M.O := by
  have h := rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension Γ ⟨_, Γ.base a⟩
  rw [Γ.const a, map_eq_zero_iff _ (algebraMap M.residue_field_field_extension_valuation Γ.L).injective,
    IsLocalRing.residue_eq_zero_iff] at h
  exact h.symm

theorem valuation_one_preserved_across_models {M : auxiliary_polynomial_system_height_bound_transcendence} (hG : good_hypothesis) {Γ Γ' : matrix_filtration_data M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : good_chart_condition Γ Q A)
    (hA' : good_chart_condition Γ' Q' A) {s : M.K} (hs : s ∈ A) (h1 : Γ.V.valuation s = 1) :
    Γ'.V.valuation s = 1 := by
  by_contra kernel_nonzero
  have hlt : Γ'.V.valuation s < 1 :=
    lt_of_le_of_ne ((Γ'.V.valuation_le_one_iff s).2 (hA'.le hs)) kernel_nonzero
  obtain ⟨a, ha⟩ := (hG M Γ').2.2.1 s
  have vars_subset_v : algebraMap M.F M.K a ∈ Γ'.V := by
    rw [← Γ'.V.valuation_le_one_iff, ← ha]
    exact hlt.le
  obtain ⟨a0, rfl⟩ := ((hG M Γ').2.2.2.1 a).1 vars_subset_v
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have cons_le_sum_pairs : Γ'.V.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ha0 : algebraMap M.O M.K a0 ≠ 0 := (Valuation.ne_zero_iff _).1 (ha ▸ cons_le_sum_pairs)
  obtain ⟨g, hg⟩ : ∃ g, g = s * (algebraMap M.O M.K a0)⁻¹ := ⟨_, rfl⟩
  have hsg : a0 • g = s := by
    rw [Algebra.smul_def, hg, mul_comm s, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hg1 : Γ'.V.valuation g = 1 := by
    rw [hg, map_mul, map_inv₀, ← ha, mul_inv_cancel₀ cons_le_sum_pairs]
  have hgV : g ∈ Γ'.V := (Γ'.V.valuation_le_one_iff g).1 hg1.le
  have hgA : g ∈ A := hA'.countable_intersection_nonempty g hgV a0 (by rintro rfl; exact ha0 (map_zero _))
    (by rw [hsg]; exact hs)
  have h_valuation_le_one_3 : Γ.V.valuation g ≤ 1 := (Γ.V.valuation_le_one_iff g).2 (hA.le hgA)
  have hm : a0 ∈ IsLocalRing.maximalIdeal M.O := (valuation_lt_one_iff_maximal_ideal_valuation_ring_order_comparability Γ' a0).1 (ha ▸ hlt)
  have hlt' := (valuation_lt_one_iff_maximal_ideal_valuation_ring_order_comparability Γ a0).2 hm
  have hslt : Γ.V.valuation s < 1 := by
    rw [← hsg, Algebra.smul_def, map_mul]
    calc _ ≤ Γ.V.valuation (algebraMap M.O M.K a0) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  exact absurd h1 hslt.ne

theorem valuation_ring_order_comparable {M : auxiliary_polynomial_system_height_bound_transcendence} (hG : good_hypothesis) {Γ Γ' : matrix_filtration_data M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A : Subalgebra M.O M.K} (hA : good_chart_condition Γ Q A)
    (hA' : good_chart_condition Γ' Q' A) : Γ.V ≤ Γ'.V := by
  intro f hf
  obtain ⟨c, hc, hermitian_matrix_eq, -⟩ := hA.adjoin_subalgebra
  have c_in_span : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (hermitian_matrix_eq hx)
  obtain ⟨s, hs, hs1, approximation_bound_transfer⟩ := ((hG M Γ).2.2.2.2 c hc c_in_span).1 f hf
  have hs' := valuation_one_preserved_across_models hG hA hA' (hermitian_matrix_eq hs) hs1
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hs'
    exact zero_ne_one hs'
  have hinv : s⁻¹ ∈ Γ'.V :=
    (Γ'.V.valuation_le_one_iff _).1 (le_of_eq (by rw [map_inv₀, hs', inv_one]))
  have hfe : f = s⁻¹ * (s * f) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [hfe]
  exact mul_mem hinv (hA'.le (hermitian_matrix_eq approximation_bound_transfer))

theorem unit_valuation_eq_one_valuation_ring_order_comparability {K : Type} [Field K] (W : ValuationSubring K) {s : K} (hs : s ∈ W)
    (hsi : s⁻¹ ∈ W) (hs0 : s ≠ 0) : W.valuation s = 1 := by
  have h1 := (W.valuation_le_one_iff s).2 hs
  have h2 := (W.valuation_le_one_iff _).2 hsi
  have hm : W.valuation s * W.valuation s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = W.valuation s * W.valuation s⁻¹ := hm.symm
    _ ≤ W.valuation s * 1 := by gcongr
    _ = W.valuation s := mul_one _

theorem subalgebra_order_from_valuation {M : auxiliary_polynomial_system_height_bound_transcendence} {Γ Γ' : matrix_filtration_data M} {Q : ValuationSubring Γ.L}
    {Q' : ValuationSubring Γ'.L} {A A' : Subalgebra M.O M.K} (hA : good_chart_condition Γ Q A)
    (hA' : good_chart_condition Γ' Q' A') (W : ValuationSubring M.K) (hW : compactness_condition W (A : Set M.K))
    (hW' : compactness_condition W (A' : Set M.K)) : A ≤ A' := by
  intro x hx
  obtain ⟨c, hc, hermitian_matrix_eq, hloc⟩ := hA.adjoin_subalgebra
  obtain ⟨c', hc', decode_ne_c, -⟩ := hA'.adjoin_subalgebra
  obtain ⟨s, hs, hs0, hsi, hsx⟩ := hloc x hx
  have s_comp_c_eq : (c.1 : Set M.K) ⊆ W := fun y hy => hW.1 (hermitian_matrix_eq hy)
  have h_exists_preimage : (c'.1 : Set M.K) ⊆ W := fun y hy => hW'.1 (decode_ne_c hy)
  obtain ⟨t, ht, height_eq_one_when_in_ring, htx⟩ := M.atlas.separated W c' hc' c hc h_exists_preimage s_comp_c_eq (s * x) hsx
  obtain ⟨u, hu, hu1, hus⟩ := M.atlas.separated W c' hc' c hc h_exists_preimage s_comp_c_eq s hs
  have hs1 : W.valuation s = 1 := unit_valuation_eq_one_valuation_ring_order_comparability W (hW.1 (hermitian_matrix_eq hs)) (hW.1 hsi) hs0
  have he1 : W.valuation (u * s * t) = 1 := by
    rw [map_mul, map_mul, hu1, hs1, height_eq_one_when_in_ring, one_mul, one_mul]
  have he0 : u * s * t ≠ 0 := by
    intro h
    rw [h, map_zero] at he1
    exact zero_ne_one he1
  have explicit_5x5_matrix : (u * s * t)⁻¹ ∈ A' := hW'.2 _ (decode_ne_c (c'.1.mul_mem hus ht)) he1
  have hxe : x = (u * s * t)⁻¹ * (u * (t * (s * x))) := by
    rw [show u * (t * (s * x)) = u * s * t * x by ring, ← mul_assoc, inv_mul_cancel₀ he0,
      one_mul]
  rw [hxe]
  exact A'.mul_mem explicit_5x5_matrix (A'.mul_mem (decode_ne_c hu) (decode_ne_c htx))

end valuation_ring_order_comparability

theorem valuation_ring_order_comparability : prop_separation := by
  intro hG M Γ Γ' Q Q' A A' hA hA'
  refine ⟨fun W hW hW' => le_antisymm (valuation_ring_order_comparability.subalgebra_order_from_valuation hA hA' W hW hW')
    (valuation_ring_order_comparability.subalgebra_order_from_valuation hA' hA W hW' hW), ?_⟩
  rintro rfl
  exact le_antisymm (valuation_ring_order_comparability.valuation_ring_order_comparable hG hA hA')
    (valuation_ring_order_comparability.valuation_ring_order_comparable hG hA' hA)

end bounded_height_framework.smooth_proper_integral_curve
