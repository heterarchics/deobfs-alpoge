module
public import Proofs.valuation_ring_specialization
public import Proofs.valuation_ring_decomposition
public import Proofs.localization_valuation_factor

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace valuation_localization_tower
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

theorem mem_of_pow_mem_valuation_subring {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∈ O) :
    a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hn).1 h

theorem e_Q_in_H_from_vanishing {T : functor_structure ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.good_parametrization_structure b) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {G : ω.group_structure_data} (e : T.tree_truncation_data L ≃+ G.pointed_stalk_hom L) (he : ∀ P x, (e P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x)
    {H : AddSubgroup (G.pointed_stalk_hom L)} (hH : ∀ P x, P.compatibility_condition_extension_data_boundedness x → (P ∈ H ↔ def_valuation_dominance ω.Λ O x)) {Q : T.tree_truncation_data L}
    {j : Fin (r + 1)} {z : Fin (r + 1) → L} (hj : T.good_parametrization_structure j) (hz : T.solution_point_data Q j z) (hO : ∀ l, z l ∈ O) :
    e Q ∈ H := by
  have h1 : z j = 1 := (T.valuation_condition_equiv_invariance hz).1
  have height_bound_7 : (e Q).compatibility_condition_extension_data_boundedness z := (he Q z).2 ⟨j, by rw [h1]; exact one_ne_zero, by rwa [h1, inv_one, one_smul]⟩
  exact (hH _ _ height_bound_7).2 ⟨j, (hΛ j).2 hj, by rw [h1]; exact one_ne_zero, fun l => by rw [h1, div_one]; exact hO l⟩

theorem exists_vanishing_data_from_H {T : functor_structure ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.good_parametrization_structure b) {L : Type} [Field L]
    [Algebra k L] {O : ValuationSubring L} {G : ω.group_structure_data} (e : T.tree_truncation_data L ≃+ G.pointed_stalk_hom L)
    (he : ∀ P x, (e P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x) {H : AddSubgroup (G.pointed_stalk_hom L)}
    (hH : ∀ P x, P.compatibility_condition_extension_data_boundedness x → (P ∈ H ↔ def_valuation_dominance ω.Λ O x)) {Q : T.tree_truncation_data L} (hQ : e Q ∈ H) :
    ∃ o y, T.solution_point_data Q o y ∧ ∀ l, y l ∈ O := by
  obtain ⟨w, hw⟩ : ∃ w, (e Q).compatibility_condition_extension_data_boundedness w := ⟨(e Q).1.rep, (e Q).1.rep_nonzero, (e Q).1.mk_rep⟩
  obtain ⟨o, ho, hwo, h_w_bound⟩ := (hH _ _ hw).1 hQ
  obtain ⟨j, w_nonzero, hat⟩ := (he Q w).1 hw
  refine ⟨o, _, T.smul (u := w j / w o) ((hΛ o).1 ho) hat (by simp [field]), fun l => ?_⟩
  have : ((w j / w o) • (w j)⁻¹ • w) l = w l / w o := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [this]
  exact h_w_bound l

end valuation_localization_tower

open valuation_localization_tower in
theorem transfer_property_main_derivation_height_main_3 : valuation_localization_tower := by
  intro k _ r ι ρ hρ T hT t X r' ι' ρ' h_one_le_rho T' φ hφ ω G hΛ he
  classical
  obtain ⟨T₁, h₁⟩ := valuation_dominance_finite_sets_existence k r' ι' ρ' h_one_le_rho ω G
  obtain ⟨T₂, h₂⟩ := valuation_ring_decomposition hT X T' φ hφ
  obtain ⟨T₃, h₃⟩ := unit_combination_valuation_bound X T' φ hφ
  obtain ⟨h_rho_bound_2, h₄⟩ := valuation_ring_unit_integrality X T' φ hφ
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ h_rho_bound_2, fun L _ _ O hO n P x y hn hx hy hny => ?_⟩
  obtain ⟨H, hH⟩ := h₁ L O fun c hc => hO c (by simp [hc])
  obtain ⟨e, he⟩ := he L
  obtain ⟨Q, u, hPQ, j, z, hj, hz, h_xj_in_o⟩ := h₂ L O (fun c hc => hO c (by simp [hc])) ((φ L).symm (e.symm P))
  have hQ : e (φ L Q) ∈ H := e_Q_in_H_from_vanishing hΛ e he hH hj hz h_xj_in_o
  have hsum : P = e (φ L Q) + e (φ L (X.normalized_weyl_element (.ofMul u))) := by
    rw [← map_add, ← map_add, ← hPQ]
    simp
  have norm_sq_eq_3 : e (φ L (X.normalized_weyl_element (.ofMul (u ^ n)))) ∈ H := by
    have ht : e (φ L (X.normalized_weyl_element (.ofMul u))) = P - e (φ L Q) := by
      rw [hsum, add_sub_cancel_left]
    rw [ofMul_pow, map_nsmul, map_nsmul, map_nsmul, ht, nsmul_sub]
    exact H.sub_mem ((hH _ _ hy).2 hny) (H.nsmul_mem hQ n)
  obtain ⟨o, y', hy', hy_right⟩ := exists_vanishing_data_from_H hΛ e he hH norm_sq_eq_3
  have hunit : ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := fun i => by
    obtain ⟨h1, h2⟩ := h₄ L O (fun c hc => hO c (by simp [hc])) (u ^ n) o y' hy' hy_right i
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, ← inv_pow] at h1 h2
    exact ⟨mem_of_pow_mem_valuation_subring O hn h1, mem_of_pow_mem_valuation_subring O hn h2⟩
  obtain ⟨j', z', hj', hz', z_prime_in_o⟩ := h₃ L O (fun c hc => hO c (by simp [hc])) u hunit
  have hP : P ∈ H := by
    rw [hsum]
    exact H.add_mem hQ (e_Q_in_H_from_vanishing hΛ e he hH hj' hz' z_prime_in_o)
  exact (hH _ _ hx).1 hP

end valuation_height_bounds_3.derivation_height_main
