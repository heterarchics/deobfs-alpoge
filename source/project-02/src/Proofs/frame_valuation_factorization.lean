import Proofs.valuation_finitary_sum_properties
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module
open scoped NNReal Classical

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (cl : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) : P.val 0 = 0 := (P.val_eq_zero_iff_nonunit cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem nonzero_valued_implies_nonzero_argument {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} (h : P.to_fin_conversion a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_alt_zero_maps_to_zero

theorem frame_valuation_factorization : main_theorem_hypotheses_valuation_residue_field_approximation_2 := by
  intro cl hI hP hL hR hK hE hIn exponential_over_theta hPl limit_of_frobenius_twists L Ω F _ _ _ _ _ b hb _ X B ⟨π₀, h₀⟩ restricted_degree
  obtain ⟨p, hp⟩ := hE L Ω b hb B
  have hx : ∀ c, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have list : ∀ z : F, (∀ c, z ≠ algebraMap Ω F c) →
      ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ solution_completeness b v z := fun z hz =>
    hL L Ω F b hb z (not_in_base_field_implies_transcendental hz) (cl.derivation_negativity_degree Ω F z hz).1
  obtain ⟨n₀, v₀, -, hv₀⟩ := list (affine_ratio_map X.x π₀.1 π₀.2) fun c h => by
    have hr : algebraMap Ω F (π₀.2 - π₀.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 h₀).2.2.symm
    rw [affine_ratio_map, div_eq_iff hr, sub_eq_iff_eq_add, ← map_mul, ← map_add] at h
    exact hx _ h
  have g₀ := (hIn L Ω F b hb X.x B p _ hp π₀ h₀ ((hv₀ _).2 ⟨0, rfl⟩)).2
  obtain ⟨n, v, inj, frame_derivative_formula⟩ := list _ ((hI L Ω F b hb _ _).2 g₀).2.2.1
  choose π hπ hg using fun i => exponential_over_theta L Ω F b hb X.x B p (v i) hp hx ((frame_derivative_formula _).2 ⟨i, rfl⟩)
  obtain ⟨S, V, e, hV, he⟩ := hR L Ω F b hb _ v (fun i => affine_ratio_map X.x (π i).1 (π i).2) inj hg
  have full : solution_completeness b V.v (∑ π ∈ B.offDiag, cross_ratio_term X.x p π) := fun w => (frame_derivative_formula w).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by rw [(he _).1, e.apply_symm_apply, hi]⟩, fun ⟨i, hi⟩ => ⟨e i, (he i).1 ▸ hi⟩⟩
  have int : ∀ i, ∀ ρ ∈ B.offDiag, V.v i (cross_ratio_term X.x p ρ) ≤ 1 := fun i =>
    (he i).1 ▸ (hIn L Ω F b hb X.x B p _ hp _ (hπ _) (hg (e i))).1
  refine ⟨S, V, _, hV, ⟨full, restricted_degree, fun i => ⟨_, hπ _, (he i).2⟩, ⟨p, hp, fun ρ hρ => ⟨fun y hy =>
    (hPl L Ω F b hb X.x B p y hp hx).1 hy ρ hρ, fun i => int i ρ hρ⟩⟩, fun y => (hPl L Ω F b hb X.x B p y hp hx).2,
    fun β hβ => ?_⟩, fun w => (full w).symm.trans ⟨exponential_over_theta L Ω F b hb X.x B p w hp hx, fun ⟨ρ, hρ, h⟩ =>
      (hIn L Ω F b hb X.x B p w hp ρ hρ h).2⟩⟩
  rw [valuation_reduction_data_reduced_basis_valuation.is_wth_power_form, (hV.red_sum_integral _ _ (int β.1)).1]
  exact β.2.valuation_sum_of_each_ge cl.multiplicative_to_additive_valuation _ _ _ (limit_of_frobenius_twists L Ω F b S V hb hV X.x B p β hp _ (hπ _) (he _).2 hβ)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
