import Proofs.ultraproduct_fiber_transfer

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.valuation_negativity_bounds

open bounded_height_framework.reduced_basis_valuation
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem valuation_agrees_with (L : conjecture_bundle_reduced_basis_valuation) {a : F} (ha : a ≠ 0) (R : valuation_subring_data_reduced_basis_valuation k F) : property_closed_under_division k a R = R.to_fin_conversion a := by
  unfold property_closed_under_division divisor_data.witt_vector_curry
  split_ifs with h
  · rfl
  · exact absurd (L.valuation_finite_support_3 k F a ha) h

theorem valuation_negative_iff_not_in_ring (L : conjecture_bundle_reduced_basis_valuation) (R : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) :
    R.to_fin_conversion a < 0 ↔ a ∉ R.R := by
  rw [L.valuation_ring_char k F R a, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  constructor
  · rintro h (h' | h')
    · exact ha h'
    · omega
  · intro h
    by_contra h'
    exact h (Or.inr (by omega))

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem sum_of_neg_valuations_bounded (D : divisor_data k F) {R R' : valuation_subring_data_reduced_basis_valuation k F} (h : R ≠ R') :
    max 0 (-D R) + max 0 (-D R') ≤ D.derivation_negativity_degree := by
  unfold divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R, R'}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_pair (f := fun x => max 0 (-D x)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem neg_valuation_single_ring_bound (D : divisor_data k F) (R : valuation_subring_data_reduced_basis_valuation k F) : max 0 (-D R) ≤ D.derivation_negativity_degree := by
  unfold divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_singleton (fun x => max 0 (-D x)) R]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

theorem exists_polynomial_negative_value (L : conjecture_bundle_reduced_basis_valuation) {a : F} (ha : a ≠ 0) (h : 0 < (property_closed_under_division k a).derivation_negativity_degree) :
    ∃ R : valuation_subring_data_reduced_basis_valuation k F, R.to_fin_conversion a < 0 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  apply h.ne'
  unfold divisor_data.derivation_negativity_degree Finsupp.sum
  refine Finset.sum_eq_zero fun R _ => ?_
  dsimp only
  rw [valuation_agrees_with L ha]
  have := kernel_nonzero R
  omega

theorem unit_ratio_is_in_image (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (N : ℕ) (hN : 2 * (genus_2 k F : ℤ) ≤ N) :
    ∃ f : F, f ≠ 0 ∧ P.to_fin_conversion f = -N ∧ ∀ R, R ≠ P → R.upper_tail_sup 0 f := by
  have total_coeff_degree : divisor_data.degree_2 (Finsupp.single P (N : ℤ)) = N := by simp [divisor_data.degree_2]
  have h1 := L.rank_decrease k F (Finsupp.single P (N : ℤ)) P (by rw [total_coeff_degree]; exact hN)
  have hnle : ¬ bounded_element_submodule k (Finsupp.single P (N : ℤ)) ≤
      bounded_element_submodule k (Finsupp.single P (N : ℤ) - Finsupp.single P 1) := by
    intro hle
    have := L.h_finite_dim_7 k F (Finsupp.single P (N : ℤ) - Finsupp.single P 1)
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfE, h_last_cond_4⟩ := SetLike.not_le_iff_exists.mp hnle
  rw [L.valuation_ring_membership] at hfE h_last_cond_4
  push Not at h_last_cond_4
  obtain ⟨R, hR⟩ := h_last_cond_4
  by_cases algebra_map_injective_3 : R = P
  · subst algebra_map_injective_3
    have h2 := hfE R
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at hR h2
    simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, not_or] at hR h2
    have h4 := h2.resolve_left hR.1
    refine ⟨f, hR.1, by omega, fun R' hR' => ?_⟩
    have h3 := hfE R'
    simpa [Finsupp.single_apply, Ne.symm hR'] using h3
  · exfalso
    apply hR
    have h3 := hfE R
    simpa [Finsupp.single_apply, Ne.symm algebra_map_injective_3] using h3

theorem height_equals_negative_value (L : conjecture_bundle_reduced_basis_valuation) {f : F} (hf : f ≠ 0) (P : valuation_subring_data_reduced_basis_valuation k F) (N : ℕ)
    (hP : P.to_fin_conversion f = -N) (hR : ∀ R, R ≠ P → R.upper_tail_sup 0 f) : (property_closed_under_division k f).derivation_negativity_degree = N := by
  unfold divisor_data.derivation_negativity_degree Finsupp.sum
  rw [Finset.sum_eq_single P]
  · dsimp only
    rw [valuation_agrees_with L hf, hP]
    omega
  · intro R _ algebra_map_injective_3
    dsimp only
    rw [valuation_agrees_with L hf]
    rcases hR R algebra_map_injective_3 with h | h
    · exact absurd h hf
    · omega
  · intro hP'
    rw [Finsupp.notMem_support_iff.mp hP']
    simp

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.valuation_negativity_bounds

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open bounded_height_framework.reduced_basis_valuation bounded_height_framework.scheme_height_bounds Filter valuation_negativity_bounds

theorem sharp_mordell_from_bounded_approximation : implication_to_next_step := by
  intro L hC hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL P
  have : ∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation k (F i)) := fun i => by
    have := L.infinitely_many_valuations_2 k (F i)
    infer_instance
  set N : ℕ := max 1 (2 * genus_2 k₀ F₀)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN2 : 2 * genus_2 k₀ F₀ ≤ N := le_max_right _ _
  obtain ⟨f, rational_in_zmultiples_implies_zero, hfP, hfR⟩ := unit_ratio_is_in_image L P N (by exact_mod_cast hN2)
  have hnc : ∀ c, f ≠ algebraMap k₀ F₀ c := by
    intro c hc
    by_cases h0 : c = 0
    · exact rational_in_zmultiples_implies_zero (by rw [hc, h0, map_zero])
    · have := L.trivial_on_base k₀ F₀ P c h0
      rw [← hc, hfP] at this
      omega
  have h_denom_inverse := (L.derivation_negativity_degree k₀ F₀ f hnc).2
  rw [height_equals_negative_value L rational_in_zmultiples_implies_zero P N hfP hfR] at h_denom_inverse
  have tensor_lsmul_kahler : ∀ᶠ i in U, Φ i f ≠ 0 ∧ (property_closed_under_division k (Φ i f)).derivation_negativity_degree = N := by
    filter_upwards [hD I U k₀ F₀ k F φ Φ hL f hnc] with i hi
    refine ⟨fun h => hi.1 0 (by rw [h, map_zero]), ?_⟩
    rw [(L.derivation_negativity_degree k (F i) (Φ i f) hi.1).2, hi.2, h_denom_inverse]
  have h_mem_14 : f ∉ P.R := (valuation_negative_iff_not_in_ring L P rational_in_zmultiples_implies_zero).mp (by rw [hfP]; omega)
  have key : ∀ Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i), (∀ᶠ i in U, (Q i).to_fin_conversion (Φ i f) < 0) →
      filter_convergence_of_ideals U Φ Q P ∧ ∀ᶠ i in U, 0 < (Q i).to_fin_conversion (Φ i P.frame_K_of_other_place) ∧
        (Q i).to_fin_conversion (Φ i f) = -(N : ℤ) * (Q i).to_fin_conversion (Φ i P.frame_K_of_other_place) := by
    intro Q hQ
    have hnot : ∀ᶠ i in U, Φ i f ∉ (Q i).R := by
      filter_upwards [hQ, tensor_lsmul_kahler] with i h1 h2
      exact (valuation_negative_iff_not_in_ring L (Q i) h2.1).mp h1
    have hT : filter_convergence_of_ideals U Φ Q P := by
      rcases (hC I U k₀ F₀ k F φ Φ hL Q).1 with h_generic | ⟨P', hP'⟩
      · obtain ⟨i, h1, h2⟩ := ((h_generic f).and hnot).exists
        exact absurd h1 h2
      · have h_closed_ball_prop : P' = P := by
          by_contra kernel_nonzero
          have hm : f ∈ P'.R := (L.valuation_ring_char k₀ F₀ P' f).mpr (hfR P' kernel_nonzero)
          obtain ⟨i, h1, h2⟩ := (((hP' f).mp hm).and hnot).exists
          exact absurd h1 h2
        exact h_closed_ball_prop ▸ hP'
    refine ⟨hT, ?_⟩
    filter_upwards [(hC I U k₀ F₀ k F φ Φ hL Q).2 P hT f] with i hi
    exact ⟨hi.1, by rw [hi.2.1, hfP]⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ i in U, ∀ R : valuation_subring_data_reduced_basis_valuation k (F i), R.to_fin_conversion (Φ i f) < 0 →
      0 < R.to_fin_conversion (Φ i P.frame_K_of_other_place) ∧ R.to_fin_conversion (Φ i f) = -(N : ℤ) * R.to_fin_conversion (Φ i P.frame_K_of_other_place) := by
    refine ultrafilter_eventually_forall U (fun i (R : valuation_subring_data_reduced_basis_valuation k (F i)) => R.to_fin_conversion (Φ i f) < 0 →
      0 < R.to_fin_conversion (Φ i P.frame_K_of_other_place) ∧ R.to_fin_conversion (Φ i f) = -(N : ℤ) * R.to_fin_conversion (Φ i P.frame_K_of_other_place)) fun Q' => ?_
    by_cases h : ∀ᶠ i in U, (Q' i).to_fin_conversion (Φ i f) < 0
    · filter_upwards [(key Q' h).2] with i hi _
      exact hi
    · filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi hneg
      exact absurd hneg hi
  let Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i) := fun i => Classical.epsilon fun R : valuation_subring_data_reduced_basis_valuation k (F i) => R.to_fin_conversion (Φ i f) < 0
  have hQ : ∀ᶠ i in U, (Q i).to_fin_conversion (Φ i f) < 0 := by
    filter_upwards [tensor_lsmul_kahler] with i hi
    exact Classical.epsilon_spec (exists_polynomial_negative_value L hi.1 (by rw [hi.2]; omega))
  have hfin : ∀ᶠ i in U, (Q i).to_fin_conversion (Φ i P.frame_K_of_other_place) = 1 ∧
      ∀ R : valuation_subring_data_reduced_basis_valuation k (F i), R.to_fin_conversion (Φ i f) < 0 → R = Q i := by
    filter_upwards [hQ, cubic_diophantine_bound_for_helper_fn, tensor_lsmul_kahler] with i hq ha hp
    obtain ⟨e1, he1⟩ := ha (Q i) hq
    have hle := neg_valuation_single_ring_bound (property_closed_under_division k (Φ i f)) (Q i)
    rw [valuation_agrees_with L hp.1, hp.2, he1] at hle
    have hle' := (le_max_right _ _).trans hle
    refine ⟨by nlinarith, fun R hR => ?_⟩
    by_contra kernel_nonzero
    obtain ⟨e2, e2_intertwining⟩ := ha R hR
    have h2 := sum_of_neg_valuations_bounded (property_closed_under_division k (Φ i f)) kernel_nonzero
    rw [valuation_agrees_with L hp.1, valuation_agrees_with L hp.1, hp.2, he1, e2_intertwining] at h2
    have h3 := (add_le_add (le_max_right _ _) (le_max_right _ _)).trans h2
    nlinarith
  refine ⟨Q, (key Q hQ).1, hfin.mono fun i hi => hi.1, fun Q' hT' => ?_⟩
  have hnot : ∀ᶠ i in U, Φ i f ∉ (Q' i).R :=
    Ultrafilter.eventually_not.mpr fun h => h_mem_14 ((hT' f).mpr h)
  filter_upwards [hnot, hfin, tensor_lsmul_kahler] with i h1 h2 h3
  exact h2.2 _ ((valuation_negative_iff_not_in_ring L (Q' i) h3.1).mpr h1)

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
