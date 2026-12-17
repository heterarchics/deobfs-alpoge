import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

section h_section_44

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem valuation_span_closed_under_subring {R : Set K} (O : ValuationSubring K)
    (hR : R ⊆ (O : Set K)) {ι : Type} [Fintype ι] {z : ι → K} (hz : ∀ l, O.valuation (z l) < 1)
    {w : K} (hw : w ∈ span_closed R z) : O.valuation w < 1 := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hR (hc l)))).trans_lt (hz l)

theorem valuation_index_extraction {X : auxiliary_polynomial_system_height_bound_transcendence L K} (Δ : delta_structure X) {n : ℕ}
    {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.local_deriv_bound b)} {z : Fin n → K}
    {ι : Fin Δ.count → Option (Fin n)} (hA : local_solution_data_height_valuation_transfer Δ b q z ι) (O : ValuationSubring K)
    (hO : X.stalk_image_subring b q ⊆ (O : Set K)) (j : Fin Δ.count)
    (hj : ∃ b', (∀ i, X.x i / X.x b' ∈ O) ∧ ∀ l, O.valuation (eqn_poly Δ b' j l) < 1) :
    ∃ i, ι j = some i ∧ O.valuation (z i) < 1 := by
  obtain ⟨b', -, hb'⟩ := hj
  have heq : ∀ l, O.valuation (eqn_poly Δ b j l) < 1 := by
    intro l
    have hr : X.x b' / X.x b ∈ O := hO (element_in_localization_at_prime q (ratio_in_localization X b b'))
    have h : eqn_poly Δ b j l = eqn_poly Δ b' j l * (X.x b' / X.x b) ^ Δ.deg j := by
      have corollary_Q := X.x_ne b
      have b_zero_eq := X.x_ne b'
      unfold eqn_poly
      rw [div_pow, div_mul_div_comm, mul_comm (X.x b' ^ _) (X.x b ^ _),
        mul_div_mul_right _ _ (pow_ne_zero _ b_zero_eq)]
    rw [h, map_mul]
    refine (mul_le_of_le_one_right' ?_).trans_lt (hb' l)
    rw [map_pow]
    exact pow_le_one' ((O.valuation_le_one_iff _).2 hr) _
  have key : ∀ w, w ∈ span_closed (X.stalk_image_subring b q) ![(ι j).elim 1 z] → O.valuation w < 1 :=
    fun w hw => valuation_span_closed_under_subring O hO heq (by rw [hA.ideal j]; exact hw)
  cases hi : ι j with
  | none =>
    have h1 := key 1 (by rw [hi]; simpa using coordinate_in_adjoin_height_valuation_transfer q ![(1 : K)] 0)
    simp at h1
  | some i =>
    exact ⟨i, rfl, key (z i) (by rw [hi]; simpa using coordinate_in_adjoin_height_valuation_transfer q ![z i] 0)⟩

theorem derivation_preserves_valuation_condition_height_valuation_transfer {n : ℕ} {z : Fin n → K}
    {D : Fin n → Derivation L K K} (hd : lattice_pairing_integer_def D z) (O : ValuationSubring K)
    (closed_under_d : ∀ a, ∀ w ∈ O, D a w ∈ O) {π : K} (hπ : is_uniformizer_height_valuation_transfer O π) (i : Fin n)
    (hz : O.valuation (z i) < 1) : is_uniformizer_height_valuation_transfer O (z i) := by
  have hD1 : D i (z i) = 1 := by rw [hd.1]; simp
  have norm_nonneg_z : z i ≠ 0 := by
    rintro h
    rw [h, map_zero] at hD1
    exact zero_ne_one hD1
  have hle : O.valuation (z i) ≤ O.valuation π := (hπ.2 _).1 hz
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have pi_ne_zero_2 := hπ.1
    obtain ⟨h, h_house_bound_5⟩ : ∃ h, z i = π * h := ⟨z i / π, by field_simp⟩
    have hh : O.valuation h < 1 := by
      refine lt_of_not_ge fun hc => ?_
      have : O.valuation π ≤ O.valuation (z i) := by
        rw [h_house_bound_5, map_mul]
        exact le_mul_of_one_le_right' hc
      exact absurd hlt (not_lt.2 this)
    have h_level_bound_2 := hπ.uniformizer_valuation_lt_one
    have hmem : ∀ w, O.valuation w < 1 → w ∈ O := fun w hw => (O.valuation_le_one_iff _).1 hw.le
    have hsum : O.valuation (π • D i h + h • D i π) < 1 := by
      refine O.valuation.map_add_lt ?_ ?_
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (closed_under_d i h (hmem h hh)))).trans_lt h_level_bound_2
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (closed_under_d i π (hmem π h_level_bound_2)))).trans_lt hh
    rw [← Derivation.leibniz, ← h_house_bound_5, hD1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨norm_nonneg_z, fun a => by rw [heq]; exact hπ.2 a⟩

theorem finite_sup_reached {ι : Type} [Finite ι] (C : ι → Prop) (f : ι → ℝ≥0∞)
    (h : 1 < ⨆ (j) (_ : C j), f j) : ∃ j, C j ∧ f j = ⨆ (j) (_ : C j), f j := by
  obtain ⟨ring_int_embedding, -⟩ := lt_iSup_iff.1 h
  have : Nonempty ι := ⟨ring_int_embedding⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ⨆ (_ : C j), f j)
  by_cases hc : C j
  · exact ⟨j, hc, by rw [← hj, iSup_pos hc]⟩
  · rw [← hj, iSup_neg hc] at h
    exact absurd h not_lt_bot

end h_section_44

theorem valuation_factorization_implies_level_weight_formula : implication_valuation_factorization_to_level_weight_formula := by
  intro hD L K _ _ _ _ X Δ n b q z ι D O hA hd hO hsub closed_under_d
  obtain ⟨-, π, hπ, -⟩ := hD L K X O hO
  unfold bounded_height_framework.height_valuation_transfer.valuation_bound_height_valuation_transfer
  by_cases h1 : (⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
      ∀ l, O.valuation (eqn_poly Δ b j l) < 1), (Δ.level : ENNReal) / Δ.weight j) ≤ 1
  · exact Or.inl (sup_eq_left.2 h1)
  obtain ⟨j, hC, h_filter_cond⟩ := finite_sup_reached _ _ (not_le.1 h1)
  obtain ⟨i, hi, hzi⟩ := valuation_index_extraction Δ hA O hsub j hC
  exact Or.inr ⟨j, i, hi, derivation_preserves_valuation_condition_height_valuation_transfer hd O closed_under_d hπ i hzi,
    by rw [sup_eq_right.2 (not_le.1 h1).le, h_filter_cond]⟩

end bounded_height_framework.height_valuation_transfer
