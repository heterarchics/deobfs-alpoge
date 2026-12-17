import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace main_refinement_condition

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem mem_specialization_of_member (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.local_deriv_bound b)) {y : K}
    (hy : y ∈ X.local_deriv_bound b) : y ∈ X.stalk_image_subring b q :=
  ⟨1, Ideal.one_notMem q.asIdeal, by simpa using hy⟩

theorem relation_transitive_valuation_subring_transfer_3 {X Y Z : auxiliary_polynomial_system_height_bound_transcendence L K} (h1 : valuation_dominates X Y) (h2 : valuation_dominates Y Z) : valuation_dominates X Z := by
  intro b
  obtain ⟨exponential_size_bound, hb1⟩ := h1 b
  obtain ⟨index_three, corollary_Q⟩ := h2 exponential_size_bound
  exact ⟨index_three, corollary_Q.trans hb1⟩

def localization_at_prime_ideal_valuation_subring_transfer_3 (A : Subalgebra L K) (Q : Ideal A) [hQ : Q.IsPrime] : Subalgebra L K where
  carrier := {y | ∃ s : A, s ∉ Q ∧ (s : K) * y ∈ A}
  mul_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, h_height_pair_u_one⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.mul_mem hsy h_height_pair_u_one
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, h_height_pair_u_one⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.add_mem (A.mul_mem t.2 hsy) (A.mul_mem s.2 h_height_pair_u_one)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' r := ⟨1, Ideal.one_notMem Q, by simp⟩
  one_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩
  zero_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩

def tocomputable_with_exp_bound (A : Subalgebra L K) (O : ValuationSubring K) (hA : ∀ a ∈ A, a ∈ O) : A →+* O where
  toFun a := ⟨a, hA a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem valuation_unit_has_val_one (O : ValuationSubring K) {z : K} (norm_nonneg_z : z ≠ 0) (hz : z ∈ O)
    (hz' : z⁻¹ ∈ O) :
    O.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨z⁻¹, hz'⟩, Subtype.ext (by simp [mul_inv_cancel₀ norm_nonneg_z])⟩
  exact (O.valuation_eq_one_iff _).1 hu

theorem valuation_subring_transfer_to_related_point (hC : special_inverse_set) (X X' : auxiliary_polynomial_system_height_bound_transcendence L K) (h_idempotent_eq : valuation_dominates X' X) (O : ValuationSubring K)
    (hO : is_valuation_ring_of_chart X O) : is_valuation_ring_of_chart X' O := by
  obtain ⟨kernel_nonzero, b, q, rationals_in_subring⟩ := hO
  have hmem : ∀ y, y ∈ O ↔ y ∈ X.stalk_image_subring b q := fun y => by
    rw [← SetLike.mem_coe, rationals_in_subring]
  have eventually_near_zero_2 : ∀ y ∈ X.local_deriv_bound b, y ∈ O := fun y hy => (hmem y).2 (mem_specialization_of_member X b q hy)
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => eventually_near_zero_2 _ (Subalgebra.algebraMap_mem _ a)
  obtain ⟨b', q', -, hq'⟩ := hC L K X' O hL
  have hA : ∀ y ∈ X'.local_deriv_bound b', y ∈ O := fun y hy => hq' (mem_specialization_of_member X' b' q' hy)
  obtain ⟨index_three, corollary_Q⟩ := h_idempotent_eq b'
  let P : PrimeSpectrum (X'.local_deriv_bound b') :=
    ⟨Ideal.comap (tocomputable_with_exp_bound _ O hA) (IsLocalRing.maximalIdeal O), inferInstance⟩
  have hP : ∀ a : X'.local_deriv_bound b', a ∈ P.asIdeal ↔ O.valuation (a : K) < 1 := fun a =>
    O.valuation_lt_one_iff (tocomputable_with_exp_bound _ O hA a)
  have h_matrix_identity : ∀ a : X'.local_deriv_bound b', a ∉ P.asIdeal → O.valuation (a : K) = 1 := fun a ha =>
    le_antisymm (O.valuation_le_one (tocomputable_with_exp_bound _ O hA a)) (not_lt.1 fun h => ha ((hP a).2 h))
  let S := localization_at_prime_ideal_valuation_subring_transfer_3 (X'.local_deriv_bound b') P.asIdeal
  have hSA : ∀ y ∈ X'.local_deriv_bound b', y ∈ S := fun y hy =>
    ⟨1, Ideal.one_notMem _, by simpa using hy⟩
  have h_inv_submult : ∀ y ∈ S, O.valuation y = 1 → y⁻¹ ∈ S := by
    rintro y ⟨t, ht, h_bound_101⟩ hy
    refine ⟨⟨_, h_bound_101⟩, fun h => ?_, ?_⟩
    · have h1 := (hP _).1 h
      simp only [map_mul, h_matrix_identity t ht, hy, one_mul, lt_self_iff_false] at h1
    · have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
      simp [mul_assoc, mul_inv_cancel₀ hy0]
  have hx0 : ∀ i, X.x i ≠ 0 := X.x_ne
  have h_witness_114 : X.local_deriv_bound b ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have hi : X.x i / X.x index_three ∈ X'.local_deriv_bound b' := corollary_Q (Algebra.subset_adjoin ⟨i, rfl⟩)
    have h_place_height_2 : X.x b / X.x index_three ∈ X'.local_deriv_bound b' := corollary_Q (Algebra.subset_adjoin ⟨b, rfl⟩)
    have frame_derivative_formula : O.valuation (X.x b / X.x index_three) = 1 := by
      refine valuation_unit_has_val_one O (div_ne_zero (hx0 b) (hx0 index_three)) (hA _ h_place_height_2) ?_
      rw [inv_div]
      exact eventually_near_zero_2 _ (Algebra.subset_adjoin ⟨index_three, rfl⟩)
    have key : X.x i / X.x b = X.x i / X.x index_three * (X.x b / X.x index_three)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (X.x index_three) (X.x b), mul_div_mul_right _ _ (hx0 index_three)]
    show X.x i / X.x b ∈ S
    rw [key]
    exact S.mul_mem (hSA _ hi) (h_inv_submult _ (hSA _ h_place_height_2) frame_derivative_formula)
  refine ⟨kernel_nonzero, b', P, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, hsy⟩ := (hmem y).1 hy
    have hs0 : (s : K) ≠ 0 := fun h => hs (by
      have : s = 0 := Subtype.ext h
      rw [this]
      exact q.asIdeal.zero_mem)
    have h_inv_mem_2 : (s : K)⁻¹ ∈ O := (hmem _).2
      ⟨s, hs, by rw [mul_inv_cancel₀ hs0]; exact (X.local_deriv_bound b).one_mem⟩
    have integrality_under_hasse_derivative_property : O.valuation (s : K) = 1 := valuation_unit_has_val_one O hs0 (eventually_near_zero_2 _ s.2) h_inv_mem_2
    have : y = (s * y) * (s : K)⁻¹ := by field_simp
    rw [this]
    exact S.mul_mem (h_witness_114 hsy) (h_inv_submult _ (h_witness_114 s.2) integrality_under_hasse_derivative_property)
  · rintro ⟨s, hs, hsy⟩
    have integrality_under_hasse_derivative_property := h_matrix_identity s hs
    have hs0 : (s : K) ≠ 0 := fun h => by simp [h] at integrality_under_hasse_derivative_property
    have : y = ((s : K) * y) * (s : K)⁻¹ := by field_simp
    change y ∈ O
    rw [this]
    refine O.mul_mem _ _ (hA _ hsy) (O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, integrality_under_hasse_derivative_property, inv_one]

theorem uniform_forms_monotone_in_valuation_bound {E : Type} [Field E] [Algebra L E] (Y : auxiliary_polynomial_system_height_bound_transcendence L E)
    {μ μ' : ValuationSubring E → ℝ≥0∞} (h : ∀ D, μ' D ≤ μ D) {p : ℕ}
    (hB : adjoin_is_algebraic_valuation_implication_chain_2 Y μ' p) :
    adjoin_is_algebraic_valuation_implication_chain_2 Y μ p := by
  obtain ⟨m, ω, hind, hω⟩ := hB
  refine ⟨m, ω, hind, fun i D hD => ?_⟩
  obtain ⟨u, a, hu, ha, hreg⟩ := hω i D hD
  refine ⟨u, a, hu, le_trans ?_ ha, hreg⟩
  gcongr
  exact h D

theorem delta_valuation_bound_at_least_one (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X) (O : ValuationSubring K) :
    1 ≤ valuation_bound_height_valuation_transfer Δ O := by
  unfold valuation_bound_height_valuation_transfer
  exact le_sup_left

theorem valuation_invariant_inequality_from_subring_inclusion (X X' : auxiliary_polynomial_system_height_bound_transcendence L K) (E : IntermediateField L K)
    (μ μ' : ValuationSubring K → ℝ≥0∞) (hμ : ∀ O, μ' O ≤ μ O)
    (hX : ∀ O, is_valuation_ring_of_chart X O → is_valuation_ring_of_chart X' O) (D : ValuationSubring E) :
    valuation_invariant_height_valuation_transfer X' μ' E D ≤ valuation_invariant_height_valuation_transfer X μ E D := by
  unfold valuation_invariant_height_valuation_transfer
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h => ?_
  refine iInf_le_of_le O <| iInf_le_of_le e <| iInf_le_of_le ⟨hX O h.1, h.2⟩ ?_
  gcongr
  exact hμ O

theorem beta_ratio_existence {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) (hrefl : ∀ i, r i i)
    (h_sum_bound_11 : ∀ i j, r i j ∨ r j i) (h_valuation_filtration : ∀ i j k, r i j → r j k → r i k) :
    ∃ c, ∀ i, r i c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (Finset.univ.filter fun i => r i c).card) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  by_contra h
  have hci := (h_sum_bound_11 i c).resolve_left h
  have hsub : (Finset.univ.filter fun j => r j c) ⊆ Finset.univ.filter fun j => r j i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact h_valuation_filtration _ _ _ hj hci
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨i, by simp [hrefl], by simpa using h⟩)
  exact absurd (hc i (Finset.mem_univ _)) (not_le.2 hlt)

end main_refinement_condition

open main_refinement_condition in
theorem main_refinement_condition : implication_refinement_to_empty_diagram_property := by
  intro hS hC hR L K _ _ _ _ X E hE
  classical
  obtain ⟨h_strict_witness, p, hp, pred_trace, cubic_diophantine_bound_for_helper_fn⟩ := hE
  refine ⟨h_strict_witness, p, hp, pred_trace, fun Y hY => ?_⟩
  obtain ⟨Y', h_witness_76, hY'⟩ := hR L K X (Finset.univ.image
    fun nat_log_eval : Fin (Y.M + 1) × Fin (Y.M + 1) => (Y.x nat_log_eval.1 : K) / (Y.x nat_log_eval.2 : K))
  obtain ⟨X', h_exists_x, term_lpzhlq⟩ := hS L K Y'
  have hx : ∀ i, (Y.x i : K) ≠ 0 := fun i h => Y.x_ne i (by simpa using h)
  have centralizer_adjoin_approx : chart_compatibility_height_valuation_transfer X' Y := by
    intro b q
    obtain ⟨b', hb'⟩ := term_lpzhlq b
    obtain ⟨c, hc⟩ := beta_ratio_existence (fun i j => (Y.x i : K) / (Y.x j : K) ∈ Y'.local_deriv_bound b')
      (fun i => by rw [div_self (hx i)]; exact (Y'.local_deriv_bound b').one_mem)
      (fun i j => by
        have := hY' b' _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
        rwa [inv_div] at this)
      (fun i j k hij hjk => by
        have := (Y'.local_deriv_bound b').mul_mem hij hjk
        rwa [div_mul_div_comm, mul_comm (Y.x i : K), mul_div_mul_left _ _ (hx j)] at this)
    exact ⟨c, fun i => mem_specialization_of_member X' b q (hb' (by push_cast; exact hc i))⟩
  have hX : ∀ O, is_valuation_ring_of_chart X O → is_valuation_ring_of_chart X' O := fun O hO =>
    valuation_subring_transfer_to_related_point hC X X' (relation_transitive_valuation_subring_transfer_3 term_lpzhlq h_witness_76) O hO
  exact uniform_forms_monotone_in_valuation_bound Y (fun D => valuation_invariant_inequality_from_subring_inclusion X X' E _ _ (fun O => delta_valuation_bound_at_least_one X _ O) hX D)
    (cubic_diophantine_bound_for_helper_fn X' Y h_exists_x hY centralizer_adjoin_approx)

end bounded_height_framework.height_valuation_transfer
