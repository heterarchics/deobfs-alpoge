import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.fiber_cardinality_genus_bounds
open valuation_derivation_degree.V
open scoped Classical

theorem state_predicate {α : Type} {s : Set α} (hs : s.Finite) (g : α → ℤ) :
    ∑ᶠ V ∈ s, g V = ∑ V ∈ hs.toFinset, g V :=
  finsum_mem_eq_finite_toFinset_sum g hs

theorem fiber_card_at_least_two {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {y : β} (hy : y ∈ N.image φ) :
    2 ≤ (N.filter fun a => φ a = y).card := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨b', hb', ne, e⟩ := h2 b hb
  have : ({b, b'} : Finset α) ⊆ N.filter (fun a => φ a = φ b) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hb, rfl⟩
    · exact Finset.mem_filter.2 ⟨hb', e⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair ne.symm] at this

theorem image_card_bound {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) :
    2 * (N.image φ).card ≤ N.card := by
  rw [Finset.card_eq_sum_card_image φ N, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => fiber_card_at_least_two N φ h2 hy

theorem image_card_bound_triple {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {exponential_size_bound product_le_exponential card_le_two_pow_threshold : α} (m1 : exponential_size_bound ∈ N) (double_poly_map : product_le_exponential ∈ N)
    (implication_chain_7 : card_le_two_pow_threshold ∈ N) (h_pow_ne_zero_6 : exponential_size_bound ≠ product_le_exponential) (h_neq_bound : card_le_two_pow_threshold ≠ exponential_size_bound) (n32 : card_le_two_pow_threshold ≠ product_le_exponential)
    (e2 : φ exponential_size_bound = φ product_le_exponential) (eval_one_neg_three_sum_twelve : φ exponential_size_bound = φ card_le_two_pow_threshold) : 2 * (N.image φ).card + 1 ≤ N.card := by
  have key : ∑ _y ∈ N.image φ, 2 < ∑ y ∈ N.image φ, (N.filter fun a => φ a = y).card := by
    refine Finset.sum_lt_sum (fun y hy => fiber_card_at_least_two N φ h2 hy) ⟨φ exponential_size_bound, Finset.mem_image_of_mem φ m1, ?_⟩
    have : ({exponential_size_bound, product_le_exponential, card_le_two_pow_threshold} : Finset α) ⊆ N.filter (fun a => φ a = φ exponential_size_bound) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨m1, rfl⟩
      · exact Finset.mem_filter.2 ⟨double_poly_map, e2.symm⟩
      · exact Finset.mem_filter.2 ⟨implication_chain_7, eval_one_neg_three_sum_twelve.symm⟩
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, h_pow_ne_zero_6, h_neq_bound.symm, n32.symm, rfl⟩] at this
    omega
  rw [Finset.sum_const, smul_eq_mul] at key
  rw [Finset.card_eq_sum_card_image φ N]
  omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} {f : L} (h : level_fifteen_axiom_structure) (hW : ∀ q : ℚ, (q : K) ∈ W) {m : ℕ}
  {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

include h hW ν in
theorem triv : ∃ c : tangent_data W f, c.D = 0 ∧ ∀ V, c.E V = 0 := by
  obtain ⟨c, -⟩ := (h.sections K L W hW f ν.tr).2.1
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-1)
  exact ⟨c', by rw [hD]; simp, fun V => by rw [hE]; simp⟩

include h hW ν in
theorem neg_mem_2 (c : tangent_data W f) : ∃ c' : tangent_data W f, c'.D = -c.D ∧ ∀ V, c'.E V = -c.E V := by
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-2)
  exact ⟨c', by rw [hD]; abel, fun V => by rw [hE]; abel⟩

include h hW ν in
theorem product_gaussian_measure (N' : Finset (tower_solution L W)) (hN' : ∀ b ∈ N', b.1 ∈ relevant_valuations_set W f) :
    ∑ᶠ V ∈ relevant_valuations_set W f, (V.g - 1) + N'.card ≤ ((genus_2 K L : ℤ) - 1) + (N'.image fun b => b.center_subring f).card := by
  obtain ⟨c, hD, hE⟩ := triv h hW ν
  have := h.base_degree_dominates_2 K L W hW f ν.tr c N' hN'
  simp only [hD, hE, map_zero, zero_add, finsum_zero] at this
  linarith

include h hW ν in
theorem fiber_count_table : 2 * ∑ᶠ V ∈ relevant_valuations_set W f, (V.g - 1) + ν.N.card = 2 * (genus_2 K L : ℤ) - 2 ∧
    ν.N.card = 2 * (ν.N.image fun b => b.center_subring f).card := by
  have hfin := (h.closure K L W hW f ν.tr).1
  have h1 := product_gaussian_measure h hW ν ν.N ν.on
  have h2 := image_card_bound ν.N (fun b => b.center_subring f) ν.pair
  have h3 := ν.count
  have e : ∑ᶠ V ∈ relevant_valuations_set W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ relevant_valuations_set W f, (V.g - 1) := by
    rw [state_predicate hfin, state_predicate hfin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  constructor <;> omega

include h hW ν in
theorem distinct_elements_with_same_image_belong_to_N {b b' : tower_solution L W} (hb : b.1 ∈ relevant_valuations_set W f) (hb' : b'.1 ∈ relevant_valuations_set W f) (hl : b.center_subring f = b'.center_subring f)
    (kernel_nonzero : b ≠ b') : b ∈ ν.N := by
  have hc := fiber_count_table h hW ν
  by_contra h_b_le_n
  by_cases h_b_in_n : b' ∈ ν.N
  · have := product_gaussian_measure h hW ν (insert b ν.N) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact ν.on x hx)
    rw [Finset.card_insert_of_notMem h_b_le_n, Finset.image_insert,
      Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨b', h_b_in_n, hl.symm⟩)] at this
    push_cast at this
    omega
  · have := product_gaussian_measure h hW ν (insert b (insert b' ν.N)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb'
      · exact ν.on x hx)
    have c1 : (insert b (insert b' ν.N)).card = ν.N.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [kernel_nonzero, h_b_le_n]), Finset.card_insert_of_notMem h_b_in_n]
    have c2 : ((insert b (insert b' ν.N)).image fun b => b.center_subring f).card ≤
        (ν.N.image fun b => b.center_subring f).card + 1 := by
      rw [Finset.image_insert, Finset.image_insert, hl, Finset.insert_idem]
      exact Finset.card_insert_le _ _
    rw [c1] at this
    push_cast at this
    omega

end fiber_cardinality_genus_bounds

theorem smooth_extension_from_level_fifteen (h : level_fifteen_axiom_structure) : global_zeta_properties := by
  unfold global_zeta_properties valuation_family_quantifier valuation_subring_quantifier alg_closed_char_zero_extension_quantifier
  intro K L _ _ _ _ _ _ W hW f m Q ν
  have hc := fiber_cardinality_genus_bounds.fiber_count_table h hW ν
  have hfin := (h.closure K L W hW f ν.tr).1
  refine ⟨?_, fun b b' hb hb' hl kernel_nonzero => ?_, fun c => ?_, ?_⟩
  · have e : ∑ᶠ V ∈ relevant_valuations_set W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ relevant_valuations_set W f, (V.g - 1) := by
      rw [fiber_cardinality_genus_bounds.state_predicate hfin, fiber_cardinality_genus_bounds.state_predicate hfin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    omega
  · have h_b_le_n := fiber_cardinality_genus_bounds.distinct_elements_with_same_image_belong_to_N h hW ν hb hb' hl kernel_nonzero
    refine ⟨h_b_le_n, fun b'' h_b_elem linear_indep => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    have h_b_in_n := fiber_cardinality_genus_bounds.distinct_elements_with_same_image_belong_to_N h hW ν hb' hb hl.symm (Ne.symm kernel_nonzero)
    have h_distinct_2 := fiber_cardinality_genus_bounds.distinct_elements_with_same_image_belong_to_N h hW ν h_b_elem hb linear_indep.symm hcon.1
    have := fiber_cardinality_genus_bounds.image_card_bound_triple ν.N (fun b => b.center_subring f) ν.pair h_b_le_n h_b_in_n h_distinct_2 kernel_nonzero hcon.1 hcon.2 hl linear_indep
    omega
  · obtain ⟨c', hD', h_k_exists⟩ := fiber_cardinality_genus_bounds.neg_mem_2 h hW ν c
    have g1 := h.base_degree_dominates_2 K L W hW f ν.tr c ν.N ν.on
    have g2 := h.base_degree_dominates_2 K L W hW f ν.tr c' ν.N ν.on
    simp only [hD', h_k_exists, map_neg] at g2
    simp only [fiber_cardinality_genus_bounds.state_predicate hfin] at g1 g2 hc ⊢
    rw [Finset.sum_neg_distrib] at g2
    omega
  · have hloc : ∀ U, weighted_homogeneous_support_condition W U → center_subring W f⁻¹ U = center_subring W f U := fun U hU =>
      (h.valuation_subring_set K L W hW f ν.tr U hU).2.1
    have hcs : relevant_valuations_set W f⁻¹ = relevant_valuations_set W f := (h.closure K L W hW f ν.tr).2.2.1
    have hbl : ∀ b : tower_solution L W, b.center_subring f⁻¹ = b.center_subring f := fun b => hloc _ ((h.basic K L W hW).2.2.2.1 b).1
    refine ⟨⟨ν.N, ν.log_val_sum_bound, fun c => ν.tr (IsAlgebraic.inv_iff.1 c), ?_, ?_, ?_, ν.off, ν.inj, ?_, ?_⟩,
      rfl, rfl⟩
    · intro b hb
      rw [hcs]
      exact ν.on b hb
    · intro j
      rw [hcs]
      exact ν.log_sum_in_factorization j
    · intro b hb
      obtain ⟨b', h1, h2, h3⟩ := ν.pair b hb
      exact ⟨b', h1, h2, by rw [hbl, hbl, h3]⟩
    · intro j
      rw [hbl, hloc _ ((h.basic K L W hW).2.2.2.2 (Q j)).1]
      exact ν.centre j
    · rw [hcs]
      exact ν.count

end bounded_height_framework.filter_structure_shift_lift_convexity
