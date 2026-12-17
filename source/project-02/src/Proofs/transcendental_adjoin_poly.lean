import Proofs.transcendental_dependence
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_ring_transcendence
open MvPolynomial IntermediateField reduced_basis_valuation

theorem X0_minus_const_ne_zero (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![c + 1, 0]) h
  simp at this

theorem X0_minus_const_degreeOf_1 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem vec_mem_adjoin_range {K : Type} [Field K] [Algebra ℂ K] (u v : K) (j : Fin 2) :
    ![u, v] j ∈ adjoin ℂ (Set.range ![u, v]) := subset_adjoin ℂ _ (Set.mem_range_self j)

def sub_2 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL : adjoin ℂ (Set.range ![u, v]) ≠ ⊥)
    (hc : alg_closed_char_zero_with_transcendental_ext ℂ (adjoin ℂ (Set.range ![u, v]))) : two_generator_field_structure where
  K := adjoin ℂ (Set.range ![u, v])
  def_X := hc
  z j := ⟨![u, v] j, vec_mem_adjoin_range u v j⟩
  top := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : K) ∈ (adjoin ℂ (Set.range fun j : Fin 2 =>
        (⟨![u, v] j, vec_mem_adjoin_range u v j⟩ : adjoin ℂ (Set.range ![u, v])))).map (adjoin ℂ (Set.range ![u, v])).val := by
      rw [adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨s, hs, hsx⟩ := (mem_map _).1 hx
    rwa [← Subtype.ext hsx]

theorem aeval_equiv_under_pair_construction {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL hc) (q : MvPolynomial (Fin 2) ℂ) :
    aeval (sub_2 u v hL hc).z q = 0 ↔ aeval ![u, v] q = 0 := by
  have h : (adjoin ℂ (Set.range ![u, v])).val (aeval (sub_2 u v hL hc).z q) = aeval ![u, v] q :=
    comp_aeval_apply _ _ q
  rw [← h]
  exact (map_eq_zero_iff _ (adjoin ℂ (Set.range ![u, v])).val.injective).symm

theorem transcendental_element_adjoin_dim {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K] (h_divides : height_axioms_hold_transcendence_main_implications) {u : K}
    (hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c) : FiniteDimensional ℂ⟮u⟯ K ∧ element_degree_as_nat ℂ u = Module.finrank ℂ⟮u⟯ K := by
  obtain ⟨h1, h2⟩ := (h_divides ℂ K).rank u hu
  exact ⟨Module.finite_of_finrank_pos (h1 ▸ h2), h1⟩

theorem exists_nonzero_poly_vanishing_at_pair_valuation_ring_transcendence {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K] (h_divides : height_axioms_hold_transcendence_main_implications) (u v : K) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧ Q.degreeOf 1 ≤ element_degree_as_nat ℂ u := by
  by_cases hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c
  · obtain ⟨hf, he⟩ := transcendental_element_adjoin_dim h_divides hu
    obtain ⟨Q, h0, h1, h2⟩ := small u v (not_in_image_implies_transcendental_valuation_ring_transcendence hu)
    exact ⟨Q, h0, h1, he ▸ h2⟩
  · push Not at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨X 0 - MvPolynomial.C c, X0_minus_const_ne_zero c, by simp [hc], ?_⟩
    rw [X0_minus_const_degreeOf_1]; exact Nat.zero_le _

theorem exists_irreducible_vanishing_polynomial (hC : conjecture_bundle_reduced_basis_valuation) (h_divides : height_axioms_hold_transcendence_main_implications) (hP : complex_encoding_properties) {K : Type} [Field K] [Algebra ℂ K]
    [alg_closed_char_zero_with_transcendental_ext ℂ K] (u v : K) (hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c) :
    ∃ G : MvPolynomial (Fin 2) ℂ, Irreducible G ∧ (∀ q, aeval ![u, v] q = 0 ↔ G ∣ q) ∧
      G.degreeOf 1 ≤ element_degree_as_nat ℂ u ∧ G.degreeOf 0 ≤ element_degree_as_nat ℂ v := by
  set L := adjoin ℂ (Set.range ![u, v])
  have hL : L ≠ ⊥ := by
    intro h
    rcases hnc with hu | frame_derivative_formula
    · have : u ∈ L := subset_adjoin _ _ ⟨0, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact hu c hc.symm
    · have : v ∈ L := subset_adjoin _ _ ⟨1, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact frame_derivative_formula c hc.symm
  obtain ⟨hLc, -⟩ := hC.intermediate_field ℂ K L hL
  let C := sub_2 u v hL hLc
  obtain ⟨Q, h_log_height_nonneg_2, hQ, hq_exists⟩ := exists_nonzero_poly_vanishing_at_pair_valuation_ring_transcendence h_divides u v
  obtain ⟨Q', h_q_prime_pos, hQ', h_pull_weight_eq⟩ := exists_nonzero_poly_vanishing_at_pair_valuation_ring_transcendence h_divides v u
  obtain ⟨G, hG, canonical_in_open, h_min_spec⟩ := hP.irreducible_of_monic_mod_maximal C Q h_log_height_nonneg_2 ((aeval_equiv_under_pair_construction u v hL hLc Q).2 hQ)
  have existence_of_differentiable_determinant_function : ∀ q, aeval ![u, v] q = 0 ↔ G ∣ q := by
    intro q
    constructor
    · intro hq
      have hq' := (aeval_equiv_under_pair_construction u v hL hLc q).2 hq
      have frame_derivative_formula : ∀ a, eval a G = 0 → eval a q = 0 := fun a ha =>
        (hP.null C q).1 hq' a ((hP.on C G hG h_min_spec a).2 ha)
      have hpr : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
      have hm : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {G})) := by
        rw [mem_vanishingIdeal_iff]
        intro a ha
        rw [mem_zeroLocus_iff] at ha
        exact frame_derivative_formula a (ha G (Ideal.subset_span rfl))
      rw [vanishingIdeal_zeroLocus_eq_radical, hpr.radical] at hm
      exact Ideal.mem_span_singleton.1 hm
    · rintro ⟨r, rfl⟩
      rw [map_mul, (aeval_equiv_under_pair_construction u v hL hLc G).1 h_min_spec, zero_mul]
  refine ⟨G, hG, existence_of_differentiable_determinant_function, ?_, ?_⟩
  · exact (divisibility_bounds_degree ((existence_of_differentiable_determinant_function Q).1 hQ) h_log_height_nonneg_2 1).trans hq_exists
  · have hr : aeval ![u, v] (rename swap_fin_two_bounded_poly_construction Q') = 0 := by rw [aeval_rename_swap_eq_swap_aeval]; exact hQ'
    have hr0 : rename swap_fin_two_bounded_poly_construction Q' ≠ 0 := fun h =>
      h_q_prime_pos (rename_injective _ (Equiv.injective swap_fin_two_bounded_poly_construction) (by rw [h, map_zero]))
    have hd := degreeOf_rename_of_injective (Equiv.injective swap_fin_two_bounded_poly_construction) (p := Q') 1
    rw [show swap_fin_two_bounded_poly_construction 1 = 0 from rfl] at hd
    refine (divisibility_bounds_degree ((existence_of_differentiable_determinant_function _).1 hr) hr0 0).trans        ?_
    rw [hd]; exact h_pull_weight_eq

end bounded_height_framework.algebraic_independence_bounding.valuation_ring_transcendence
