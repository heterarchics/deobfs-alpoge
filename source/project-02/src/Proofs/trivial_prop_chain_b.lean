import Proofs.valuation_weighted_sum_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

theorem trivial_proposition_chain_b : lattice_reduction_implication_chain_b := by
  intro ⟨hC, hA⟩ h_measure_bound_4 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N u hN hu
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨S, T, hS, hT, hST⟩ := hN.1
  have hu' : ∀ c, u ≠ algebraMap Ω F c := hu u (by simp)
  have h1 : (1 : F) ≠ u := fun h => hu' 1 (by simp [← h])
  have h0 : u ≠ 0 := by simpa using hu' 0
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (hB.def_X F y hy _ _ (finset_pair_satisfies_predicate u).map_ne_x).psi_fibre_iff _ _ hS.map_ne_x
  obtain ⟨Q', h_q_exists_3, h_q_prime_prop⟩ := (hB.def_X F y hy _ _ (finset_pair_satisfies_predicate u).map_ne_x).psi_fibre_iff _ _ hT.map_ne_x
  let i₀ : ({1, u} : Finset F) := ⟨1, by simp⟩
  let i₁ : ({1, u} : Finset F) := ⟨u, by simp⟩
  have hi : (Finset.univ : Finset ({1, u} : Finset F)) = {i₀, i₁} := by
    ext ⟨s, hs⟩
    simpa only [i₀, i₁, Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] using hs
  have kernel_nonzero : i₀ ≠ i₁ := fun h => h1 (congrArg Subtype.val h)
  refine ((((Q ∪ Q').image fun z => z i₁ / z i₀).finite_toSet).union
    (((h_measure_bound_4 Ω F).2.2 u hu).1.preimage (algebraMap L Ω).injective.injOn)).subset fun c hc => by_contra fun hn => hc ?_
  rw [Set.mem_union, not_or] at hn
  let w : ({1, u} : Finset F) → L := fun s => if s = i₀ then -c else 1
  have hw : ∀ z ∈ Q ∪ Q', w ⬝ᵥ z ≠ 0 := fun z hz h => by
    rw [dotProduct, hi, Finset.sum_pair kernel_nonzero] at h
    simp only [w, if_pos, if_neg kernel_nonzero.symm] at h
    refine hn.1 (Finset.mem_image.2 ⟨z, hz, div_eq_of_eq_mul (fun h' => ?_) (by linear_combination h)⟩)
    have : z = 0 := funext fun s => by
      rcases Finset.mem_insert.1 (hi ▸ Finset.mem_univ s) with rfl | hs
      · exact h'
      · rw [Finset.mem_singleton.1 hs]
        simpa [h'] using h
    simp [this, q_bracket_bound, h_q_exists_3] at hz
  have e : u - card_le_pow_self Ω c = ∑ s : ({1, u} : Finset F), card_le_pow_self Ω (w s) * (s : F) := by
    rw [hi, Finset.sum_pair kernel_nonzero]
    simp only [w, if_pos, if_neg kernel_nonzero.symm, i₀, i₁, card_le_pow_self, map_neg, map_one]
    ring
  obtain ⟨a0, a1, a2⟩ := pm_identity w (fun z hz => hw z (Finset.mem_union_left _ hz)) _ e
  obtain ⟨-, -, a3⟩ := h_q_prime_prop w (fun z hz => hw z (Finset.mem_union_right _ hz)) _ e
  obtain ⟨s1, -, s2⟩ := (h_measure_bound_4 Ω F).1 _ (finset_pair_satisfies_predicate u)
  have key : ∀ P ∈ (property_closed_under_division Ω (u - card_le_pow_self Ω c) + monomial_weight Ω {1, u}).support, P.to_fin_conversion (u - card_le_pow_self Ω c) = 1 ∧ monomial_weight Ω {1, u} P = 0 := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 a0] at hP
    have one_le_I1 := (P.iff_le_valuation one_ne_zero).1 ((hC.valuation_ring_membership Ω F _ _).1 (s1 1 (by simp)) P)
    have three_le_two_pow_I1 := (P.iff_le_valuation h0).1 ((hC.valuation_ring_membership Ω F _ _).1 (s1 u (by simp)) P)
    have one_le_Co_choice_cardinality_bounds_2 : monomial_weight Ω {1, u} P = 0 ∨ P.to_fin_conversion u = -monomial_weight Ω {1, u} P := by
      obtain ⟨s, hs, -, h⟩ := (s2 P).2
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Or.inl (by simpa [P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio] using h)
      · exact Or.inr (Finset.mem_singleton.1 hs ▸ h)
    have K_Co_le : ¬2 ≤ P.to_fin_conversion (u - card_le_pow_self Ω c) := fun h => hn.2 ⟨P, h⟩
    rw [P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio] at one_le_I1
    rcases lt_or_ge (P.to_fin_conversion u) 0 with h | h
    · have : P.to_fin_conversion (u - card_le_pow_self Ω c) = P.to_fin_conversion u := by
        rcases eq_or_ne (algebraMap L Ω c) 0 with h' | h'
        · simp [card_le_pow_self, h']
        · rw [sub_eq_add_neg, P.valuation_of_sum_dominated hC h0 (by rwa [P.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio, hC.trivial_on_base Ω F P _ h'])]
      omega
    · have := (P.iff_le_valuation a0).1 (P.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation (Or.inr h) (P.zero_algebraMap hC.trivial_on_base _))
      omega
  have e1 : property_closed_under_division Ω (u - card_le_pow_self Ω c) + monomial_weight Ω {1, u} = ∑ P ∈ (property_closed_under_division Ω (u - card_le_pow_self Ω c) + monomial_weight Ω {1, u}).support, Finsupp.single P 1 :=
    (Finsupp.sum_single _).symm.trans (Finset.sum_congr rfl fun P hP => by
      simp [valuation_agrees_with hC.valuation_finite_support_3 a0, key P hP])
  generalize (property_closed_under_division Ω (u - card_le_pow_self Ω c) + monomial_weight Ω {1, u}).support = Z at key e1
  refine ⟨Z, ⟨a0, ⟨w, e⟩, e1⟩, fun P hP => ⟨(key P hP).1, (key P hP).2, fun b => ?_⟩, ?_⟩
  · have one_le_I1 := (s2 P).1
    rw [(key P hP).2, eq_comm, neg_eq_zero] at one_le_I1
    rw [(hL.cl _ (finset_pair_satisfies_predicate u)).2, center_subring, hi, one_le_I1]
    simpa [i₀, i₁, P.ring_hom_preserves_one_discriminant_height_main hC, P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr (key P hP).1.ge)]
      using b.b_algebraMap_le_one c
  rw [show neg_low_s Ω (fun s : ({1, u} : Finset F) => (s : F)) = monomial_weight Ω {1, u} from rfl, e1, full_equivalence_data.finsupp_single_weighted_sum] at a2 a3
  obtain ⟨d1, d2⟩ := hL.add _ _ (norm_of_finset K S) hN.1 (integral_closure_is_integral_element hT) fun V hV => by
    rw [S_bound_add_le_shift, hST V hV, valuation_sub_div, div_mul_cancel₀ _ (divisor_valuation_ne_zero _ _)]
  have frame_derivative_formula := (Inter.has_integral_value.zero_2 hm).le hm ⟨a1, rfl⟩ fun b => by
    rcases eq_or_ne (inf_coefficient_bound (fun s : ({1, u} : Finset F) => (s : F)) 1 b.1 (u - card_le_pow_self Ω c)) 0 with h | h
    · rw [h, valuation_zero_eq_zero_reduced_basis_valuation]
    · exact valuation_one_eq_zero_reduced_basis_valuation ▸ valuation_antitone_reduced_basis_valuation_2 (pos_iff_ne_zero.2 h)
        (csInf_le (OrderBot.bddBelow _) (e ▸ full_equivalence_data.beta_one_in_level_one b (finset_pair_satisfies_predicate u).map_ne_x w))
  have d3 : (0 : ℝ) ≤ (monomial_weight Ω S).degree_2 - (monomial_weight Ω T).degree_2 := by
    have := hN.2
    rw [hL.deg N hN.1] at this
    rw [← (hL.cl S hS).1, d1, (hL.cl T hT).1, divisor_data.add_is_additive]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (genus_2 Ω F)]
  have two_le_W3_two_pow_2 : ∀ P, weighted_sum_sieve_parameters_and_approximation L (fun s : S => (s : F)) t P =
      weighted_sum_sieve_parameters_and_approximation L (fun s : T => (s : F)) t P - step_mean fun b => neg_log (l N P b) := fun P => by
    have z := hL.size _ hN.1 P
    have z' := hL.size _ (integral_closure_is_integral_element hT) P
    simp only [weighted_sum_sieve_parameters_and_approximation, ← (hL.cl S hS).2, ← (hL.cl T hT).2, d2]
    rw [← neg_add', add_comm, ← hm.integral_axioms_2.add _ _ z.2 z'.2]
    exact congrArg (fun φ => -step_mean φ) (funext fun b => log_mul_nonneg (z.to_nat_primrec b).ne' (z'.to_nat_primrec b).ne')
  simp only [two_le_W3_two_pow_2, Finset.sum_sub_distrib] at a2
  have := mul_nonneg frame_derivative_formula d3
  rw [linear_constraints.scaled_finrank_bilinear_form hB hST.valuation_eventually_max linear_constraints.rfl, scaled_finrank_bilinear_form, map_sub, LinearMap.sub_apply, mul_sub, norm_of_finset, norm_of_finset, norm_of_finset, a2, a3]
  unfold norm_of_vector monomial_weight at *
  linarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
