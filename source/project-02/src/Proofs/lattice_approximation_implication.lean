import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem main_result_lattice_approximation_implication : configuration_from_hypotheses := by
  intro hC hS hB hF L _ S degree_parity_cond
  obtain ⟨hd, hcu, hgen, h_integrable_9, full_closure_witness, cone_witt_cond, -⟩ := hS L S
  have mem : ∀ i E y, y ∈ (S.X i).R 2 E ↔ ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), P.upper_tail_sup (-(2 * (S.X i).K P + E P)) y := fun i E y => by
    simp [Frame.R, hC.valuation_ring_membership L _ _ y]
  have indicator_divisor_bounds : ∀ i P, S.indicator_divisor i P = 0 ∨ S.indicator_divisor i P = 1 := fun i P => by rw [hcu]; split_ifs <;> simp
  have c1 : ∀ β ∈ S.count_in_N, S.indicator_divisor β.1 β.2 = 1 := fun β h => by rw [hcu, if_pos h]
  have sh : ∀ β ∈ S.count_in_N, ∀ n y, β.2.upper_tail_sup n (y * S.gen β ^ (2 : ℤ)) ↔ β.2.upper_tail_sup (n - (2 * (S.X β.1).K β.2 + 2)) y := by
    intro β h n y
    rcases eq_or_ne y 0 with rfl | h0
    · simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    have g_at_base := zpow_ne_zero 2 (hgen β).1
    rw [β.2.iff_le_valuation h0, β.2.iff_le_valuation (mul_ne_zero h0 g_at_base), hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ h0 g_at_base,
      β.2.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (hgen β).1, (hgen β).2, c1 β h]
    omega
  let U : Submodule L (∀ i, S.K i) := .pi Set.univ fun i => (S.X i).R 2 ((2 : ℤ) • S.indicator_divisor i)
  have reg : ∀ q ∈ U, ∀ β ∈ S.count_in_N, β.2.upper_tail_sup 0 (q β.1 * S.gen β ^ (2 : ℤ)) := fun q hq β h => by
    rw [sh β h]
    simpa [c1 β h] using (mem _ _ _).1 (hq β.1 trivial) β.2
  obtain ⟨r, hr⟩ : ∃ r : (∀ i, S.K i) →ₗ[L] (S.dependent_pair_type → L), ∀ q ∈ U, ∀ β ∈ S.count_in_N,
      r q β = β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) := by
    obtain ⟨r, hr⟩ := LinearMap.exists_extend (p := U) (V' := S.dependent_pair_type → L)
      ⟨⟨fun q β => if β ∈ S.count_in_N then β.2.val (q.1 β.1 * S.gen β ^ (2 : ℤ)) else 0, fun q q' => funext fun β => by
        rw [Pi.add_apply]
        split_ifs with h
        · rw [← β.2.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (reg _ q.2 β h) (reg _ q'.2 β h), ← add_mul]
          rfl
        · rw [add_zero]⟩, fun c q => funext fun β => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with h
        · rw [← β.2.smul_fst_commutes hC c (reg _ q.2 β h), ← smul_mul_assoc]
          rfl
        · rw [mul_zero]⟩
    exact ⟨r, fun q hq β h => (congrFun (LinearMap.congr_fun hr ⟨q, hq⟩) β).trans (if_pos h)⟩
  have sec : ∀ q, q ∈ S.poly_degree_bound_structure 2 0 ↔ q ∈ U ∧ ∀ β ∈ S.count_in_N, r q β = r q (S.H_dominates_image β) := fun q => by
    rw [cone_witt_cond 2 0 q fun _ _ => rfl]
    simp only [Pi.zero_apply, add_zero, show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_mul]
    refine ⟨fun h => ⟨fun i _ => h.1 i, fun β hβ => ?_⟩, fun h => ⟨fun i => h.1 i trivial, fun β hβ => ?_⟩⟩
    · rw [hr q (fun i _ => h.1 i) β hβ, hr q (fun i _ => h.1 i) _ (S.action_membership_equiv.2 hβ), h.2 β hβ]
    · rw [← hr q h.1 β hβ, ← hr q h.1 _ (S.action_membership_equiv.2 hβ), h.2 β hβ]
  have zero : ∀ q ∈ U, ∀ β ∈ S.count_in_N, r q β = 0 ↔ β.2.upper_tail_sup (-(2 * (S.X β.1).K β.2 + 1)) (q β.1) := fun q hq β h => by
    rw [hr q hq β h, β.2.val_eq_zero_iff_nonunit hC (reg q hq β h), sh β h]
    congr! 1
    ring
  have indicator_at_index_measure_minkowski_constructions : ∀ i (E : divisor_data L (S.K i)), (∀ P, E P ≤ 2 * S.indicator_divisor i P) → ∀ y ∈ (S.X i).R 2 E, Pi.single i y ∈ U ∧
      ∀ γ ∈ S.count_in_N, (∀ P, γ = ⟨i, P⟩ → E P ≤ 1) → r (Pi.single i y) γ = 0 := fun i E hE y hy => by
    have hU : Pi.single i y ∈ U := fun j _ => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]
        exact (mem _ _ _).2 fun P => P.val_mono_valuation_algebraic_properties_3 (by simpa using hE P) ((mem _ _ _).1 hy P)
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    refine ⟨hU, fun ⟨j, P⟩ hγ h => (zero _ hU _ hγ).2 ?_⟩
    rcases eq_or_ne j i with rfl | h'
    · rw [Pi.single_eq_same]
      exact P.val_mono_valuation_algebraic_properties_3 (by simpa using h P rfl) ((mem _ _ _).1 hy P)
    · rw [Pi.single_eq_of_ne h']
      exact .inl rfl
  have g2 : ∀ β ∈ S.count_in_N, S.gen β ^ (2 : ℤ) = (β.2.frame_K_of_other_place / (S.X β.1).D β.2.frame_K_of_other_place) ^ 2 := fun β h => by
    rw [galois_frame_structure.gen, if_pos h, zpow_ofNat]
  have hn : ∀ β ∈ S.two_element_finset, β ∈ S.count_in_N := fun β h => (mem_filter.1 h).1
  have hf := fun β h => h_integrable_9 β (hn β h) ((full_closure_witness degree_parity_cond β (hn β h)).2 h).1
  have hfe := fun β h => ((full_closure_witness degree_parity_cond β (hn β h)).2 h).2
  have one : ∀ β ∈ S.two_element_finset, ∃ q ∈ U, ∀ γ ∈ S.count_in_N, r q γ = if γ = β then 1 else 0 := fun ⟨i, P⟩ h => by
    have h1 := c1 _ (hn _ h)
    obtain ⟨y, parameter_y_at_least_one, y2⟩ := hF L _ (S.X i) (S.indicator_divisor i) (indicator_divisor_bounds i) (mem_filter.1 h).2 P h1
    obtain ⟨s1, s2⟩ := indicator_at_index_measure_minkowski_constructions i _ (fun Q => by
      rcases eq_or_ne Q P with rfl | h
      · simp [show S.indicator_divisor i Q = 1 from h1]
      · rcases indicator_divisor_bounds i Q with c | c <;> simp [c, h]) y parameter_y_at_least_one
    refine ⟨_, s1, fun γ hγ => ?_⟩
    split_ifs with e
    · rw [e, hr _ s1 _ (hn _ h), g2 _ (hn _ h), Pi.single_eq_same, y2]
    · refine s2 γ hγ fun Q hQ => ?_
      have : Q ≠ P := fun h => e (h ▸ hQ)
      rcases indicator_divisor_bounds i Q with c | c <;> simp [c, this]
  have single_element : ∀ β ∈ S.two_element_finset, (∀ q ∈ U, r q (S.H_dominates_image β) = r q (S.H_dominates_image (S.tail_span β))) ∧
      ∃ q ∈ U, ∀ γ ∈ S.count_in_N, r q γ = if γ = S.H_dominates_image β ∨ γ = S.H_dominates_image (S.tail_span β) then 1 else 0 := fun β h => by
    obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := hf β h
    have n1 := S.action_membership_equiv.2 (hn β h)
    have shift_two_2 := S.action_membership_equiv.2 a1
    have hw := (a_le_t_minus_invR_times_J_with_Q _ shift_two_2).2 (.inr rfl)
    have d0 := (degree_parity_cond.2 _ n1).2 (by rw [S.involution_is_identity]; exact (mem_filter.1 h).2)
    have ne : S.H_dominates_image β ≠ S.H_dominates_image (S.tail_span β) := fun h => a2 (S.conjugation_injective h).symm
    generalize S.H_dominates_image β = A, S.H_dominates_image (S.tail_span β) = B at *
    obtain ⟨w, P⟩ := A
    obtain ⟨w', Q⟩ := B
    obtain rfl : w' = w := hw
    have ne' : P ≠ Q := fun h => ne (h ▸ rfl)
    obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := (hB L _ (S.X w') P Q ((degree_parity_cond.1 _).2 d0) ne').2
    have e : Finsupp.single P 2 + Finsupp.single Q 2 = (2 : ℤ) • S.indicator_divisor w' := Finsupp.ext fun R => by
      have : ⟨w', R⟩ ∈ S.count_in_N ↔ R = P ∨ R = Q :=
        ⟨fun h => by simpa using (a_le_t_minus_invR_times_J_with_Q _ h).1 rfl, by rintro (rfl | rfl) <;> assumption⟩
      rw [Finsupp.add_apply, Finsupp.smul_apply, hcu, if_congr this rfl rfl]
      by_cases h1 : R = P
      · simp [h1, ne']
      · by_cases h2 : R = Q
        · simp [h2, ne'.symm]
        · simp [h1, h2]
    rw [e] at parameter_y_at_least_one
    obtain ⟨s1, s2⟩ := indicator_at_index_measure_minkowski_constructions w' _ (fun _ => le_rfl) y (parameter_y_at_least_one ▸ Submodule.mem_span_singleton_self y)
    have r1 := reg _ s1 _ n1
    have r2 := reg _ s1 _ shift_two_2
    rw [← g2 _ n1] at y2
    rw [← g2 _ shift_two_2] at h_zero_set_cover
    rw [Pi.single_eq_same] at r1 r2
    refine ⟨fun q hq => ?_, _, s1, fun γ hγ => ?_⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (parameter_y_at_least_one.le (hq w' trivial))
      rw [hr q hq _ n1, hr q hq _ shift_two_2, ← hc, smul_mul_assoc, smul_mul_assoc, P.smul_fst_commutes hC c r1, Q.smul_fst_commutes hC c r2,
        y2, h_zero_set_cover]
    · split_ifs with e
      · rcases e with rfl | rfl <;> rwa [hr _ s1 _ hγ, Pi.single_eq_same]
      · exact s2 γ hγ fun R hR => (e ((a_le_t_minus_invR_times_J_with_Q γ hγ).1 (by rw [hR]))).elim
  let f : (∀ i, S.K i) →ₗ[L] (S.dependent_pair_type → L) := .pi fun β => if β ∈ S.two_element_finset then .proj β ∘ₗ r else 0
  have algebraic_extension_formally_etale : ∀ q β, f q β = if β ∈ S.two_element_finset then r q β else 0 := fun q β => by
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  refine ⟨f, fun q hq β => ?_, le_antisymm ?_ (iSup_le ?_), le_antisymm ?_ (Submodule.span_le.2 ?_),
    fun i hi => ?_⟩
  · rw [algebraic_extension_formally_etale]
    exact if_ctx_congr Iff.rfl (fun h => hr q ((sec q).1 hq).1 β (hn β h)) fun _ => rfl
  · rintro q ⟨h1, h2⟩
    obtain ⟨u, m⟩ := (sec q).1 h1
    have derivation_pair_in_closure : ∀ β ∈ S.two_element_finset, r q β = 0 := fun β h => by simpa [algebraic_extension_formally_etale, h] using congrFun (LinearMap.mem_ker.1 h2) β
    rw [← univ_sum_single q]
    refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨q i, (mem _ _ _).2 fun P => ?_, rfl⟩
    by_cases h : ⟨i, P⟩ ∈ S.count_in_N
    · rw [c1 _ h]
      refine (zero q u _ h).1 ((em _).elim (derivation_pair_in_closure _) fun h' => (m _ h).trans (derivation_pair_in_closure _ ?_))
      exact by_contra fun h'' => h' ((full_closure_witness degree_parity_cond _ h).1.2 h'')
    · simpa [hcu, h] using (mem _ _ _).1 (u i trivial) P
  · rintro i _ ⟨y, hy, rfl⟩
    obtain ⟨s1, s2⟩ := indicator_at_index_measure_minkowski_constructions i _ (fun P => by have := indicator_divisor_bounds i P; omega) y hy
    have main_theorem_chain_2_main_implication_chains := fun γ hγ => s2 γ hγ fun P _ => by have := indicator_divisor_bounds i P; omega
    refine ⟨(sec _).2 ⟨s1, fun β h => (main_theorem_chain_2_main_implication_chains β h).trans (main_theorem_chain_2_main_implication_chains _ (S.action_membership_equiv.2 h)).symm⟩, funext fun β => ?_⟩
    exact (algebraic_extension_formally_etale _ β).trans (ite_eq_right_iff.2 fun h => main_theorem_chain_2_main_implication_chains β (hn β h))
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, m⟩ := (sec q).1 hq
    have := (S.def_X S.pos.some).char_zero_k
    have e1 : ∑ β ∈ S.two_element_finset, r q β • Pi.single β (1 : L) = f q := funext fun γ => by
      simp [algebraic_extension_formally_etale, Finset.sum_apply, Pi.single_apply]
    have e2 : ∑ β ∈ S.two_element_finset, r q β • Pi.single (S.tail_span β) (1 : L) = f q := by
      rw [← e1]
      exact sum_nbij' S.tail_span S.tail_span hfe hfe (fun β h => (hf β h).2.2.1) (fun β h => (hf β h).2.2.1) fun β h => by
        rw [m β (hn β h), (single_element β h).1 q u, ← m _ (hf β h).1]
    rw [← Submodule.smul_mem_iff _ (two_ne_zero (α := L)), two_smul]
    nth_rw 1 [← e1]
    rw [← e2, ← sum_add_distrib]
    refine sum_mem fun β h => ?_
    rw [← smul_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, h, by congr!⟩)
  · rintro _ ⟨β, h, rfl⟩
    obtain ⟨q_bracket_bound, u1, r1⟩ := one β h
    obtain ⟨pm_identity, primrec_snd_unpair, r2⟩ := one _ (hfe β h)
    obtain ⟨ev_negation_identity, witt_vector_generator_root_height_bounds_3_2, real_inequality_convexity⟩ := (single_element β h).2
    have ne := (hf β h).2.1
    have sp : ∀ γ A B : S.dependent_pair_type, B ≠ A →
        (if γ = A ∨ γ = B then (1 : L) else 0) = (if γ = A then 1 else 0) + if γ = B then 1 else 0 := by
      intro γ A B h
      by_cases h1 : γ = A
      · simp [h1, h.symm]
      · simp [h1]
    refine ⟨q_bracket_bound + pm_identity + ev_negation_identity, (sec _).2 ⟨add_mem (add_mem u1 primrec_snd_unpair) witt_vector_generator_root_height_bounds_3_2, fun γ hγ => ?_⟩, funext fun γ => ?_⟩
    · have h' := S.action_membership_equiv.2 hγ
      have swap_fin_two_bounded_poly_construction : ∀ A, S.H_dominates_image γ = A ↔ γ = S.H_dominates_image A := fun A => S.conjugation_involutive_indexed_field_family_involution.eq_iff
      simp only [map_add, Pi.add_apply, r1 _ hγ, r2 _ hγ, real_inequality_convexity _ hγ, r1 _ h', r2 _ h', real_inequality_convexity _ h', swap_fin_two_bounded_poly_construction, S.involution_is_identity,
        sp _ _ _ ne, sp _ _ _ (S.conjugation_injective.ne ne)]
      ring
    · rw [algebraic_extension_formally_etale]
      split_ifs with hγ
      · have one_le_I1 : γ ≠ S.H_dominates_image β := fun e => (full_closure_witness degree_parity_cond β (hn β h)).1.1 h (e ▸ hγ)
        have three_le_two_pow_I1 : γ ≠ S.H_dominates_image (S.tail_span β) := fun e => (full_closure_witness degree_parity_cond _ (hf β h).1).1.1 (hfe β h) (e ▸ hγ)
        simp [r1 _ (hn _ hγ), r2 _ (hn _ hγ), real_inequality_convexity _ (hn _ hγ), one_le_I1, three_le_two_pow_I1, Pi.single_apply]
        congr!
      · have one_le_I1 : γ ≠ β := fun e => hγ (e ▸ h)
        have three_le_two_pow_I1 : γ ≠ S.tail_span β := fun e => hγ (e ▸ hfe β h)
        simp [one_le_I1, three_le_two_pow_I1]
  · have g_at_base := (degree_parity_cond.1 i).2 hi
    rw [galois_frame_structure.d, divisor_data.add_is_additive, hC.rank_formula_3, g_at_base] at hi
    rw [index_var, Frame.R, hC.neg_degree_trivial _ _ _ (by rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hC.rank_formula_3, g_at_base]; omega),
      Submodule.map_bot]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
