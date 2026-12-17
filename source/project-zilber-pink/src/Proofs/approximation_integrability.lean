module
public import Proofs.step_function_integral_bounds_2

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace step_approximation_integrability

structure good_function_structure_probabilistic_independence_bounds (x : transfer_structure_embedding_tower_proportionality Λ M) (f : ℕ) (𝔟 : integral_element_structure M) (ε : ℝ) : Prop where
  fin : 𝔟.bdd_above_condition
  Z_satisfies_relation : D1_lt_d x (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.digit_weighted_with_piecewise_gamma / Λ.Q f ≤ x.digit_weighted_with_piecewise_gamma.toReal + ε

theorem good_function_structure_probabilistic_independence_bounds.mono {x : transfer_structure_embedding_tower_proportionality Λ M} {f : ℕ} {𝔟 : integral_element_structure M} {ε ε' : ℝ} (h : good_function_structure_probabilistic_independence_bounds x f 𝔟 ε) (le : ε ≤ ε') :
    good_function_structure_probabilistic_independence_bounds x f 𝔟 ε' :=
  ⟨h.fin, h.Z_satisfies_relation.trans le, by linarith [h.dg]⟩

theorem good_function_structure_probabilistic_independence_bounds.pull {x : transfer_structure_embedding_tower_proportionality Λ M} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : good_function_structure_probabilistic_independence_bounds x f 𝔟 ε) :
    good_function_structure_probabilistic_independence_bounds x (f + 1) (𝔟.pull Λ) ε := by
  refine ⟨(𝔟.pull_scales_by_q Λ).2.1.2 h.fin, by rw [transfer_structure_embedding_tower_proportionality.gen_succ_pull_eq_gen_complete_lattice_valuation_rank_3]; exact h.Z_satisfies_relation, le_of_eq_of_le ?_ h.dg⟩
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  rw [(𝔟.pull_scales_by_q Λ).2.2, show ((Λ.Q (f + 1) : ℝ≥0) : ℝ) =
      Λ.q * Λ.Q f by simp [chain_threshold_structure.Q, pow_succ, mul_comm],
    mul_div_mul_left _ _ hq.ne']

private theorem gen_distance_equiv_approximation {x : transfer_structure_embedding_tower_proportionality Λ M} {f : ℕ} {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {ε : ℝ} :
    D1_lt_d x (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) ≤ ε ↔ witt_congruence_pair Λ x.1 f 𝔟 ε :=
  (transfer_structure_embedding_tower_proportionality.sup_dist_char_pointwise _ _ ε).trans ⟨fun H => ⟨h, H⟩, fun H => H.2⟩

theorem approximation_exists_eventually_step_approximation_integrability_3 {x : transfer_structure_embedding_tower_proportionality Λ M} (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, good_function_structure_probabilistic_independence_bounds x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, hn, hd⟩ := transfer_structure_embedding_tower_proportionality.approximation_by_reals x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  induction f, hf using Nat.le_induction with
  | base => exact ⟨𝔟, hn.1, (gen_distance_equiv_approximation hn.1).2 hn, hd⟩
  | succ f _ ih => obtain ⟨𝔠, h⟩ := ih; exact ⟨_, h.pull⟩

omit [Infinite K] in
theorem gen_const_sub_evaluates_to_sub (f : ℕ) (S : M.Sub Unit) (h) : (transfer_structure_embedding_tower_proportionality.gen Λ f (integral_element_structure.const S) h).1 = fun _ => S :=
  funext fun _ => integral_element_structure.const_eq_set S _

theorem subunit_approximation (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    good_function_structure_probabilistic_independence_bounds (transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S) f (integral_element_structure.const S) ε := by
  refine ⟨(integral_element_structure.const_satisfies_with_zero_limit S).1, ?_, ?_⟩
  · rw [show transfer_structure_embedding_tower_proportionality.gen Λ f _ _ = transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S from transfer_structure_embedding_tower_proportionality.ext fun s => congrFun (gen_const_sub_evaluates_to_sub f S _) s, dist_self_eq_zero_modular_lattice_metric]
    exact hε
  · rw [(integral_element_structure.const_satisfies_with_zero_limit S).2, zero_div]
    exact add_nonneg ENNReal.toReal_nonneg hε

theorem value_lower_bound_from_distance {x : transfer_structure_embedding_tower_proportionality Λ M} (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.bdd_above_condition),
    D1_lt_d x (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔡 h) ≤ η → x.digit_weighted_with_piecewise_gamma.toReal - ε ≤ 𝔡.digit_weighted_with_piecewise_gamma / Λ.Q f := by
  by_cases h0 : x.digit_weighted_with_piecewise_gamma.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h0.trans (div_nonneg 𝔡.digit_extraction_is_nonnegative (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.digit_weighted_with_piecewise_gamma.toReal - ε) < x.digit_weighted_with_piecewise_gamma := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  simp only [transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  refine ⟨η, hη, fun f 𝔡 h hd => ?_⟩
  have := lt.trans_le (iInf_le_of_le f (iInf_le_of_le 𝔡 (iInf_le _ ((gen_distance_equiv_approximation h).1 hd))))
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

private theorem distance_inf_inf_subadditive {L : Type*} [Lattice L] [valued_lattice L] (a b c d : L) : D1_lt_d (a ⊓ b) (c ⊓ d) ≤
    D1_lt_d a c + D1_lt_d b d := by
  have h := dist_inf_le b d c
  rw [inf_comm b c, inf_comm d c] at h
  exact (edist_triangle_inequality _ (c ⊓ b) _).trans (add_le_add (dist_inf_le a c b) h)

private theorem distance_sup_sup_subadditive {L : Type*} [Lattice L] [valued_lattice L] (a b c d : L) : D1_lt_d (a ⊔ b) (c ⊔ d) ≤
    D1_lt_d a c + D1_lt_d b d := by
  have h := dist_sup_le b d c
  rw [sup_comm b c, sup_comm d c] at h
  exact (edist_triangle_inequality _ (c ⊔ b) _).trans (add_le_add (dist_sup_le a c b) h)

theorem base_change_nonempty {x y : transfer_structure_embedding_tower_proportionality Λ M} (le : y ≤ x) (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) (hy : y.digit_weighted_with_piecewise_gamma ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, good_function_structure_probabilistic_independence_bounds x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, good_function_structure_probabilistic_independence_bounds y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := value_lower_bound_from_distance hx (ε := ε / 3) (by positivity)
  have h1 := min_le_left η (ε / 3)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (approximation_exists_eventually_step_approximation_integrability_3 hy hδ).mono fun f ⟨f_mem_cocompact, h₀⟩ 𝔠
      hc => ⟨f_mem_cocompact.good_map_inter 𝔠, integral_element_structure.le_iff_forall_b_le.2 fun e => inf_le_right,
    h₀.fin.good_map_inter hc.fin, ?_, ?_⟩⟩
  · have h := distance_inf_inf_subadditive y x (transfer_structure_embedding_tower_proportionality.gen Λ f f_mem_cocompact h₀.fin) (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔠 hc.fin)
    rw [inf_eq_left.2 le, ← transfer_structure_embedding_tower_proportionality.gen_preserves_meet f h₀.fin hc.fin] at h
    linarith [h₀.Z_satisfies_relation, hc.Z_satisfies_relation]
  have join : D1_lt_d x (transfer_structure_embedding_tower_proportionality.gen Λ f (f_mem_cocompact.min_add_x 𝔠) (h₀.fin.min_add_x hc.fin)) ≤ η := by
    have h := distance_sup_sup_subadditive y x (transfer_structure_embedding_tower_proportionality.gen Λ f f_mem_cocompact h₀.fin) (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔠 hc.fin)
    rw [sup_eq_right.2 le, ← transfer_structure_embedding_tower_proportionality.gen_preserves_join f h₀.fin hc.fin] at h
    linarith [h₀.Z_satisfies_relation, hc.Z_satisfies_relation]
  have height_data_distance := integral_element_structure.drop h₀.fin hc.fin ∅
  rw [Finset.sum_empty, add_zero] at height_data_distance
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.q_positive f
  have key : (f_mem_cocompact.good_map_inter 𝔠).digit_weighted_with_piecewise_gamma / Λ.Q f ≤ f_mem_cocompact.digit_weighted_with_piecewise_gamma / Λ.Q f + 𝔠.digit_weighted_with_piecewise_gamma / Λ.Q f - (f_mem_cocompact.min_add_x 𝔠).digit_weighted_with_piecewise_gamma / Λ.Q f := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  linarith [hx' f _ _ join, h₀.dg, hc.dg]

private theorem chain_has_minimum (s : Finset (transfer_structure_embedding_tower_proportionality Λ M)) (chain : IsChain (· ≤ ·) (s : Set (transfer_structure_embedding_tower_proportionality Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z := by
  obtain ⟨m, hm, exists_orthogonal_nilpotent_element⟩ := s.exists_min_image transfer_structure_embedding_tower_proportionality.rank_in_subset hs
  exact ⟨m, hm, fun z hz => (chain.total hm hz).elim id fun h => h.eq_or_lt.elim
      (fun e => e.symm.le)
    fun lt => absurd (transfer_structure_embedding_tower_proportionality.rank_strictly_monotone lt) (not_lt.2 (exists_orthogonal_nilpotent_element z hz))⟩

theorem monotone_approximation_on_chain (s : Finset (transfer_structure_embedding_tower_proportionality Λ M)) (chain : IsChain (· ≤ ·) (s : Set (transfer_structure_embedding_tower_proportionality Λ M)))
    (hs : ∀ x ∈ s, x.digit_weighted_with_piecewise_gamma ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : transfer_structure_embedding_tower_proportionality Λ M → integral_element_structure M, MonotoneOn F s ∧
        ∀ x ∈ s, good_function_structure_probabilistic_independence_bounds x f (F x) ε := by
  classical
  induction s using Finset.strongInduction generalizing ε with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exact .of_forall
      fun _ => ⟨fun _ => integral_element_structure.const ⊥, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨y, hy, hy_eq⟩ := chain_has_minimum s chain kernel_nonzero
  have tsub : s.erase y ⊂ s := Finset.erase_ssubset hy
  have is_chain_erase : IsChain (· ≤ ·) ((s.erase y : Finset _) : Set (transfer_structure_embedding_tower_proportionality Λ M)) :=
    chain.mono (Finset.coe_subset.2 (Finset.erase_subset y s))
  have ht : ∀ x ∈ s.erase y, x.digit_weighted_with_piecewise_gamma ≠ ∞ := fun x hx => hs x (Finset.mem_of_mem_erase hx)
  rcases (s.erase y).eq_empty_or_nonempty with cartan_element_bracket_action | chart_det_nonzero
  · refine (approximation_exists_eventually_step_approximation_integrability_3 (hs y hy) hε).mono fun f
      ⟨𝔟, h_basis_le⟩ => ⟨fun _ => 𝔟, fun _ _ _ _ _ => le_rfl, fun x hx => ?_⟩
    obtain rfl : x = y := by_contra fun e => by simpa [cartan_element_bracket_action] using Finset.mem_erase.2 ⟨e, hx⟩
    exact h_basis_le
  obtain ⟨m, hm, h_optimal_center⟩ := chain_has_minimum _ is_chain_erase chart_det_nonzero
  obtain ⟨δ, hδ, ext⟩ := base_change_nonempty (hy_eq m (Finset.mem_of_mem_erase hm)) (ht m hm) (hs y hy) hε
  refine ((ih _ tsub is_chain_erase ht (lt_min hε hδ)).and ext).mono fun f ⟨⟨F, Fmono, h_mono_pair⟩, E⟩ => ?_
  obtain ⟨𝔟, h_b_exists, h_basis_le⟩ := E (F m) ((h_mono_pair m hm).mono (min_le_right _ _))
  refine ⟨fun z => if z = y then 𝔟 else F z, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · by_cases ay : a = y <;> by_cases hby : b = y <;> simp only [ay, hby, ite_true, ite_false]
    · exact le_rfl
    · exact h_b_exists.trans
        (Fmono hm (Finset.mem_erase.2 ⟨hby, hb⟩) (h_optimal_center b (Finset.mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (hy_eq a ha)) ay
    · exact Fmono (Finset.mem_erase.2 ⟨ay, ha⟩) (Finset.mem_erase.2 ⟨hby, hb⟩) hab
  · by_cases e : x = y
    · simp only [e, ite_true]; exact h_basis_le
    · simp only [e, ite_false]; exact (h_mono_pair x (Finset.mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)

omit [Infinite K] in
theorem const_le_top (𝔟 : integral_element_structure M) : 𝔟 ≤ integral_element_structure.const ⊤ :=
  integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_top_eval]; exact le_top
omit [Infinite K] in
theorem bot_le_const (𝔟 : integral_element_structure M) : integral_element_structure.const ⊥ ≤ 𝔟 :=
  integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_bot_eval_is_bot]; exact bot_le

theorem monotone_approximation_on_chain_with_endpoints (s : Finset (transfer_structure_embedding_tower_proportionality Λ M)) (chain : IsChain (· ≤ ·) (s : Set (transfer_structure_embedding_tower_proportionality Λ M)))
    (hs : ∀ x ∈ s, x.digit_weighted_with_piecewise_gamma ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : transfer_structure_embedding_tower_proportionality Λ M →
        integral_element_structure M, MonotoneOn F s ∧
      (∀ x ∈ s, good_function_structure_probabilistic_independence_bounds x f (F x) ε) ∧ F ⊤ = integral_element_structure.const ⊤ ∧ F ⊥ = integral_element_structure.const ⊥ := by
  classical
  have tb : (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = ⊥ → integral_element_structure.const (⊤ : M.Sub Unit) = integral_element_structure.const ⊥ :=
      fun e => congrArg integral_element_structure.const (by
    rw [← transfer_structure_embedding_tower_proportionality.top_eval_is_top_complete_lattice_valuation_rank_3 (Λ := Λ) OnePoint.infty, e, transfer_structure_embedding_tower_proportionality.bot_eval_is_bot_v2])
  refine (monotone_approximation_on_chain s chain hs hε).mono fun f ⟨F, Fmono, h_mono_pair⟩ =>
    ⟨fun z => if z = ⊤ then integral_element_structure.const ⊤ else if z =
        ⊥ then integral_element_structure.const ⊥ else F z, fun a ha b hb hab => ?_,
      fun x hx => ?_, by simp, ?_⟩
  ·
    dsimp only
    split_ifs <;> first | exact const_le_top _ | exact bot_le_const _ | exact Fmono ha hb hab |
        simp_all
  · dsimp only
    split_ifs with block_embed weighted_assignment_eval
    · rw [block_embed, ← transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top]; exact subunit_approximation f ⊤ hε.le
    · rw [weighted_assignment_eval, ← transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot]; exact subunit_approximation f ⊥ hε.le
    · exact h_mono_pair x hx
  · by_cases h : (⊥ : transfer_structure_embedding_tower_proportionality Λ M) = ⊤
    · simp only [h, ite_true]; exact tb h.symm
    · simp only [h, ite_false, ite_true]

end step_approximation_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
