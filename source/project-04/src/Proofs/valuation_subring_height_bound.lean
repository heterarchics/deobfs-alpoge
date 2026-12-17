import Proofs.schneider_transcendence_height
import Proofs.log_support_sup_bound
import Proofs.derivation_adjoin_preservation
import Proofs.adjoin_absolute_value
import Proofs.height_place_estimates
import Proofs.instruction_term_evaluation

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

namespace bounded_height_framework.schneider_transcendence_height.instruction_term_height_bounds

def constant_support_singleton {k K : Type} {p M c s : ℕ} : step_case k K p M c s → Finset k
  | .const a => {a}
  | _ => ∅

theorem valuation_subring_membership_bound {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : a ∈ O) : a ∈ z.A ∧ w (z.val a) ≤ 1 := by
  rcases hd with h | ⟨h, h0⟩
  · exact ⟨h, (hO a h).1.1 ha⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · have k_nonneg : z.val 0 = 0 := by rw [alg_hom_coeval_eq z (zero_mem _)]; exact map_zero z.φ
    exact ⟨zero_mem _, by rw [k_nonneg, map_zero]; exact zero_le_one⟩
  exfalso
  have h1 : O.valuation a⁻¹ < 1 := (hO _ h).2.2 (by rw [h0, map_zero]; exact one_pos)
  have h2 : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have h3 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h4 : O.valuation a * O.valuation a⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le h2) h1
  exact absurd h3 h4.ne

theorem valuation_subring_strict_bound {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : O.valuation a < 1) : a ∈ z.A ∧ w (z.val a) < 1 := by
  have h := (valuation_subring_membership_bound z O w hO hd ((O.valuation_le_one_iff a).1 ha.le)).1
  exact ⟨h, (hO a h).2.1 ha⟩

theorem product_max_one_lower_bound {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (g : ι → F) :
    1 ≤ ∏ a ∈ S, max 1 (w (g a)) :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun _ _ => le_max_left _ _

theorem product_max_one_monotone {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {S₁ S₂ : Finset ι} (g : ι → F)
    (h : S₁ ⊆ S₂) : ∏ a ∈ S₁, max 1 (w (g a)) ≤ ∏ a ∈ S₂, max 1 (w (g a)) := by
  classical
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (product_max_one_lower_bound w S₁ g)) (product_max_one_lower_bound w _ g)

end bounded_height_framework.schneider_transcendence_height.instruction_term_height_bounds

namespace bounded_height_framework.schneider_transcendence_height

open instruction_term_height_bounds

theorem trivial_implication_chain_holds : implication_chain_2_schneider_transcendence_height := by
  intro compactness nonarch_val_subring upper_bound_expression k K _ _ _ _ Y Δ p m τ f last_component_3
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, halg, D, hD, h_subalgebra_le⟩ := upper_bound_expression k K Y Δ p m τ f last_component_3
  set E : IntermediateField k K := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have h_analytic_at_10 := existence_of_good_coefficient Δ D (E : Set K) m f h_subalgebra_le
  obtain ⟨s, hs⟩ := compactness K (term_type_abbrev Δ (p := p)) (active_denominator_set Δ D E m f) (conditional_denominator_set Δ D E) fun O =>
    let ⟨c, _, hA, hB⟩ := h_analytic_at_10 O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, h_top_mem, h_u0_le_u, -⟩ := h_subalgebra_le ⊤ fun _ => trivial
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ conditional_denominator_set Δ D E c, O.valuation b < 1) → good_hypotheses Δ D E c := by
    intro O c hB
    by_contra fatou_component
    have := hB 1 (by simp [conditional_denominator_set, fatou_component])
    simp at this
  set U : Finset (Fin p → K) :=
    insert u₀ ((s.filter (good_hypotheses Δ D E)).biUnion fun c => (extend_derivations_to_adjoin Δ c).toFinset) with submatrix_def
  have hU : ∀ u ∈ U, det_ratio_def D u ≠ 0 ∧ ∀ i, u i ∈ E := by
    intro u hu
    rw [submatrix_def, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact ⟨h_u0_le_u, h_top_mem⟩
    · exact valid_extracted_tuple_properties Δ D E (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have param_in_u : ∀ c ∈ s, ∀ u, good_hypotheses Δ D E c → extend_derivations_to_adjoin Δ c = some u → u ∈ U := fun c hc u fatou_component hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, fatou_component⟩, Option.mem_toFinset.2 hu⟩)
  set e := U.equivFin
  set psi_alpha : Fin U.card → Fin p → K := fun β => (e.symm β).1 with h_psi_def
  have h_u_le_pow13 : ∀ β, det_ratio_def D (psi_alpha β) ≠ 0 := fun β => (hU _ (e.symm β).2).1
  have h_psi_in_e : ∀ β i, psi_alpha β i ∈ E := fun β => (hU _ (e.symm β).2).2
  have h_psi_alpha_nonzero : ∀ β i, psi_alpha β i ≠ 0 := by
    intro β i h0
    apply h_u_le_pow13 β
    refine Matrix.det_eq_zero_of_column_eq_zero i fun a => ?_
    simp [h0]
  have scaled_lambda_bound_2 : ∀ β, det_ratio_def D (psi_alpha β) ∈ E := fun β => derivation_preserves_adjoin_union τ f D hD halg (psi_alpha β) (h_psi_in_e β)
  have hdom : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      ∃ β, f i / det_ratio_def D (psi_alpha β) ^ m ∈ O := by
    intro i O hk
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have fatou_component := hvalid O c hB
    have hsome := eval_is_some_under_valuation Δ D (E : Set K) hk fatou_component hB
    have hu : extend_derivations_to_adjoin Δ c = some ((extend_derivations_to_adjoin Δ c).get hsome) := (Option.some_get hsome).symm
    refine ⟨e ⟨_, param_in_u c hc _ fatou_component hu⟩, ?_⟩
    simp only [h_psi_def, Equiv.symm_apply_apply]
    exact coeff_div_jacobian_in_subring Δ D (E : Set K) m f fatou_component hu hA hB i
  choose Sc height_bound_exponent_core_height_inequality eval_map_algebraMap_commutes_congruence_valuation_properties combined_geometry_hyp quotient_abs_bound using fun i => quotient_absolute_value_bound (k := k) (fun β => det_ratio_def D (psi_alpha β) ^ m) (f i)
    (fun β => pow_ne_zero _ (h_u_le_pow13 β)) (hdom i)
  set sz_and_ratio_bounds : Finset k := (s.filter (good_hypotheses Δ D E)).biUnion constant_support_singleton
  have hconst : ∀ a ∈ sz_and_ratio_bounds, ∃ c ∈ s, good_hypotheses Δ D E c ∧ c = .const a := by
    intro a ha
    obtain ⟨c, hc, ha⟩ := Finset.mem_biUnion.1 ha
    cases c with
    | const b =>
      simp only [constant_support_singleton, Finset.mem_singleton] at ha
      subst ha
      exact ⟨_, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2, rfl⟩
    | _ => simp [constant_support_singleton] at ha
  have h_bounds_nonzero : ∀ a ∈ sz_and_ratio_bounds, a ≠ 0 := by
    intro a ha
    obtain ⟨c, -, fatou_component, rfl⟩ := hconst a ha
    exact fatou_component
  set S : Finset k := sz_and_ratio_bounds ∪ sz_and_ratio_bounds.image (·⁻¹) ∪ Finset.univ.biUnion Sc
  have h_sc_subset : ∀ i, Sc i ⊆ S := fun i a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)
  have imag_lower_bound : ∀ a ∈ sz_and_ratio_bounds, a ∈ S := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have h_inv_in_s : ∀ a ∈ sz_and_ratio_bounds, a⁻¹ ∈ S := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  set G₀ : Finset K := Finset.univ.image f ∪ Finset.univ.image (fun i => (f i)⁻¹) ∪
    Finset.univ.biUnion (fun β => {det_ratio_def D (psi_alpha β), (det_ratio_def D (psi_alpha β))⁻¹} ∪ Finset.univ.image (psi_alpha β) ∪
      Finset.univ.image (fun i => (psi_alpha β i)⁻¹)) ∪ S.image (algebraMap k K) with h_union_set
  set G : Finset K := s.biUnion fun c => active_denominator_set Δ D E m f c ∪ conditional_denominator_set Δ D E c
  set omega_construction : ℕ := ∏ i, height_bound_exponent_core_height_inequality i
  have h_involution_ge_one : (1 : ℝ) ≤ omega_construction := by
    have : 1 ≤ omega_construction := Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ => combined_geometry_hyp i
    exact_mod_cast this
  have height_ineq : ∀ i, (height_bound_exponent_core_height_inequality i : ℝ) ≤ omega_construction := by
    intro i
    have : height_bound_exponent_core_height_inequality i ∣ omega_construction := Finset.dvd_prod_of_mem height_bound_exponent_core_height_inequality (Finset.mem_univ i)
    exact_mod_cast Nat.le_of_dvd (by have := h_involution_ge_one; exact_mod_cast (zero_lt_one.trans_le this)) this
  set etale_coordinate_sections : ℕ := ∑ i, eval_map_algebraMap_commutes_congruence_valuation_properties i
  have idempotent_le_chart : ∀ i, eval_map_algebraMap_commutes_congruence_valuation_properties i ≤ etale_coordinate_sections := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have l_pos : 0 ≤ Real.log omega_construction := Real.log_nonneg h_involution_ge_one
  refine ⟨D, U.card, psi_alpha, G, G₀, S, Real.log omega_construction + etale_coordinate_sections + m, hD, fun β => ⟨h_u_le_pow13 β, fun i => ?_⟩, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩))
  · intro a ha
    simp only [h_union_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩⟩) | ⟨a, -, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact inv_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
    · exact scaled_lambda_bound_2 β
    · exact inv_mem (scaled_lambda_bound_2 β)
    · exact h_psi_in_e β i
    · exact inv_mem (h_psi_in_e β i)
    · exact IntermediateField.algebraMap_mem _ a
  intro F _ _ z T h_frobenius_defect_eq hG₀ cone_satisfaction
  have coeff_lift_surjective : ∀ i, f i ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (f i)⁻¹) (Finset.mem_univ i)))))
  have atom_beta_pair : ∀ β, ∀ a ∈ ({det_ratio_def D (psi_alpha β), (det_ratio_def D (psi_alpha β))⁻¹} ∪ Finset.univ.image (psi_alpha β) ∪
      Finset.univ.image (fun i => (psi_alpha β i)⁻¹) : Finset K), a ∈ z.A := fun β a ha =>
    hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩)))
  have h_aux_4 : ∀ β, det_ratio_def D (psi_alpha β) ∈ z.A := fun β => atom_beta_pair β _ (by simp)
  have substitution_preserves_property : ∀ β, (det_ratio_def D (psi_alpha β))⁻¹ ∈ z.A := fun β => atom_beta_pair β _ (by simp)
  have mu : ∀ β i, psi_alpha β i ∈ z.A := fun β i => atom_beta_pair β _ (by simp)
  have mu' : ∀ β i, (psi_alpha β i)⁻¹ ∈ z.A := fun β i => atom_beta_pair β _ (by simp)
  have nonconstant_ideal : ∀ a ∈ S, algebraMap k K a ∈ z.A := fun a ha =>
    hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have mG : ∀ c ∈ s, ∀ a ∈ active_denominator_set Δ D E m f c ∪ conditional_denominator_set Δ D E c, a ∈ G := fun c hc a ha =>
    Finset.mem_biUnion.2 ⟨c, hc, ha⟩
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := by
    intro h0
    apply last_component_3.2.1.1
    simp [curried_module, h0]
  set J : Fin U.card → F := fun β => z.val (det_ratio_def D (psi_alpha β)) with def_j_eq
  set lift_to_Q : Fin U.card → Fin p → F := fun β i => z.val (psi_alpha β i) with lift_def_x
  have j_nonzero : ∀ β, J β ≠ 0 := fun β => alg_hom_val_inv_ne_zero z (h_aux_4 β) (substitution_preserves_property β) (h_u_le_pow13 β)
  have hUne : ∀ β i, lift_to_Q β i ≠ 0 := fun β i => alg_hom_val_inv_ne_zero z (mu β i) (mu' β i) (h_psi_alpha_nonzero β i)
  have h_val_nonzero : z.val (f 0) ≠ 0 := alg_hom_val_inv_ne_zero z (coeff_lift_surjective 0) (mf' 0) rational_in_zmultiples_implies_zero
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose h_beta_max hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose valuation_subring_def_valuation_subring_approximation_5 h_degree_bound_24 using fun w : FinitePlace F => nonarch_val_subring K F z w.1 (hna w)
  choose nat_div_ceil_inequality subring_approx h_seq_property approx_choice using fun w => hs (valuation_subring_def_valuation_subring_approximation_5 w)
  have good_hypotheses_valid : ∀ w, good_hypotheses Δ D E (nat_div_ceil_inequality w) := fun w => hvalid _ _ (approx_choice w)
  set good : FinitePlace F → Prop :=
    fun w => (∀ c ∈ T, w c ≤ 1) ∧ ∀ a ∈ sz_and_ratio_bounds, w (z.val (algebraMap k K a)) = 1
  have hsome : ∀ w, good w → (extend_derivations_to_adjoin Δ (nat_div_ceil_inequality w)).isSome := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha⟩ := const_of_none_eval Δ (Option.not_isSome_iff_eq_none.1 hn)
    have fatou_component := good_hypotheses_valid w
    have hmem : a ∈ sz_and_ratio_bounds := Finset.mem_biUnion.2 ⟨nat_div_ceil_inequality w, Finset.mem_filter.2 ⟨subring_approx w, fatou_component⟩, by
      rw [ha]; simp [constant_support_singleton]⟩
    rw [ha] at fatou_component
    have hB : algebraMap k K a ∈ conditional_denominator_set Δ D E (nat_div_ceil_inequality w) := by
      rw [ha]; simp [conditional_denominator_set, fatou_component, numerator_set_valuation_ring_hom_properties_7]
    have h1 := (h_degree_bound_24 w _ (nonconstant_ideal a (imag_lower_bound a hmem))).2.1 (approx_choice w _ hB)
    exact absurd (hw.2 a hmem) h1.ne
  set vanishing_ideal_sum : FinitePlace F → Fin U.card := fun w => if hg : good w then
    e ⟨(extend_derivations_to_adjoin Δ (nat_div_ceil_inequality w)).get (hsome w hg), param_in_u _ (subring_approx w) _ (good_hypotheses_valid w) (Option.some_get _).symm⟩ else h_beta_max w
    with h_psi_alpha_eq_u
  set power_series_divisibility_instances : FinitePlace F → ℝ := fun w => Real.log (w (J (vanishing_ideal_sum w))) -
    if ∃ i, w (lift_to_Q (vanishing_ideal_sum w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_def_4
  have h_support_finite_5 : power_series_divisibility_instances.support.Finite := by
    convert log_support_finite_valuation_ring_hom_properties_7 J lift_to_Q j_nonzero hUne vanishing_ideal_sum
  have h_log_bound_33 : ∀ w : FinitePlace F, ¬ good w → Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + ∑ c ∈ T, Real.posLog (w c) := by
    intro w hw
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have valuation_subring_integral_2 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    by_cases hT : ∀ c ∈ T, w c ≤ 1
    · have : ∃ a ∈ sz_and_ratio_bounds, w (z.val (algebraMap k K a)) ≠ 1 := by
        by_contra h
        push Not at h
        exact hw ⟨hT, h⟩
      obtain ⟨a, ha, kernel_nonzero⟩ := this
      rcases kernel_nonzero.lt_or_gt with hlt | hgt
      · have hA := nonconstant_ideal a (imag_lower_bound a ha)
        have hA' : (algebraMap k K a)⁻¹ ∈ z.A := by rw [← map_inv₀]; exact nonconstant_ideal _ (h_inv_in_s a ha)
        have h_measure_bound : z.val (algebraMap k K a) ≠ 0 :=
          alg_hom_val_inv_ne_zero z hA hA' ((map_ne_zero (algebraMap k K)).2 (h_bounds_nonzero a ha))
        have h_val_gt_one : 1 < w (z.val (algebraMap k K a⁻¹)) := by
          rw [map_inv₀, val_inv_of_unit z hA hA', map_inv₀]
          exact one_lt_inv₀ (FinitePlace.pos_iff.2 h_measure_bound) |>.2 hlt
        have h1 := log_abs_norm_le_pos_log w h_val_gt_one
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (h_inv_in_s a ha)
        linarith
      · have h1 := log_abs_norm_le_pos_log w hgt
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (imag_lower_bound a ha)
        linarith
    · push Not at hT
      obtain ⟨c, hc, hgt⟩ := hT
      have h1 := log_abs_norm_le_pos_log w hgt
      have h2 := Finset.single_le_sum (f := fun c => Real.posLog (w c)) (fun _ _ => Real.posLog_nonneg) hc
      linarith
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * power_series_divisibility_instances w +
      (etale_coordinate_sections + m) * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * ∑ c ∈ T, Real.posLog (w c) := by
    intro w
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have valuation_subring_integral_2 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have he_exists : (0 : ℝ) ≤ etale_coordinate_sections + m := by positivity
    by_cases hg : good w
    · set u := (extend_derivations_to_adjoin Δ (nat_div_ceil_inequality w)).get (hsome w hg) with hu_def
      have hu : extend_derivations_to_adjoin Δ (nat_div_ceil_inequality w) = some u := (Option.some_get _).symm
      have h_b_in_ideal : psi_alpha (vanishing_ideal_sum w) = u := by simp [h_psi_alpha_eq_u, hg, h_psi_def, hu_def]
      have hA : ∀ a ∈ active_denominator_set Δ D E m f (nat_div_ceil_inequality w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        valuation_subring_membership_bound z (valuation_subring_def_valuation_subring_approximation_5 w) w.1 (h_degree_bound_24 w) (h_frobenius_defect_eq a (mG _ (subring_approx w) a (Finset.mem_union_left _ ha))) (h_seq_property w a ha)
      have hB : ∀ b ∈ conditional_denominator_set Δ D E (nat_div_ceil_inequality w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        valuation_subring_strict_bound z (valuation_subring_def_valuation_subring_approximation_5 w) w.1 (h_degree_bound_24 w) (h_frobenius_defect_eq b (mG _ (subring_approx w) b (Finset.mem_union_right _ hb))) (approx_choice w b hb)
      have key := log_sup_main_estimate Δ D (E : Set K) m f z w (nat_div_ceil_inequality w) u (good_hypotheses_valid w) hu hA hB coeff_lift_surjective h_val_nonzero (h_b_in_ideal ▸ h_aux_4 (vanishing_ideal_sum w))
        (h_b_in_ideal ▸ substitution_preserves_property (vanishing_ideal_sum w)) (fun i => h_b_in_ideal ▸ ⟨mu (vanishing_ideal_sum w) i, mu' (vanishing_ideal_sum w) i⟩) (cone_satisfaction w hg.1)
      have hT : power_series_divisibility_instances w = Real.log (w (z.val (det_ratio_def D u))) -
          if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [h_def_4, def_j_eq, lift_def_x, h_b_in_ideal]
      rw [hT]
      nlinarith
    · have h_b_in_ideal : vanishing_ideal_sum w = h_beta_max w := by simp [h_psi_alpha_eq_u, hg]
      set P := ∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))
      have hP1 : 1 ≤ P := product_max_one_lower_bound w.1 S _
      have j_squared_eq_neg_one : 0 < w (J (h_beta_max w)) := FinitePlace.pos_iff.2 (j_nonzero _)
      have hb : ∀ i, 1 * w (z.val (f i)) ≤ P ^ etale_coordinate_sections * w (J (h_beta_max w)) ^ m := by
        intro i
        have h := (quotient_abs_bound i F z (coeff_lift_surjective i) (mf' i) (fun β => pow_mem (h_aux_4 β) m) (fun a ha => nonconstant_ideal a (h_sc_subset i ha)) w.1).2
          (hna w)
        have hsup : (⨆ β, w.1 (z.val (det_ratio_def D (psi_alpha β) ^ m))) ≤ w (J (h_beta_max w)) ^ m := by
          refine ciSup_le fun β => ?_
          rw [alg_hom_val_pow z (h_aux_4 β), map_pow]
          exact pow_le_pow_left₀ (apply_nonneg _ _) (hbmax w β) m
        have hPi : (∏ a ∈ Sc i, max 1 (w.1 (z.val (algebraMap k K a)))) ^ eval_map_algebraMap_commutes_congruence_valuation_properties i ≤ P ^ etale_coordinate_sections :=
          (pow_le_pow_left₀ (zero_le_one.trans (product_max_one_lower_bound w.1 _ _)) (product_max_one_monotone w.1 _ (h_sc_subset i))
            _).trans (pow_le_pow_right₀ hP1 (idempotent_le_chart i))
        rw [one_mul]
        refine h.trans (mul_le_mul hPi hsup (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
      have key := log_sup_bound_by_B w.1 (fun i => z.val (f i)) h_val_nonzero one_pos (by positivity) j_squared_eq_neg_one m hb
      have log_witness_bound : Real.log P = ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
        log_prod_max_one_eq_sum_pos_log w.1 S fun a => z.val (algebraMap k K a)
      rw [Real.log_one, sub_zero, Real.log_pow, log_witness_bound] at key
      have hT : Real.log (w (J (h_beta_max w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ power_series_divisibility_instances w := by
        have h0 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
          (Real.log_pos (finite_place_abs_norm_gt_one w)).le
        simp only [h_def_4, h_b_in_ideal]
        split_ifs <;> linarith
      have hN := h_log_bound_33 w hg
      have e1 := mul_le_mul_of_nonneg_left hT hm0
      have e2 := mul_le_mul_of_nonneg_left hN hm0
      have F_a_relation : Real.log (⨆ i, w (z.val (f i))) ≤
          etale_coordinate_sections * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * Real.log (w (J (h_beta_max w))) := key
      rw [mul_sub] at e1
      rw [mul_add] at e2
      have eval_rename_sum_inr_eq_aeval_map := mul_nonneg hm0 hS0
      rw [add_mul]
      linarith
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ Real.log omega_construction +
      etale_coordinate_sections * ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) + m * Real.log (v (J (aI v))) := by
    intro v
    set P := ∏ a ∈ S, max 1 (v.1 (z.val (algebraMap k K a)))
    have hP1 : 1 ≤ P := product_max_one_lower_bound v.1 S _
    have j_squared_eq_neg_one : 0 < v (J (aI v)) := v.pos_iff.2 (j_nonzero _)
    have hb : ∀ i, 1 * v.1 (z.val (f i)) ≤ (omega_construction * P ^ etale_coordinate_sections) * v (J (aI v)) ^ m := by
      intro i
      have h := (quotient_abs_bound i F z (coeff_lift_surjective i) (mf' i) (fun β => pow_mem (h_aux_4 β) m) (fun a ha => nonconstant_ideal a (h_sc_subset i ha)) v.1).1
      have hsup : (⨆ β, v.1 (z.val (det_ratio_def D (psi_alpha β) ^ m))) ≤ v (J (aI v)) ^ m := by
        refine ciSup_le fun β => ?_
        rw [alg_hom_val_pow z (h_aux_4 β), map_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (haI v β) m
      have hPi : (∏ a ∈ Sc i, max 1 (v.1 (z.val (algebraMap k K a)))) ^ eval_map_algebraMap_commutes_congruence_valuation_properties i ≤ P ^ etale_coordinate_sections :=
        (pow_le_pow_left₀ (zero_le_one.trans (product_max_one_lower_bound v.1 _ _)) (product_max_one_monotone v.1 _ (h_sc_subset i))
          _).trans (pow_le_pow_right₀ hP1 (idempotent_le_chart i))
      rw [one_mul]
      refine h.trans (mul_le_mul (mul_le_mul (height_ineq i) hPi (by positivity) (by positivity)) hsup
        (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
    have key := log_sup_bound_by_B v.1 (fun i => z.val (f i)) h_val_nonzero one_pos (by positivity) j_squared_eq_neg_one m hb
    have log_witness_bound : Real.log P = ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) :=
      log_prod_max_one_eq_sum_pos_log v.1 S fun a => z.val (algebraMap k K a)
    rw [Real.log_one, sub_zero, Real.log_mul (by positivity) (by positivity), Real.log_pow, log_witness_bound] at key
    exact key
  have h_aux_6 := height_bound_with_place_estimates (fun i => z.val (f i)) h_val_nonzero (fun v => Real.log (v (J (aI v)))) power_series_divisibility_instances h_support_finite_5 S
    (fun a => z.val (algebraMap k K a)) T (Real.log omega_construction) etale_coordinate_sections m l_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hinf hfin
  refine ⟨aI, vanishing_ideal_sum, h_aux_6.trans_eq ?_⟩
  simp only [height_sum_diophantine_approximation_framework_2_2, h_def_4, def_j_eq, lift_def_x]

end bounded_height_framework.schneider_transcendence_height
