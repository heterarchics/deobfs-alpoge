import Proofs.scaled_span_lattice
import Proofs.valuation_span_subring

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace integral_linearity

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem integral_finite_sum_linearity {ι : Type} (X : Frame Ω F) (P : Finset ι) (f : ι → valuation_subring_data_reduced_basis_valuation Ω F → ℝ) (n : ℤ) (q : F) :
    weighted_sum_with_shift X (fun y => ∑ β ∈ P, f β y) n q = ∑ β ∈ P, weighted_sum_with_shift X (f β) n q := by
  unfold weighted_sum_with_shift
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem integral_scalar_mult_integral_linearity (X : Frame Ω F) (c : ℝ) (f : valuation_subring_data_reduced_basis_valuation Ω F → ℝ) (n : ℤ) (q : F) :
    weighted_sum_with_shift X (fun y => c * f y) n q = c * weighted_sum_with_shift X f n q := by
  unfold weighted_sum_with_shift
  rw [Finsupp.mul_sum]
  congr 1
  ext y m
  ring

end integral_linearity

theorem integral_section_main_theorem : prop_e_degree_injection_implies_measure_existence := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs hd
  obtain ⟨d₀, hd₀, transcendence_basis_implies_intermediate_field_generation, -⟩ := hd.sum_map_inl_x
  have hpre := hP.model.pre
  have hR := o.valuation_extension_property_via_adjoin.rings L Ω F t hB E.X b S M hpre
  have hC := o.scalar_compat L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have co_intertwining := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.cond_reduced_basis_2 L Ω F t hB E.X b S M hpre
  have house_one_le_one_house_function_and_theta_polynomials := o.valuation_extension_property_via_adjoin.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, h_compact_covering, -⟩, -⟩ := o.valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB E.X b S M hpre
  have h_c0 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have h_submodule_inv : ∀ y β, M.Over y β → y.to_fin_conversion (M.gen E.X β)⁻¹ = -E.X.K y := by
    intro y β hy
    have := (house_one_le_one_house_function_and_theta_polynomials _ hK0).1 y β hy
    rw [h_compact_covering] at this
    simp only [Pi.inv_apply] at this
    linarith
  have h_submodule_bsc : ∀ y β, M.Over y β → y.to_fin_conversion (G β) = -((n : ℤ) * E.X.K y) := by
    intro y β hy
    have := (house_one_le_one_house_function_and_theta_polynomials _ hG.eval_term).1 y β hy
    rw [hG.neg_low_s] at this
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    linarith
  have h_neg_closed : ∀ β, ∀ a ∈ M.computable_with_exp_bound β, -a ∈ M.computable_with_exp_bound β := fun β a ha =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => V.neg_mem _ (hV a ha)
  have h_neg_one_in_module : ∀ β, (-1 : F) ∈ M.computable_with_exp_bound β := fun β =>
    ((hR.2 β).2.2.1 _).2 fun V _ _ => V.neg_mem _ V.one_mem
  have in_valuation_ring : ∀ β, ∀ a ∈ M.computable_with_exp_bound β, a ∈ valuation_subring_from_beta M β := fun β a ha => ((hR.2 β).2.2.2 a ha).1
  have hlen : ∀ β ∈ P, 0 ≤ M.edge_length β := fun β hβ => ((co_intertwining β).2.2.2 (hP.sub hβ)).1.le
  have extended_node_to_base : ∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P → β ∈ S.count_in_N := by
    rintro β (h | h)
    · exact hP.sub h
    · have h' := hP.sub h
      simp only [galois_frame_structure.count_in_N, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.involution_is_identity] at h' ⊢
      exact fun e => h' e.symm
  have hxx : ∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P → par_or_unit M P β = M.par β ∧ par_or_unit M P (S.H_dominates_image β) = M.par (S.H_dominates_image β) := by
    intro β h
    have h' : S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P := by rw [S.involution_is_identity]; exact h.symm
    exact ⟨by simp [par_or_unit, h], by simp only [par_or_unit, h', ite_true]⟩
  have hxx' : ∀ β, ¬(β ∈ P ∨ S.H_dominates_image β ∈ P) → par_or_unit M P β = 1 := fun β h => by simp [par_or_unit, h]
  have edge_length_bound : ∀ β (w₀ : Ω), M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F w₀ → M.edge_length β = neg_log (b.1 w₀) := by
    intro β w₀ hw
    have h1 := (co_intertwining (S.H_dominates_image β)).2.2.1
    have h2 : M.v (S.H_dominates_image β).1 (M.par β) * M.v (S.H_dominates_image β).1 (M.par (S.H_dominates_image β)) = b.1 w₀ := by
      rw [← map_mul, hw, hpre.ext]
    rw [h1, mul_one] at h2
    simp only [reduction_problem_data.edge_length, h2]
  have embed_extended_into_augmented : ∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P →
      (valuation_subring_from_beta M β).valuation (M.par (S.H_dominates_image β)) ≤ (valuation_subring_from_beta M β).valuation (M.par β) := by
    intro β h
    obtain ⟨w₀, hw0, hwb, hw⟩ := (hpre.par β).2.2 (extended_node_to_base β h)
    have h1 := (co_intertwining β).2.2.1
    have hp0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    rw [valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hp0, ((hR.2 β).1 _)]
    have h2 : M.v β.1 (M.par (S.H_dominates_image β)) = b.1 w₀ := by
      have := congrArg (M.v β.1) hw
      rw [map_mul, h1, one_mul, hpre.ext] at this
      exact this
    have h3 : M.v β.1 (M.par (S.H_dominates_image β) / M.par β) = b.1 w₀ := by rw [map_div₀, h1, h2, div_one]
    refine ⟨h3.le.trans hwb.le, Or.inl ?_⟩
    exact (hpre.extend_valuation_zero β.1 _ (h3.le.trans hwb.le)).2 (h3 ▸ hwb)
  have h_par_nonzero_2 : ∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P → M.par β ≠ 0 := by
    intro β h
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 (extended_node_to_base β h)
    exact fun e => hw0 (by simpa [e] using hw.symm)
  have h_shift_le_3 : ∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P → solution_point_data M P β (valuation_subring_from_beta M β) := by
    intro β h
    refine ⟨in_valuation_ring β, ?_⟩
    rw [(hxx β h).1, (hxx β h).2, ← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ (h_par_nonzero_2 β h)]
    exact embed_extended_into_augmented β h
  have valuation_group_eq : ∀ β (V : ValuationSubring F), (∀ a ∈ M.computable_with_exp_bound β, a ∈ V) → value_group_s d V = V.valuation (G β) :=
    fun β V hV => (transcendence_basis_implies_intermediate_field_generation V).trans (hd₀.size β V hV)
  have degree_le_2 : ∀ β β', β' ∈ ({β} : Finset S.dependent_pair_type) ∨ S.H_dominates_image β' ∈ ({β} : Finset S.dependent_pair_type) → k β' = k β := by
    intro β β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · rw [h]
    · rw [← h, hk.H_dominates_image]
  have product_bound_pow : ∀ β ∈ P, ∀ β', β' ∈ ({β} : Finset S.dependent_pair_type) ∨ S.H_dominates_image β' ∈ ({β} : Finset S.dependent_pair_type) → β' ∈ P ∨ S.H_dominates_image β' ∈ P := by
    intro β hβ β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · exact Or.inl (h ▸ hβ)
    · exact Or.inr (h ▸ hβ)
  have hsub : ∀ β ∈ P, ({β} : Finset S.dependent_pair_type) ⊆ S.count_in_N := fun β hβ => by
    simpa using hP.sub hβ
  have morphism_evaluation_at_points := fun β (hβ : β ∈ P) => o.zeros L Ω F t hB E.X b S M hpre {β} (hsub β hβ)
  set μ₁ : S.dependent_pair_type → valuation_subring_data_reduced_basis_valuation Ω F → ℝ := fun β y => ∑ β' ∈ ({β} : Finset S.dependent_pair_type) with M.Over y β', M.edge_length β' / 2
  have hμ : (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.edge_length β / 2) = fun y => ∑ β ∈ P, (k β : ℝ) * μ₁ β y := by
    ext y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [μ₁, Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> ring
  have derivation_comb_zero : ∀ (m : ℤ) (q : F) (a : S.dependent_pair_type → ℝ), (∀ β ∈ P, weighted_sum_with_shift E.X (μ₁ β) m q ≤ a β) →
      weighted_sum_with_shift E.X (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.edge_length β / 2) m q ≤ ∑ β ∈ P, (k β : ℝ) * a β := by
    intro m q a h
    rw [hμ, integral_linearity.integral_finite_sum_linearity]
    refine Finset.sum_le_sum fun β hβ => ?_
    rw [integral_linearity.integral_scalar_mult_integral_linearity]
    exact mul_le_mul_of_nonneg_left (h β hβ) (Nat.cast_nonneg _)
  have hmem : ∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P → valuation_subring_from_beta M β ∈ (P ∪ P.image S.H_dominates_image).image (valuation_subring_from_beta M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.H_dominates_image β, h, S.involution_is_identity β⟩)
  have exists_compatible_beta : ∀ β ∈ P, (k β : ℝ) * M.edge_length β = N * neg_log (b.1 ω) := by
    intro β hβ
    have h := congrArg neg_log (hk.pow β hβ).2
    simp only [neg_log, NNReal.coe_pow, Real.log_pow, reduction_problem_data.edge_length] at h ⊢
    ring_nf at h ⊢
    linarith
  have hsq : ∀ β ∈ P, (k β : ℝ) * ((k β : ℝ) * M.edge_length β) = (N : ℝ) ^ 2 * (neg_log (b.1 ω) ^ 2 / M.edge_length β) := by
    intro β hβ
    by_cases hl : M.edge_length β = 0
    · have h0 : (N : ℝ) * neg_log (b.1 ω) = 0 := by rw [← exists_compatible_beta β hβ, hl, mul_zero]
      simp [hl]
    · calc (k β : ℝ) * ((k β : ℝ) * M.edge_length β) = ((k β : ℝ) * M.edge_length β) ^ 2 / M.edge_length β := by field_simp
        _ = _ := by rw [exists_compatible_beta β hβ]; ring
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.edge_length β / 2, (P ∪ P.image S.H_dominates_image).image (valuation_subring_from_beta M),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V h_busemann_retraction
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.computable_with_exp_bound β₀, a ∈ V := fun a ha =>
      (h_busemann_retraction a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have h_comap_bound : ∀ a ∈ M.computable_with_exp_bound (S.H_dominates_image β₀), a ∈ V := fun a ha => hO a (M.module_map_invariance β₀ ▸ ha)
    obtain ⟨β', beta_exists_2, h_extra_46, prime_spec_base_iff⟩ : ∃ β', (∀ a ∈ M.computable_with_exp_bound β', a ∈ V) ∧ solution_point_data M P β' V ∧ M.Over y β' := by
      rcases V.mem_or_inv_mem (par_or_unit M P (S.H_dominates_image β₀) / par_or_unit M P β₀) with h | h
      · exact ⟨β₀, hO, ⟨hO, h⟩, Or.inl rfl⟩
      · refine ⟨S.H_dominates_image β₀, h_comap_bound, ⟨h_comap_bound, ?_⟩, Or.inr (S.involution_is_identity β₀).symm⟩
        rw [inv_div] at h
        rwa [S.involution_is_identity]
    have hsuv := valuation_group_eq β' V beta_exists_2
    have h_le_sup := hd.top β' V h_extra_46
    have h_const_apply : level_weight t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β') ^ 3 := (hC β' V beta_exists_2).symm
    have hg0 : V.valuation (M.gen E.X β') ≠ 0 := (V.valuation.ne_zero_iff).2 (h_c0 β')
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ neg_log (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.edge_length β / 2 ∧
        V.valuation (algebraMap Ω F c₀) ≤ V.valuation (par_or_unit M P β') ^ k β' by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hsuv, h_le_sup, h_const_apply, map_div₀, map_mul, map_pow, div_pow, mul_comm (E.l.sup V.valuation), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hg0)]
      have : V.valuation (algebraMap Ω F c₀) * V.valuation (G β') ≤
          V.valuation (G β') * V.valuation (par_or_unit M P β') ^ k β' := by
        rw [mul_comm]; gcongr
      exact mul_le_mul_left (pow_le_pow_left' this 3) _
    by_cases h : β' ∈ P ∨ S.H_dominates_image β' ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β').2.2 (extended_node_to_base β' h)
      have := hB.closed
      obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc1 : c₁ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₁.symm)
      refine ⟨c₁ ^ k β', pow_ne_zero _ hc1, ?_, ?_⟩
      · have hlg : neg_log (b.1 w₀) = 2 * neg_log (b.1 c₁) := by
          rw [← hc₁, map_pow]
          simp only [neg_log, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        have h_log_cubed_mul : neg_log (b.1 (c₁ ^ k β')) = k β' * neg_log (b.1 c₁) := by
          simp only [map_pow, neg_log, NNReal.coe_pow, Real.log_pow]
          ring
        obtain ⟨β₁, h1, h_over_y, hw1, from_membership⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.H_dominates_image β₁) = algebraMap Ω F w₀ ∧ k β₁ = k β' := by
          rcases h with h | h
          · exact ⟨β', h, prime_spec_base_iff, hw, rfl⟩
          · refine ⟨S.H_dominates_image β', h, ?_, by rw [S.involution_is_identity, mul_comm]; exact hw, hk.H_dominates_image β'⟩
            rcases prime_spec_base_iff with e | e
            · exact Or.inr (by rw [S.involution_is_identity]; exact e)
            · exact Or.inl e
        have hl := edge_length_bound β₁ w₀ hw1
        calc neg_log (b.1 (c₁ ^ k β')) = (k β₁ : ℝ) * M.edge_length β₁ / 2 := by rw [h_log_cubed_mul, hl, hlg, from_membership]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun β => (k β : ℝ) * M.edge_length  β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1;        positivity)
            (Finset.mem_filter.2 ⟨h1, h_over_y⟩)
      · have hp0 := h_par_nonzero_2 β' h
        have hle : V.valuation (M.par (S.H_dominates_image β')) ≤ V.valuation (M.par β') := by
          have h2 := h_extra_46.2
          rw [(hxx β' h).1, (hxx β' h).2] at h2
          exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hp0).2 h2
        have bounded_integral_power_and_root : V.valuation (algebraMap Ω F c₁) ≤ V.valuation (M.par β') := by
          rw [valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hp0]
          apply valuation_span_subring.sqrt_mem_valuation_subring
          have : (algebraMap Ω F c₁ / M.par β') ^ 2 = M.par (S.H_dominates_image β') / M.par β' := by
            rw [div_pow, ← map_pow, hc₁, ← hw, pow_two, mul_div_mul_left _ _ hp0]
          rw [this, ← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hp0]
          exact hle
        rw [map_pow, map_pow, (hxx β' h).1]
        exact pow_le_pow_left' bounded_integral_power_and_root _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, neg_log, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · rw [hxx' β' h, map_one, map_one, one_pow]
  · intro q hq zero_character_bounded_denominator hqV
    refine (derivation_comb_zero ((n : ℤ) + 1) q (fun β => (k β : ℝ) * M.edge_length β) fun β hβ => ?_).trans
      (le_of_eq ((Finset.sum_congr rfl hsq).trans (Finset.mul_sum _ _ _).symm))
    have := morphism_evaluation_at_points β hβ ((n : ℤ) + 1) (k β) q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) zero_character_bounded_denominator
      fun β' h => by
        have h' := product_bound_pow β hβ β' h
        have h_gen_bound := (hg1 β' (extended_node_to_base β' h')).1
        refine ⟨mul_ne_zero (hG.eval_term.ne β') (inv_ne_zero (h_c0 β')), ?_, fun y hy => ?_, ?_⟩
        · rw [h_gen_bound, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (h_c0 β'))]
          exact h_neg_closed β' _ (hG.eval_term.H_dominates_image β')
        · rw [o.k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y _ _ (hG.eval_term.ne β') (inv_ne_zero (h_c0 β')), h_submodule_bsc y β' hy, h_submodule_inv y β' hy]
          ring
        · rw [hqV _ (hmem β' h'), hd.top β' _ (h_shift_le_3 β' h'), (hxx β' h').1, degree_le_2 β β' h]
          congr 1
          rw [div_eq_mul_inv]
          ring
    simpa [μ₁] using this
  · intro q hq zero_character_bounded_denominator hqV
    refine (derivation_comb_zero (n : ℤ) q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    have := morphism_evaluation_at_points β hβ (n : ℤ) 0 q G hq zero_character_bounded_denominator fun β' h =>
      have h' := product_bound_pow β hβ β' h
      ⟨hG.eval_term.ne β', hG.eval_term.H_dominates_image β', fun y hy => h_submodule_bsc y β' hy, by
        rw [hqV _ (hmem β' h'), valuation_group_eq β' _ (in_valuation_ring β'), pow_zero, mul_one]⟩
    simpa [μ₁] using this
  · intro q hq zero_character_bounded_denominator hqV
    refine (derivation_comb_zero 3 q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with ht_def
    have valuation_subring_integral_2 : T ≠ 0 := by
      rw [ht_def]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := morphism_evaluation_at_points β hβ 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq zero_character_bounded_denominator fun β' h => by
      have h' := product_bound_pow β hβ β' h
      have h_gen_bound := (hg1 β' (extended_node_to_base β' h')).1
      have log_lower_bound : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 valuation_subring_integral_2
      refine ⟨mul_ne_zero log_lower_bound (pow_ne_zero _ (inv_ne_zero (h_c0 β'))), ?_, fun y hy => ?_, ?_⟩
      · rw [h_gen_bound, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero log_lower_bound (pow_ne_zero _ (inv_ne_zero (h_c0 β'))))]
        exact h_neg_one_in_module β'
      · have hm := o.k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y
        have hi := inv_ne_zero (h_c0 β')
        rw [pow_succ, pow_two, hm _ _ log_lower_bound (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, o.k.def_X.trivial_on_base Ω F y T valuation_subring_integral_2, h_submodule_inv y β' hy]
        ring
      · set V := valuation_subring_from_beta M β'
        have h_moller_condition : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [ht_def]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β').2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β'.1 t) ▸ (((hR.2 β').1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β' h'), pow_zero, mul_one, map_mul, map_pow, map_inv₀, h_moller_condition, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (h_c0 β')))]
        exact hC β' V (in_valuation_ring β')
    simpa [μ₁] using this

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
