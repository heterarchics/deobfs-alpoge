import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace valuation_span_subring

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem perm_entry_in_triple (V : ValuationSubring F) (s : Set (multiplicative_submultiplicative F ρ)) (m : V.ValueGroup)
    (hs : ∀ g ∈ s, V.valuation g.2 ≤ m) : ∀ g ∈ Submodule.span V s, V.valuation g.2 ≤ m := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Prod.snd_add]
    exact (V.valuation.map_add x.2 y.2).trans (max_le hx hy)
  | smul a x _ hx =>
    have : (a • x).2 = (a : F) * x.2 := rfl
    rw [this, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem valuation_max_formula_valuation_span_subring {X : Frame Ω F} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {P : Finset S.dependent_pair_type} {τ : Ω}
    {lam : S.dependent_pair_type → Fin ρ → F} {G : S.dependent_pair_type → F} {d : Finset (ExtData Ω F ρ)} (hd : valuation_span_compatibility X M P τ lam G d)
    (β : S.dependent_pair_type) (V : ValuationSubring F) (hV : ∀ a ∈ M.computable_with_exp_bound β, a ∈ V) :
    sign_of_bool d V = max (V.valuation (G β * (par_or_unit M P β / M.gen X β)))
      (V.valuation (G β * (par_or_unit M P (S.H_dominates_image β) / M.gen X (S.H_dominates_image β)))) := by
  have h_deformation := hd.span β V hV
  have hgen : ∀ g ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam β, scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam (S.H_dominates_image β)}), V.valuation g.2 ≤
        max (V.valuation (G β * (par_or_unit M P β / M.gen X β)))
          (V.valuation (G β * (par_or_unit M P (S.H_dominates_image β) / M.gen X (S.H_dominates_image β)))) := by
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with ⟨j, rfl⟩ | hg
    · simp
    · rcases hg with rfl | hg
      · exact le_of_eq_of_le (by simp [scaled_lift_vector_extended_scheme_cofinal_bounds]) (le_max_left _ _)
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        exact le_of_eq_of_le (by simp [scaled_lift_vector_extended_scheme_cofinal_bounds]) (le_max_right _ _)
  have hsg : ∀ g ∈ energy_vector (g_image_finset d) V, V.valuation g.2 ≤ sign_of_bool d V := by
    refine perm_entry_in_triple V _ _ fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (show g ∈ d.image ExtData.g from hg)
    exact Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.g.2) hi
  rw [h_deformation] at hsg
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have : i.g ∈ energy_vector (g_image_finset d) V := Submodule.subset_span (by simp [g_image_finset]; exact ⟨i, hi, rfl⟩)
    rw [h_deformation] at this
    exact perm_entry_in_triple V _ _ hgen _ this
  · apply max_le
    · have := hsg (G β • scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam β) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [scaled_lift_vector_extended_scheme_cofinal_bounds] using this
    · have := hsg (G β • scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam (S.H_dominates_image β)) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [scaled_lift_vector_extended_scheme_cofinal_bounds] using this

theorem sqrt_mem_valuation_subring (V : ValuationSubring F) {a : F} (h : a ^ 2 ∈ V) : a ∈ V := by
  rcases V.mem_or_inv_mem a with ha | ha
  · exact ha
  · by_cases h0 : a = 0
    · simp [h0]
    · have : a = a ^ 2 * a⁻¹ := by field_simp
      rw [this]
      exact mul_mem h ha

end valuation_span_subring

theorem prop_implication_h_extended_scheme_cofinal_bounds_3 : prop_implication_g_extended_scheme_cofinal_bounds := by
  intro k valuation_extension_property_via_adjoin hcan hz L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd
  have hpre := hP.model.pre
  have hR := valuation_extension_property_via_adjoin.rings L Ω F t hB E.X b S M hpre
  have morphism_evaluation_at_points := hz L Ω F t hB E.X b S M hpre P hP.sub
  have hC := hcan L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have co_intertwining := k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := k.model.cond_reduced_basis_2 L Ω F t hB E.X b S M hpre
  have house_one_le_one_house_function_and_theta_polynomials := valuation_extension_property_via_adjoin.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, h_compact_covering, -⟩, -⟩ := valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB E.X b S M hpre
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
  have h_beta_in_p : ∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P →
      sign_of_bool d (valuation_subring_from_beta M β) = (valuation_subring_from_beta M β).valuation (G β * (M.par β / M.gen E.X β)) := by
    intro β h
    rw [valuation_span_subring.valuation_max_formula_valuation_span_subring hd β _ (in_valuation_ring β), (hxx β h).1, (hxx β h).2, (hg1 β (extended_node_to_base β h)).1]
    refine max_eq_left ?_
    simp only [map_mul, map_div₀, Valuation.map_neg]
    exact mul_le_mul_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left (embed_extended_into_augmented β h) _) _
  have hmem : ∀ β, β ∈ P ∨ S.H_dominates_image β ∈ P → valuation_subring_from_beta M β ∈ (P ∪ P.image S.H_dominates_image).image (valuation_subring_from_beta M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.H_dominates_image β, h, S.involution_is_identity β⟩)
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, M.edge_length β / 2, (P ∪ P.image S.H_dominates_image).image (valuation_subring_from_beta M), ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V h_busemann_retraction
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.computable_with_exp_bound β₀, a ∈ V := fun a ha =>
      (h_busemann_retraction a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have transcendence_basis_implies_intermediate_field_generation := hd.size β₀ V hO
    have h_const_apply : level_weight t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3 := (hC β₀ V hO).symm
    have hsg := valuation_span_subring.valuation_max_formula_valuation_span_subring hd β₀ V hO
    have hg0 : V.valuation (M.gen E.X β₀) ≠ 0 := (V.valuation.ne_zero_iff).2 (h_c0 β₀)
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ neg_log (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, M.edge_length β / 2 ∧
        V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀) ≤ sign_of_bool d V * V.valuation (M.gen E.X β₀) by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [transcendence_basis_implies_intermediate_field_generation, h_const_apply]
      calc (V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀)) ^ 3 * E.l.sup V.valuation
          ≤ (sign_of_bool d V * V.valuation (M.gen E.X β₀)) ^ 3 * E.l.sup V.valuation :=
            mul_le_mul_left (pow_le_pow_left' hle 3) _
        _ = sign_of_bool d V ^ 3 * (E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3) := by
            rw [mul_pow, mul_assoc, mul_comm (V.valuation (M.gen E.X β₀) ^ 3)]
    have log_height_bound : ∀ a : F, V.valuation (G β₀ * (a / M.gen E.X β₀)) * V.valuation (M.gen E.X β₀) =
        V.valuation a * V.valuation (G β₀) := by
      intro a
      rw [map_mul, map_div₀, div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
      exact mul_comm _ _
    by_cases h : β₀ ∈ P ∨ S.H_dominates_image β₀ ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β₀).2.2 (extended_node_to_base β₀ h)
      have := hB.closed
      obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc0 : c₀ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₀.symm)
      refine ⟨c₀, hc0, ?_, ?_⟩
      · obtain ⟨β₁, h1, prime_spec_base_iff, hw1⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.H_dominates_image β₁) = algebraMap Ω F w₀ := by
          rcases h with h | h
          · exact ⟨β₀, h, Or.inl rfl, hw⟩
          · exact ⟨S.H_dominates_image β₀, h, Or.inr (S.involution_is_identity β₀).symm, by rw [S.involution_is_identity, mul_comm]; exact hw⟩
        have hl := edge_length_bound β₁ w₀ hw1
        have hlg : neg_log (b.1 w₀) = 2 * neg_log (b.1 c₀) := by
          rw [← hc₀, map_pow]
          simp only [neg_log, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        calc neg_log (b.1 c₀) = M.edge_length β₁ / 2 := by rw [hl, hlg]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun       β => M.edge_length β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity)
            (Finset.mem_filter.2 ⟨h1, prime_spec_base_iff⟩)
      · have hp0 : M.par β₀ ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have h_pos_log_nonneg_2 : M.par (S.H_dominates_image β₀) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have h_gen_bound := (hg1 β₀ (extended_node_to_base β₀ h)).1
        rw [hsg, (hxx β₀ h).1, (hxx β₀ h).2, h_gen_bound]
        have hneg : V.valuation (G β₀ * (M.par (S.H_dominates_image β₀) / -M.gen E.X β₀)) =
            V.valuation (G β₀ * (M.par (S.H_dominates_image β₀) / M.gen E.X β₀)) := by
          rw [div_neg, mul_neg, Valuation.map_neg]
        rw [hneg]
        have bounded_integral_power_and_root : ∀ p p' : F, p ≠ 0 → p * p' = algebraMap Ω F w₀ → V.valuation p' ≤ V.valuation p →
            V.valuation (algebraMap Ω F c₀) ≤ V.valuation p := by
          intro p p' hp hpp hle
          rw [valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hp]
          apply valuation_span_subring.sqrt_mem_valuation_subring
          have : (algebraMap Ω F c₀ / p) ^ 2 = p' / p := by
            rw [div_pow, ← map_pow, hc₀, ← hpp, pow_two, mul_div_mul_left _ _ hp]
          rw [this, ← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ hp]
          exact hle
        rcases le_total (V.valuation (M.par (S.H_dominates_image β₀))) (V.valuation (M.par β₀)) with hle | hle
        · calc _ ≤ V.valuation (M.par β₀) * V.valuation (G β₀) := mul_le_mul_left (bounded_integral_power_and_root _ _ hp0 hw hle) _
            _ = _ := (log_height_bound _).symm
            _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
        · calc _ ≤ V.valuation (M.par (S.H_dominates_image β₀)) * V.valuation (G β₀) :=
                mul_le_mul_left (bounded_integral_power_and_root _ _ h_pos_log_nonneg_2 (by rw [mul_comm]; exact hw) hle) _
            _ = _ := (log_height_bound _).symm
            _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, neg_log, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · have := log_height_bound (par_or_unit M P β₀)
        rw [hxx' β₀ h, map_one, one_mul] at this
        rw [map_one, map_one, one_mul, ← this, hsg, hxx' β₀ h]
        exact mul_le_mul_left (le_max_left (V.valuation (G β₀ * (1 / M.gen E.X β₀))) _) _
  · intro q hq zero_character_bounded_denominator hqV
    have := morphism_evaluation_at_points ((n : ℤ) + 1) 1 q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) zero_character_bounded_denominator fun β h => by
      have h_gen_bound := (hg1 β (extended_node_to_base β h)).1
      refine ⟨mul_ne_zero (hG.eval_term.ne β) (inv_ne_zero (h_c0 β)), ?_, fun y hy => ?_, ?_⟩
      · rw [h_gen_bound, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (h_c0 β))]
        exact h_neg_closed β _ (hG.eval_term.H_dominates_image β)
      · rw [k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y _ _ (hG.eval_term.ne β) (inv_ne_zero (h_c0 β)), h_submodule_bsc y β hy, h_submodule_inv y β hy]
        ring
      · rw [hqV _ (hmem β h), h_beta_in_p β h, pow_one, mul_assoc, div_eq_mul_inv, mul_comm (M.par β)]
    simpa using this
  · intro q hq zero_character_bounded_denominator hqV
    have := morphism_evaluation_at_points (n : ℤ) 0 q G hq zero_character_bounded_denominator fun β h => ⟨hG.eval_term.ne β, hG.eval_term.H_dominates_image β, fun y hy => h_submodule_bsc y β hy, by
      rw [hqV _ (hmem β h), hd.size β _ (in_valuation_ring β), pow_zero, mul_one]⟩
    simpa using this
  · intro q hq zero_character_bounded_denominator hqV
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with ht_def
    have valuation_subring_integral_2 : T ≠ 0 := by
      rw [ht_def]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := morphism_evaluation_at_points 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq zero_character_bounded_denominator fun β h => by
      have h_gen_bound := (hg1 β (extended_node_to_base β h)).1
      have log_lower_bound : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 valuation_subring_integral_2
      refine ⟨mul_ne_zero log_lower_bound (pow_ne_zero _ (inv_ne_zero (h_c0 β))), ?_, fun y hy => ?_, ?_⟩
      · rw [h_gen_bound, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero log_lower_bound (pow_ne_zero _ (inv_ne_zero (h_c0 β))))]
        exact h_neg_one_in_module β
      · have hm := k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y
        have hi := inv_ne_zero (h_c0 β)
        rw [pow_succ, pow_two, hm _ _ log_lower_bound (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, k.def_X.trivial_on_base Ω F y T valuation_subring_integral_2, h_submodule_inv y β hy]
        ring
      · set V := valuation_subring_from_beta M β
        have h_moller_condition : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [ht_def]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β).2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β.1 t) ▸ (((hR.2 β).1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β h), pow_zero, mul_one, map_mul, map_pow, map_inv₀, h_moller_condition, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (h_c0 β)))]
        exact hC β V (in_valuation_ring β)
    simpa using this

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
