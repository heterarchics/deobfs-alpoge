import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace conjugation_fixed_field_valuation

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem sup_column_spans_le {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} (φ : W →ₗ[F] F)
    (c : V.ValueGroup) {T : Set W} (hT : ∀ g ∈ T, V.valuation (φ g) ≤ c) {g : W}
    (hg : g ∈ Submodule.span V T) : V.valuation (φ g) ≤ c := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    have : a • x = (a : F) • x := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem module_map_invariance {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) : M.computable_with_exp_bound (S.H_dominates_image β) = M.computable_with_exp_bound β := by
  ext a
  simp only [reduction_problem_data.computable_with_exp_bound, reduction_problem_data.Over, S.involution_is_identity]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem mem_onepoint_image_iff {S : galois_frame_structure L} {β : S.dependent_pair_type} : β ∈ S.count_in_N ↔ S.H_dominates_image β ≠ β := by
  simp [galois_frame_structure.count_in_N]

theorem action_membership_equiv {S : galois_frame_structure L} {β : S.dependent_pair_type} : S.H_dominates_image β ∈ S.count_in_N ↔ β ∈ S.count_in_N := by
  rw [mem_onepoint_image_iff, mem_onepoint_image_iff, S.involution_is_identity, ne_comm]

theorem val_algebraMap_eq_id {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 := by
  have h0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  refine le_antisymm ((V.valuation_le_one_iff _).2 (hV c)) ?_
  rw [← map_one V.valuation, valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h0, one_div, ← map_inv₀]
  exact hV _

theorem list_common_prefix_split [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) {t : Ω} (hB : transcendental_extension_setup L t) {X : Frame Ω F} {b : ring_hom_data L t}
    {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (pre : good_model b.1 M) (V : ValuationSubring F) (hV : ∀ a, algebraMap Ω F a ∈ V) :
    ∃ β, (∀ a ∈ M.computable_with_exp_bound β, a ∈ V) ∧ (V = ⊤ ∨ ∃ y : valuation_subring_data_reduced_basis_valuation Ω F, y.R = V ∧ M.sp y = β) := by
  rcases valuation_subring_trivial_or_special (Ω := Ω) hV with rfl | ⟨y, rfl⟩
  · obtain ⟨y⟩ := @Infinite.nonempty _ (k.def_X.infinitely_many_valuations_2 Ω F)
    exact ⟨M.sp y, fun a _ => ValuationSubring.mem_top a, .inl rfl⟩
  · exact ⟨M.sp y, fun a ha => (((valuation_extension_property_via_adjoin.rings L Ω F t hB X b S M pre).1 y).2.2.2 _ (.inl rfl) a ha).2,
      .inr ⟨y, rfl, rfl⟩⟩

theorem valuation_gen_power_identity [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) {t : Ω} (hB : transcendental_extension_setup L t) {X : Frame Ω F} {b : ring_hom_data L t}
    {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (pre : good_model b.1 M) {n : ℕ} {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G)
    (neg_low_s : gauss_valuation_on_polynomials M G = n • X.K) {V : ValuationSubring F} {β : S.dependent_pair_type}
    (hc : V = ⊤ ∨ ∃ y : valuation_subring_data_reduced_basis_valuation Ω F, y.R = V ∧ M.sp y = β) :
    V.valuation (G β) = V.valuation ((M.gen X β)⁻¹ ^ n) := by
  obtain ⟨hK, h_compact_covering, -⟩ := (valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB X b S M pre).1
  have hg0 : M.gen X β ≠ 0 := by simpa using hK.ne β
  have kernel_nonzero : (M.gen X β)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero hg0)
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact le_antisymm ((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ kernel_nonzero).2 (ValuationSubring.mem_top _)) ((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds _ (hG.ne _)).2 (ValuationSubring.mem_top _))
  · have house_pow_le_pow_house := ((valuation_extension_property_via_adjoin.mul L Ω F t hB X b S M pre).2 _ hK).1 (n : ℤ)
    have h1 := (valuation_extension_property_via_adjoin.one L Ω F t hB X b S M pre G hG).1 y (M.sp y) (.inl rfl)
    have h2 := (valuation_extension_property_via_adjoin.one L Ω F t hB X b S M pre _ house_pow_le_pow_house.1).1 y (M.sp y) (.inl rfl)
    rw [neg_low_s] at h1
    rw [house_pow_le_pow_house.2.1, h_compact_covering] at h2
    have e : y.to_fin_conversion (G (M.sp y)) = y.to_fin_conversion ((M.gen X (M.sp y))⁻¹ ^ n) := by
      simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at h1 h2
      linarith
    exact le_antisymm ((valuation_le_iff_relation k.def_X y kernel_nonzero).2 (.inr e.ge)) ((valuation_le_iff_relation k.def_X y (hG.ne _)).2 (.inr e.le))

theorem valuation_membership_preserved {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {P : Finset S.dependent_pair_type}
    (hP : good_model_structure_scheme_height_bounds X b M P) {V : ValuationSubring F} {β : S.dependent_pair_type} (hO : ∀ a ∈ M.computable_with_exp_bound β, a ∈ V) (β' : S.dependent_pair_type)
    (hβ' : β' = β ∨ β' = S.H_dominates_image β) : par_or_unit M P β' ∈ V := by
  unfold par_or_unit
  split_ifs
  · apply hO
    rcases hβ' with rfl | rfl
    · exact (hP.model.par _).1
    · rw [← module_map_invariance]; exact (hP.model.par _).1
  · exact V.one_mem

theorem valuation_of_constructed_element_is_one {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {P : Finset S.dependent_pair_type}
    (hP : good_model_structure_scheme_height_bounds X b M P) {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {β : S.dependent_pair_type}
    (hO : ∀ a ∈ M.computable_with_exp_bound β, a ∈ V) : V.valuation (par_or_unit M P β) = 1 := by
  unfold par_or_unit
  split_ifs with h
  · have hn : β ∈ S.count_in_N := by
      rcases h with h | h
      · exact hP.sub h
      · exact action_membership_equiv.1 (hP.sub h)
    obtain ⟨c, hc, -, e⟩ := (hP.model.par β).2.2 hn
    have h1 : V.valuation (M.par β) ≤ 1 := (V.valuation_le_one_iff _).2 (hO _ (hP.model.par β).1)
    have h2 : V.valuation (M.par (S.H_dominates_image β)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hO _ (by rw [← module_map_invariance]; exact (hP.model.par _).1))
    refine le_antisymm h1 ?_
    calc (1 : V.ValueGroup) = V.valuation (M.par β * M.par (S.H_dominates_image β)) := by rw [e, val_algebraMap_eq_id hV hc]
      _ ≤ V.valuation (M.par β) := by rw [map_mul]; exact mul_le_of_le_one_right' h2
  · exact map_one _

theorem gen_conjugate_valuation_equal [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) {t : Ω} (hB : transcendental_extension_setup L t) {X : Frame Ω F} {b : ring_hom_data L t} {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (pre : good_model b.1 M) (V : ValuationSubring F) (β : S.dependent_pair_type) :
    V.valuation (M.gen X (S.H_dominates_image β)) = V.valuation (M.gen X β) := by
  by_cases hn : β ∈ S.count_in_N
  · rw [(k.model.cond_reduced_basis_2 L Ω F t hB X b S M pre β hn).1, Valuation.map_neg]
  · rw [mem_onepoint_image_iff, not_not] at hn
    rw [hn]

theorem scaled_lam_minus_target_in_V [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) {t : Ω} (hB : transcendental_extension_setup L t) {E : Ext Ω F ρ r} {b : ring_hom_data L t}
    {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {P : Finset S.dependent_pair_type} (hP : good_model_structure_scheme_height_bounds E.X b.1 M P) {io : S.dependent_pair_type → Fin ρ}
    {f : Fin ρ → F} {lam : S.dependent_pair_type → Fin ρ → F} (hF : regularity_lift_condition E M P io f lam) {V : ValuationSubring F} {β : S.dependent_pair_type}
    (hc : V = ⊤ ∨ ∃ y : valuation_subring_data_reduced_basis_valuation Ω F, y.R = V ∧ M.sp y = β) (β' : S.dependent_pair_type) (hβ' : β' = β ∨ β' = S.H_dominates_image β)
    (j : Fin ρ) : par_or_unit M P β' / M.gen E.X β' * (lam β' j - E.place_product_bound V j) ∈ V := by
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact ValuationSubring.mem_top _
  · have hO : M.Over y β' := by
      rcases hβ' with rfl | rfl
      · exact .inl rfl
      · exact .inr (S.involution_is_identity _).symm
    have h1 : (E.place_product_bound y.R j - lam β' j) / M.gen E.X β' ∈ y.R := (k.def_X.valuation_ring_char Ω F y _).2 (hF.reg β' y hO j)
    have h2 : par_or_unit M P β' ∈ y.R := by
      unfold par_or_unit
      split_ifs
      · exact (((valuation_extension_property_via_adjoin.rings L Ω F t hB E.X b S M hP.model.pre).1 y).2.2.2 β' hO _ (hP.model.par β').1).2
      · exact y.R.one_mem
    have e : par_or_unit M P β' / M.gen E.X β' * (lam β' j - E.place_product_bound y.R j) =
        par_or_unit M P β' * -((E.place_product_bound y.R j - lam β' j) / M.gen E.X β') := by ring
    rw [e]
    exact mul_mem h2 (neg_mem h1)

theorem good_filter [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) (h_roth_theorem : module_action_scalar_compat) {t : Ω} (hB : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F)
    {E : Ext Ω F ρ r} (hcan : derivation_valuation_condition_valuation_derivation_degree L t E.X E.l E.k) {b : ring_hom_data L t} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    {P : Finset S.dependent_pair_type} (hP : good_model_structure_scheme_height_bounds E.X b.1 M P) {io : S.dependent_pair_type → Fin ρ} {f : Fin ρ → F} {lam : S.dependent_pair_type → Fin ρ → F}
    {n : ℕ} {G : S.dependent_pair_type → F} {τ : Ω} {d : Finset (ExtData Ω F ρ)} (hF : regularity_lift_condition E M P io f lam)
    (hG : growth_param_conditions E.X M n G) (h_bounded_6 : valuation_span_compatibility E.X M P τ lam G d) : ext_is_good E n d := by
  have pre := hP.model.pre
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, -⟩ : ∃ i ∈ d, i.e = 0 := by
      have : (0 : Fin ρ → Ω) ∈ (e_image_finset d : Set (Fin ρ → Ω)) := by rw [h_bounded_6.analytic_factorization_through_s.2]; exact Set.mem_insert _ _
      simpa [e_image_finset] using this
    exact ⟨i, hi, by rw [h_bounded_6.analytic_factorization_through_s.1 i hi]; exact one_ne_zero⟩
  · rw [eq_top_iff, h_bounded_6.analytic_factorization_through_s.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun j => Set.mem_insert_of_mem _ ⟨j, ?_⟩)
    simp
  obtain ⟨β, hO, hc⟩ := list_common_prefix_split (X := E.X) k valuation_extension_property_via_adjoin hB pre V hV
  have transcendence_basis_implies_intermediate_field_generation : value_group_s d V = V.valuation (G β) := h_bounded_6.size β V hO
  have h_s_c_ne_zero := h_roth_theorem L Ω F t hB hg E.X E.l E.k hcan b S M P hP β V hO
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at h_s_c_ne_zero
  have hl : E.l.sup V.valuation = V.valuation (M.gen E.X β)⁻¹ ^ 3 := by
    rw [map_inv₀, inv_pow]
    exact eq_inv_of_mul_eq_one_left h_s_c_ne_zero
  have h_group : V.valuation (G β) = V.valuation (M.gen E.X β)⁻¹ ^ n := by
    rw [← map_pow]; exact valuation_gen_power_identity k valuation_extension_property_via_adjoin hB pre hG.eval_term hG.neg_low_s hc
  have h_deformation := h_bounded_6.span β V hO
  have h_det_bound_2 : ∀ i ∈ d, i.g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β, scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)})) := fun i hi => by
    rw [← h_deformation]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hx1 := valuation_of_constructed_element_is_one hP hV hO
  have hxo : V.valuation (par_or_unit M P (S.H_dominates_image β)) ≤ 1 := (V.valuation_le_one_iff _).2 (valuation_membership_preserved hP hO _ (.inr rfl))
  have h_gen_bound := gen_conjugate_valuation_equal (X := E.X) k hB pre V β
  have hsg : sign_of_bool d V = V.valuation (G β) * V.valuation (M.gen E.X β)⁻¹ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      refine sup_column_spans_le (LinearMap.snd F _ F) _ ?_ (h_det_bound_2 i hi)
      rintro _ ⟨g, hg', rfl⟩
      rcases hg' with ⟨j, rfl⟩ | hg'
      · simp
      · rcases hg' with rfl | rfl
        · simp [scaled_lift_vector_extended_scheme_cofinal_bounds, hx1]
        · simp only [scaled_lift_vector_extended_scheme_cofinal_bounds, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul, mul_one, map_mul, map_div₀, map_inv₀]
          rw [h_gen_bound, div_eq_mul_inv]
          exact mul_le_mul' le_rfl (mul_le_of_le_one_left' hxo)
    · have hu : G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β ∈ energy_vector (g_image_finset d) V := by
        rw [h_deformation]; exact Submodule.subset_span ⟨_, Or.inr (Set.mem_insert _ _), rfl⟩
      have := sup_column_spans_le (LinearMap.snd F _ F) (sign_of_bool d V) ?_ hu
      · simpa [scaled_lift_vector_extended_scheme_cofinal_bounds, hx1] using this
      · intro g hg
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
        exact Finset.le_sup (f := fun i => V.valuation i.g.2) hi
  refine ⟨?_, ?_, ?_⟩
  · rw [transcendence_basis_implies_intermediate_field_generation, h_group, hl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [hsg, h_group, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i hi j
    rw [transcendence_basis_implies_intermediate_field_generation]
    let φ : multiplicative_submultiplicative F ρ →ₗ[F] F := (LinearMap.proj (R := F) (φ := fun _ : Fin ρ => F) j).comp (LinearMap.fst F _ F) - E.place_product_bound V j • LinearMap.snd F _ F
    have hφ : ∀ g : multiplicative_submultiplicative F ρ, φ g = g.1 j - g.2 * E.place_product_bound V j := fun g => by simp [φ, mul_comm]
    rw [← hφ]
    refine sup_column_spans_le φ _ ?_ (h_det_bound_2 i hi)
    rintro _ ⟨g, hg', rfl⟩
    rw [hφ]
    rcases hg' with ⟨j', rfl⟩ | hg'
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero, map_mul]
      refine mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ?_)
      rw [Pi.single_apply]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    · have key : ∀ β', (β' = β ∨ β' = S.H_dominates_image β) → V.valuation ((G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β').1 j -
          (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β').2 * E.place_product_bound V j) ≤ V.valuation (G β) := fun β' hβ' => by
        have e : (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β').1 j - (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β').2 * E.place_product_bound V j =
            G β * (par_or_unit M P β' / M.gen E.X β' * (lam β' j - E.place_product_bound V j)) := by
          simp only [scaled_lift_vector_extended_scheme_cofinal_bounds, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (scaled_lam_minus_target_in_V k valuation_extension_property_via_adjoin hB hP hF hc β' hβ' j))
      rcases hg' with rfl | rfl
      · exact key _ (.inl rfl)
      · exact key _ (.inr rfl)

end conjugation_fixed_field_valuation

theorem three_hypotheses_bounded_degree_result : prop_implication_b_extended_scheme_cofinal_bounds := by
  intro k valuation_extension_property_via_adjoin h_roth_theorem L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hL h_bounded_6
  exact conjugation_fixed_field_valuation.good_filter k valuation_extension_property_via_adjoin h_roth_theorem hB hg hE.can hP hF hG h_bounded_6

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
