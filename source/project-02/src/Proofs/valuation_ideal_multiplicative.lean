import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace main_theorem_module

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
  {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}

theorem nonempty_extension_existence_valuation_ideal_multiplicative_properties (k : main_prop_structure) (i : S.ι) : Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := by
  have := k.def_X.infinitely_many_valuations_2 L (S.K i)
  infer_instance

theorem valuation_one_or_neg_one_eq_one {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1)
    (h2 : w a⁻¹ ≤ 1) : w a = 1 := by
  rw [map_inv₀] at h2
  have kernel_nonzero : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ kernel_nonzero).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem valuation_zero_eventually (k : main_prop_structure) {β : S.dependent_pair_type} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.computable_with_exp_bound β)
    (h2 : a⁻¹ ∈ M.computable_with_exp_bound β) (x : valuation_subring_data_reduced_basis_valuation Ω F) (hx : M.Over x β) : x.to_fin_conversion a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.iff_le_valuation ha] at e1
  rw [x.iff_le_valuation (inv_ne_zero ha), x.valuation_inv_negates k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio ha] at e2
  omega

theorem product_in_squared_level (k : main_prop_structure) {β : S.dependent_pair_type} {a a' : F} (ha : a ∈ M.computable_with_exp_bound β) (ha' : a' ∈ M.computable_with_exp_bound β) :
    a * a' ∈ M.computable_with_exp_bound β :=
  (M.ring k.def_X β).mul_mem ha ha'

theorem valuation_ratio_in_ideal {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (β : S.dependent_pair_type) :
    G β / G (S.H_dominates_image β) ∈ M.computable_with_exp_bound β := by
  have h := hG.H_dominates_image (S.H_dominates_image β)
  rwa [S.involution_is_identity, M.module_map_invariance] at h

theorem mem_module_closed_under_integer_powers (k : main_prop_structure) {β : S.dependent_pair_type} {a : F} (h1 : a ∈ M.computable_with_exp_bound β) (h2 : a⁻¹ ∈ M.computable_with_exp_bound β)
    (n : ℤ) : a ^ n ∈ M.computable_with_exp_bound β := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact M.valuation_ideal_pow_mem k.def_X β h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact M.valuation_ideal_pow_mem k.def_X β h2 m

theorem valuation_zero_when_unit_in_module (k : main_prop_structure) {t : Ω} (ht : transcendental_extension_setup L t) {b : ring_hom_data L t} (X : Frame Ω F)
    (hM : good_model b.1 M) (hR : valuation_subring_bundle) {γ : S.dependent_pair_type} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.computable_with_exp_bound γ)
    (h2 : a⁻¹ ∈ M.computable_with_exp_bound γ) : M.lift_to_pair_construction Ω γ a = 0 := by
  have hV := k.to_fiber_data ht hM
  have frame_derivative_formula : M.v γ.1 a = 1 := valuation_one_or_neg_one_eq_one ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have h_main_bound_4 : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.extend_valuation_zero γ.1 a h1.2.1).mp h0
    rw [frame_derivative_formula] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a frame_derivative_formula] at g2
  rw [hV.eq_adjoined_ideal_of_homogeneous_agreement γ a 1 (by rw [one_smul]; exact frame_derivative_formula), one_smul]
  rw [γ.2.iff_le_valuation h_main_bound_4] at g1
  rw [γ.2.iff_le_valuation (inv_ne_zero h_main_bound_4), γ.2.valuation_inv_negates k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio h_main_bound_4] at g2
  omega

theorem valuation_of_power_valuation_pair_norm_relations (k : main_prop_structure) {t : Ω} (ht : transcendental_extension_setup L t) {b : ring_hom_data L t} (hM : good_model b.1 M)
    (β : S.dependent_pair_type) {a : F} (ha : a ≠ 0) (n : ℤ) : M.lift_to_pair_construction Ω β (a ^ n) = n * M.lift_to_pair_construction Ω β a := by
  have hV := k.to_fiber_data ht hM
  have h1 : M.lift_to_pair_construction Ω β (1 : F) = 0 := by simpa using hV.has_valuation_shift_embedding β 1 one_ne_zero
  have house_pow_le_pow_house : ∀ m : ℕ, M.lift_to_pair_construction Ω β (a ^ m) = m * M.lift_to_pair_construction Ω β a := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hV.matrix_mul_2x2_entry β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, house_pow_le_pow_house]
  · have h := hV.matrix_mul_2x2_entry β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, house_pow_le_pow_house] at h
    rw [zpow_neg, zpow_natCast]
    linarith

end main_theorem_module

theorem main_theorem_module : main_theorem_part_f := by
  intro k hR hO L Ω F _ _ _ _ _ _ t ht X b S M hM
  have hV := k.to_fiber_data ht hM
  have hC := k.def_X
  have hd : ∀ G, gauss_valuation_nondegeneracy M G → ∀ x, gauss_valuation_on_polynomials M G x = -x.to_fin_conversion (G (M.sp x)) := fun G hG x =>
    (hO L Ω F t ht X b S M hM G hG).1 x _ (M.over_sp_valuation x)
  have frame_derivative_formula : ∀ G, gauss_valuation_nondegeneracy M G → ∀ i (P : valuation_subring_data_reduced_basis_valuation L (S.K i)),
      gauss_valuation_on_field_extension M G i P = -M.lift_to_pair_construction Ω ⟨i, P⟩ (G ⟨i, P⟩) := fun G hG i P =>
    ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).1
  have hs : ∀ G, gauss_valuation_nondegeneracy M G → ∀ i (P : valuation_subring_data_reduced_basis_valuation L (S.K i)), gauss_valuation_supremum M G i = M.v i (G ⟨i, P⟩) :=
    fun G hG i P => ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).2.2.1
  refine ⟨fun f hf => ?_, fun G hG => ⟨fun n => ?_, fun G' hG' => ?_, fun G' hu => ?_⟩⟩
  · have hG : gauss_valuation_nondegeneracy M (fun _ => f) := by
      refine ⟨fun _ => hf, fun β => ?_, fun _ _ _ => rfl, hC.valuation_finite_support_3 Ω F f hf⟩
      show f / f ∈ M.computable_with_exp_bound β
      rw [div_self hf]
      exact (M.ring hC β).one_mem
    refine ⟨hG, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hG x, Finsupp.neg_apply, valuation_agrees_with hC.valuation_finite_support_3 hf]
    · have hc : M.v i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) = 1 :=
        Classical.epsilon_spec (hV.scale i f hf)
      have hg : M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) ≠ 0 :=
        fun h0 => by
          have h3 := (hM.extend_valuation_zero i _ hc.le).mp h0
          rw [hc] at h3
          exact lt_irrefl _ h3
      have e : gauss_valuation_on_field_extension M (fun _ => f) i =
          -property_closed_under_division L (M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f)) := by
        ext P
        rw [frame_derivative_formula _ hG i P, Finsupp.neg_apply, valuation_agrees_with hC.valuation_finite_support_3 hg]
        rfl
      unfold gauss_valuation_exponent
      rw [e, divisor_data.valuation_neg_reduced_basis_valuation, hC.valuation_sep L (S.K i) _ hg, neg_zero]
  · have h_gap_strict : gauss_valuation_nondegeneracy M (G ^ n) := by
      refine ⟨fun β => ?_, fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G β ^ n ≠ 0
        exact zpow_ne_zero n (hG.ne β)
      · show G (S.H_dominates_image β) ^ n / G β ^ n ∈ M.computable_with_exp_bound β
        rw [← div_zpow]
        exact main_theorem_module.mem_module_closed_under_integer_powers k (hG.H_dominates_image β) (by rw [inv_div]; exact main_theorem_module.valuation_ratio_in_ideal hG β) n
      · show M.v i (G ⟨i, P⟩ ^ n) = M.v i (G ⟨i, P'⟩ ^ n)
        rw [map_zpow₀, map_zpow₀, hG.size i P P']
      · refine hG.fin.subset fun x hx => ?_
        show x.to_fin_conversion (G (M.sp x)) ≠ 0
        intro h0
        apply hx
        show x.to_fin_conversion (G (M.sp x) ^ n) = 0
        rw [x.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (hG.ne _), h0, mul_zero]
    refine ⟨h_gap_strict, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ h_gap_strict, Finsupp.smul_apply, hd _ hG, smul_eq_mul]
      show -x.to_fin_conversion (G (M.sp x) ^ n) = _
      rw [x.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (hG.ne _)]
      ring
    · obtain ⟨P⟩ := main_theorem_module.nonempty_extension_existence_valuation_ideal_multiplicative_properties k i
      have e : gauss_valuation_on_field_extension M (G ^ n) i = n • gauss_valuation_on_field_extension M G i := by
        ext Q
        rw [frame_derivative_formula _ h_gap_strict, Finsupp.smul_apply, frame_derivative_formula _ hG, smul_eq_mul]
        show -M.lift_to_pair_construction Ω ⟨i, Q⟩ (G ⟨i, Q⟩ ^ n) = _
        rw [main_theorem_module.valuation_of_power_valuation_pair_norm_relations k ht hM _ (hG.ne _)]
        ring
      refine ⟨e, by unfold gauss_valuation_exponent; rw [e, divisor_data.divisor_smul_coeff], ?_⟩
      rw [hs _ h_gap_strict i P, hs _ hG i P]
      exact map_zpow₀ _ _ _
  · have h_iso : gauss_valuation_nondegeneracy M (G * G') := by
      refine ⟨fun β => mul_ne_zero (hG.ne β) (hG'.ne β), fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G (S.H_dominates_image β) * G' (S.H_dominates_image β) / (G β * G' β) ∈ M.computable_with_exp_bound β
        rw [mul_div_mul_comm]
        exact main_theorem_module.product_in_squared_level k (hG.H_dominates_image β) (hG'.H_dominates_image β)
      · show M.v i (G ⟨i, P⟩ * G' ⟨i, P⟩) = M.v i (G ⟨i, P'⟩ * G' ⟨i, P'⟩)
        rw [map_mul, map_mul, hG.size i P P', hG'.size i P P']
      · refine (hG.fin.union hG'.fin).subset fun x hx => ?_
        rw [Set.mem_union]
        by_cases h1 : x.to_fin_conversion (G (M.sp x)) = 0
        · refine Or.inr fun h2 => hx ?_
          show x.to_fin_conversion (G (M.sp x) * G' (M.sp x)) = 0
          rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ (hG.ne _) (hG'.ne _), h1, h2, add_zero]
        · exact Or.inl h1
    refine ⟨h_iso, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ h_iso, Finsupp.add_apply, hd _ hG, hd _ hG']
      show -x.to_fin_conversion (G (M.sp x) * G' (M.sp x)) = _
      rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ (hG.ne _) (hG'.ne _)]
      ring
    · obtain ⟨P⟩ := main_theorem_module.nonempty_extension_existence_valuation_ideal_multiplicative_properties k i
      have e : gauss_valuation_on_field_extension M (G * G') i = gauss_valuation_on_field_extension M G i + gauss_valuation_on_field_extension M G' i := by
        ext Q
        rw [frame_derivative_formula _ h_iso, Finsupp.add_apply, frame_derivative_formula _ hG, frame_derivative_formula _ hG']
        show -M.lift_to_pair_construction Ω ⟨i, Q⟩ (G ⟨i, Q⟩ * G' ⟨i, Q⟩) = _
        rw [hV.matrix_mul_2x2_entry _ _ _ (hG.ne _) (hG'.ne _)]
        ring
      refine ⟨e, by unfold gauss_valuation_exponent; rw [e, divisor_data.add_is_additive], ?_⟩
      rw [hs _ h_iso i P, hs _ hG i P, hs _ hG' i P]
      exact map_mul _ _ _
  · have hu0 : ∀ β, G' β / G β ≠ 0 := fun β => div_ne_zero (hu β).1 (hG.ne β)
    have hu1 : ∀ β, (G' β / G β)⁻¹ ∈ M.computable_with_exp_bound β := fun β => by
      rw [inv_div]
      exact (hu β).2.2
    have hsplit : ∀ β, G' β = G β * (G' β / G β) := fun β =>
      (mul_div_cancel₀ _ (hG.ne β)).symm
    have hvu : ∀ β, M.v β.1 (G' β) = M.v β.1 (G β) := fun β => by
      rw [hsplit β, map_mul, main_theorem_module.valuation_one_or_neg_one_eq_one (hu0 β) (hu β).2.1.2.1 (hu1 β).2.1, mul_one]
    have add_order_eq_n : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.to_fin_conversion (G' (M.sp x)) = x.to_fin_conversion (G (M.sp x)) := fun x => by
      rw [hsplit (M.sp x), hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ (hG.ne _) (hu0 _),
        main_theorem_module.valuation_zero_eventually k (hu0 _) (hu _).2.1 (hu1 _) x (M.over_sp_valuation x), add_zero]
    have h_nondegeneracy : gauss_valuation_nondegeneracy M G' := by
      refine ⟨fun β => (hu β).1, fun β => ?_, fun i P P' => ?_, ?_⟩
      · have h' : G' (S.H_dominates_image β) / G (S.H_dominates_image β) ∈ M.computable_with_exp_bound β := by
          have := (hu (S.H_dominates_image β)).2.1
          rwa [M.module_map_invariance] at this
        have hb := hG.ne β
        have hb' := (hu β).1
        have ho := hG.ne (S.H_dominates_image β)
        have e : G' (S.H_dominates_image β) / G' β =
            G (S.H_dominates_image β) / G β * (G' (S.H_dominates_image β) / G (S.H_dominates_image β)) * (G β / G' β) := by
          field_simp
        rw [e]
        exact main_theorem_module.product_in_squared_level k (main_theorem_module.product_in_squared_level k (hG.H_dominates_image β) h') (hu β).2.2
      · exact (hvu ⟨i, P⟩).trans ((hG.size i P P').trans (hvu ⟨i, P'⟩).symm)
      · simp only [add_order_eq_n]
        exact hG.fin
    refine ⟨h_nondegeneracy, ?_, ?_, ?_, ?_⟩
    · ext x
      rw [hd _ h_nondegeneracy, hd _ hG, add_order_eq_n]
    · funext i
      ext P
      rw [frame_derivative_formula _ h_nondegeneracy, frame_derivative_formula _ hG, hsplit ⟨i, P⟩, hV.matrix_mul_2x2_entry _ _ _ (hG.ne _) (hu0 _),
        main_theorem_module.valuation_zero_when_unit_in_module k ht X hM hR (hu0 _) (hu _).2.1 (hu1 _), add_zero]
    · funext i
      obtain ⟨P⟩ := main_theorem_module.nonempty_extension_existence_valuation_ideal_multiplicative_properties k i
      rw [hs _ h_nondegeneracy i P, hs _ hG i P]
      exact hvu ⟨i, P⟩
    · ext φ
      show (∀ β, φ / G' β ∈ M.computable_with_exp_bound β) ↔ ∀ β, φ / G β ∈ M.computable_with_exp_bound β
      constructor
      · intro h β
        have e : φ / G β = φ / G' β * (G' β / G β) := (div_mul_div_cancel₀ (hu β).1).symm
        rw [e]
        exact main_theorem_module.product_in_squared_level k (h β) (hu β).2.1
      · intro h β
        have e : φ / G' β = φ / G β * (G β / G' β) := (div_mul_div_cancel₀ (hG.ne β)).symm
        rw [e]
        exact main_theorem_module.product_in_squared_level k (h β) (hu β).2.2

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
