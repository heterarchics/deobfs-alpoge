import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

namespace adelic_bounded_sets_valuations

private noncomputable def adelic_evaluation_at_power (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) (α : valuation_subring_data_reduced_basis_valuation k F → F) : k :=
  P.val (P.frame_K_of_other_place ^ n * α P)

private noncomputable def adelic_indicator_function (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) : valuation_subring_data_reduced_basis_valuation k F → F :=
  fun Q => if Q = P then P.frame_K_of_other_place ^ n else 0

private theorem mem_height_module_iff (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {E : divisor_data k F}
    {α : valuation_subring_data_reduced_basis_valuation k F → F} : α ∈ bounded_by_divisor_span E ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(E P)) (α P) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact P.zero_base_valuation_arithmetic_laurent_series _
    | add x y _ _ hx hy => intro P; exact hA k F P _ _ _ (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      have h := P.field_valuation_mul hM (P.zero_algebraMap hC c) (hx P)
      simp only [zero_add] at h
      simpa only [Pi.smul_apply, Algebra.smul_def] using h
  · intro h
    exact Submodule.subset_span h

private theorem height_module_monotone {D E : divisor_data k F} (h : D ≤ E) : bounded_by_divisor_span D ≤ bounded_by_divisor_span E :=
  Submodule.span_mono fun _ hα P => P.val_mono_valuation_algebraic_properties_3 (neg_le_neg (h P)) (hα P)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem mem_constant_functions_iff {g : valuation_subring_data_reduced_basis_valuation k F → F} : g ∈ const_map_witt_vector_valuation_filtration_2 k F ↔ ∃ f : F, g = fun _ => f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

private theorem membership_scaled_division (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    {E : divisor_data k F} {f : F} : f ∈ bounded_element_submodule k E ↔ (fun _ : valuation_subring_data_reduced_basis_valuation k F => f) ∈ bounded_by_divisor_span E := by
  rw [hI k F, mem_height_module_iff hM hA hC]

private theorem valuation_shift_by_unit_power (hM : valuation_multiplicative_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F)
    {m n : ℤ} {x : F} : P.upper_tail_sup m (P.frame_K_of_other_place ^ n * x) ↔ P.upper_tail_sup (m - n) x := by
  by_cases hx : x = 0
  · simp [hx, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  have ht := P.valuation_uniformizer_is_nonzero hP
  have kernel_nonzero : P.frame_K_of_other_place ^ n * x ≠ 0 := mul_ne_zero (zpow_ne_zero n ht) hx
  rw [P.iff_le_valuation kernel_nonzero, P.iff_le_valuation hx, hM k F P _ _ (zpow_ne_zero n ht) hx, P.valuation_int_pow_scales hM ht,
    P.valuation_uniformizer_val hP]
  omega

private theorem valuation_additive_on_zero_level (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation)
    (P : valuation_subring_data_reduced_basis_valuation k F) {x y : F} (hx : P.upper_tail_sup 0 x) (hy : P.upper_tail_sup 0 y) (c : k) :
    P.val (x - algebraMap k F c * y) = P.val x - c * P.val y := by
  apply P.val_one_eq hM hA hC hV
  have h : x - algebraMap k F c * y - algebraMap k F (P.val x - c * P.val y) =
      (x - algebraMap k F (P.val x)) - algebraMap k F c * (y - algebraMap k F (P.val y)) := by
    rw [map_sub, map_mul]
    ring
  rw [h]
  refine P.val_sub_valuation_algebraic_properties_3 hM hA (P.val_residue_exists hV hx) ?_
  simpa using P.field_valuation_mul hM (P.zero_algebraMap hC c) (P.val_residue_exists hV hy)

private theorem val_eq_zero_iff_nonunit (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation)
    (P : valuation_subring_data_reduced_basis_valuation k F) {y : F} (hy : P.upper_tail_sup 0 y) : P.val y = 0 ↔ P.upper_tail_sup 1 y := by
  constructor
  · intro h
    simpa [h] using P.val_residue_exists hV hy
  · intro h
    exact P.val_one_eq hM hA hC hV (by simpa using h)

private theorem extension_additive_on_subspace (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation)
    (hV : valuation_residue_approximation) {E : divisor_data k F} (P : valuation_subring_data_reduced_basis_valuation k F) {a b : valuation_subring_data_reduced_basis_valuation k F → F} (ha : a ∈ bounded_by_divisor_span E)
    (hb : b ∈ bounded_by_divisor_span E) (c : k) :
    adelic_evaluation_at_power P (E P) (a - c • b) = adelic_evaluation_at_power P (E P) a - c * adelic_evaluation_at_power P (E P) b := by
  rw [mem_height_module_iff hM hA hC] at ha hb
  have h0 : ∀ β : valuation_subring_data_reduced_basis_valuation k F → F, (∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q.upper_tail_sup (-(E Q)) (β Q)) →
      P.upper_tail_sup 0 (P.frame_K_of_other_place ^ (E P) * β P) := fun β hβ => by
    rw [valuation_shift_by_unit_power hM hP]
    simpa using hβ P
  unfold adelic_evaluation_at_power
  have h : P.frame_K_of_other_place ^ (E P) * (a - c • b) P =
      P.frame_K_of_other_place ^ (E P) * a P - algebraMap k F c * (P.frame_K_of_other_place ^ (E P) * b P) := by
    rw [Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
    ring
  rw [h, valuation_additive_on_zero_level hM hA hC hV P (h0 a ha) (h0 b hb)]

private theorem membership_change_at_point (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation) (hV : valuation_residue_approximation) {A C : divisor_data k F} {P : valuation_subring_data_reduced_basis_valuation k F} (h_intro_13 : C P = A P + 1)
    (h_det_ne_zero_2 : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q ≠ P → C Q = A Q) {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ bounded_by_divisor_span C) :
    α ∈ bounded_by_divisor_span A ↔ adelic_evaluation_at_power P (C P) α = 0 := by
  rw [mem_height_module_iff hM hA hC] at hα ⊢
  have h0 : P.upper_tail_sup 0 (P.frame_K_of_other_place ^ (C P) * α P) := by
    rw [valuation_shift_by_unit_power hM hP]
    simpa using hα P
  unfold adelic_evaluation_at_power
  rw [val_eq_zero_iff_nonunit hM hA hC hV P h0, valuation_shift_by_unit_power hM hP, h_intro_13,
    show (1 : ℤ) - (A P + 1) = -(A P) by ring]
  constructor
  · intro h
    exact h P
  · intro h Q
    by_cases hQ : Q = P
    · rw [hQ]
      exact h
    · rw [← h_det_ne_zero_2 Q hQ]
      exact hα Q

private theorem nR_c_c8_B_z_le_nR_C_I1_B_z (h_val_bound_23 : valuation_ring_finite_dimensional) (hSt : divisor_rank_inequality) (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation)
    (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (hV : valuation_residue_approximation) (A C : divisor_data k F)
    (P : valuation_subring_data_reduced_basis_valuation k F) (hCs : C = A + Finsupp.single P 1) (hfin : FiniteDimensional k (principal_divisor_class_type k A)) :
    FiniteDimensional k (principal_divisor_class_type k C) ∧ (principal_divisor_class_rank k A : ℤ) - principal_divisor_class_rank k C =
      1 - ((Module.finrank k (bounded_element_submodule k C) : ℤ) - Module.finrank k (bounded_element_submodule k A)) := by
  have h_intro_13 : C P = A P + 1 := by simp [hCs]
  have h_det_ne_zero_2 : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q ≠ P → C Q = A Q := fun Q hQ => by
    simp [hCs, Ne.symm hQ]
  have hAC : A ≤ C := Finsupp.le_def.mpr fun Q => by
    by_cases hQ : Q = P
    · rw [hQ, h_intro_13]
      omega
    · rw [h_det_ne_zero_2 Q hQ]
  have total_coeff_degree : (C - A).degree_2 = 1 := by
    simp [hCs, divisor_data.degree_2]
  have reduce_polynomial_identity_to_S := hSt k F A C hAC
  rw [total_coeff_degree] at reduce_polynomial_identity_to_S
  have := h_val_bound_23 k F A
  have := h_val_bound_23 k F C
  have h_reg_cond : bounded_element_submodule k A ≤ bounded_element_submodule k C := frame_rank_monotone hI hAC
  have hmono := Submodule.finrank_mono h_reg_cond
  have hsup : bounded_by_divisor_span A ⊔ const_map_witt_vector_valuation_filtration_2 k F ≤ bounded_by_divisor_span C ⊔ const_map_witt_vector_valuation_filtration_2 k F := sup_le_sup_right (height_module_monotone hAC) _
  unfold principal_divisor_class_rank
  by_cases p_j_eq_two_false : bounded_element_submodule k C ≤ bounded_element_submodule k A
  ·
    have h_comap_eq : bounded_element_submodule k C = bounded_element_submodule k A := le_antisymm p_j_eq_two_false h_reg_cond
    have heC : adelic_indicator_function P (-(C P)) ∈ bounded_by_divisor_span C := by
      rw [mem_height_module_iff hM hA hC]
      intro Q
      by_cases hQ : Q = P
      · rw [hQ]
        simp only [adelic_indicator_function, ↓reduceIte]
        refine Or.inr ?_
        rw [P.valuation_int_pow_scales hM (P.valuation_uniformizer_is_nonzero hP), P.valuation_uniformizer_val hP, mul_one]
      · simp only [adelic_indicator_function, hQ, ↓reduceIte]
        exact Q.zero_base_valuation_arithmetic_laurent_series _
    have adelic_eval_one : adelic_evaluation_at_power P (C P) (adelic_indicator_function P (-(C P))) = 1 := by
      simp only [adelic_evaluation_at_power, adelic_indicator_function, ↓reduceIte]
      rw [← zpow_add₀ (P.valuation_uniformizer_is_nonzero hP), add_neg_cancel, zpow_zero]
      simpa using P.val_algebraMap_eq_id hM hA hC hV (1 : k)
    have h_in_span : adelic_indicator_function P (-(C P)) ∈ finite_support_valuations_span k F := by
      apply Submodule.subset_span
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      rw [Set.mem_singleton_iff]
      by_contra kernel_nonzero
      apply hQ
      simp only [adelic_indicator_function, kernel_nonzero, ↓reduceIte]
      exact Q.zero_base_valuation_arithmetic_laurent_series 0
    set hat_predicate := Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span A ⊔ const_map_witt_vector_valuation_filtration_2 k F) with hSA
    set linear_recurrence_and_polynomial_bounds := Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span C ⊔ const_map_witt_vector_valuation_filtration_2 k F) with hSC
    have hS : hat_predicate ≤ linear_recurrence_and_polynomial_bounds := Submodule.comap_mono hsup
    let e : finite_support_valuations_span k F := ⟨adelic_indicator_function P (-(C P)), h_in_span⟩
    have h_in_bounds : e ∈ linear_recurrence_and_polynomial_bounds := by
      rw [hSC, Submodule.mem_comap]
      exact Submodule.mem_sup_left heC
    have h_not_in_hat : e ∉ hat_predicate := by
      intro h
      rw [hSA, Submodule.mem_comap, Submodule.mem_sup] at h
      obtain ⟨a, ha, g, hg, h_sum_le_tower⟩ := h
      obtain ⟨f, rfl⟩ := mem_constant_functions_iff.mp hg
      have h_indicator_eq_2 : adelic_indicator_function P (-(C P)) = a + fun _ => f := h_sum_le_tower.symm
      have hfC : (fun _ : valuation_subring_data_reduced_basis_valuation k F => f) ∈ bounded_by_divisor_span C := by
        have h' : (fun _ : valuation_subring_data_reduced_basis_valuation k F => f) = adelic_indicator_function P (-(C P)) - a := by
          rw [h_indicator_eq_2]
          abel
        rw [h']
        exact sub_mem heC (height_module_monotone hAC ha)
      have hfA : (fun _ : valuation_subring_data_reduced_basis_valuation k F => f) ∈ bounded_by_divisor_span A :=
        (membership_scaled_division hI hM hA hC).mp (p_j_eq_two_false ((membership_scaled_division hI hM hA hC).mpr hfC))
      have h_result_31 : adelic_indicator_function P (-(C P)) ∈ bounded_by_divisor_span A := by
        rw [h_indicator_eq_2]
        exact add_mem ha hfA
      have h0 := (membership_change_at_point hM hA hC hP hV h_intro_13 h_det_ne_zero_2 heC).mp h_result_31
      rw [adelic_eval_one] at h0
      exact one_ne_zero h0
    have hK : linear_recurrence_and_polynomial_bounds.map hat_predicate.mkQ = k ∙ hat_predicate.mkQ e := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        simp only [SetLike.mem_coe, hSC, Submodule.mem_comap, Submodule.mem_sup] at hx
        obtain ⟨a, ha, g, hg, h_sum_le_tower⟩ := hx
        rw [Submodule.mem_span_singleton]
        refine ⟨adelic_evaluation_at_power P (C P) a, (sub_eq_zero.mp ?_).symm⟩
        rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hSA,
          Submodule.mem_comap, Submodule.mem_sup]
        refine ⟨a - adelic_evaluation_at_power P (C P) a • adelic_indicator_function P (-(C P)), ?_, g, hg, ?_⟩
        · rw [membership_change_at_point hM hA hC hP hV h_intro_13 h_det_ne_zero_2 (sub_mem ha (Submodule.smul_mem _ _ heC)),
            extension_additive_on_subspace hM hA hC hP hV P ha heC, adelic_eval_one, mul_one, sub_self]
        · simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, e]
          rw [show (x : valuation_subring_data_reduced_basis_valuation k F → F) = a + g from h_sum_le_tower.symm]
          abel
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨e, h_in_bounds, rfl⟩
    have kernel_nonzero : hat_predicate.mkQ e ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact h_not_in_hat
    have hK1 : Module.finrank k (linear_recurrence_and_polynomial_bounds.map hat_predicate.mkQ) = 1 := by
      rw [hK]
      exact finrank_span_singleton kernel_nonzero
    let eqv := Submodule.quotientQuotientEquivQuotient hat_predicate linear_recurrence_and_polynomial_bounds hS
    have : FiniteDimensional k (principal_divisor_class_type k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h1 := Submodule.finrank_quotient_add_finrank (linear_recurrence_and_polynomial_bounds.map hat_predicate.mkQ)
    rw [LinearEquiv.finrank_eq eqv, hK1] at h1
    rw [h_comap_eq]
    change ((Module.finrank k (finite_support_valuations_span k F ⧸ hat_predicate) : ℕ) : ℤ) - Module.finrank k (finite_support_valuations_span k F ⧸ linear_recurrence_and_polynomial_bounds) = _
    omega
  ·
    obtain ⟨f, hfC, hfA⟩ := SetLike.not_le_iff_exists.mp p_j_eq_two_false
    have hlt : Module.finrank k (bounded_element_submodule k A) < Module.finrank k (bounded_element_submodule k C) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h_reg_cond fun h => hfA (h ▸ hfC))
    have hb := (membership_scaled_division hI hM hA hC).mp hfC
    have bound_le_t : (fun _ : valuation_subring_data_reduced_basis_valuation k F => f) ∉ bounded_by_divisor_span A := fun h => hfA ((membership_scaled_division hI hM hA hC).mpr h)
    have h_orthogonality : adelic_evaluation_at_power P (C P) (fun _ : valuation_subring_data_reduced_basis_valuation k F => f) ≠ 0 := fun h =>
      bound_le_t ((membership_change_at_point hM hA hC hP hV h_intro_13 h_det_ne_zero_2 hb).mpr h)
    have heq : Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span A ⊔ const_map_witt_vector_valuation_filtration_2 k F) =
        Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span C ⊔ const_map_witt_vector_valuation_filtration_2 k F) := by
      refine le_antisymm (Submodule.comap_mono hsup) fun x hx => ?_
      rw [Submodule.mem_comap, Submodule.mem_sup] at hx ⊢
      obtain ⟨a, ha, g, hg, h_sum_le_tower⟩ := hx
      set r := adelic_evaluation_at_power P (C P) a / adelic_evaluation_at_power P (C P) (fun _ : valuation_subring_data_reduced_basis_valuation k F => f)
      refine ⟨a - r • (fun _ : valuation_subring_data_reduced_basis_valuation k F => f), ?_, r • (fun _ : valuation_subring_data_reduced_basis_valuation k F => f) + g, ?_, ?_⟩
      · rw [membership_change_at_point hM hA hC hP hV h_intro_13 h_det_ne_zero_2 (sub_mem ha (Submodule.smul_mem _ _ hb)),
          extension_additive_on_subspace hM hA hC hP hV P ha hb, div_mul_cancel₀ _ h_orthogonality, sub_self]
      · exact add_mem (Submodule.smul_mem _ _ (mem_constant_functions_iff.mpr ⟨f, rfl⟩)) hg
      · rw [← h_sum_le_tower]
        abel
    let eqv := Submodule.quotEquivOfEq _ _ heq
    have : FiniteDimensional k (principal_divisor_class_type k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h2 : Module.finrank k (principal_divisor_class_type k A) = Module.finrank k (principal_divisor_class_type k C) := eqv.finrank_eq
    omega

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem nonneg_divisor_zero_implies_zero (D : divisor_data k F) (h0 : 0 ≤ D) (hd : D.degree_2 = 0) :
    D = 0 := by
  unfold divisor_data.degree_2 Finsupp.sum at hd
  rw [Finset.sum_eq_zero_iff_of_nonneg fun P _ => h0 P] at hd
  ext P
  by_cases hP : P ∈ D.support
  · exact hd P hP
  · simpa using Finsupp.notMem_support_iff.mp hP

private theorem degree_rank_change_for_divisor (h_val_bound_23 : valuation_ring_finite_dimensional) (hSt : divisor_rank_inequality) (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation)
    (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (hV : valuation_residue_approximation) (n : ℕ) :
    ∀ A B : divisor_data k F, A ≤ B → (B - A).degree_2 = n → FiniteDimensional k (principal_divisor_class_type k A) →
      FiniteDimensional k (principal_divisor_class_type k B) ∧ (principal_divisor_class_rank k A : ℤ) - principal_divisor_class_rank k B =
        (B - A).degree_2 - ((Module.finrank k (bounded_element_submodule k B) : ℤ) - Module.finrank k (bounded_element_submodule k A)) := by
  induction n with
  | zero =>
    intro A B hAB hd hfin
    have hBA : B - A = 0 :=
      nonneg_divisor_zero_implies_zero _ (sub_nonneg.mpr hAB) (by simpa using hd)
    obtain rfl : B = A := sub_eq_zero.mp hBA
    exact ⟨hfin, by simp [divisor_data.degree_2]⟩
  | succ n ih =>
    intro A B hAB hd hfin
    have kernel_nonzero : B - A ≠ 0 := by
      intro h
      rw [h] at hd
      simp [divisor_data.degree_2] at hd
      omega
    obtain ⟨P, h_ideal_neq⟩ : ∃ P, (B - A) P ≠ 0 := by
      by_contra h
      exact kernel_nonzero (Finsupp.ext fun Q => not_not.mp fun hQ => h ⟨Q, hQ⟩)
    have hlt : A P < B P := by
      have h1 := hAB P
      have h2 : B P - A P ≠ 0 := by simpa using h_ideal_neq
      omega
    set C := A + Finsupp.single P 1 with hCs
    have hCB : C ≤ B := Finsupp.le_def.mpr fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]
        simp [C]
        omega
      · have := hAB Q
        simp [C, Ne.symm hQ, this]
    have total_coeff_degree : (B - C).degree_2 = n := by
      rw [hCs, sub_add_eq_sub_sub, divisor_data.degree_sub, hd]
      simp [divisor_data.degree_2]
    obtain ⟨hfC, h1⟩ := nR_c_c8_B_z_le_nR_C_I1_B_z h_val_bound_23 hSt hI hM hA hC hP hV A C P hCs hfin
    obtain ⟨hfB, h2⟩ := ih C B hCB total_coeff_degree hfC
    refine ⟨hfB, ?_⟩
    rw [hd]
    rw [total_coeff_degree] at h2
    push_cast
    omega

end adelic_bounded_sets_valuations

theorem main_result_placeholder_reduced_basis_valuation_2 : prop_implication_chain_3 := by
  intro _ h_val_bound_23 hSt hI hM hA hC _ hP hV k F _ _ _ _ A B hAB hfin
  have hdn : (B - A).degree_2 = ((B - A).degree_2.toNat : ℤ) := by
    have : 0 ≤ (B - A).degree_2 := by
      unfold divisor_data.degree_2 Finsupp.sum
      exact Finset.sum_nonneg fun P _ => sub_nonneg.mpr (hAB P)
    omega
  exact adelic_bounded_sets_valuations.degree_rank_change_for_divisor h_val_bound_23 hSt hI hM hA hC hP hV _ A B hAB hdn hfin

end bounded_height_framework.reduced_basis_valuation
