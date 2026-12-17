import Proofs.valuation_reduced_basis

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F)

namespace valuation_subring_data_reduced_basis_valuation

theorem zero_base_valuation_arithmetic_laurent_series (n : ℤ) : P.upper_tail_sup n 0 := Or.inl rfl

theorem val_mono_valuation_algebraic_properties_3 {n m : ℤ} {a : F} (h : n ≤ m) (ha : P.upper_tail_sup m a) : P.upper_tail_sup n a :=
  ha.imp_right fun h' => le_trans h h'

theorem iff_le_valuation {n : ℤ} {a : F} (ha : a ≠ 0) : P.upper_tail_sup n a ↔ n ≤ P.to_fin_conversion a :=
  ⟨fun h => h.resolve_left ha, Or.inr⟩

theorem height_one_valuation_one (hM : valuation_multiplicative_reduced_basis_valuation) : P.to_fin_conversion (1 : F) = 0 := by
  have h := hM k F P 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem valuation_inv_negates (hM : valuation_multiplicative_reduced_basis_valuation) {a : F} (ha : a ≠ 0) : P.to_fin_conversion a⁻¹ = -P.to_fin_conversion a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, P.height_one_valuation_one hM] at h
  omega

theorem valuation_div_subtracts (hM : valuation_multiplicative_reduced_basis_valuation) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.to_fin_conversion (a / b) = P.to_fin_conversion a - P.to_fin_conversion b := by
  rw [div_eq_mul_inv, hM k F P a b⁻¹ ha (inv_ne_zero hb), P.valuation_inv_negates hM hb]
  ring

theorem valuation_nat_pow_scales (hM : valuation_multiplicative_reduced_basis_valuation) {a : F} (ha : a ≠ 0) (n : ℕ) : P.to_fin_conversion (a ^ n) = n * P.to_fin_conversion a := by
  induction n with
  | zero => simp [P.height_one_valuation_one hM]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem valuation_int_pow_scales (hM : valuation_multiplicative_reduced_basis_valuation) {a : F} (ha : a ≠ 0) (n : ℤ) : P.to_fin_conversion (a ^ n) = n * P.to_fin_conversion a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, P.valuation_nat_pow_scales hM ha]
  · rw [zpow_neg, zpow_natCast, P.valuation_inv_negates hM (pow_ne_zero m ha), P.valuation_nat_pow_scales hM ha]
    ring

theorem valuation_neg_one_eq_zero (hM : valuation_multiplicative_reduced_basis_valuation) : P.to_fin_conversion (-1 : F) = 0 := by
  have h := hM k F P (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_neg, P.height_one_valuation_one hM] at h
  omega

theorem valuation_neg_symmetry (hM : valuation_multiplicative_reduced_basis_valuation) (a : F) : P.to_fin_conversion (-a) = P.to_fin_conversion a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← neg_one_mul, hM k F P _ _ (neg_ne_zero.mpr one_ne_zero) ha, P.valuation_neg_one_eq_zero hM, zero_add]

theorem val_neg_valuation_algebraic_properties_3 (hM : valuation_multiplicative_reduced_basis_valuation) {n : ℤ} {a : F} (ha : P.upper_tail_sup n a) : P.upper_tail_sup n (-a) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rwa [P.valuation_neg_symmetry hM])

theorem val_sub_valuation_algebraic_properties_3 (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) {n : ℤ} {a b : F} (ha : P.upper_tail_sup n a) (hb : P.upper_tail_sup n b) :
    P.upper_tail_sup n (a - b) := by
  rw [sub_eq_add_neg]
  exact hA k F P n a _ ha (P.val_neg_valuation_algebraic_properties_3 hM hb)

theorem field_valuation_mul (hM : valuation_multiplicative_reduced_basis_valuation) {n m : ℤ} {a b : F} (ha : P.upper_tail_sup n a) (hb : P.upper_tail_sup m b) :
    P.upper_tail_sup (n + m) (a * b) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  rcases hb with h' | h'
  · exact Or.inl (by simp [h'])
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  by_cases corollary_Q : b = 0
  · exact Or.inl (by simp [corollary_Q])
  exact Or.inr (by rw [hM k F P a b ha0 corollary_Q]; omega)

theorem valuation_algebra_map_smul (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {c : k} (hc : c ≠ 0) (a : F) :
    P.to_fin_conversion (algebraMap k F c * a) = P.to_fin_conversion a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hM k F P _ _ ((map_ne_zero _).mpr hc) ha, hC k F P c hc, zero_add]

theorem zero_algebraMap (hC : valuation_trivial_on_base_reduced_basis_valuation) (c : k) : P.upper_tail_sup 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (by rw [hC k F P c hc])

theorem valuation_sum_of_each_ge (hA : valuation_additive_reduced_basis_valuation) {ι : Type} (s : Finset ι) (n : ℤ) (f : ι → F)
    (h : ∀ i ∈ s, P.upper_tail_sup n (f i)) : P.upper_tail_sup n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hA k F P n _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_algebra_map_one_iff_zero (hC : valuation_trivial_on_base_reduced_basis_valuation) {c : k} (h : P.upper_tail_sup 1 (algebraMap k F c)) : c = 0 := by
  by_contra hc
  rcases h with h | h
  · exact hc ((map_eq_zero_iff _ (algebraMap k F).injective).mp h)
  · rw [hC k F P c hc] at h
    omega

theorem valuation_uniformizer_val (hP : valuation_surjective_reduced_basis_valuation) : P.to_fin_conversion P.frame_K_of_other_place = 1 := by
  have h : ∃ z : F, P.to_fin_conversion z = 1 := hP k F P
  unfold frame_K_of_other_place
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem valuation_uniformizer_is_nonzero (hP : valuation_surjective_reduced_basis_valuation) : P.frame_K_of_other_place ≠ 0 := by
  intro h
  have := P.valuation_uniformizer_val hP
  rw [h] at this
  unfold to_fin_conversion at this
  simp only [ZeroMemClass.zero_mem, if_true] at this
  unfold maximal_ideal_power_membership_valuation_arithmetic_laurent_series at this
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs] at this
  simp at this

theorem val_residue_exists (hV : valuation_residue_approximation) {a : F} (ha : P.upper_tail_sup 0 a) :
    P.upper_tail_sup 1 (a - algebraMap k F (P.val a)) := hV k F P a ha

theorem val_one_eq (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation) {a : F} {c : k}
    (h : P.upper_tail_sup 1 (a - algebraMap k F c)) : P.val a = c := by
  have ha : P.upper_tail_sup 0 a := by
    have h2 : a = (a - algebraMap k F c) + algebraMap k F c := by ring
    rw [h2]
    exact hA k F P 0 _ _ (P.val_mono_valuation_algebraic_properties_3 (by norm_num) h) (P.zero_algebraMap hC c)
  have h1 := P.val_residue_exists hV ha
  have h3 := P.val_sub_valuation_algebraic_properties_3 hM hA h h1
  have h4 : a - algebraMap k F c - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by rw [map_sub]; ring
  rw [h4] at h3
  exact sub_eq_zero.mp (P.valuation_algebra_map_one_iff_zero hC h3)

theorem val_algebraMap_eq_id (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation) (c : k) :
    P.val (algebraMap k F c) = c :=
  P.val_one_eq hM hA hC hV (Or.inl (sub_self _))

theorem val_add_height_bound_valuation_framework (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation) {a b : F}
    (ha : P.upper_tail_sup 0 a) (hb : P.upper_tail_sup 0 b) : P.val (a + b) = P.val a + P.val b := by
  apply P.val_one_eq hM hA hC hV
  have h : a + b - algebraMap k F (P.val a + P.val b) =
      (a - algebraMap k F (P.val a)) + (b - algebraMap k F (P.val b)) := by rw [map_add]; ring
  rw [h]
  exact hA k F P 1 _ _ (P.val_residue_exists hV ha) (P.val_residue_exists hV hb)

theorem valuation_val_mul (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation) {a b : F}
    (ha : P.upper_tail_sup 0 a) (hb : P.upper_tail_sup 0 b) : P.val (a * b) = P.val a * P.val b := by
  apply P.val_one_eq hM hA hC hV
  have h : a * b - algebraMap k F (P.val a * P.val b) =
      (a - algebraMap k F (P.val a)) * b + algebraMap k F (P.val a) * (b - algebraMap k F (P.val b)) := by
    rw [map_mul]; ring
  rw [h]
  refine hA k F P 1 _ _ ?_ ?_
  · simpa using P.field_valuation_mul hM (P.val_residue_exists hV ha) hb
  · simpa using P.field_valuation_mul hM (P.zero_algebraMap hC (P.val a)) (P.val_residue_exists hV hb)

end valuation_subring_data_reduced_basis_valuation

theorem divisor_data.add_is_additive (D E : divisor_data k F) : (D + E).degree_2 = D.degree_2 + E.degree_2 := by
  unfold divisor_data.degree_2
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem divisor_data.valuation_neg_reduced_basis_valuation (D : divisor_data k F) : (-D).degree_2 = -D.degree_2 := by
  unfold divisor_data.degree_2
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  simp [Finsupp.sum]

theorem divisor_data.degree_sub (D E : divisor_data k F) : (D - E).degree_2 = D.degree_2 - E.degree_2 := by
  rw [sub_eq_add_neg, divisor_data.add_is_additive, divisor_data.valuation_neg_reduced_basis_valuation, sub_eq_add_neg]

theorem divisor_data.divisor_smul_coeff (n : ℤ) (D : divisor_data k F) : (n • D).degree_2 = n * D.degree_2 := by
  unfold divisor_data.degree_2
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp [Finsupp.sum, Finset.mul_sum]

theorem frame_rank_monotone (hI : valuation_ring_membership_char) {D E : divisor_data k F} (h : D ≤ E) : bounded_element_submodule k D ≤ bounded_element_submodule k E := by
  intro f hf
  rw [hI k F] at hf ⊢
  intro P
  exact P.val_mono_valuation_algebraic_properties_3 (by have := h P; omega) (hf P)

theorem algebraMap_zero_in_valuation (hI : valuation_ring_membership_char) (hC : valuation_trivial_on_base_reduced_basis_valuation) (c : k) : algebraMap k F c ∈ bounded_element_submodule k 0 := by
  rw [hI k F]
  intro P
  simpa using P.zero_algebraMap hC c


theorem valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical {P Q : valuation_subring_data_reduced_basis_valuation k F} (h : P.R = Q.R) : P = Q := by
  obtain ⟨R, h1, h2⟩ := P
  obtain ⟨R', h_coeff_eq_15, h2'⟩ := Q
  simp only at h
  subst h
  rfl

theorem divisor_data.finite_support_sum_eval (φ : valuation_subring_data_reduced_basis_valuation k F → ℤ) (h : (Function.support φ).Finite) (P : valuation_subring_data_reduced_basis_valuation k F) :
    divisor_data.witt_vector_curry φ P = φ P := by
  unfold divisor_data.witt_vector_curry
  rw [dif_pos h]
  rfl

theorem valuation_agrees_with (morphism_evaluation_at_points : valuation_finite_support) {f : F} (hf : f ≠ 0) (P : valuation_subring_data_reduced_basis_valuation k F) : property_closed_under_division k f P = P.to_fin_conversion f :=
  divisor_data.finite_support_sum_eval _ (morphism_evaluation_at_points k F f hf) P

end bounded_height_framework.reduced_basis_valuation
