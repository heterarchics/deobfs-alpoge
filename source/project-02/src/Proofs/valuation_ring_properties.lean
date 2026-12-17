import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace lattice_reduction_main_result

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K]

theorem poly_at_zero_is_zero (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) : P.to_fin_conversion 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series 0 = 0 := by
    unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [valuation_subring_data_reduced_basis_valuation.to_fin_conversion, P.R.zero_mem, h0]

variable [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]

theorem poly_at_one_is_zero (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) : P.to_fin_conversion 1 = 0 := by
  have := L.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem field_valuation_mul (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {m n : ℤ} {a c : K} (ha : P.upper_tail_sup m a)
    (hc : P.upper_tail_sup n c) : P.upper_tail_sup (m + n) (a * c) := by
  by_cases a0 : a = 0
  · left; simp [a0]
  by_cases c0 : c = 0
  · left; simp [c0]
  rcases ha with h | h
  · exact absurd h a0
  rcases hc with h' | h'
  · exact absurd h' c0
  right
  rw [L.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K P a c a0 c0]
  omega

theorem zero_of_mem (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {a : K} (h : a ∈ P.R) : P.upper_tail_sup 0 a :=
  (L.valuation_ring_char dual_algebraic_closure_Q K P a).mp h

theorem valuation_zero_implies_mem_R (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {a : K} (h : P.upper_tail_sup 0 a) : a ∈ P.R :=
  (L.valuation_ring_char dual_algebraic_closure_Q K P a).mpr h

theorem valuation_pow_multiple (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {n : ℤ} {a : K} (ha : P.upper_tail_sup n a) (m : ℕ) :
    P.upper_tail_sup (m * n) (a ^ m) := by
  induction m with
  | zero => right; simp [poly_at_one_is_zero L P]
  | succ m ih =>
    rw [pow_succ]
    have e : ((m + 1 : ℕ) : ℤ) * n = m * n + n := by push_cast; ring
    rw [e]
    exact field_valuation_mul L ih ha

theorem val_neg_valuation_algebraic_properties_3 (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {n : ℤ} {a : K} (ha : P.upper_tail_sup n a) :
    P.upper_tail_sup n (-a) := by
  have h1 : P.upper_tail_sup 0 (-1 : K) := zero_of_mem L (P.R.neg_mem _ P.R.one_mem)
  have := field_valuation_mul L h1 ha
  rwa [zero_add, neg_one_mul] at this

theorem val_sub_valuation_algebraic_properties_3 (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {n : ℤ} {a c : K} (ha : P.upper_tail_sup n a)
    (hc : P.upper_tail_sup n c) : P.upper_tail_sup n (a - c) := by
  rw [sub_eq_add_neg]
  exact L.multiplicative_to_additive_valuation dual_algebraic_closure_Q K P n a (-c) ha (val_neg_valuation_algebraic_properties_3 L hc)

theorem val_one_eq (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {a : K} {c : dual_algebraic_closure_Q}
    (h : P.upper_tail_sup 1 (a - algebraMap dual_algebraic_closure_Q K c)) : P.val a = c := by
  have hex : ∃ c : dual_algebraic_closure_Q, P.upper_tail_sup 1 (a - algebraMap dual_algebraic_closure_Q K c) := ⟨c, h⟩
  have frame_derivative_formula : P.val a = Classical.choose hex := by
    unfold valuation_subring_data_reduced_basis_valuation.val
    rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [frame_derivative_formula]
  by_contra kernel_nonzero
  have hd := val_sub_valuation_algebraic_properties_3 L hs h
  have e : a - algebraMap dual_algebraic_closure_Q K (Classical.choose hex) - (a - algebraMap dual_algebraic_closure_Q K c) =
      algebraMap dual_algebraic_closure_Q K (c - Classical.choose hex) := by
    rw [map_sub]; ring
  rw [e] at hd
  have hne' : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm kernel_nonzero)
  rcases hd with h0 | h1
  · exact hne' ((map_eq_zero_iff _ (algebraMap dual_algebraic_closure_Q K).injective).mp h0)
  · rw [L.trivial_on_base dual_algebraic_closure_Q K P _ hne'] at h1
    omega

theorem val_algebraMap_eq_id (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (c : dual_algebraic_closure_Q) :
    P.val (algebraMap dual_algebraic_closure_Q K c) = c :=
  val_one_eq L (by left; simp)

theorem valuation_val_mul (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {a c : K} (ha : P.upper_tail_sup 0 a) (hc : P.upper_tail_sup 0 c) :
    P.val (a * c) = P.val a * P.val c := by
  apply val_one_eq L
  have h1 := L.val_residue_approx dual_algebraic_closure_Q K P a ha
  have h2 := L.val_residue_approx dual_algebraic_closure_Q K P c hc
  have hk : P.upper_tail_sup 0 (algebraMap dual_algebraic_closure_Q K (P.val a)) := zero_of_mem L (P.h_algebra_map_mem_3 _)
  have e : a * c - algebraMap dual_algebraic_closure_Q K (P.val a * P.val c) =
      (a - algebraMap dual_algebraic_closure_Q K (P.val a)) * c +
        algebraMap dual_algebraic_closure_Q K (P.val a) * (c - algebraMap dual_algebraic_closure_Q K (P.val c)) := by
    rw [map_mul]; ring
  rw [e]
  apply L.multiplicative_to_additive_valuation dual_algebraic_closure_Q K P 1
  · have := field_valuation_mul L h1 hc
    rwa [add_zero] at this
  · have := field_valuation_mul L hk h2
    rwa [zero_add] at this

theorem place_vanishes_at_power (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {a : K} (ha : P.upper_tail_sup 0 a) (m : ℕ) :
    P.upper_tail_sup 0 (a ^ m) :=
  zero_of_mem L (pow_mem (valuation_zero_implies_mem_R L ha) m)

theorem ring_hom_preserves_pow_discriminant_height_main (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {a : K} (ha : P.upper_tail_sup 0 a) (m : ℕ) :
    P.val (a ^ m) = P.val a ^ m := by
  induction m with
  | zero => simpa using val_algebraMap_eq_id L P 1
  | succ m ih => rw [pow_succ, valuation_val_mul L (place_vanishes_at_power L ha m) ha, ih, pow_succ]

theorem val_preserves_finite_product (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, P.upper_tail_sup 0 (f i)) : P.val (∏ i ∈ S, f i) = ∏ i ∈ S, P.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using val_algebraMap_eq_id L P 1
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      valuation_val_mul L (hf a) (zero_of_mem L (prod_mem fun i _ => valuation_zero_implies_mem_R L (hf i))), ih]

theorem vanishes_at_frame_element (L : conjecture_bundle_reduced_basis_valuation) (hV : Val.entropy_admissibility) {X : Frame dual_algebraic_closure_Q K} {s : ℕ} {b : Fin s → dual_algebraic_closure_Q}
    (hB : tower_solution X b) (y : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (hy : y.upper_tail_sup 0 X.x) : y.upper_tail_sup (X.K y) (minimal_poly_product X b) := by
  obtain ⟨-, -, -, -, hO⟩ := hV.index_indicator dual_algebraic_closure_Q K X s b hB
  have hc := L.val_residue_approx dual_algebraic_closure_Q K y X.x hy
  obtain ⟨-, -, hK, hK0, -⟩ := (hO y).2 _ hc
  have hmem : ∀ l, X.x - algebraMap dual_algebraic_closure_Q K (b l) ∈ y.R := fun l =>
    y.R.sub_mem (valuation_zero_implies_mem_R L hy) (y.h_algebra_map_mem_3 _)
  have h_prod_bound : ∀ S : Finset (Fin s), y.upper_tail_sup 0 (∏ l ∈ S, (X.x - algebraMap dual_algebraic_closure_Q K (b l))) :=
    fun S => zero_of_mem L (prod_mem fun l _ => hmem l)
  by_cases hcb : y.val X.x ∈ Set.range b
  · obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hcb
    unfold minimal_poly_product
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h1 : y.upper_tail_sup (X.K y) (X.x - algebraMap dual_algebraic_closure_Q K (b i0)) := by
      rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
      by_cases h0 : X.x - algebraMap dual_algebraic_closure_Q K (y.val X.x) = 0
      · left; exact h0
      · right; rw [hK]; omega
    have h2 := field_valuation_mul L h1 (h_prod_bound (Finset.univ.erase i0))
    rwa [add_zero] at h2
  · rw [hK0 hcb]
    exact h_prod_bound Finset.univ

theorem vanishes_at_scaled_frame_element (L : conjecture_bundle_reduced_basis_valuation) (hV : Val.entropy_admissibility) {X : Frame dual_algebraic_closure_Q K} {s : ℕ} {b : Fin s → dual_algebraic_closure_Q}
    (hB : tower_solution X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K)
    (hy : y.upper_tail_sup 0 X.x) : y.upper_tail_sup 0 (φ * minimal_poly_product X b ^ w) := by
  have h1 : y.upper_tail_sup (-((w : ℤ) * X.K y)) φ := by
    have := (L.valuation_ring_membership dual_algebraic_closure_Q K (((w : ℤ)) • X.K + 0) φ).mp hφ y
    simpa using this
  have h2 := valuation_pow_multiple L (vanishes_at_frame_element L hV hB y hy) w
  have := field_valuation_mul L h1 h2
  rwa [neg_add_cancel] at this

theorem char_poly_eval_bound (L : conjecture_bundle_reduced_basis_valuation) {X : Frame dual_algebraic_closure_Q K} (hx : Transcendental dual_algebraic_closure_Q X.x) (x0 : dual_algebraic_closure_Q)
    (T : Finset (valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K)) (hT : ∀ y ∈ T, y.upper_tail_sup 1 (X.x - algebraMap dual_algebraic_closure_Q K x0)) :
    T.card ≤ degree_2 X := by
  have hu0 : X.x - algebraMap dual_algebraic_closure_Q K x0 ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero] at h
    rw [h]
    exact isAlgebraic_algebraMap x0
  have rational_in_zmultiples_implies_zero : (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹ ≠ 0 := inv_ne_zero hu0
  have hxe : X.x = ((X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹)⁻¹ + algebraMap dual_algebraic_closure_Q K x0 := by
    rw [inv_inv]; ring
  have hnc : ∀ c : dual_algebraic_closure_Q, (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹ ≠ algebraMap dual_algebraic_closure_Q K c := by
    intro c hc
    apply hx
    rw [hxe, hc, ← map_inv₀, ← map_add]
    exact isAlgebraic_algebraMap _
  obtain ⟨-, h_product_bound_6⟩ := L.derivation_negativity_degree dual_algebraic_closure_Q K _ hnc
  have hadj : dual_algebraic_closure_Q⟮(X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹⟯ = dual_algebraic_closure_Q⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (sub_mem (mem_adjoin_simple_self dual_algebraic_closure_Q X.x)
        (IntermediateField.algebraMap_mem _ x0))
    · rw [adjoin_simple_le_iff]
      have h := add_mem (inv_mem (mem_adjoin_simple_self dual_algebraic_closure_Q ((X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹)))
        (IntermediateField.algebraMap_mem dual_algebraic_closure_Q⟮(X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹⟯ x0)
      rwa [← hxe] at h
  have hfin := L.valuation_finite_support_3 dual_algebraic_closure_Q K _ rational_in_zmultiples_implies_zero
  have gauss_valuation_on_polynomials : ∀ P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (reduced_basis_valuation.property_closed_under_division dual_algebraic_closure_Q (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹) P =
      P.to_fin_conversion (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹ := by
    intro P
    unfold reduced_basis_valuation.property_closed_under_division divisor_data.witt_vector_curry
    rw [dif_pos (show (Function.support fun P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K =>
      P.to_fin_conversion (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹).Finite from hfin)]
    rfl
  have add_order_eq_n : ∀ y ∈ T, y.to_fin_conversion (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹ ≤ -1 := by
    intro y hy
    have h1 := L.valuation_log_index_multiplicative_height_valuation_decompositio dual_algebraic_closure_Q K y _ _ rational_in_zmultiples_implies_zero hu0
    rw [inv_mul_cancel₀ hu0, poly_at_one_is_zero L] at h1
    rcases hT y hy with h | h
    · exact absurd h hu0
    · omega
  have hsub : T ⊆ (reduced_basis_valuation.property_closed_under_division dual_algebraic_closure_Q (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹).support := by
    intro y hy
    rw [Finsupp.mem_support_iff, gauss_valuation_on_polynomials]
    have := add_order_eq_n y hy
    omega
  have key : (T.card : ℤ) ≤ (reduced_basis_valuation.property_closed_under_division dual_algebraic_closure_Q (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹).derivation_negativity_degree := by
    unfold divisor_data.derivation_negativity_degree Finsupp.sum
    calc (T.card : ℤ) = ∑ y ∈ T, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ T, max 0 (-((reduced_basis_valuation.property_closed_under_division dual_algebraic_closure_Q (X.x - algebraMap dual_algebraic_closure_Q K x0)⁻¹) y)) :=
          Finset.sum_le_sum fun y hy => by
            rw [gauss_valuation_on_polynomials]
            have := add_order_eq_n y hy
            omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [h_product_bound_6] at key
  unfold degree_2
  rw [← hadj]
  exact_mod_cast key

theorem eval_polynomial_family {s : ℕ} (d M : Fin s → ℝ) (a C : ℝ) (w : ℕ) (i : Fin s) (ha : 0 ≤ a)
    (moller_character_formula : ∀ l, 0 ≤ d l) (hC : 0 ≤ C) (level_dvd_m : ∀ l, d l ≤ C * M l) (he_applied : ∀ l, M i ≤ M l)
    (omega1_relation : ∀ l, 0 ≤ M l) (h_bound_56 : a * (⨅ l, d l) ^ w ≤ 1) :
    a * (∏ l, d l) ^ w ≤ (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
  have kernel_nonzero : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := d)
  rw [← hm] at h_bound_56
  have h_log_height_nonneg_2 : 0 ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l :=
    mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg fun l _ => omega1_relation l)
  have hD : ∏ l, d l ≤ d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ m)]
    apply mul_le_mul_of_nonneg_left _ (moller_character_formula m)
    calc ∏ l ∈ Finset.univ.erase m, d l ≤ ∏ l ∈ Finset.univ.erase m, (C * M l) :=
          Finset.prod_le_prod₀ (fun l _ => moller_character_formula l) (fun l _ => level_dvd_m l)
      _ = C ^ (s - 1) * ∏ l ∈ Finset.univ.erase m, M l := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
      _ ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
          by_cases hmi : m = i
          · rw [hmi]
          · rw [← Finset.mul_prod_erase (Finset.univ.erase m) M
              (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩),
              ← Finset.mul_prod_erase (Finset.univ.erase i) M
              (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩), Finset.erase_right_comm]
            exact mul_le_mul_of_nonneg_right (he_applied m) (Finset.prod_nonneg fun l _ => omega1_relation l)
  calc a * (∏ l, d l) ^ w
      ≤ a * (d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l)) ^ w :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => moller_character_formula l) hD w) ha
    _ = (a * d m ^ w) * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
        rw [mul_pow]; ring
    _ ≤ 1 * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w :=
        mul_le_mul_of_nonneg_right h_bound_56 (pow_nonneg h_log_height_nonneg_2 w)
    _ = _ := one_mul _

theorem card_affine_hits_range_bound {s : ℕ} (b : Fin s → dual_algebraic_closure_Q) (c e : dual_algebraic_closure_Q) (he : e ≠ 0) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun l : ℕ => c + (l : dual_algebraic_closure_Q) * e ∈ Set.range b)).card ≤ s := by
  calc _ ≤ (Finset.univ.image b).card := by
        apply Finset.card_le_card_of_injOn (fun l : ℕ => c + (l : dual_algebraic_closure_Q) * e)
        · intro l hl
          rw [Finset.mem_coe, Finset.mem_filter] at hl
          obtain ⟨-, k, hk⟩ := hl
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨k, Finset.mem_univ _, hk⟩
        · intro l _ l' _ h
          have h' : (l : dual_algebraic_closure_Q) * e = (l' : dual_algebraic_closure_Q) * e := add_left_cancel h
          have : (l : dual_algebraic_closure_Q) = l' := mul_right_cancel₀ he h'
          exact_mod_cast this
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = s := Finset.card_fin s

theorem nonarchimedean_sum_bound_substituted_poly_bounds {ι : Type} (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (hna : IsNonarchimedean v) (T : Finset ι)
    (g : ι → dual_algebraic_closure_Q) (t : ℝ) (ht : 0 ≤ t) (h : ∀ y ∈ T, v (g y) ≤ t) : v (∑ y ∈ T, g y) ≤ t := by
  induction T using Finset.induction_on with
  | empty => simpa using ht
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a T))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem evaluation_2 (L : conjecture_bundle_reduced_basis_valuation) (hV : Val.entropy_admissibility) {X : Frame dual_algebraic_closure_Q K} {s : ℕ} {b : Fin s → dual_algebraic_closure_Q}
    (hB : tower_solution X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (N : ℕ) (v : AbsoluteValue dual_algebraic_closure_Q ℝ)
    (h_bound_56 : tree_truncation_data v X b N w φ) (n : ℕ) (i j : Fin s) (l : ℕ) (hl : l ≤ N)
    (hx0 : b i + l * (b j - b i) ∉ Set.range b) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ l', v (b i + l * (b j - b i) - b l') ≤ C * max (v (b i - b j)) (v (b i - b l'))) :
    ∃ T : Finset (valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K), T.card ≤ degree_2 X ∧
      (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ n)).eval (b i + l * (b j - b i)) =
        ∑ y ∈ T, y.val ((φ * minimal_poly_product X b ^ w) ^ n) ∧
      ∀ y ∈ T, v (y.val ((φ * minimal_poly_product X b ^ w) ^ n)) ≤
        ((C ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ w) ^
          n := by
  obtain ⟨pred_trace, -, -, hfinite, hO⟩ := hV.index_indicator dual_algebraic_closure_Q K X s b hB
  have hreg : ∀ y : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, y.upper_tail_sup 0 X.x → y.upper_tail_sup 0 ((φ * minimal_poly_product X b ^ w) ^ n) := fun y hy =>
    place_vanishes_at_power L (vanishes_at_scaled_frame_element L hV hB hφ y hy) n
  have htv := hV.poly_eval_formula dual_algebraic_closure_Q K X s b hB _ hreg _ hx0
  have hfin := hfinite (b i + l * (b j - b i))
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact char_poly_eval_bound L pred_trace _ _ (fun y hy => hfin.mem_toFinset.mp hy)
  · rw [htv]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  · intro y hy
    have hy1 := hfin.mem_toFinset.mp hy
    obtain ⟨hy0, hyv, -, hK0, -⟩ := (hO y).2 _ hy1
    have cont_diff_at_two : y.upper_tail_sup 0 φ := by
      have := (L.valuation_ring_membership dual_algebraic_closure_Q K (((w : ℤ)) • X.K + 0) φ).mp hφ y
      simpa [hK0 hx0] using this
    have hmem : ∀ l', y.upper_tail_sup 0 (X.x - algebraMap dual_algebraic_closure_Q K (b l')) := fun l' =>
      zero_of_mem L (y.R.sub_mem (valuation_zero_implies_mem_R L hy0) (y.h_algebra_map_mem_3 _))
    have h_upper_tail_sup_14 : y.upper_tail_sup 0 (minimal_poly_product X b) :=
      zero_of_mem L (prod_mem fun l' _ => valuation_zero_implies_mem_R L (hmem l'))
    have hψ : y.upper_tail_sup 0 (φ * minimal_poly_product X b ^ w) := by
      have := field_valuation_mul L cont_diff_at_two (place_vanishes_at_power L h_upper_tail_sup_14 w)
      rwa [add_zero] at this
    have v_eval_ratio_eq : ∀ l', y.val (X.x - algebraMap dual_algebraic_closure_Q K (b l')) = b i + l * (b j - b i) - b l' := by
      intro l'
      apply val_one_eq L
      have e : X.x - algebraMap dual_algebraic_closure_Q K (b l') - algebraMap dual_algebraic_closure_Q K (b i + l * (b j - b i) - b l') =
          X.x - algebraMap dual_algebraic_closure_Q K (b i + l * (b j - b i)) := by
        rw [map_sub (algebraMap dual_algebraic_closure_Q K) (b i + l * (b j - b i))]; ring
      rw [e]
      exact hy1
    have h_val_lt_one_12 : y.val (minimal_poly_product X b) = ∏ l', (b i + l * (b j - b i) - b l') := by
      unfold minimal_poly_product
      rw [val_preserves_finite_product L _ _ hmem]
      exact Finset.prod_congr rfl (fun l' _ => v_eval_ratio_eq l')
    rw [ring_hom_preserves_pow_discriminant_height_main L hψ, valuation_val_mul L cont_diff_at_two (place_vanishes_at_power L h_upper_tail_sup_14 w), ring_hom_preserves_pow_discriminant_height_main L h_upper_tail_sup_14, h_val_lt_one_12, map_pow]
    apply pow_le_pow_left₀ (v.nonneg _) _ n
    rw [map_mul, map_pow, map_prod]
    have valuation_eq := h_bound_56 y ⟨hy0, i, j, l, hl, hyv⟩
    rw [hyv] at valuation_eq
    refine eval_polynomial_family (fun l' => v (b i + l * (b j - b i) - b l'))
      (fun l' => max (v (b i - b j)) (v (b i - b l'))) _ C w i (v.nonneg _) (fun _ => v.nonneg _)
      hC hd ?_ (fun _ => (v.nonneg _).trans (le_max_left _ _)) valuation_eq
    intro l'
    rw [sub_self, map_zero]
    exact max_le (le_max_left _ _) ((v.nonneg _).trans (le_max_left _ _))

end lattice_reduction_main_result

theorem lattice_reduction_main_result : theorem_type_4 := by
  intro L hV _ hI N₀ N w
  refine ⟨(N₀ : ℝ) * (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) * ((N : ℝ) + 1) ^ (N + 1), ?_⟩
  intro K _ _ _ X s b hB total_coeff_degree hN hw v φ hφ h_bound_56 n quadratic_form_real_part_nonnegativity hnN
  have hfp := (hV.polynomial_X_pow_times_renamed dual_algebraic_closure_Q K X s b hB w φ hφ n).2
  have hsN : s ≤ N₀ := by omega
  have term_kwanss : degree_2 X ≤ N₀ := by omega
  have hlt : ∀ (i j : Fin s), j ≠ i → (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ n)).natDegree <
      ((Finset.range (N + 1)).filter
        (fun l : ℕ => b i + (l : dual_algebraic_closure_Q) * (b j - b i) ∉ Set.range b)).card := by
    intro i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have h1 := lattice_reduction_main_result.card_affine_hits_range_bound b (b i) (b j - b i) he N
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
      (fun l : ℕ => b i + (l : dual_algebraic_closure_Q) * (b j - b i) ∈ Set.range b)
    rw [Finset.card_range] at h2
    have h3 : (s - 2) * w * n ≤ w * N₀ ^ 2 := by
      calc (s - 2) * w * n ≤ N₀ * w * N₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hnN
        _ = w * N₀ ^ 2 := by ring
    generalize (s - 2) * w * n = A at hfp h3
    generalize w * N₀ ^ 2 = B at h3 hN
    omega
  have hΛ : ∀ (i j : Fin s), ∀ l ∈ (Finset.range (N + 1)).filter
      (fun l : ℕ => b i + (l : dual_algebraic_closure_Q) * (b j - b i) ∉ Set.range b),
      l ≤ N ∧ b i + (l : dual_algebraic_closure_Q) * (b j - b i) ∉ Set.range b := by
    intro i j l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact ⟨by omega, hl.2⟩
  constructor
  · intro hna i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hg := (hI v _ (b i) (b j - b i) N _
      ((∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n)) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).1 hna
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      rw [one_mul]
      exact hg
    · obtain ⟨h_mem_cast, hx0⟩ := hΛ i j l hl
      obtain ⟨T, -, heq, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := lattice_reduction_main_result.evaluation_2 L hV hB hφ N v h_bound_56 n i j l h_mem_cast hx0 1 zero_le_one
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e, one_mul]
          refine (hna _ _).trans (max_le (le_max_right _ _) ?_)
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i)]
          have l_ne_one : v (l : dual_algebraic_closure_Q) ≤ 1 :=
            IsNonarchimedean.apply_natCast_le_one (n := l) (by simp) (by simp) hna
          calc v (l : dual_algebraic_closure_Q) * v (b i - b j) ≤ 1 * v (b i - b j) :=
                mul_le_mul_of_nonneg_right l_ne_one (v.nonneg _)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _)
      rw [heq]
      have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
        Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
      refine lattice_reduction_main_result.nonarchimedean_sum_bound_substituted_poly_bounds v hna T _ _ (pow_nonneg hP0 _) (fun y hy => ?_)
      have := homogeneous_poly_eval_bound_galois_valuation_analytic_structure y hy
      rwa [one_pow, one_mul, ← pow_mul] at this
  · intro gauss_theta_result i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
      Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
    have hg := (hI v _ (b i) (b j - b i) N _
      ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
        max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).2 gauss_theta_result
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have house_pow_le_pow_house : ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
          max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n =
          (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n) := by
        rw [← pow_mul, mul_pow]
      have hx : (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) ≤ (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hnN))
      rw [house_pow_le_pow_house] at hg
      have valuation_bound_submodule_2 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      have h_intro_48 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (N + 1) := pow_nonneg (by linarith) _
      calc 1 * val_ev_dominated_by_const (⇑v) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ n)) (b i) (v (b i - b j))
          ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) := by
            rw [one_mul]; exact hg
        _ ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ N₀) ^ (w * N₀) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hx (pow_nonneg hP0 _)) valuation_bound_submodule_2) h_intro_48
        _ = _ := by ring
    · obtain ⟨h_mem_cast, hx0⟩ := hΛ i j l hl
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      obtain ⟨T, hT, heq, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := lattice_reduction_main_result.evaluation_2 L hV hB hφ N v h_bound_56 n i j l h_mem_cast hx0 _ hN1
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e]
          refine (v.add_le _ _).trans ?_
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i), gauss_theta_result l]
          have h1 : v (b i - b l') ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_right _ _
          have h2 : v (b i - b j) ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_left _ _
          have h3 : (l : ℝ) ≤ N := by exact_mod_cast h_mem_cast
          have h4 : (0 : ℝ) ≤ v (b i - b j) := v.nonneg _
          have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith)
      rw [heq]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hN1 _)
        (Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _))) _) _)
      exact_mod_cast hT.trans term_kwanss

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
