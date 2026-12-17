import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open Polynomial IntermediateField

section step_function_structure_matrix_step_filtration_foundations

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem valuation_subtraction_equal (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {n : ℤ} {a b : F}
    (h : P.upper_tail_sup n (a - b)) (hb : b ≠ 0) (number_field_height_bound_main : P.to_fin_conversion b < n) : a ≠ 0 ∧ P.to_fin_conversion a = P.to_fin_conversion b := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hb (neg_eq_zero.mp h)
    · rw [P.valuation_neg_symmetry hM] at h
      omega
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : P.upper_tail_sup (P.to_fin_conversion b + 1) a := Or.inr (by omega)
    have h2 : P.upper_tail_sup (P.to_fin_conversion b + 1) (a - b) := P.val_mono_valuation_algebraic_properties_3 (by omega) h
    have h3 := P.val_sub_valuation_algebraic_properties_3 hM hA h1 h2
    rw [sub_sub_cancel] at h3
    rcases h3 with h3 | h3
    · exact hb h3
    · omega
  · have h1 : P.upper_tail_sup (P.to_fin_conversion b) (a - b) := P.val_mono_valuation_algebraic_properties_3 number_field_height_bound_main.le h
    have h2 := hA k F P (P.to_fin_conversion b) _ _ h1 (Or.inr le_rfl)
    rw [sub_add_cancel] at h2
    exact (P.iff_le_valuation ha).mp h2

private theorem valuation_product_equals_sum (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : P.to_fin_conversion (∏ i ∈ s, x i) = ∑ i ∈ s, P.to_fin_conversion (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.height_one_valuation_one hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k F P _ _ (hx j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

private theorem valuation_separating_element_reduced_basis_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation)
    (hW : weak_approximation_existence) (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (Q : valuation_subring_data_reduced_basis_valuation k F) :
    ∃ π : F, π ≠ 0 ∧ Q.to_fin_conversion π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.to_fin_conversion π = 0 := by
  obtain ⟨π, hπ⟩ := hW k F (insert Q S) (fun R => if R = Q then R.frame_K_of_other_place else 1)
    (fun R => if R = Q then 2 else 1)
  have hQ := hπ Q (Finset.mem_insert_self Q S)
  simp only [↓reduceIte] at hQ
  have embed_extended_into_augmented := Q.valuation_uniformizer_val hP
  obtain ⟨pi_ne_zero_2, h_pi_6⟩ := valuation_subtraction_equal hM hA Q hQ (Q.valuation_uniformizer_is_nonzero hP) (by omega)
  refine ⟨π, pi_ne_zero_2, h_pi_6.trans embed_extended_into_augmented, fun Q' hQ' kernel_nonzero => ?_⟩
  have h := hπ Q' (Finset.mem_insert_of_mem hQ')
  simp only [kernel_nonzero, ↓reduceIte] at h
  have h1 := Q'.height_one_valuation_one hM
  rw [(valuation_subtraction_equal hM hA Q' h one_ne_zero (by omega)).2, h1]

private theorem valuation_ring_uniqueness (hM : valuation_multiplicative_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) (W : ValuationSubring F) (hle : P.R ≤ W) (hW : W ≠ ⊤) : W = P.R := by
  by_contra kernel_nonzero
  obtain ⟨a, a_not_mem_w, h_in_annihilator⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm kernel_nonzero))
  have ha0 : a ≠ 0 := fun h => h_in_annihilator (h ▸ P.R.zero_mem)
  have h_base_change_neg : P.to_fin_conversion a < 0 := by
    have h := (hR k F P a).not.mp h_in_annihilator
    simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, not_or, not_le] at h
    exact h.2
  have height_eq_one_when_in_ring : P.to_fin_conversion P.frame_K_of_other_place = 1 := P.valuation_uniformizer_val hP
  have height_of_finite_family_nonneg : P.frame_K_of_other_place ≠ 0 := P.valuation_uniformizer_is_nonzero hP
  have hmem : ∀ x : F, x ≠ 0 → 0 ≤ P.to_fin_conversion x → x ∈ P.R :=
    fun x _ h => (hR k F P x).mpr (Or.inr h)
  have h_uniformizer_mem : ∀ n : ℕ, P.frame_K_of_other_place ^ n ∈ P.R := fun n =>
    hmem _ (pow_ne_zero _ height_of_finite_family_nonneg) (by rw [P.valuation_nat_pow_scales hM height_of_finite_family_nonneg, height_eq_one_when_in_ring]; positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -P.to_fin_conversion a := ⟨(-P.to_fin_conversion a).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hu0 : a * P.frame_K_of_other_place ^ (m + 1) ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ height_of_finite_family_nonneg)
  have height_bounded_of_strict : P.to_fin_conversion (a * P.frame_K_of_other_place ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ ha0 (pow_ne_zero _ height_of_finite_family_nonneg), P.valuation_nat_pow_scales hM height_of_finite_family_nonneg, height_eq_one_when_in_ring]
    omega
  have u_inv_in_o : (a * P.frame_K_of_other_place ^ (m + 1))⁻¹ ∈ P.R :=
    hmem _ (inv_ne_zero hu0) (by rw [P.valuation_inv_negates hM hu0, height_bounded_of_strict]; simp)
  have h_smooth_scale_invariant : P.frame_K_of_other_place⁻¹ ∈ W := by
    have h : P.frame_K_of_other_place⁻¹ = a * P.frame_K_of_other_place ^ m * (a * P.frame_K_of_other_place ^ (m + 1))⁻¹ := by
      field_simp
      ring
    rw [h]
    exact mul_mem (mul_mem a_not_mem_w (hle (h_uniformizer_mem _))) (hle u_inv_in_o)
  apply hW
  rw [eq_top_iff]
  intro b _
  by_cases corollary_Q : b = 0
  · rw [corollary_Q]
    exact W.zero_mem
  by_cases h_approximation_9 : 0 ≤ P.to_fin_conversion b
  · exact hle (hmem b corollary_Q h_approximation_9)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -P.to_fin_conversion b := ⟨(-P.to_fin_conversion b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbt : b * P.frame_K_of_other_place ^ j ∈ P.R :=
    hmem _ (mul_ne_zero corollary_Q (pow_ne_zero _ height_of_finite_family_nonneg))
      (by rw [hM k F P _ _ corollary_Q (pow_ne_zero _ height_of_finite_family_nonneg), P.valuation_nat_pow_scales hM height_of_finite_family_nonneg, height_eq_one_when_in_ring]; omega)
  have h : b = b * P.frame_K_of_other_place ^ j * P.frame_K_of_other_place⁻¹ ^ j := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg, one_pow, mul_one]
  rw [h]
  exact mul_mem (hle hbt) (pow_mem h_smooth_scale_invariant j)

end step_function_structure_matrix_step_filtration_foundations

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E]

omit [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E] in
private theorem valuation_ring_restriction_equiv {P : valuation_subring_data_reduced_basis_valuation k F} {Q : valuation_subring_data_reduced_basis_valuation k E} (hQ : Q.restrict_2 F = P) (a : F) :
    a ∈ P.R ↔ algebraMap F E a ∈ Q.R := by
  subst hQ
  exact ValuationSubring.mem_comap

omit [alg_closed_char_zero_with_transcendental_ext k E] in
private theorem integral_subalgebra_monotone (hM : valuation_multiplicative_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) [Algebra P.R E] [IsScalarTower P.R F E] (f : E)
    (hf : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P → f ∈ Q.R) : IsIntegral P.R f := by
  by_contra hfi
  have h_exists_24 : f ∉ (integralClosure P.R E).toSubring := fun h => hfi h
  obtain ⟨V, h_quad_relation, h_f_property⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h_exists_24
  have h_zero_locus_prop : ∀ a : F, a ∈ P.R → algebraMap F E a ∈ V := by
    intro a ha
    apply h_quad_relation
    have h : algebraMap F E a = algebraMap P.R E ⟨a, ha⟩ := by
      rw [IsScalarTower.algebraMap_apply P.R F E]
      rfl
    rw [h]
    exact isIntegral_algebraMap
  let Q : valuation_subring_data_reduced_basis_valuation k E :=
    { R := V
      h_algebra_map_mem_3 := fun c => by
        rw [IsScalarTower.algebraMap_apply k F E]
        exact h_zero_locus_prop _ (P.h_algebra_map_mem_3 c)
      ne_top := fun h => h_f_property (h ▸ ValuationSubring.mem_top f) }
  have hQ : Q.restrict_2 F = P := by
    apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
    exact valuation_ring_uniqueness hM hR hP P _
      (fun a ha => ValuationSubring.mem_comap.mpr (h_zero_locus_prop a ha)) (R_comap_ne_top Q)
  exact h_f_property (hf Q hQ)

private theorem norm_valuation_nonneg (hM : valuation_multiplicative_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation)
    (h_o_exists : valuation_compatibility_with_extension) (P : valuation_subring_data_reduced_basis_valuation k F) {f : E} (rational_in_zmultiples_implies_zero : f ≠ 0)
    (hf : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P → f ∈ Q.R) :
    0 ≤ P.to_fin_conversion (Algebra.norm F f) ∧
      ∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P → 0 < Q.to_fin_conversion f → 0 < P.to_fin_conversion (Algebra.norm F f) := by
  let : Algebra P.R E := ((algebraMap F E).comp (algebraMap P.R F)).toAlgebra
  have : IsScalarTower P.R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsIntegral P.R f := integral_subalgebra_monotone hM hR hP P f hf
  have hxF : IsIntegral F f := hx.tower_top
  have exists_orthogonal_nilpotent_element : minpoly F f = (minpoly P.R f).map (algebraMap P.R F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hx
  have hcoeff : (minpoly F f).coeff 0 = algebraMap P.R F ((minpoly P.R f).coeff 0) := by
    rw [exists_orthogonal_nilpotent_element, Polynomial.coeff_map]
  set c : F := algebraMap P.R F ((minpoly P.R f).coeff 0) with hc
  have hc0 : c ≠ 0 := by rw [← hcoeff]; exact minpoly.coeff_zero_ne_zero hxF rational_in_zmultiples_implies_zero
  have hnorm : Algebra.norm F f =
      ((-1) ^ (minpoly F f).natDegree * c) ^ Module.finrank F⟮f⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hxF,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hxF, minpoly_gen,
      adjoin.powerBasis_dim, hcoeff]
  have hm : 0 < Module.finrank F⟮f⟯ E := Module.finrank_pos
  have bounded_dep_constant : ((-1 : F) ^ (minpoly F f).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have add_order_eq_n : P.to_fin_conversion (Algebra.norm F f) = (Module.finrank F⟮f⟯ E : ℤ) * P.to_fin_conversion c := by
    rw [hnorm, P.valuation_nat_pow_scales hM (mul_ne_zero bounded_dep_constant hc0), hM k F P _ _ bounded_dep_constant hc0,
      P.valuation_nat_pow_scales hM (neg_ne_zero.mpr one_ne_zero), P.valuation_neg_one_eq_zero hM]
    ring
  have hcR : c ∈ P.R := ((minpoly P.R f).coeff 0).2
  have h_submodule_base_nonneg : 0 ≤ P.to_fin_conversion c := ((hR k F P c).mp hcR).resolve_left hc0
  refine ⟨by rw [add_order_eq_n]; positivity, fun Q hQ hpos => ?_⟩
  set g : E := aeval f (minpoly P.R f).divX with hg
  have heq : f * g + algebraMap F E c = 0 := by
    have h := minpoly.aeval P.R f
    rw [← X_mul_divX_add (minpoly P.R f), map_add, map_mul, aeval_X, aeval_C,
      IsScalarTower.algebraMap_apply P.R F E] at h
    exact h
  have h_g_le_n_2 : g ∈ Q.R := by
    rw [hg, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P.R F E]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact (valuation_ring_restriction_equiv hQ _).mp ((minpoly P.R f).divX.coeff i).2
    · exact hf Q hQ
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at heq
    exact hc0 heq
  have h_g_nonneg : 0 ≤ Q.to_fin_conversion g := ((hR k E Q g).mp h_g_le_n_2).resolve_left hg0
  have h_ce_upper : algebraMap F E c = -(f * g) := by linear_combination heq
  have h1 : Q.to_fin_conversion (algebraMap F E c) = Q.to_fin_conversion f + Q.to_fin_conversion g := by
    rw [h_ce_upper, Q.valuation_neg_symmetry hM, hM k E Q f g rational_in_zmultiples_implies_zero hg0]
  have h2 : Q.to_fin_conversion (algebraMap F E c) = (Q.restricted_degree F : ℤ) * P.to_fin_conversion c := by
    rw [h_o_exists k F E Q c hc0, hQ]
  have hcpos : 0 < P.to_fin_conversion c := by
    rcases h_submodule_base_nonneg.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at h2
      omega
  rw [add_order_eq_n]
  positivity

end Ext

theorem valuation_ring_main_result : prop_j_integral_closure_via_valuations := by
  intro hSR h_o_exists _ hM hA _ hR hP _ hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  refine ⟨S, hS, ?_⟩
  have h_levitation : ∀ x y : E, x ≠ 0 → y ≠ 0 → P.to_fin_conversion (Algebra.norm F (x * y)) =
      P.to_fin_conversion (Algebra.norm F x) + P.to_fin_conversion (Algebra.norm F y) := fun x y hx hy => by
    rw [map_mul]
    exact hM k F P _ _ (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
  have h_inv_weight_norm : ∀ x : E, Algebra.norm F x⁻¹ = (Algebra.norm F x)⁻¹ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have submodule_base_change_3 : ∀ (x : E) (n : ℤ), x ≠ 0 → P.to_fin_conversion (Algebra.norm F (x ^ n)) =
      n * P.to_fin_conversion (Algebra.norm F x) := fun x n hx => by
    rw [map_zpow' (Algebra.norm F) h_inv_weight_norm, P.valuation_int_pow_scales hM (Algebra.norm_ne_zero_iff.mpr hx)]
  have hreg : ∀ g : E, (∀ Q ∈ S, 0 ≤ Q.to_fin_conversion g) → ∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P → g ∈ Q.R :=
    fun g h Q hQ => (hR k E Q g).2 (Or.inr (h Q ((hS Q).1 hQ)))
  have hunit : ∀ u : E, u ≠ 0 → (∀ Q ∈ S, Q.to_fin_conversion u = 0) → P.to_fin_conversion (Algebra.norm F u) = 0 := by
    intro u hu h
    have h1 := (norm_valuation_nonneg hM hR hP h_o_exists P hu
      (hreg u fun Q hQ => (h Q hQ).ge)).1
    have h2 := (norm_valuation_nonneg hM hR hP h_o_exists P (inv_ne_zero hu)
      (hreg u⁻¹ fun Q hQ => by rw [Q.valuation_inv_negates hM hu, h Q hQ]; rfl)).1
    rw [h_inv_weight_norm, P.valuation_inv_negates hM (Algebra.norm_ne_zero_iff.mpr hu)] at h2
    omega
  have hπ : ∀ Q ∈ S, ∃ π : E, π ≠ 0 ∧ Q.to_fin_conversion π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.to_fin_conversion π = 0 :=
    fun Q _ => valuation_separating_element_reduced_basis_valuation hM hA hP hW S Q
  choose! π pi_ne_zero_2 h_level_bound_2 h_sum_eq_17 using hπ
  have h_card_option_le : ∀ Q ∈ S, ∀ Q' ∈ S, Q'.to_fin_conversion (π Q) = if Q' = Q then 1 else 0 := by
    intro Q hQ Q' hQ'
    split_ifs with h
    · rw [h, h_level_bound_2 Q hQ]
    · exact h_sum_eq_17 Q hQ Q' hQ' h
  have hc1 : ∀ Q ∈ S, 1 ≤ P.to_fin_conversion (Algebra.norm F (π Q)) := by
    intro Q hQ
    have := (norm_valuation_nonneg hM hR hP h_o_exists P (pi_ne_zero_2 Q hQ)
      (hreg _ fun Q' hQ' => by rw [h_card_option_le Q hQ Q' hQ']; split_ifs <;> norm_num)).2 Q
      ((hS Q).2 hQ) (by rw [h_level_bound_2 Q hQ]; norm_num)
    omega
  have v_le_bound_expr : ∀ g : E, g ≠ 0 → P.to_fin_conversion (Algebra.norm F g) =
      ∑ Q ∈ S, Q.to_fin_conversion g * P.to_fin_conversion (Algebra.norm F (π Q)) := by
    intro g hg
    set w : E := ∏ Q ∈ S, π Q ^ Q.to_fin_conversion g with hw
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q hQ => zpow_ne_zero _ (pi_ne_zero_2 Q hQ)
    have aeval_x_in_q : ∀ Q' ∈ S, Q'.to_fin_conversion w = Q'.to_fin_conversion g := by
      intro Q' hQ'
      rw [hw, valuation_product_equals_sum hM Q' S _ fun Q hQ => zpow_ne_zero _ (pi_ne_zero_2 Q hQ)]
      rw [Finset.sum_eq_single Q']
      · rw [Q'.valuation_int_pow_scales hM (pi_ne_zero_2 Q' hQ'), h_level_bound_2 Q' hQ', mul_one]
      · intro Q hQ kernel_nonzero
        rw [Q'.valuation_int_pow_scales hM (pi_ne_zero_2 Q hQ), h_sum_eq_17 Q hQ Q' hQ' (Ne.symm kernel_nonzero), mul_zero]
      · intro h; exact absurd hQ' h
    have hu0 : g * w⁻¹ ≠ 0 := mul_ne_zero hg (inv_ne_zero hw0)
    have hu : P.to_fin_conversion (Algebra.norm F (g * w⁻¹)) = 0 := by
      refine hunit _ hu0 fun Q' hQ' => ?_
      rw [hM k E Q' _ _ hg (inv_ne_zero hw0), Q'.valuation_inv_negates hM hw0, aeval_x_in_q Q' hQ']
      ring
    have h_approx_bound_14 : P.to_fin_conversion (Algebra.norm F g) = P.to_fin_conversion (Algebra.norm F (g * w⁻¹ * w)) := by
      rw [inv_mul_cancel_right₀ hw0]
    rw [h_approx_bound_14, h_levitation _ _ hu0 hw0, hu, zero_add, hw, map_prod,
      valuation_product_equals_sum hM P S _ fun Q hQ => Algebra.norm_ne_zero_iff.mpr (zpow_ne_zero _ (pi_ne_zero_2 Q hQ))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact submodule_base_change_3 _ _ (pi_ne_zero_2 Q hQ)
  set t : F := P.frame_K_of_other_place with ht
  have height_eq_one_when_in_ring : P.to_fin_conversion t = 1 := P.valuation_uniformizer_val hP
  have height_of_finite_family_nonneg : t ≠ 0 := P.valuation_uniformizer_is_nonzero hP
  have h_subalgebra_incl : ∀ Q ∈ S, Q.to_fin_conversion (algebraMap F E t) = Q.restricted_degree F := by
    intro Q hQ
    rw [h_o_exists k F E Q t height_of_finite_family_nonneg, (hS Q).2 hQ, height_eq_one_when_in_ring, mul_one]
  have h_diff_det_hyp : ∀ Q ∈ S, 0 < Q.restricted_degree F := by
    intro Q hQ
    by_contra h0
    have k_nonneg : Q.restricted_degree F = 0 := by omega
    have add_order_eq_n : Q.to_fin_conversion (algebraMap F E t) = 0 := by rw [h_subalgebra_incl Q hQ, k_nonneg]; rfl
    have hmem : algebraMap F E t⁻¹ ∈ Q.R := by
      rw [map_inv₀]
      refine (hR k E Q _).2 (Or.inr ?_)
      rw [Q.valuation_inv_negates hM ((_root_.map_ne_zero _).mpr height_of_finite_family_nonneg), add_order_eq_n]; rfl
    have hP' := (hR k F P t⁻¹).1 ((valuation_ring_restriction_equiv ((hS Q).2 hQ) t⁻¹).2 hmem)
    rcases hP' with h | h
    · exact inv_ne_zero height_of_finite_family_nonneg h
    · rw [P.valuation_inv_negates hM height_of_finite_family_nonneg, height_eq_one_when_in_ring] at h; omega
  have total_coeff_degree := v_le_bound_expr (algebraMap F E t) ((_root_.map_ne_zero _).mpr height_of_finite_family_nonneg)
  rw [Algebra.norm_algebraMap, P.valuation_nat_pow_scales hM height_of_finite_family_nonneg, height_eq_one_when_in_ring, mul_one] at total_coeff_degree
  have hsum' : ∑ Q ∈ S, (Q.restricted_degree F : ℤ) * (P.to_fin_conversion (Algebra.norm F (π Q)) - 1) = 0 := by
    have h1 : ((∑ Q ∈ S, Q.restricted_degree F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by rw [hsum]
    push_cast at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h1, total_coeff_degree]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun Q hQ => by rw [h_subalgebra_incl Q hQ]
  have hc : ∀ Q ∈ S, P.to_fin_conversion (Algebra.norm F (π Q)) = 1 := by
    intro Q hQ
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ =>
      mul_nonneg (by positivity) (sub_nonneg.mpr (hc1 Q hQ))).1 hsum' Q hQ
    rcases mul_eq_zero.1 h with h | h
    · have := h_diff_det_hyp Q hQ; omega
    · omega
  rw [v_le_bound_expr f hf]
  exact Finset.sum_congr rfl fun Q hQ => by rw [hc Q hQ, mul_one]

end bounded_height_framework.reduced_basis_valuation
