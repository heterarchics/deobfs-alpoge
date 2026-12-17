import Proofs.ultraproduct_fiber_transfer
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.rational_function_valuation

open reduced_basis_valuation Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Ord

variable [alg_closed_char_zero_with_transcendental_ext k K]

theorem unit_valuation_nonzero_rational_function_valuation (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) {f : K} {a : k} (ha : a ≠ 0)
    (h : Q.upper_tail_sup 1 (f - algebraMap k K a)) : f ≠ 0 ∧ Q.to_fin_conversion f = 0 := by
  have rational_in_zmultiples_implies_zero : Q.upper_tail_sup 0 f := by
    have h2 : f = (f - algebraMap k K a) + algebraMap k K a := by ring
    rw [h2]
    exact hL.multiplicative_to_additive_valuation k K Q 0 _ _ (Q.val_mono_valuation_algebraic_properties_3 (by norm_num) h) (Q.zero_algebraMap hL.trivial_on_base a)
  have kernel_nonzero : f ≠ 0 := by
    intro hf
    rw [hf, zero_sub] at h
    have h3 := Q.val_neg_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio h
    rw [neg_neg] at h3
    exact ha (Q.valuation_algebra_map_one_iff_zero hL.trivial_on_base h3)
  refine ⟨kernel_nonzero, ?_⟩
  have h0 : 0 ≤ Q.to_fin_conversion f := (Q.iff_le_valuation kernel_nonzero).mp rational_in_zmultiples_implies_zero
  by_contra h1
  have h_coeff_eq_15 : Q.upper_tail_sup 1 f := (Q.iff_le_valuation kernel_nonzero).mpr (by omega)
  have h3 := Q.val_sub_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation h_coeff_eq_15 h
  rw [sub_sub_cancel] at h3
  exact ha (Q.valuation_algebra_map_one_iff_zero hL.trivial_on_base h3)

theorem valuation_aeval_nonneg (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) {x : K} (hx : Q.upper_tail_sup 0 x) (p : k[X]) :
    Q.upper_tail_sup 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa [aeval_C] using Q.zero_algebraMap hL.trivial_on_base a
  | add p q hp hq => rw [map_add]; exact hL.multiplicative_to_additive_valuation k K Q 0 _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio ih hx

theorem aeval_eval_difference_regularity (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) {x : K} {c : k} (hx : Q.upper_tail_sup 0 x)
    (ht : Q.upper_tail_sup 1 (x - algebraMap k K c)) (q : k[X]) :
    Q.upper_tail_sup 1 (aeval x q - algebraMap k K (q.eval c)) := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c)
  have h2 : aeval x q - algebraMap k K (q.eval c) = (x - algebraMap k K c) * aeval x s := by
    have h3 := congrArg (aeval x) hs
    simpa [map_sub, aeval_C, aeval_X, map_mul] using h3
  rw [h2]
  simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio ht (valuation_aeval_nonneg hL Q hx s)

end Ord

def is_rational_function_at_c (x : K) (c : k) (r : K) : Prop :=
  ∃ p q : k[X], q.eval c ≠ 0 ∧ r = aeval x p / aeval x q

section is_wth_power_form

variable {x : K} {c : k}

theorem aeval_is_rational_at_c (p : k[X]) : is_rational_function_at_c x c (aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

theorem rational_at_c_add (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {r s : K} (hr : is_rational_function_at_c x c r) (hs : is_rational_function_at_c x c s) : is_rational_function_at_c x c (r + s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * q' + p' * q, q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_add_div _ _ (hU q hq) (hU q' hq')]
  simp only [map_add, map_mul]
  ring

theorem rational_at_c_mul {r s : K} (hr : is_rational_function_at_c x c r) (hs : is_rational_function_at_c x c s) : is_rational_function_at_c x c (r * s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * p', q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_mul_div_comm]
  simp [map_mul]

theorem rational_at_c_finset_sum (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, is_rational_function_at_c x c (f i)) :
    is_rational_function_at_c x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aeval_is_rational_at_c (x := x) (c := c) 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact rational_at_c_add hU (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem rational_at_c_derivation (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) (D : Derivation k K K) (hD : D x = 1) {r : K} (hr : is_rational_function_at_c x c r) :
    is_rational_function_at_c x c (D r) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  refine ⟨q * derivative p - p * derivative q, q ^ 2, by simp [eval_pow, hq], ?_⟩
  have h0 := hU q hq
  rw [Derivation.leibniz_div, D.map_aeval, D.map_aeval, hD]
  simp only [smul_eq_mul, mul_one, map_sub, map_mul, map_pow]
  field_simp

theorem ring_hom_lifting (x : K) (c : k) {q : k[X]} (hq : q ≠ 0) :
    ∃ (m : ℕ) (q₁ : k[X]), q₁.eval c ≠ 0 ∧ aeval x q = (x - algebraMap k K c) ^ m * aeval x q₁ := by
  obtain ⟨q₁, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq c
  refine ⟨q.rootMultiplicity c, q₁, fun h0 => hn (dvd_iff_isRoot.mpr h0), ?_⟩
  conv_lhs => rw [h]
  simp [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem integral_power_membership (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0)
    (height_of_finite_family_nonneg : x - algebraMap k K c ≠ 0) {r : K} (hr : r ∈ k⟮x⟯) :
    ∃ m : ℕ, is_rational_function_at_c x c ((x - algebraMap k K c) ^ m * r) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · exact ⟨0, by simpa [hq] using aeval_is_rational_at_c (x := x) (c := c) 0⟩
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨m, q₁, hq₁, he⟩ := ring_hom_lifting x c zero_character_bounded_denominator
  refine ⟨m, p, q₁, hq₁, ?_⟩
  rw [he]
  have h1 := hU q₁ hq₁
  field_simp

end is_wth_power_form

section section_scope_17

variable [alg_closed_char_zero_with_transcendental_ext k K] {x : K} {c : k}

theorem aeval_nonzero_and_val_zero (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) (hx : Q.upper_tail_sup 0 x)
    (ht : Q.upper_tail_sup 1 (x - algebraMap k K c)) {q : k[X]} (hq : q.eval c ≠ 0) :
    aeval x q ≠ 0 ∧ Q.to_fin_conversion (aeval x q) = 0 :=
  unit_valuation_nonzero_rational_function_valuation hL Q hq (aeval_eval_difference_regularity hL Q hx ht q)

theorem rational_at_c_implies_in_support (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) (hx : Q.upper_tail_sup 0 x)
    (ht : Q.upper_tail_sup 1 (x - algebraMap k K c)) {r : K} (hr : is_rational_function_at_c x c r) : Q.upper_tail_sup 0 r := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨h0, add_order_eq_n⟩ := aeval_nonzero_and_val_zero hL Q hx ht hq
  rw [div_eq_mul_inv]
  have hi : Q.upper_tail_sup 0 (aeval x q)⁻¹ := Or.inr (by rw [Q.valuation_inv_negates hL.valuation_log_index_multiplicative_height_valuation_decompositio h0, add_order_eq_n]; simp)
  simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (valuation_aeval_nonneg hL Q hx p) hi

theorem in_support_implies_rational_at_c (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k K) (hx : Q.upper_tail_sup 0 x)
    (ht : Q.upper_tail_sup 1 (x - algebraMap k K c)) (height_of_finite_family_nonneg : x - algebraMap k K c ≠ 0) {r : K}
    (hr : r ∈ k⟮x⟯) (hr0 : Q.upper_tail_sup 0 r) : is_rational_function_at_c x c r := by
  have he : 1 ≤ Q.to_fin_conversion (x - algebraMap k K c) := (Q.iff_le_valuation height_of_finite_family_nonneg).mp ht
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · simpa [hq] using aeval_is_rational_at_c (x := x) (c := c) 0
  by_cases hp : aeval x p = 0
  · simpa [hp] using aeval_is_rational_at_c (x := x) (c := c) 0
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨m, q₁, hq₁, h_approx_4⟩ := ring_hom_lifting x c zero_character_bounded_denominator
  obtain ⟨m', p₁, hp₁, hpe⟩ := ring_hom_lifting x c hp0
  obtain ⟨h_q1_ne_zero, h_aeval_nonzero⟩ := aeval_nonzero_and_val_zero hL Q hx ht hq₁
  obtain ⟨h_aeval_nonzero_4, hp₁o⟩ := aeval_nonzero_and_val_zero hL Q hx ht hp₁
  by_cases hmm : m ≤ m'
  · refine ⟨(X - C c) ^ (m' - m) * p₁, q₁, hq₁, ?_⟩
    rw [h_approx_4, hpe, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    have house_pow_le_pow_house : (x - algebraMap k K c) ^ m' =
        (x - algebraMap k K c) ^ m * (x - algebraMap k K c) ^ (m' - m) := by
      rw [← pow_add]; congr 1; omega
    rw [house_pow_le_pow_house]
    field_simp
  · exfalso
    have kernel_nonzero : aeval x p / aeval x q ≠ 0 := div_ne_zero hp hq
    have h1 := (Q.iff_le_valuation kernel_nonzero).mp hr0
    rw [Q.valuation_div_subtracts hL.valuation_log_index_multiplicative_height_valuation_decompositio hp hq, hpe, h_approx_4, hL.valuation_log_index_multiplicative_height_valuation_decompositio k K Q _ _ (pow_ne_zero _ height_of_finite_family_nonneg) h_aeval_nonzero_4,
      hL.valuation_log_index_multiplicative_height_valuation_decompositio k K Q _ _ (pow_ne_zero _ height_of_finite_family_nonneg) h_q1_ne_zero, Q.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio height_of_finite_family_nonneg,
      Q.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio height_of_finite_family_nonneg, hp₁o, h_aeval_nonzero] at h1
    have h2 : (m' : ℤ) + 1 ≤ m := by omega
    nlinarith

end section_scope_17

theorem frame_derivative_valuation_shift [alg_closed_char_zero_with_transcendental_ext k K] (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) (Q : valuation_subring_data_reduced_basis_valuation k K) {h : K}
    (hh : h ≠ 0) {m : ℕ} (hm : Q.to_fin_conversion h = m + 1) : X.D h ≠ 0 ∧ Q.to_fin_conversion (X.D h) = m - X.K Q := by
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := K)
  set z := Q.frame_K_of_other_place with z_def
  have hz : Q.to_fin_conversion z = 1 := Q.valuation_uniformizer_val hL.h_val_surjective
  have norm_nonneg_z : z ≠ 0 := Q.valuation_uniformizer_is_nonzero hL.h_val_surjective
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, Q.valuation_alt_zero_maps_to_zero] at hz; exact absurd hz (by norm_num)
    · rw [hc, hL.trivial_on_base k K Q c h0] at hz; exact absurd hz (by norm_num)
  obtain ⟨h_structure, hDz⟩ := hL.exists_derivation_unit k K z hnc
  have closed_under_d := hL.derivation_scaling_value k K h_structure X.D z hDz
  obtain ⟨frame_deriv_identity, h_valuation_power⟩ := X.frame_derivative_and_K_identity hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value hL.frame_k_formula Q hz
  have h_weyl_norm : ∀ f ∈ Q.R, h_structure f ∈ Q.R := by
    have hE := hL.h_derivation_coeff_formula k K Q z (h_structure.restrictScalars ℤ) 0 hz (by intro c; simp)
    have h1 : (h_structure.restrictScalars ℤ) z ∈ Q.R := by
      rw [Derivation.restrictScalars_apply, hDz]; exact Q.R.one_mem
    intro f hf
    exact hE.1.mpr h1 f hf
  set w := h / z ^ (m + 1) with h_w_def_2
  have h_z_pow_eq : z ^ (m + 1) ≠ 0 := pow_ne_zero _ norm_nonneg_z
  have hw0 : w ≠ 0 := div_ne_zero hh h_z_pow_eq
  have hwo : Q.to_fin_conversion w = 0 := by
    rw [h_w_def_2, Q.valuation_div_subtracts hL.valuation_log_index_multiplicative_height_valuation_decompositio hh h_z_pow_eq, Q.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hm, hz]; push_cast; ring
  have h_partial_choice : w ∈ Q.R := (hL.valuation_ring_char k K Q w).mpr (Or.inr hwo.ge)
  have h_denominator_bound : Q.upper_tail_sup 0 (h_structure w) := (hL.valuation_ring_char k K Q _).mp (h_weyl_norm w h_partial_choice)
  have sl2_lower_nonzero : h = z ^ (m + 1) * w := by rw [h_w_def_2]; field_simp
  set v := Q.val w with v_def_3
  have hv1 : Q.upper_tail_sup 1 (w - algebraMap k K v) := Q.val_residue_exists hL.val_residue_approx (Or.inr hwo.ge)
  have cons_le_sum_pairs : v ≠ 0 := by
    intro frame_derivative_formula
    rw [frame_derivative_formula, map_zero, sub_zero] at hv1
    have h2 := (Q.iff_le_valuation hw0).mp hv1
    omega
  set u := ((m + 1 : ℕ) : K) * w + z * h_structure w with hu_def
  have structure_eq_zm_u : h_structure h = z ^ m * u := by
    rw [sl2_lower_nonzero, Derivation.leibniz, Derivation.leibniz_pow, hDz, hu_def]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    push_cast
    ring
  have hu : Q.upper_tail_sup 1 (u - algebraMap k K (((m + 1 : ℕ) : k) * v)) := by
    have h2 : u - algebraMap k K (((m + 1 : ℕ) : k) * v) =
        algebraMap k K ((m + 1 : ℕ) : k) * (w - algebraMap k K v) + z * h_structure w := by
      rw [hu_def, map_mul, map_natCast]; ring
    rw [h2]
    refine hL.multiplicative_to_additive_valuation k K Q 1 _ _ ?_ ?_
    · simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (Q.zero_algebraMap hL.trivial_on_base ((m + 1 : ℕ) : k)) hv1
    · simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (Or.inr hz.ge : Q.upper_tail_sup 1 z) h_denominator_bound
  obtain ⟨hu0, huo⟩ := unit_valuation_nonzero_rational_function_valuation hL Q
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) cons_le_sum_pairs) hu
  have h_nonvanishing_result : X.D h = X.D z * (z ^ m * u) := by
    have h3 := congrArg (fun D' : Derivation k K K => D' h) closed_under_d
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    rw [h3, structure_eq_zm_u]
  have obtain_decomp : z ^ m ≠ 0 := pow_ne_zero _ norm_nonneg_z
  refine ⟨?_, ?_⟩
  · rw [h_nonvanishing_result]; exact mul_ne_zero frame_deriv_identity (mul_ne_zero obtain_decomp hu0)
  · rw [h_nonvanishing_result, hL.valuation_log_index_multiplicative_height_valuation_decompositio k K Q _ _ frame_deriv_identity (mul_ne_zero obtain_decomp hu0), hL.valuation_log_index_multiplicative_height_valuation_decompositio k K Q _ _ obtain_decomp hu0,
      Q.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz, huo, h_valuation_power]
    ring

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.rational_function_valuation

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open reduced_basis_valuation Polynomial IntermediateField rational_function_valuation

theorem main_implies_auxiliary_conclusion : implication_to_auxiliary_ultraproduct_transfer_framework := by
  intro hL rep_zero_witness k K _ _ _ _ X Q n e a hx h_deformation hreg
  obtain ⟨hnc, -, hK⟩ := rep_zero_witness k K X Q
  set c := Q.val X.x with hc
  set t := X.x - algebraMap k K c with t_def
  have height_eq_one_when_in_ring : Q.upper_tail_sup 1 t := Q.val_residue_exists hL.val_residue_approx hx
  have height_of_finite_family_nonneg : t ≠ 0 := sub_ne_zero.mpr (hnc c)
  have he1 : 1 ≤ Q.to_fin_conversion t := (Q.iff_le_valuation height_of_finite_family_nonneg).mp height_eq_one_when_in_ring
  have h_spectral_bound : X.K Q = Q.to_fin_conversion t - 1 := by
    have h1 : (1 : k) • X.x + algebraMap k K (-c) = t := by
      rw [one_smul, map_neg, ← sub_eq_add_neg]
    have h2 := hK 1 (-c) one_ne_zero (by rw [h1]; omega)
    rwa [h1] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℕ, Q.to_fin_conversion t = E := ⟨(Q.to_fin_conversion t).toNat, by omega⟩
  suffices fourier_parity : E = 1 by rw [h_spectral_bound, hE, fourier_parity]; norm_num
  by_contra fourier_parity
  have hU : ∀ q : k[X], q.eval c ≠ 0 → aeval X.x q ≠ 0 := fun q hq =>
    (aeval_nonzero_and_val_zero hL Q hx height_eq_one_when_in_ring hq).1
  let M : K → Prop := fun h => ∃ r : Fin n → K, (∀ j, is_rational_function_at_c X.x c (r j)) ∧ h = ∑ j, r j * e j
  have h_integral : ∀ h, M h → Q.upper_tail_sup 0 h := by
    rintro h ⟨r, hr, rfl⟩
    refine Q.valuation_sum_of_each_ge hL.multiplicative_to_additive_valuation _ 0 _ fun j _ => ?_
    simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (rational_at_c_implies_in_support hL Q hx height_eq_one_when_in_ring (hr j)) (hreg j).1
  have ha : ∀ j l, is_rational_function_at_c X.x c (a j l : K) := fun j l =>
    in_support_implies_rational_at_c hL Q hx height_eq_one_when_in_ring height_of_finite_family_nonneg (a j l).2 ((hreg j).2.2 l)
  have h_det_eq_d : ∀ h, M h → M (X.D h) := by
    rintro h ⟨r, hr, rfl⟩
    refine ⟨fun l => X.D (r l) + ∑ j, r j * (a j l : K), fun l => rational_at_c_add hU
      (rational_at_c_derivation hU X.D X.hD (hr l)) (rational_at_c_finset_sum hU _ _ fun j _ => rational_at_c_mul (hr j) (ha j l)), ?_⟩
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, (hreg _).2.1, IntermediateField.smul_def,
      Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, Finset.sum_comm (f := fun x i => r i * (a i x : K) * e x)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hz := Q.valuation_uniformizer_val hL.h_val_surjective
  have norm_nonneg_z := Q.valuation_uniformizer_is_nonzero hL.h_val_surjective
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (h_deformation ▸ Submodule.mem_top (x := Q.frame_K_of_other_place))
  choose m hm using fun j => integral_power_membership hU height_of_finite_family_nonneg (b j).2
  let N := ∑ j, m j
  have hmN : ∀ j, m j ≤ N := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have omega1_relation : M (t ^ N * Q.frame_K_of_other_place) := by
    refine ⟨fun j => t ^ N * (b j : K), fun j => ?_, ?_⟩
    · have h1 : t ^ N * (b j : K) = t ^ (N - m j) * (t ^ m j * b j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN j)]
      show is_rational_function_at_c X.x c (t ^ N * (b j : K))
      rw [h1]
      refine rational_at_c_mul ?_ (hm j)
      have h2 := aeval_is_rational_at_c (x := X.x) (c := c) ((Polynomial.X - C c) ^ (N - m j))
      rwa [map_pow, map_sub, aeval_X, aeval_C] at h2
    · rw [← hb, Finset.mul_sum]
      simp only [IntermediateField.smul_def, smul_eq_mul, mul_assoc]
  have hdesc : ∀ j : ℕ, ∀ h, M h → h ≠ 0 → Q.to_fin_conversion h = 1 + j * E → False := by
    intro j
    induction j with
    | zero =>
      intro h hM hh ho
      obtain ⟨hD0, d_def_x⟩ := frame_derivative_valuation_shift hL X Q hh (m := 0) (by rw [ho]; simp)
      have h1 := (Q.iff_le_valuation hD0).mp (h_integral _ (h_det_eq_d h hM))
      rw [d_def_x, h_spectral_bound, hE] at h1
      push_cast at h1
      omega
    | succ j ih =>
      intro h hM hh ho
      obtain ⟨hD0, d_def_x⟩ := frame_derivative_valuation_shift hL X Q hh (m := (j + 1) * E) (by rw [ho]; push_cast; ring)
      exact ih _ (h_det_eq_d h hM) hD0 (by rw [d_def_x, h_spectral_bound, hE]; push_cast; ring)
  have height_bound_with_discriminant_height_and_lattice_definitions : t ^ N * Q.frame_K_of_other_place ≠ 0 := mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) norm_nonneg_z
  exact hdesc N _ omega1_relation height_bound_with_discriminant_height_and_lattice_definitions (by
    rw [hL.valuation_log_index_multiplicative_height_valuation_decompositio k K Q _ _ (pow_ne_zero _ height_of_finite_family_nonneg) norm_nonneg_z, Q.valuation_nat_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio height_of_finite_family_nonneg, hE, hz]; ring)

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
