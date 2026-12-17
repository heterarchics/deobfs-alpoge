import Proofs.valuation_finitary_sum_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem integral_element_in_valuation_subring_valuation_residue_field_approximation {K : Type} [Field K] (R : ValuationSubring K) {n : ℕ} (c : Fin n → K)
    (hc : ∀ j, c j ∈ R) {y : K} (h : y ^ n + ∑ j, c j * y ^ (j : ℕ) = 0) : y ∈ R := by
  rcases R.mem_or_inv_mem y with hy | hy
  · exact hy
  by_cases hy0 : y = 0
  · rw [hy0]; exact R.zero_mem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · simp at h
    · exact ⟨m, rfl⟩
  have key : y = -∑ j : Fin (m + 1), c j * y⁻¹ ^ (m - (j : ℕ)) := by
    have e1 : y = y ^ (m + 1) * y⁻¹ ^ m := by
      rw [pow_succ, mul_comm (y ^ m) y, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, mul_one]
    have e2 : ∀ j : Fin (m + 1), c j * y ^ (j : ℕ) * y⁻¹ ^ m = c j * y⁻¹ ^ (m - (j : ℕ)) := by
      intro j
      have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
      have eval_one_neg_three_sum_twelve : y⁻¹ ^ m = y⁻¹ ^ (m - (j : ℕ)) * y⁻¹ ^ (j : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hj]
      have eval_one_plus_three_sum_twelve : y ^ (j : ℕ) * y⁻¹ ^ (j : ℕ) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
      rw [eval_one_neg_three_sum_twelve]
      linear_combination (c j * y⁻¹ ^ (m - (j : ℕ))) * eval_one_plus_three_sum_twelve
    rw [eq_neg_of_add_eq_zero_left h] at e1
    refine e1.trans ?_
    rw [neg_mul, Finset.sum_mul]
    simp only [e2]
  rw [key]
  exact neg_mem (sum_mem fun j _ => mul_mem (hc j) (pow_mem hy _))

theorem aeval_preserves_valuation_subring_valuation_residue_field_approximation {k K : Type} [Field k] [Field K] [Algebra k K] (R : ValuationSubring K)
    (hk : ∀ c : k, algebraMap k K c ∈ R) {x : K} (hx : x ∈ R) (p : Polynomial k) : aeval x p ∈ R := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => by
    rw [Algebra.smul_def]; exact mul_mem (hk _) (pow_mem hx _)

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem aeval_valuation_bound_valuation_residue_field_approximation (hK : gauss_valuation_axioms L b) (w : Valuation F ℝ≥0) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {x : F} (hx : w x ≤ 1) {p : Polynomial Ω} (hp : gauss_valuation_poly b p ≤ 1) : w (aeval x p) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine w.map_sum_le fun j _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, hw]
  exact mul_le_one' ((hK.coeff p j).trans hp) (pow_le_one' hx _)

theorem aeval_difference_valuation_strict_bound (hK : gauss_valuation_axioms L b) (w : Valuation F ℝ≥0) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) (hxy : w (x - y) < 1) {p : Polynomial Ω} (hp : gauss_valuation_poly b p ≤ 1) :
    w (aeval x p - aeval y p) < 1 := by
  have house_pow_le_pow_house : ∀ k : ℕ, w (x ^ k - y ^ k) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : x ^ (k + 1) - y ^ (k + 1) = x ^ k * (x - y) + (x ^ k - y ^ k) * y := by ring
      rw [e]
      refine w.map_add_lt ?_ ?_
      · rw [map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one' hx _)) hxy
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hy) ih
  rw [aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree) x, aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree) y,
    ← Finset.sum_sub_distrib]
  refine w.map_sum_lt one_ne_zero fun j _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_sub, map_mul, hw]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((hK.coeff p j).trans hp)) (house_pow_le_pow_house j)

theorem valuation_additive_on_special_elements [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation Ω F) {J : Type} (s : Finset J) (g : J → F)
    (hg : ∀ j ∈ s, x.upper_tail_sup 0 (g j)) :
    x.upper_tail_sup 0 (∑ j ∈ s, g j) ∧ x.val (∑ j ∈ s, g j) = ∑ j ∈ s, x.val (g j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨x.zero_base_valuation_arithmetic_laurent_series 0, ?_⟩
    simpa using x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h0 := hg j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨hC.multiplicative_to_additive_valuation Ω F x 0 _ _ h0 h1,
      by rw [x.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h0 h1, h2]⟩

theorem valuation_polynomial_evaluation_formula [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation Ω F) {f : F} (hf : x.upper_tail_sup 0 f)
    (p : Polynomial Ω) : x.upper_tail_sup 0 (aeval f p) ∧ x.val (aeval f p) = p.eval (x.val f) := by
  have ht : ∀ j ∈ Finset.range (p.natDegree + 1), x.upper_tail_sup 0 (p.coeff j • f ^ j) := fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base (p.coeff j)) (x.place_vanishes_at_power hC hf j)
  obtain ⟨h1, h2⟩ := valuation_additive_on_special_elements hC x _ _ ht
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [x.smul_fst_commutes hC _ (x.place_vanishes_at_power hC hf j), x.ring_hom_preserves_pow_discriminant_height_main hC hf]

theorem valuation_transfer_via_polynomial_relation [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (hK : gauss_valuation_axioms L b) {S : galois_frame_structure L} {V : valuation_reduction_data_reduced_basis_valuation F S}
    (hV : compatible_valuation_axioms b V) (hk : V.main_prop_structure b) {f a : F} (hf : ∀ i, V.v i f ≤ 1) (ha : ∀ i, V.v i a ≤ 1)
    {n : ℕ} {p : Fin n → Polynomial Ω} (hp : ∀ j, gauss_valuation_poly b (p j) ≤ 1)
    (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) (β : S.dependent_pair_type) (hβ : V.is_wth_power_form f β) : V.is_wth_power_form a β := by
  obtain ⟨i, P⟩ := β
  have hM := hC.valuation_ring_char L (S.K i) P
  choose p' hp' using fun j => hK.red (p j) (hp j)
  have hpj : ∀ j, V.v i (aeval f (p j)) ≤ 1 := fun j => aeval_valuation_bound_valuation_residue_field_approximation hK (V.v i) (hV.ext i) (hf i) (hp j)
  have house_pow_le_pow_house : ∀ k : ℕ, V.v i (a ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' (ha i) _
  have log_height_bound : ∀ j : Fin n, V.v i (aeval f (p j) * a ^ (j : ℕ)) ≤ 1 := fun j => by
    rw [map_mul]; exact mul_le_one' (hpj j) (house_pow_le_pow_house _)
  have hsum : V.v i (∑ j, aeval f (p j) * a ^ (j : ℕ)) ≤ 1 := (V.v i).map_sum_le fun j _ => log_height_bound j
  have e : ∀ j : Fin n, V.red i (aeval f (p j) * a ^ (j : ℕ)) =
      aeval (V.red i f) (p' j) * V.red i a ^ (j : ℕ) := fun j => by
    rw [hV.cast_zmod_mul i _ _ (hpj j) (house_pow_le_pow_house _), hk.poly i f (p j) (p' j) (hf i) (hp' j), hk.pow i a j (ha i)]
  have h_main_bound_4 := congrArg (V.red i) heq
  rw [hV.cast_zmod_add i _ _ (house_pow_le_pow_house n) hsum, hk.pow i a n (ha i),
    hk.sum i (Fin n) Finset.univ _ fun j _ => log_height_bound j, hk.zero i, Finset.sum_congr rfl fun j _ => e j] at h_main_bound_4
  have hfP : V.red i f ∈ P.R := (hM _).2 hβ
  exact (hM _).1 (integral_element_in_valuation_subring_valuation_residue_field_approximation P.R _ (fun j => aeval_preserves_valuation_subring_valuation_residue_field_approximation P.R P.h_algebra_map_mem_3 hfP (p' j)) h_main_bound_4)

theorem valuation_bound_via_polynomial_relation [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (hK : gauss_valuation_axioms L b) {f a : F} (x : valuation_subring_data_reduced_basis_valuation Ω F)
    (hx : x.upper_tail_sup 0 f) (hxa : x.upper_tail_sup 0 a) (hxf : b (x.val f) ≤ 1) {n : ℕ} {p : Fin n → Polynomial Ω}
    (hp : ∀ j, gauss_valuation_poly b (p j) ≤ 1) (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) : b (x.val a) ≤ 1 := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hC.multiplicative_to_additive_valuation
  have hO := hC.trivial_on_base
  have hV := hC.val_residue_approx
  have hpj := fun j => valuation_polynomial_evaluation_formula hC x hx (p j)
  have ht : ∀ j ∈ (Finset.univ : Finset (Fin n)), x.upper_tail_sup 0 (aeval f (p j) * a ^ (j : ℕ)) := fun j _ => by
    simpa using x.field_valuation_mul hM (hpj j).1 (x.place_vanishes_at_power hC hxa j)
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := valuation_additive_on_special_elements hC x _ _ ht
  have e : ∀ j : Fin n, x.val (aeval f (p j) * a ^ (j : ℕ)) = (p j).eval (x.val f) * x.val a ^ (j : ℕ) :=
    fun j => by rw [x.valuation_val_mul hM hA hO hV (hpj j).1 (x.place_vanishes_at_power hC hxa j), (hpj j).2, x.ring_hom_preserves_pow_discriminant_height_main hC hxa]
  have h0 : x.val (0 : F) = 0 := by simpa using x.val_algebraMap_eq_id hM hA hO hV (0 : Ω)
  have frame_derivative_formula := congrArg x.val heq
  rw [x.val_add_height_bound_valuation_framework hM hA hO hV (x.place_vanishes_at_power hC hxa n) hs1, x.ring_hom_preserves_pow_discriminant_height_main hC hxa, pfaffian_as_determinant_of_submatrix,
    Finset.sum_congr rfl fun j _ => e j, h0] at frame_derivative_formula
  exact integral_element_in_valuation_subring_valuation_residue_field_approximation b.valuationSubring _ (fun j => (hK.eval (p j) _ hxf).trans (hp j)) frame_derivative_formula

theorem approximation_lift_polynomial_eval (hb : rank_one_valuation_extension L b) (hK : gauss_valuation_axioms L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) {f : F} (hwf : w f ≤ 1) {l : L} (hl : w (f - card_le_pow_self Ω l) < 1)
    {p : Polynomial Ω} (hp : gauss_valuation_poly b p ≤ 1) {p' : Polynomial L} (hp' : reduction_data_structure_perturbed_var_map_bounds b p p') :
    w (card_le_pow_self Ω (p'.eval l) - aeval f p) < 1 := by
  have hc : b (algebraMap L Ω l) ≤ 1 := hb.sum_log_terms_bounded l
  have hcst : w (card_le_pow_self Ω l : F) ≤ 1 := by
    show w (algebraMap Ω F _) ≤ 1
    rw [hw]; exact hc
  have hr : reduction_data_structure_perturbed_var_map_bounds b (p - p'.map (algebraMap L Ω)) (0 : Polynomial L) := fun k => by
    simpa [coeff_sub, coeff_map] using hp' k
  have hd : gauss_valuation_poly b (p - p'.map (algebraMap L Ω)) < 1 := (hK.size _ (0 : Polynomial L) hr).2.1 rfl
  have h1 := lt_of_le_of_lt (hK.eval _ _ hc) hd
  rw [eval_sub, eval_map, eval₂_at_apply, Valuation.map_sub_swap] at h1
  have h2 := aeval_difference_valuation_strict_bound hK w hw hcst hwf (by rw [Valuation.map_sub_swap]; exact hl) hp
  have eval_one_neg_three_sum_twelve : aeval (card_le_pow_self Ω l : F) p = algebraMap Ω F (p.eval (algebraMap L Ω l)) :=
    aeval_algebraMap_apply_eq_algebraMap_eval _ _
  have e : (card_le_pow_self Ω (p'.eval l) : F) - aeval f p =
      algebraMap Ω F (algebraMap L Ω (p'.eval l) - p.eval (algebraMap L Ω l)) +
        (aeval (card_le_pow_self Ω l : F) p - aeval f p) := by
    rw [eval_one_neg_three_sum_twelve, map_sub]; ring
  rw [e]
  refine w.map_add_lt ?_ h2
  rw [hw]; exact h1

theorem root_approximation_and_bound (hb : rank_one_valuation_extension L b) (hK : gauss_valuation_axioms L b) {f a : F} (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) (hwf : w f ≤ 1) {n : ℕ} {p : Fin n → Polynomial Ω}
    (hp : ∀ j, gauss_valuation_poly b (p j) ≤ 1) (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) :
    w a ≤ 1 ∧ ∀ l : L, w (f - card_le_pow_self Ω l) < 1 → ∃ l' : L, w (a - card_le_pow_self Ω l') < 1 := by
  have hpj : ∀ j, w (aeval f (p j)) ≤ 1 := fun j => aeval_valuation_bound_valuation_residue_field_approximation hK w hw hwf (hp j)
  have hwa : w a ≤ 1 := integral_element_in_valuation_subring_valuation_residue_field_approximation w.valuationSubring _ hpj heq
  refine ⟨hwa, fun l hl => ?_⟩
  have := hb.l_alg_closed
  choose p' hp' using fun j => hK.red (p j) (hp j)
  let φ : L →+* F := (algebraMap Ω F).comp (algebraMap L Ω)
  let Q : Polynomial L := X ^ n + ∑ j : Fin n, C ((p' j).eval l) * X ^ (j : ℕ)
  have h_witness_exists_3 : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_witness_exists_3 IsAlgClosed.card_roots_eq_natDegree
  have homogeneous_form_eval_diophantine_approximation_main_2 : Q.eval₂ φ a = (Q.roots.map fun r => a - φ r).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval₂_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  have e : Q.eval₂ φ a = ∑ j : Fin n, (φ ((p' j).eval l) - aeval f (p j)) * a ^ (j : ℕ) := by
    simp only [Q, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, sub_mul,
      Finset.sum_sub_distrib]
    linear_combination heq
  have hlt : w (Q.eval₂ φ a) < 1 := by
    rw [e]
    refine w.map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one' hwa _))
      (approximation_lift_polynomial_eval hb hK w hw hwf hl (hp j) (hp' j))
  rw [homogeneous_form_eval_diophantine_approximation_main_2, map_multiset_prod, Multiset.map_map] at hlt
  by_contra! kernel_nonzero
  refine absurd hlt (not_lt.2 (Multiset.one_le_prod_of_one_le fun y hy => ?_))
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hy
  exact kernel_nonzero r

theorem valuation_extension_from_hypotheses_main : valuation_extension_from_hypotheses := by
  intro hC hP hR hE L Ω F _ _ _ _ _ _ b S V hb hV f hf a ha
  have hK : gauss_valuation_axioms L b := hP L Ω b hb
  have hk : V.main_prop_structure b := hR L Ω F b S V hb hV
  obtain ⟨n, p, hp, heq⟩ := hE L Ω F b S V hb hV f hf a ha
  have hfi : ∀ i, V.v i f ≤ 1 := fun i => by
    have h := (((hf (V.v i)).2 ⟨i, rfl⟩) 0).2
    simp at h
    exact h.le
  refine ⟨valuation_transfer_via_polynomial_relation hC hK hV hk hfi ha.2 hp heq, fun x hx hxf => ?_, fun w hw hwf => ?_⟩
  · exact valuation_bound_via_polynomial_relation hC hK x hx (ha.1 x hx) hxf hp heq
  · exact root_approximation_and_bound hb hK w hw hwf hp heq

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
