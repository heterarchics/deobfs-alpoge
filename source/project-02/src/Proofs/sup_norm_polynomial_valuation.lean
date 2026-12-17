import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Norm

variable {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0)

private lemma coeff_bound_by_sup_norm_valuation_residue_field_approximation (p : Polynomial Ω) (k : ℕ) : b (p.coeff k) ≤ gauss_valuation_poly b p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [notMem_support_iff.mp hk, map_zero]
    exact zero_le

private lemma sup_norm_iff_coefficient_bound (p : Polynomial Ω) (s : ℝ≥0) : gauss_valuation_poly b p ≤ s ↔ ∀ k, b (p.coeff k) ≤ s :=
  ⟨fun h k => (coeff_bound_by_sup_norm_valuation_residue_field_approximation b p k).trans h, fun h => Finset.sup_le fun k _ => h k⟩

private lemma sup_norm_attained_valuation_residue_field_approximation (p : Polynomial Ω) : ∃ k, gauss_valuation_poly b p = b (p.coeff k) := by
  rcases p.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, ?_⟩
    simp [gauss_valuation_poly, support_eq_empty.mp h]
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ h (fun k => b (p.coeff k))
    exact ⟨k, hk⟩

private lemma sup_norm_eq_zero_iff (p : Polynomial Ω) : gauss_valuation_poly b p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext k
    rw [coeff_zero]
    exact b.zero_iff.mp (le_antisymm ((sup_norm_iff_coefficient_bound b p 0).mp h.le k) (zero_le))
  · rintro rfl
    simp [gauss_valuation_poly]

private lemma sup_norm_triangle_inequality (p q : Polynomial Ω) : gauss_valuation_poly b (p + q) ≤ max (gauss_valuation_poly b p) (gauss_valuation_poly b q) :=
  (sup_norm_iff_coefficient_bound b _ _).mpr fun k => by
    rw [coeff_add]
    exact (b.map_add _ _).trans (max_le_max (coeff_bound_by_sup_norm_valuation_residue_field_approximation b p k) (coeff_bound_by_sup_norm_valuation_residue_field_approximation b q k))

private lemma sup_norm_constant_polynomial (c : Ω) : gauss_valuation_poly b (C c) = b c := by
  by_cases hc : c = 0
  · simp [gauss_valuation_poly, hc]
  · simp [gauss_valuation_poly, support_C hc]

private lemma sup_norm_linear_polynomial (c : Ω) : gauss_valuation_poly b (X - C c) = max 1 (b c) := by
  have h0 : (X - C c : Polynomial Ω).coeff 0 = -c := by simp
  have h1 : (X - C c : Polynomial Ω).coeff 1 = 1 := by simp
  apply le_antisymm
  · refine (sup_norm_iff_coefficient_bound b _ _).mpr fun k => ?_
    rcases k with _ | _ | k
    · rw [h0, Valuation.map_neg]
      exact le_max_right _ _
    · rw [h1, map_one]
      exact le_max_left _ _
    · have : (X - C c : Polynomial Ω).coeff (k + 2) = 0 := by simp [coeff_X]
      rw [this, map_zero]
      exact zero_le
  · refine max_le ?_ ?_
    · have h := coeff_bound_by_sup_norm_valuation_residue_field_approximation b (X - C c) 1
      rwa [h1, map_one] at h
    · have h := coeff_bound_by_sup_norm_valuation_residue_field_approximation b (X - C c) 0
      rwa [h0, Valuation.map_neg] at h

private lemma eval_bound_by_sup_norm (p : Polynomial Ω) (c : Ω) (hc : b c ≤ 1) : b (p.eval c) ≤ gauss_valuation_poly b p := by
  rw [eval_eq_sum_range]
  refine b.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow]
  calc b (p.coeff k) * b c ^ k ≤ gauss_valuation_poly b p * 1 :=
        mul_le_mul' (coeff_bound_by_sup_norm_valuation_residue_field_approximation b p k) (pow_le_one₀ (zero_le) hc)
    _ = gauss_valuation_poly b p := mul_one _

private lemma sup_norm_submultiplicative (p q : Polynomial Ω) : gauss_valuation_poly b (p * q) ≤ gauss_valuation_poly b p * gauss_valuation_poly b q :=
  (sup_norm_iff_coefficient_bound b _ _).mpr fun n => by
    rw [coeff_mul]
    refine b.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul' (coeff_bound_by_sup_norm_valuation_residue_field_approximation b p _) (coeff_bound_by_sup_norm_valuation_residue_field_approximation b q _)

private lemma strict_coefficient_bound_exists (p : Polynomial Ω) :
    ∃ i, b (p.coeff i) = gauss_valuation_poly b p ∧ ∀ k < i, b (p.coeff k) < gauss_valuation_poly b p := by
  have h : ∃ i, b (p.coeff i) = gauss_valuation_poly b p := (sup_norm_attained_valuation_residue_field_approximation b p).imp fun _ h => h.symm
  exact ⟨Nat.find h, Nat.find_spec h,
    fun k hk => lt_of_le_of_ne (coeff_bound_by_sup_norm_valuation_residue_field_approximation b p k) (Nat.find_min h hk)⟩

private lemma gauss_lemma_mul (p q : Polynomial Ω) : gauss_valuation_poly b (p * q) = gauss_valuation_poly b p * gauss_valuation_poly b q := by
  refine le_antisymm (sup_norm_submultiplicative b p q) ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gauss_valuation_poly]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [gauss_valuation_poly]
  have hp' : 0 < gauss_valuation_poly b p := pos_iff_ne_zero.mpr fun h => hp ((sup_norm_eq_zero_iff b p).mp h)
  have hq' : 0 < gauss_valuation_poly b q := pos_iff_ne_zero.mpr fun h => hq ((sup_norm_eq_zero_iff b q).mp h)
  obtain ⟨i, hi, hi'⟩ := strict_coefficient_bound_exists b p
  obtain ⟨j, hj, hj'⟩ := strict_coefficient_bound_exists b q
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  have h_prod_bound : b (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), p.coeff x.1 * q.coeff x.2) <
      gauss_valuation_poly b p * gauss_valuation_poly b q := by
    refine b.map_sum_lt (mul_pos hp' hq').ne' fun x hx => ?_
    obtain ⟨kernel_nonzero, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    rcases lt_or_ge x.1 i with h | h
    · calc b (p.coeff x.1) * b (q.coeff x.2) ≤ b (p.coeff x.1) * gauss_valuation_poly b q :=
            mul_le_mul_of_nonneg_left (coeff_bound_by_sup_norm_valuation_residue_field_approximation b q _) zero_le
        _ < gauss_valuation_poly b p * gauss_valuation_poly b q := mul_lt_mul_of_pos_right (hi' _ h) hq'
    · have h2 : x.2 < j := by
        rcases h.lt_or_eq with h | h
        · omega
        · exact absurd (Prod.ext h.symm (by simp; omega)) kernel_nonzero
      calc b (p.coeff x.1) * b (q.coeff x.2) ≤ gauss_valuation_poly b p * b (q.coeff x.2) :=
            mul_le_mul_of_nonneg_right (coeff_bound_by_sup_norm_valuation_residue_field_approximation b p _) zero_le
        _ < gauss_valuation_poly b p * gauss_valuation_poly b q := mul_lt_mul_of_pos_left (hj' _ h2) hp'
  have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
    (fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) hmem
  calc gauss_valuation_poly b p * gauss_valuation_poly b q = b (p.coeff i * q.coeff j) := by rw [map_mul, hi, hj]
    _ = b ((p * q).coeff (i + j)) := by
        rw [coeff_mul, ← hsplit]
        exact (Valuation.map_add_eq_of_lt_left b (by rwa [map_mul,  hi, hj])).symm
    _ ≤ gauss_valuation_poly b (p * q) := coeff_bound_by_sup_norm_valuation_residue_field_approximation b _ _

end Norm

section Red

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0)

private lemma valuation_bounded_by_one_on_L (frame_derivative_formula : rank_one_valuation_extension L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (frame_derivative_formula.const l hl).le

private lemma valuation_lt_one_implies_zero_valuation_residue_field_approximation (frame_derivative_formula : rank_one_valuation_extension L b) (l : L) (h : b (algebraMap L Ω l) < 1) :
    l = 0 := by
  by_contra hl
  exact h.ne (frame_derivative_formula.const l hl)

private lemma approximation_bounded_by_one (frame_derivative_formula : rank_one_valuation_extension L b) {x : Ω} {l : L}
    (h : b (x - algebraMap L Ω l) < 1) : b x ≤ 1 := by
  have e : x = (x - algebraMap L Ω l) + algebraMap L Ω l := by ring
  rw [e]
  exact (b.map_add _ _).trans (max_le h.le (valuation_bounded_by_one_on_L b frame_derivative_formula l))

private lemma approximation_add_valuation_residue_field_approximation {x y : Ω} {l m : L} (h : b (x - algebraMap L Ω l) < 1)
    (h' : b (y - algebraMap L Ω m) < 1) : b (x + y - algebraMap L Ω (l + m)) < 1 := by
  have e : x + y - algebraMap L Ω (l + m) = (x - algebraMap L Ω l) + (y - algebraMap L Ω m) := by
    rw [map_add]; ring
  rw [e]
  exact (b.map_add _ _).trans_lt (max_lt h h')

private lemma approximation_mul_valuation_residue_field_approximation (frame_derivative_formula : rank_one_valuation_extension L b) {x y : Ω} {l m : L}
    (h : b (x - algebraMap L Ω l) < 1) (h' : b (y - algebraMap L Ω m) < 1) :
    b (x * y - algebraMap L Ω (l * m)) < 1 := by
  have e : x * y - algebraMap L Ω (l * m) =
      (x - algebraMap L Ω l) * y + algebraMap L Ω l * (y - algebraMap L Ω m) := by
    rw [map_mul]; ring
  rw [e]
  refine (b.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_of_le_one_right zero_le (approximation_bounded_by_one b frame_derivative_formula h')).trans_lt h
  · exact (mul_le_of_le_one_left zero_le (valuation_bounded_by_one_on_L b frame_derivative_formula l)).trans_lt h'

variable (L) in
private def approx_subring_def (frame_derivative_formula : rank_one_valuation_extension L b) : Subring (Polynomial Ω × Polynomial L) where
  carrier := {x | reduction_data_structure_perturbed_var_map_bounds b x.1 x.2}
  mul_mem' {x y} hx hy k := by
    have hx : reduction_data_structure_perturbed_var_map_bounds b x.1 x.2 := hx
    have hy : reduction_data_structure_perturbed_var_map_bounds b y.1 y.2 := hy
    show b ((x.1 * y.1).coeff k - algebraMap L Ω ((x.2 * y.2).coeff k)) < 1
    rw [coeff_mul, coeff_mul, map_sum, ← Finset.sum_sub_distrib]
    exact b.map_sum_lt one_ne_zero fun z _ => approximation_mul_valuation_residue_field_approximation b frame_derivative_formula (hx z.1) (hy z.2)
  one_mem' k := by
    show b ((1 : Polynomial Ω).coeff k - algebraMap L Ω ((1 : Polynomial L).coeff k)) < 1
    rw [coeff_one, coeff_one]
    split_ifs <;> simp
  add_mem' {x y} hx hy k := by
    have hx : reduction_data_structure_perturbed_var_map_bounds b x.1 x.2 := hx
    have hy : reduction_data_structure_perturbed_var_map_bounds b y.1 y.2 := hy
    show b ((x.1 + y.1).coeff k - algebraMap L Ω ((x.2 + y.2).coeff k)) < 1
    rw [coeff_add, coeff_add]
    exact approximation_add_valuation_residue_field_approximation b (hx k) (hy k)
  zero_mem' k := by
    show b ((0 : Polynomial Ω).coeff k - algebraMap L Ω ((0 : Polynomial L).coeff k)) < 1
    simp
  neg_mem' {x} hx k := by
    have hx : reduction_data_structure_perturbed_var_map_bounds b x.1 x.2 := hx
    show b ((-x.1).coeff k - algebraMap L Ω ((-x.2).coeff k)) < 1
    rw [coeff_neg, coeff_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact hx k

private lemma gauss_lemma_lift_exists (frame_derivative_formula : rank_one_valuation_extension L b) (p : Polynomial Ω) (hp : gauss_valuation_poly b p ≤ 1) :
    ∃ p' : Polynomial L, reduction_data_structure_perturbed_var_map_bounds b p p' := by
  have hc : ∀ k, ∃ l : L, b (p.coeff k - algebraMap L Ω l) < 1 :=
    fun k => frame_derivative_formula.residue _ ((coeff_bound_by_sup_norm_valuation_residue_field_approximation b p k).trans hp)
  choose f hf using hc
  refine ⟨∑ k ∈ p.support, monomial k (f k), fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hk
  · exact hf k
  · rw [notMem_support_iff.mp hk]
    simp

private lemma approx_unique_valuation_residue_field_approximation (frame_derivative_formula : rank_one_valuation_extension L b) (p : Polynomial Ω) (p' p'' : Polynomial L) (h' : reduction_data_structure_perturbed_var_map_bounds b p p')
    (h'' : reduction_data_structure_perturbed_var_map_bounds b p p'') : p' = p'' := by
  ext k
  have hlt : b (algebraMap L Ω (p'.coeff k - p''.coeff k)) < 1 := by
    have e : algebraMap L Ω (p'.coeff k - p''.coeff k) =
        (p.coeff k - algebraMap L Ω (p''.coeff k)) - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      rw [map_sub]; ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt (h'' k) (h' k))
  exact sub_eq_zero.mp (valuation_lt_one_implies_zero_valuation_residue_field_approximation b frame_derivative_formula _ hlt)

private lemma approx_gauss_lemma_bound (frame_derivative_formula : rank_one_valuation_extension L b) (p : Polynomial Ω) (p' : Polynomial L) (h : reduction_data_structure_perturbed_var_map_bounds b p p') :
    gauss_valuation_poly b p ≤ 1 ∧ (p' = 0 ↔ gauss_valuation_poly b p < 1) := by
  refine ⟨(sup_norm_iff_coefficient_bound b p 1).mpr fun k => approximation_bounded_by_one b frame_derivative_formula (h k), ?_, ?_⟩
  · rintro rfl
    obtain ⟨k, hk⟩ := sup_norm_attained_valuation_residue_field_approximation b p
    rw [hk]
    simpa using h k
  · intro hlt
    ext k
    rw [coeff_zero]
    refine valuation_lt_one_implies_zero_valuation_residue_field_approximation b frame_derivative_formula _ ?_
    have e : algebraMap L Ω (p'.coeff k) = p.coeff k - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt ((coeff_bound_by_sup_norm_valuation_residue_field_approximation b p k).trans_lt hlt) (h k))

private lemma approx_map_self (p' : Polynomial L) : reduction_data_structure_perturbed_var_map_bounds b (p'.map (algebraMap L Ω)) p' :=
  fun k => by simp

private lemma approx_add_valuation_residue_field_approximation (frame_derivative_formula : rank_one_valuation_extension L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : reduction_data_structure_perturbed_var_map_bounds b p p')
    (hq : reduction_data_structure_perturbed_var_map_bounds b q q') : reduction_data_structure_perturbed_var_map_bounds b (p + q) (p' + q') :=
  (approx_subring_def L b frame_derivative_formula).add_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma approx_mul_valuation_residue_field_approximation (frame_derivative_formula : rank_one_valuation_extension L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : reduction_data_structure_perturbed_var_map_bounds b p p')
    (hq : reduction_data_structure_perturbed_var_map_bounds b q q') : reduction_data_structure_perturbed_var_map_bounds b (p * q) (p' * q') :=
  (approx_subring_def L b frame_derivative_formula).mul_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma approx_det_valuation_residue_field_approximation (frame_derivative_formula : rank_one_valuation_extension L b) (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω))
    (m' : Matrix (Fin d) (Fin d) (Polynomial L)) (h : ∀ i j, reduction_data_structure_perturbed_var_map_bounds b (m i j) (m' i j)) :
    reduction_data_structure_perturbed_var_map_bounds b m.det m'.det := by
  let S := approx_subring_def L b frame_derivative_formula
  let M : Matrix (Fin d) (Fin d) S := fun i j => ⟨(m i j, m' i j), h i j⟩
  have h1 : ((RingHom.fst _ _).comp S.subtype).mapMatrix M = m := by
    ext i j
    rfl
  have h2 : ((RingHom.snd _ _).comp S.subtype).mapMatrix M = m' := by
    ext i j
    rfl
  have e1 := RingHom.map_det ((RingHom.fst _ _).comp S.subtype) M
  have e2 := RingHom.map_det ((RingHom.snd _ _).comp S.subtype) M
  rw [h1] at e1
  rw [h2] at e2
  rw [← e1, ← e2]
  exact M.det.2

private lemma valuation_dense (frame_derivative_formula : rank_one_valuation_extension L b) (c c' : Ω) (h : b c < b c') :
    ∃ e, b c < b e ∧ b e < b c' := by
  have hc' : c' ≠ 0 := fun h0 => by simp [h0] at h
  have h_bc_pos : 0 < b c' := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc')
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨s, hs0, hs1⟩ := frame_derivative_formula.small
    refine ⟨c' * s, ?_, ?_⟩
    · rw [map_zero, map_mul]
      exact mul_pos h_bc_pos (pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hs0))
    · rw [map_mul]
      exact mul_lt_of_lt_one_right h_bc_pos hs1
  · have := frame_derivative_formula.closed
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (c * c') (n := 2) (by norm_num)
    have hb : b e ^ 2 = b c * b c' := by rw [← map_pow, he, map_mul]
    have hcp : 0 < b c := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc)
    refine ⟨e, ?_, ?_⟩
    · have hsq : b c ^ 2 < b e ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_left h hcp
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq
    · have hsq : b e ^ 2 < b c' ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_right h h_bc_pos
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq

private lemma valuation_small_element_exists_valuation_residue_field_approximation (frame_derivative_formula : rank_one_valuation_extension L b) (s : ℝ≥0) (hs : 0 < s) : ∃ c, c ≠ 0 ∧ b c < s := by
  obtain ⟨t, height_of_finite_family_nonneg, height_eq_one_when_in_ring⟩ := frame_derivative_formula.small
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs height_eq_one_when_in_ring
  exact ⟨t ^ n, pow_ne_zero _ height_of_finite_family_nonneg, by rwa [map_pow]⟩

end Red

theorem valuation_extension_property_alt : valuation_extension_property_alias_valuation_main_theorems := by
  unfold valuation_extension_property_alias_valuation_main_theorems gauss_norm_exists
  intro L Ω _ _ _ b frame_derivative_formula
  exact
    { coeff := coeff_bound_by_sup_norm_valuation_residue_field_approximation b
      is_match_at := sup_norm_attained_valuation_residue_field_approximation b
      zero := sup_norm_eq_zero_iff b
      add := sup_norm_triangle_inequality b
      mul := gauss_lemma_mul b
      const := sup_norm_constant_polynomial b
      lin := sup_norm_linear_polynomial b
      eval := eval_bound_by_sup_norm b
      red := gauss_lemma_lift_exists b frame_derivative_formula
      uniq := approx_unique_valuation_residue_field_approximation b frame_derivative_formula
      size := approx_gauss_lemma_bound b frame_derivative_formula
      lift := approx_map_self b
      cast_zmod_add := approx_add_valuation_residue_field_approximation b frame_derivative_formula
      cast_zmod_mul := approx_mul_valuation_residue_field_approximation b frame_derivative_formula
      reduction_mod_N_preserves_det := approx_det_valuation_residue_field_approximation b frame_derivative_formula
      between := valuation_dense b frame_derivative_formula
      exists_val_special_element := valuation_small_element_exists_valuation_residue_field_approximation b frame_derivative_formula }

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
