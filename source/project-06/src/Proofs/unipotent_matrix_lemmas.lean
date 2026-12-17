module

public import Mathlib

@[expose] public section

namespace valuation_height_bounds_3

open Matrix Module
open scoped MatrixGroups

variable {p : ℕ}

private def upper_unipotent_valuation_height_bounds_5 (t : ZMod p) : GL (Fin 2) (ZMod p) :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

private def lower_unipotent (t : ZMod p) : GL (Fin 2) (ZMod p) :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

private lemma upper_unipotent_coe (t : ZMod p) :
    (upper_unipotent_valuation_height_bounds_5 t : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, t; 0, 1] :=
  rfl

private lemma lower_unipotent_coe (t : ZMod p) :
    (lower_unipotent t : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; t, 1] :=
  rfl

private lemma upper_unipotent_zero : upper_unipotent_valuation_height_bounds_5 (0 : ZMod p) = 1 :=
  Units.ext <| by simp [upper_unipotent_coe, one_fin_two]

private lemma upper_unipotent_mul (s t : ZMod p) :
    upper_unipotent_valuation_height_bounds_5 s * upper_unipotent_valuation_height_bounds_5 t = upper_unipotent_valuation_height_bounds_5 (s + t) :=
  Units.ext <| by simp [upper_unipotent_coe, add_comm]

private lemma upper_unipotent_pow (t : ZMod p) (n : ℕ) :
    upper_unipotent_valuation_height_bounds_5 t ^ n = upper_unipotent_valuation_height_bounds_5 ((n : ZMod p) * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, upper_unipotent_zero]
  | succ n ih => rw [pow_succ, ih, upper_unipotent_mul, Nat.cast_succ, add_one_mul]

private lemma lower_unipotent_zero : lower_unipotent (0 : ZMod p) = 1 :=
  Units.ext <| by simp [lower_unipotent_coe, one_fin_two]

private lemma upper_triangular_mul (s t : ZMod p) :
    lower_unipotent s * lower_unipotent t = lower_unipotent (s + t) :=
  Units.ext <| by simp [lower_unipotent_coe]

private lemma upper_triangular_pow_valuation_height_bounds_5_2 (t : ZMod p) (n : ℕ) :
    lower_unipotent t ^ n = lower_unipotent ((n : ZMod p) * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, lower_unipotent_zero]
  | succ n ih => rw [pow_succ, ih, upper_triangular_mul, Nat.cast_succ, add_one_mul]

variable [Fact p.Prime]

private lemma lower_triangular_all_in_subgroup {K : Subgroup (GL (Fin 2) (ZMod p))} {a : ZMod p} (ha : a ≠ 0)
    (hK : upper_unipotent_valuation_height_bounds_5 a ∈ K) (t : ZMod p) : upper_unipotent_valuation_height_bounds_5 t ∈ K := by
  have h := K.pow_mem hK (t / a).val
  rwa [upper_unipotent_pow, ZMod.natCast_zmod_val, div_mul_cancel₀ t ha] at h

private lemma upper_triangular_all_in_subgroup {K : Subgroup (GL (Fin 2) (ZMod p))} {a : ZMod p} (ha : a ≠ 0)
    (hK : lower_unipotent a ∈ K) (t : ZMod p) : lower_unipotent t ∈ K := by
  have h := K.pow_mem hK (t / a).val
  rwa [upper_triangular_pow_valuation_height_bounds_5_2, ZMod.natCast_zmod_val, div_mul_cancel₀ t ha] at h

private lemma sl2_decomposition_with_nonzero_offdiag {A : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : A.det = 1)
    (hc : A 1 0 ≠ 0) :
    A = !![1, (A 0 0 - 1) / A 1 0; 0, 1] * !![1, 0; A 1 0, 1] *
      !![1, (A 1 1 - 1) / A 1 0; 0, 1] := by
  rw [det_fin_two] at hA
  have hb : A 0 1 = (A 0 0 * A 1 1 - 1) / A 1 0 := by
    field_simp
    linear_combination -hA
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb] <;> field_simp <;> ring

private lemma sl2_generated_by_unipotents {K : Subgroup (GL (Fin 2) (ZMod p))}
    (hU : ∀ t, upper_unipotent_valuation_height_bounds_5 t ∈ K) (hL : ∀ t, lower_unipotent t ∈ K) (s : GL (Fin 2) (ZMod p))
    (hs : GeneralLinearGroup.det s = 1) : s ∈ K := by
  have key (s : GL (Fin 2) (ZMod p)) (hs : (s : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1)
      (hc : (s : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 ≠ 0) : s ∈ K := by
    set A := (s : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hfac : s = upper_unipotent_valuation_height_bounds_5 ((A 0 0 - 1) / A 1 0) * lower_unipotent (A 1 0) *
        upper_unipotent_valuation_height_bounds_5 ((A 1 1 - 1) / A 1 0) :=
      Units.ext (sl2_decomposition_with_nonzero_offdiag hs hc)
    rw [hfac]
    exact K.mul_mem (K.mul_mem (hU _) (hL _)) (hU _)
  have hs' : (s : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
    simpa using congrArg Units.val hs
  by_cases hc : (s : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · have det_bound_divisibility := hs'
    rw [det_fin_two, hc, mul_zero, sub_zero] at det_bound_divisibility
    have h1 : ((lower_unipotent 1 * s : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0
        ≠ 0 := by
      rw [Units.val_mul, lower_unipotent_coe, mul_apply, Fin.sum_univ_two, hc]
      simpa using left_ne_zero_of_mul_eq_one det_bound_divisibility
    have h2 := key _ (by rw [Units.val_mul, det_mul, hs', lower_unipotent_coe, det_fin_two_of]; ring)
      h1
    simpa using K.mul_mem (K.inv_mem (hL 1)) h2
  · exact key s hs' hc

private lemma matrix_cayley_hamilton_2x2 (N : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    N * N = N.trace • N - N.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, trace_fin_two, det_fin_two] <;> ring

private lemma nilpotent_2x2_squared_zero {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ^ p = 0) :
    N * N = 0 := by
  have hp := (Fact.out : p.Prime)
  have det_bound_divisibility : N.det = 0 := by
    have h := congrArg det hN
    rw [det_pow, det_zero] at h
    exact eq_zero_of_pow_eq_zero h
  have hsq := matrix_cayley_hamilton_2x2 N
  rw [det_bound_divisibility, zero_smul, sub_zero] at hsq
  have house_pow_le_pow_house (k : ℕ) : N ^ (k + 1) = N.trace ^ k • N := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_assoc, hsq, smul_smul, pow_succ]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
  have hk' := house_pow_le_pow_house k
  rw [← hk, hN, eq_comm, smul_eq_zero] at hk'
  rcases hk' with h | h
  · rw [hsq, eq_zero_of_pow_eq_zero h, zero_smul]
  · rw [h, zero_mul]

private lemma order_p_matrix_fixed_vector_structure {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hMp : M ^ p = 1)
    (hM1 : M ≠ 1) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ M *ᵥ v = v ∧ (∀ x, ∃ c : ZMod p, M *ᵥ x = x + c • v) ∧
      ∀ x, M *ᵥ x = x → ∃ c : ZMod p, c • v = x := by
  set N := M - 1 with hN
  have hMN (x : Fin 2 → ZMod p) : M *ᵥ x = x + N *ᵥ x := by simp [hN, sub_mulVec]
  have h_intro_26 : N ^ p = 0 := by
    have h := add_pow_char_of_commute p (Commute.one_left N)
    rwa [hN, add_sub_cancel, hMp, one_pow, left_eq_add] at h
  have hNN := nilpotent_2x2_squared_zero h_intro_26
  obtain ⟨x, hx⟩ : ∃ x, N *ᵥ x ≠ 0 := by
    by_contra! h
    exact sub_ne_zero.mpr hM1 <| toLin'.injective <| LinearMap.ext fun x => by
      rw [toLin'_apply, h x, map_zero, LinearMap.zero_apply]
  set v := N *ᵥ x
  have hle : LinearMap.range (toLin' N) ≤ LinearMap.ker (toLin' N) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, toLin'_apply, toLin'_apply, mulVec_mulVec, hNN, zero_mulVec]
  have boolean_component_weight : Submodule.span (ZMod p) {v} ≤ LinearMap.range (toLin' N) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x, toLin'_apply N x⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker (toLin' N)
  have h1 := Submodule.finrank_mono boolean_component_weight
  have h2 := Submodule.finrank_mono hle
  rw [finrank_span_singleton hx] at h1
  rw [finrank_fin_fun] at hrank
  have existence_of_differentiable_determinant_function : Submodule.span (ZMod p) {v} = LinearMap.ker (toLin' N) :=
    Submodule.eq_of_le_of_finrank_eq (boolean_component_weight.trans hle) (by rw [finrank_span_singleton hx]; omega)
  have hmem (y : Fin 2 → ZMod p) (hy : N *ᵥ y = 0) : ∃ c : ZMod p, c • v = y := by
    rw [← Submodule.mem_span_singleton, existence_of_differentiable_determinant_function, LinearMap.mem_ker, toLin'_apply]
    exact hy
  refine ⟨v, hx, ?_, fun y => ?_, fun y hy => hmem y ?_⟩
  · rw [hMN, show N *ᵥ v = 0 by rw [mulVec_mulVec, hNN, zero_mulVec], add_zero]
  · obtain ⟨c, hc⟩ := hmem (N *ᵥ y) (by rw [mulVec_mulVec, hNN, zero_mulVec])
    exact ⟨c, by rw [hMN, hc]⟩
  · rwa [hMN, add_eq_left] at hy

private def matrix_from_columns (v w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![v 0, w 0; v 1, w 1]

private lemma matrix_from_columns_mulVec (v w u : Fin 2 → ZMod p) :
    matrix_from_columns v w *ᵥ u = u 0 • v + u 1 • w := by
  ext i
  fin_cases i <;> simp [matrix_from_columns, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma matrix_from_columns_det_nonzero {v w : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0)
    (hw : ∀ c : ZMod p, w ≠ c • v) : (matrix_from_columns v w).det ≠ 0 := by
  intro h
  obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.mpr h
  rw [matrix_from_columns_mulVec] at hu
  have hu1 : u 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero, smul_eq_zero] at hu
    exact hu0 (funext fun i => by fin_cases i <;> simp [hu.resolve_right boolean_component_weight, h1])
  refine hw (-(u 0 / u 1)) (funext fun i => ?_)
  have hi := congrFun hu i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  field_simp
  linear_combination hi

private lemma matrix_eq_of_mulVec_eq_valuation_height_bounds_5 {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  toLin'.injective (LinearMap.ext fun u => by simpa using h u)

theorem subgroup_order_dvd_p_dichotomy (G : Subgroup (GL (Fin 2) (ZMod p))) (hdvd : p ∣ Nat.card G) :
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact (Fact.out : p.Prime).one_lt.ne (by rw [← hg, orderOf_one])
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) with hM
  have hgp := pow_orderOf_eq_one g
  rw [hg] at hgp
  have hMp : M ^ p = 1 := by
    rw [hM, ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hgp]
    rfl
  have hM1 : M ≠ 1 := fun h => hg1 (Subtype.ext (Units.ext h))
  obtain ⟨v, cons_le_sum_pairs, h_eval_property, homogeneous_component_preserved_under_move, hfix⟩ := order_p_matrix_fixed_vector_structure hMp hM1
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ h ∈ G, ∃ c : ZMod p, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v
  · exact Or.inl ⟨v, cons_le_sum_pairs, cubic_diophantine_bound_for_helper_fn⟩
  refine Or.inr ?_
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨h, hG, hw⟩ := cubic_diophantine_bound_for_helper_fn
  set H : Matrix (Fin 2) (Fin 2) (ZMod p) := (h : Matrix (Fin 2) (Fin 2) (ZMod p))
  set H' : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))
  have h_extra_10 : H * H' = 1 := Units.mul_inv h
  have h_unit_inverse : H' * H = 1 := Units.inv_mul h
  set w := H *ᵥ v
  obtain ⟨a, ha⟩ := homogeneous_component_preserved_under_move w
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hfix w (by rw [ha, zero_smul, add_zero])
    exact hw c hc.symm
  obtain ⟨b, hb⟩ := homogeneous_component_preserved_under_move (H' *ᵥ v)
  have aeval_vanishes_2 : H *ᵥ (H' *ᵥ v) = v := by rw [mulVec_mulVec, h_extra_10, one_mulVec]
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hfix _ (by rw [hb, zero_smul, add_zero])
    have hvw : v = c • w := by rw [← aeval_vanishes_2, ← hc, mulVec_smul]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact cons_le_sum_pairs (by simpa using hvw)
    exact hw c⁻¹ (by rw [hvw, smul_smul, inv_mul_cancel₀ hc0, one_smul])
  have h_row_op_closed : (H * M * H') *ᵥ v = v + b • w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_add, aeval_vanishes_2, mulVec_smul]
  have ih_result : H' *ᵥ w = v := by rw [show w = H *ᵥ v from rfl, mulVec_mulVec, h_unit_inverse, one_mulVec]
  have torsion_eq : (H * M * H') *ᵥ w = w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ih_result, h_eval_property]
  have hQ := matrix_from_columns_det_nonzero cons_le_sum_pairs hw
  set Q := GeneralLinearGroup.mkOfDetNeZero _ hQ
  set K := G.comap (MulAut.conj Q).toMonoidHom
  have hconj {s k : GL (Fin 2) (ZMod p)} (hk : k ∈ G)
      (hs : matrix_from_columns v w * s = k * matrix_from_columns v w) : s ∈ K := by
    have hQs : Q * s = k * Q := Units.ext hs
    simpa [K, hQs] using hk
  have hU : upper_unipotent_valuation_height_bounds_5 a ∈ K := hconj g.2 <| matrix_eq_of_mulVec_eq_valuation_height_bounds_5 fun u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_from_columns_mulVec, matrix_from_columns_mulVec, mulVec_add,
      mulVec_smul, mulVec_smul, h_eval_property, ha]
    simp [upper_unipotent_coe, mulVec, dotProduct, Fin.sum_univ_two]
    module
  have hL : lower_unipotent b ∈ K := hconj (G.mul_mem (G.mul_mem hG g.2) (G.inv_mem hG)) <|
    matrix_eq_of_mulVec_eq_valuation_height_bounds_5 fun u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_from_columns_mulVec, matrix_from_columns_mulVec,
        show ((h * g * h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = H * M * H'
          from rfl, mulVec_add, mulVec_smul, mulVec_smul, h_row_op_closed, torsion_eq]
      simp [lower_unipotent_coe, mulVec, dotProduct, Fin.sum_univ_two]
      module
  intro s
  have hs := sl2_generated_by_unipotents (lower_triangular_all_in_subgroup ha0 hU) (upper_triangular_all_in_subgroup corollary_Q hL)
    (Q⁻¹ * s * Q)
    (by rw [map_mul, map_mul, map_inv, SpecialLinearGroup.coeToGL_det, mul_one, inv_mul_cancel])
  simpa [K, mul_assoc] using hs

end valuation_height_bounds_3
