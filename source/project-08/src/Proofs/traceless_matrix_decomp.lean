module

public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4.matrix_two_by_two_structure

open Matrix MulAction

open scoped MatrixGroups Classical

section h_section_20

variable {F : Type*} [Field F]

noncomputable def traceless_part (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  A - (A.trace / 2) • 1

def is_non_scalar (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1

lemma traceless_part_explicit (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    traceless_part A = !![(A 0 0 - A 1 1) / 2, A 0 1; A 1 0, (A 1 1 - A 0 0) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceless_part, trace_fin_two] <;> field_simp <;> ring

lemma traceless_part_has_zero_trace (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    (traceless_part A).trace = 0 := by
  rw [traceless_part_explicit h2, trace_fin_two_of]
  ring

lemma matrix_decomposition_matrix_two_by_two_structure (A : Matrix (Fin 2) (Fin 2) F) :
    A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + traceless_part A := by
  simp [traceless_part]

lemma traceless_part_commutes (A : Matrix (Fin 2) (Fin 2) F) :
    A * traceless_part A = traceless_part A * A := by
  simp [traceless_part, mul_sub, sub_mul]

lemma traceless_matrix_squared {J : Matrix (Fin 2) (Fin 2) F} (left_kernel_of_one_minus_eps : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [trace_fin_two] at left_kernel_of_one_minus_eps
  have hd_one_one : J 1 1 = -J 0 0 := by linear_combination left_kernel_of_one_minus_eps
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, hd_one_one] <;> ring

lemma traceless_commuting_matrix_is_scalar_multiple (h2 : (2 : F) ≠ 0) {A J : Matrix (Fin 2) (Fin 2) F}
    (hA : is_non_scalar A) (left_kernel_of_one_minus_eps : J.trace = 0) (hc : A * J = J * A) :
    ∃ c : F, J = c • traceless_part A := by
  rw [trace_fin_two] at left_kernel_of_one_minus_eps
  have hd_one_one : J 1 1 = -J 0 0 := by linear_combination left_kernel_of_one_minus_eps
  have block_matrix_product_first_entry := congrFun (congrFun hc 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun hc 0) 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hd_one_one] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  rw [traceless_part_explicit h2]
  rcases hA with hb | hc' | hd
  · refine ⟨J 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd_one_one] <;> field_simp <;>
      (first
        | linear_combination h_upper_unipotent_apply
        | linear_combination -h_upper_unipotent_apply
        | linear_combination block_matrix_product_first_entry)
  · refine ⟨J 1 0 / A 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd_one_one] <;> field_simp <;>
      (first
        | linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
        | linear_combination -frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
        | linear_combination block_matrix_product_first_entry
        | linear_combination -block_matrix_product_first_entry)
  · have hd' : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hd
    refine ⟨2 * J 0 0 / (A 0 0 - A 1 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd_one_one] <;> field_simp <;>
      (first
        | linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
        | linear_combination -frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
        | linear_combination h_upper_unipotent_apply
        | linear_combination -h_upper_unipotent_apply
        | ring)

end h_section_20


section Modular

variable {p : ℕ} [Fact p.Prime]

lemma two_ne_zero_mod_p_tangent_vector_properties (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := (Fact.out : p.Prime).two_le
  omega

lemma center_element_is_scalar_matrix {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) : ∃ a : ZMod p, g.1 = a • 1 := by
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  exact ⟨a, by rw [← ha]; simp [Matrix.smul_one_eq_diagonal]⟩

lemma scalar_matrix_in_center {g : GL (Fin 2) (ZMod p)} (a : ZMod p)
    (h : g.1 = a • 1) : g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  rw [Subgroup.mem_center_iff]
  intro x
  ext1
  simp [h]

lemma noncentral_element_is_invertible {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : is_non_scalar g.1 := by
  by_contra h
  simp only [is_non_scalar, not_or, not_not] at h
  obtain ⟨height_zero_one_bound, eval_sum_result, hd⟩ := h
  apply hg
  refine scalar_matrix_in_center (g.1 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [height_zero_one_bound, eval_sum_result, hd]

lemma power_of_scalar_plus_nilpotent {s : ZMod p} {T : Matrix (Fin 2) (Fin 2) (ZMod p)} (hT : T * T = 0)
    (k : ℕ) : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + T) ^ (k + 1) =
      s ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (((k + 1 : ℕ) : ZMod p) * s ^ k) • T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hT, smul_zero, add_zero]
    push_cast
    module

lemma noncentral_adjugate_nonsingular (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hG : ¬ p ∣ Nat.card G) {g : GL (Fin 2) (ZMod p)} (h_g_dominates : g ∈ G)
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : (traceless_part g.1).det ≠ 0 := by
  have h2 := two_ne_zero_mod_p_tangent_vector_properties hp
  intro det_bound_divisibility
  set T := traceless_part g.1 with ht_def
  set s := g.1.trace / 2 with hs
  have hT : T * T = 0 := by
    rw [traceless_matrix_squared (traceless_part_has_zero_trace h2 _), det_bound_divisibility]
    simp
  have valuation_subring_integral_2 : T ≠ 0 := by
    intro h0
    apply hg
    refine scalar_matrix_in_center s ?_
    rw [matrix_decomposition_matrix_two_by_two_structure g.1, ← ht_def, h0, add_zero]
  have hm := orderOf_pos g
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = k + 1 := ⟨orderOf g - 1, by omega⟩
  have house_pow_le_pow_house := power_of_scalar_plus_nilpotent (s := s) hT k
  rw [← matrix_decomposition_matrix_two_by_two_structure, ← hk] at house_pow_le_pow_house
  have h1 : g.1 ^ orderOf g = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  rw [h1] at house_pow_le_pow_house
  have pred_trace := congrArg Matrix.trace house_pow_le_pow_house
  rw [trace_add, trace_smul, trace_smul, traceless_part_has_zero_trace h2, trace_one] at pred_trace
  simp only [Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at pred_trace
  have hs1 : s ^ orderOf g = 1 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by exact_mod_cast h2
    exact mul_right_cancel₀ h2' (pred_trace.symm.trans (one_mul _).symm)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hs1
    exact zero_ne_one hs1
  rw [hs1, one_smul] at house_pow_le_pow_house
  have hz : ((orderOf g : ZMod p) * s ^ k) • T = 0 := by
    rw [← add_right_inj (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), add_zero]
    exact house_pow_le_pow_house.symm
  rw [smul_eq_zero, mul_eq_zero] at hz
  rcases hz with (house_pow_le_pow_house | house_pow_le_pow_house) | house_pow_le_pow_house
  · rw [CharP.cast_eq_zero_iff (ZMod p) p] at house_pow_le_pow_house
    apply hG
    have hdvd := orderOf_dvd_natCard (⟨g, h_g_dominates⟩ : G)
    rw [Subgroup.orderOf_mk] at hdvd
    exact house_pow_le_pow_house.trans hdvd
  · exact pow_ne_zero k hs0 house_pow_le_pow_house
  · exact valuation_subring_integral_2 house_pow_le_pow_house

noncomputable scoped instance galois_field_p2_fintype : Fintype (GaloisField p 2) := Fintype.ofFinite _

lemma every_nonzero_zmod_p_element_has_sqrt_in_galois (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∃ c : GaloisField p 2, c * c = algebraMap (ZMod p) (GaloisField p 2) a := by
  have hchar : ringChar (GaloisField p 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 2) p]
    exact hp
  have kernel_nonzero : algebraMap (ZMod p) (GaloisField p 2) a ≠ 0 :=
    (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr ha
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  obtain ⟨r, hr⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp)
  have exp_nilpotent_intertiner : p ^ 2 / 2 = (p - 1) * (r + 1) := by
    rw [hr, Nat.add_sub_cancel]
    have : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    rw [this, Nat.mul_add_div (by norm_num)]
    norm_num
  have hsq : algebraMap (ZMod p) (GaloisField p 2) a ^ (Fintype.card (GaloisField p 2) / 2) =
      1 := by
    rw [hcard, exp_nilpotent_intertiner, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, one_pow]
  obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar kernel_nonzero).mpr hsq
  exact ⟨c, hc.symm⟩

end Modular

section valuation_height_bounds_2

variable {p : ℕ} [Fact p.Prime]

noncomputable def gl_map_to_galois (p : ℕ) [Fact p.Prime] :
    GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2) :=
  GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2))

lemma gl_map_to_galois_apply (g : GL (Fin 2) (ZMod p)) :
    (gl_map_to_galois p g).1 = g.1.map (algebraMap (ZMod p) (GaloisField p 2)) := rfl

def is_admissible_involution (G : Subgroup (GL (Fin 2) (ZMod p)))
    (J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) : Prop :=
  J * J = 1 ∧ J.trace = 0 ∧ ∃ h ∈ G, h ∉ Subgroup.center (GL (Fin 2) (ZMod p)) ∧
    (gl_map_to_galois p h).1 * J = J * (gl_map_to_galois p h).1

abbrev cross_term_type (G : Subgroup (GL (Fin 2) (ZMod p))) : Type :=
  {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2) // is_admissible_involution G J}

lemma conjugation_preserves_admissible {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (left_kernel_of_one_minus_eps : is_admissible_involution G J) (g : G) :
    is_admissible_involution G ((gl_map_to_galois p g).1 * J * (gl_map_to_galois p g)⁻¹.1) := by
  obtain ⟨h1, h2, h, hG, morphism_evaluation_at_points, hc⟩ := left_kernel_of_one_minus_eps
  set A := gl_map_to_galois p g
  have hAB : A.1 * A⁻¹.1 = 1 := A.mul_inv
  have hBA : A⁻¹.1 * A.1 = 1 := A.inv_mul
  refine ⟨?_, ?_, g * h * (g : GL (Fin 2) (ZMod p))⁻¹,
    G.mul_mem (G.mul_mem g.2 hG) (G.inv_mem g.2), ?_, ?_⟩
  · calc A.1 * J * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * (J * (A⁻¹.1 * A.1) * J) * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = 1 := by rw [hBA, mul_one, h1, mul_one, hAB]
  · rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul, h2]
  · intro hz
    apply morphism_evaluation_at_points
    have := (inferInstance : (Subgroup.center (GL (Fin 2) (ZMod p))).Normal).conj_mem _ hz
      (g : GL (Fin 2) (ZMod p))⁻¹
    simpa [mul_assoc] using this
  · have hH : (gl_map_to_galois p (g * h * (g : GL (Fin 2) (ZMod p))⁻¹)).1 =
        A.1 * (gl_map_to_galois p h).1 * A⁻¹.1 := by
      simp [A, map_mul, map_inv]
    rw [hH]
    set H := (gl_map_to_galois p h).1
    calc A.1 * H * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * H * (A⁻¹.1 * A.1) * J * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = A.1 * (H * J) * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * (J * H) * A⁻¹.1 := by rw [hc]
      _ = A.1 * J * (A⁻¹.1 * A.1) * H * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * J * A⁻¹.1 * (A.1 * H * A⁻¹.1) := by simp only [mul_assoc]

noncomputable scoped instance (G : Subgroup (GL (Fin 2) (ZMod p))) : MulAction G (cross_term_type G) where
  smul g J := ⟨(gl_map_to_galois p g).1 * J.1 * (gl_map_to_galois p g)⁻¹.1, conjugation_preserves_admissible J.2 g⟩
  one_smul J := Subtype.ext (by
    change (gl_map_to_galois p ((1 : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (gl_map_to_galois p ((1 : G) : GL (Fin 2) (ZMod p)))⁻¹.1 = J.1
    simp)
  mul_smul g h J := Subtype.ext (by
    change (gl_map_to_galois p ((g * h : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (gl_map_to_galois p ((g * h : G) : GL (Fin 2) (ZMod p)))⁻¹.1 =
      (gl_map_to_galois p g).1 * ((gl_map_to_galois p h).1 * J.1 * (gl_map_to_galois p h)⁻¹.1) * (gl_map_to_galois p g)⁻¹.1
    simp [map_mul, mul_assoc])

lemma smul_balanced_partition_eval {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : cross_term_type G) :
    (g • J).1 = (gl_map_to_galois p g).1 * J.1 * (gl_map_to_galois p g)⁻¹.1 := rfl

lemma commutant_equiv_centralizer_commute {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : cross_term_type G) :
    g • J = J ↔ (gl_map_to_galois p g).1 * J.1 = J.1 * (gl_map_to_galois p g).1 := by
  have hAB : (gl_map_to_galois p g).1 * (gl_map_to_galois p g)⁻¹.1 = 1 := (gl_map_to_galois p g).mul_inv
  have hBA : (gl_map_to_galois p g)⁻¹.1 * (gl_map_to_galois p g).1 = 1 := (gl_map_to_galois p g).inv_mul
  rw [Subtype.ext_iff, smul_balanced_partition_eval]
  constructor
  · intro h
    calc (gl_map_to_galois p g).1 * J.1 = (gl_map_to_galois p g).1 * J.1 * (gl_map_to_galois p g)⁻¹.1 * (gl_map_to_galois p g).1 := by
          rw [mul_assoc _ (gl_map_to_galois p g)⁻¹.1, hBA, mul_one]
      _ = J.1 * (gl_map_to_galois p g).1 := by rw [h]
  · intro h
    rw [h, mul_assoc, hAB, mul_one]

lemma neg_j_in_commutant {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (left_kernel_of_one_minus_eps : is_admissible_involution G J) : is_admissible_involution G (-J) := by
  obtain ⟨h1, h2, h, hG, morphism_evaluation_at_points, hc⟩ := left_kernel_of_one_minus_eps
  exact ⟨by rw [neg_mul_neg, h1], by rw [trace_neg, h2, neg_zero], h, hG, morphism_evaluation_at_points,
    by rw [Matrix.mul_neg, Matrix.neg_mul, hc]⟩

end valuation_height_bounds_2

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

lemma two_ne_zero_in_gf_p2 (hp : p ≠ 2) : (2 : GaloisField p 2) ≠ 0 := by
  have := (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr (two_ne_zero_mod_p_tangent_vector_properties hp)
  rwa [map_ofNat] at this

lemma trace_map_compat_gf (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p)) :
    (traceless_part g.1).map (algebraMap (ZMod p) (GaloisField p 2)) =
      traceless_part (gl_map_to_galois p g).1 := by
  rw [traceless_part_explicit (two_ne_zero_mod_p_tangent_vector_properties hp), traceless_part_explicit (two_ne_zero_in_gf_p2 hp),
    gl_map_to_galois_apply]
  ext i j
  have h_algebra_map_two : algebraMap (ZMod p) (GaloisField p 2) 2 = 2 := map_ofNat _ 2
  fin_cases i <;> fin_cases j <;> simp [map_div₀, h_algebra_map_two]

lemma condition_preserved_under_lift {g : GL (Fin 2) (ZMod p)} (hg : is_non_scalar g.1) :
    is_non_scalar (gl_map_to_galois p g).1 := by
  have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
  simp only [is_non_scalar, gl_map_to_galois_apply, Matrix.map_apply] at hg ⊢
  rcases hg with h | h | h
  · exact Or.inl ((map_ne_zero _).mpr h)
  · exact Or.inr (Or.inl ((map_ne_zero _).mpr h))
  · exact Or.inr (Or.inr fun e => h (hinj e))

lemma fixed_commutant_classification (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ c : GaloisField p 2, c ≠ 0 ∧ is_admissible_involution G (c • traceless_part (gl_map_to_galois p h).1) ∧
      ∀ J : cross_term_type G, h • J = J ↔ (J.1 = c • traceless_part (gl_map_to_galois p h).1 ∨
        J.1 = -(c • traceless_part (gl_map_to_galois p h).1)) := by
  set φ := algebraMap (ZMod p) (GaloisField p 2) with hφ
  set D := (traceless_part (h : GL (Fin 2) (ZMod p)).1).det with hD
  have hD0 : D ≠ 0 := noncentral_adjugate_nonsingular hp hG h.2 hh
  obtain ⟨c, hc⟩ := every_nonzero_zmod_p_element_has_sqrt_in_galois hp (-D⁻¹) (neg_ne_zero.mpr (inv_ne_zero hD0))
  set T := traceless_part (gl_map_to_galois p h).1 with hT
  have h2 := two_ne_zero_in_gf_p2 hp
  have trace_eq_zero : T.trace = 0 := traceless_part_has_zero_trace h2 _
  have h_det_ne_zero_2 : T.det = φ D := by
    rw [hT, ← trace_map_compat_gf hp, hD, RingHom.map_det]
    rfl
  have h_indep_family : T * T = (-φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [traceless_matrix_squared trace_eq_zero, h_det_ne_zero_2]
  have h_phi_d_ne_zero : φ D ≠ 0 := (map_ne_zero φ).mpr hD0
  have h_entropy_bound_4 : c * c * -φ D = 1 := by
    rw [hc, map_neg, map_inv₀, neg_mul_neg, inv_mul_cancel₀ h_phi_d_ne_zero]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h_entropy_bound_4
  have hsq : ∀ c' : GaloisField p 2, (c' • T) * (c' • T) =
      (c' * c' * -φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    intro c'
    rw [smul_mul_smul_comm, h_indep_family, smul_smul]
  have hcomm : (gl_map_to_galois p h).1 * T = T * (gl_map_to_galois p h).1 := traceless_part_commutes _
  have degree_bound_eq_2 : is_admissible_involution G (c • T) :=
    ⟨by rw [hsq, h_entropy_bound_4, one_smul], by rw [trace_smul, trace_eq_zero, smul_zero], h, h.2, hh,
      by rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]⟩
  refine ⟨c, hc0, degree_bound_eq_2, fun J => ?_⟩
  rw [commutant_equiv_centralizer_commute]
  constructor
  · intro left_kernel_of_one_minus_eps
    obtain ⟨c', hc'⟩ := traceless_commuting_matrix_is_scalar_multiple h2
      (condition_preserved_under_lift (noncentral_element_is_invertible hh)) J.2.2.1 left_kernel_of_one_minus_eps
    have h_period_domain_exists := J.2.1
    rw [hc', hsq] at h_period_domain_exists
    have e1 : c' * c' * -φ D = 1 := by
      have := congrFun (congrFun h_period_domain_exists 0) 0
      simpa using this
    have hcc : c' * c' = c * c :=
      mul_right_cancel₀ (neg_ne_zero.mpr h_phi_d_ne_zero) (e1.trans h_entropy_bound_4.symm)
    rcases mul_self_eq_mul_self_iff.mp hcc with e | e
    · left
      rw [hc', e]
    · right
      rw [hc', e, neg_smul]
  · rintro (left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps) <;> rw [left_kernel_of_one_minus_eps]
    · rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, hcomm, Matrix.smul_mul]

lemma fixed_commutant_card_two (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    Fintype.card (fixedBy (cross_term_type G) h) = 2 := by
  obtain ⟨c, hc0, degree_bound_eq_2, hfix⟩ := fixed_commutant_classification hp hG h hh
  set P : cross_term_type G := ⟨_, degree_bound_eq_2⟩ with hP
  set Q : cross_term_type G := ⟨_, neg_j_in_commutant degree_bound_eq_2⟩ with hQ
  have hPQ : P ≠ Q := by
    intro e
    have e' : c • traceless_part (gl_map_to_galois p h).1 = -(c • traceless_part (gl_map_to_galois p h).1) :=
      congrArg Subtype.val e
    have h0 : c • traceless_part (gl_map_to_galois p h).1 = 0 := by
      have h2 : (2 : GaloisField p 2) • (c • traceless_part (gl_map_to_galois p h).1) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [e']
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (two_ne_zero_in_gf_p2 hp)
    have h1 := degree_bound_eq_2.1
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  have h_set_eq_singleton : fixedBy (cross_term_type G) h = {P, Q} := by
    ext J
    rw [mem_fixedBy, hfix, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, h_set_eq_singleton, Set.ncard_pair hPQ]

lemma central_element_fixes_commutant (g : G)
    (hg : (g : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p))) (J : cross_term_type G) :
    g • J = J := by
  rw [commutant_equiv_centralizer_commute]
  obtain ⟨a, ha⟩ := center_element_is_scalar_matrix hg
  have is_unit_preserved_under_ring_map : (g : GL (Fin 2) (ZMod p)).1.map (algebraMap (ZMod p) (GaloisField p 2)) =
      algebraMap (ZMod p) (GaloisField p 2) a • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [gl_map_to_galois_apply, is_unit_preserved_under_ring_map, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Fixed

end valuation_height_bounds_4.matrix_two_by_two_structure
