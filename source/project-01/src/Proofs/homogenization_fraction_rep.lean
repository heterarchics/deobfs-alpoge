import Proofs.valuation_wronskian_implications

noncomputable section

open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.schneider_transcendence_height.homogenization_and_fraction_representation

section Homogeneous

variable {σ k F : Type} [Field k] [Field F] [Algebra k F]

theorem aeval_homogeneous_scaling_weighted_dehomogenization_cone {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : F)
    (v : σ → F) : aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← total_coeff_degree, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {M : ℕ}

def homogenize_via_X0 (P : MvPolynomial (Fin (M + 1)) k) : MvPolynomial (Fin (M + 1)) k :=
  ∑ e ∈ Finset.range (P.totalDegree + 1), X 0 ^ (P.totalDegree - e) * homogeneousComponent e P

theorem homogenize_is_homogeneous_homogenization_and_fraction_representation (P : MvPolynomial (Fin (M + 1)) k) :
    (homogenize_via_X0 P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (P.totalDegree - e)).mul
    (homogeneousComponent_isHomogeneous e P)
  rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))] at h

theorem homogenize_agrees_when_x0_is_one {v : Fin (M + 1) → F} (ratio_le_sum_cross : v 0 = 1) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval v (homogenize_via_X0 P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [homogenize_via_X0, ratio_le_sum_cross, map_sum]

theorem homogenize_dehomogenization_identity (y : Fin (M + 1) → F) (h0 : y 0 ≠ 0) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval (fun i => (y 0)⁻¹ * y i) P = (y 0)⁻¹ ^ P.totalDegree * aeval y (homogenize_via_X0 P) := by
  rw [← homogenize_agrees_when_x0_is_one (v := fun i => (y 0)⁻¹ * y i) (inv_mul_cancel₀ h0),
    aeval_homogeneous_scaling_weighted_dehomogenization_cone (homogenize_is_homogeneous_homogenization_and_fraction_representation P)]

end Homogeneous

section Fractions

variable {σ k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  {x : σ → K} {v : σ → F}

variable (x v) in
def is_integral_element_unit_ball_integral_closure (a : K) (PQ : MvPolynomial σ k × MvPolynomial σ k) : Prop :=
  aeval v PQ.2 ≠ 0 ∧ aeval x PQ.2 * a = aeval x PQ.1

theorem fraction_representation_addition {a b : K} {PQ pq_pair : MvPolynomial σ k × MvPolynomial σ k} (ha : is_integral_element_unit_ball_integral_closure x v a PQ)
    (hb : is_integral_element_unit_ball_integral_closure x v b pq_pair) :
    is_integral_element_unit_ball_integral_closure x v (a + b) (PQ.1 * pq_pair.2 + pq_pair.1 * PQ.2, PQ.2 * pq_pair.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul, map_add]
  linear_combination aeval x pq_pair.2 * ha.2 + aeval x PQ.2 * hb.2

theorem rep_mul_homogenization_and_fraction_representation {a b : K} {PQ pq_pair : MvPolynomial σ k × MvPolynomial σ k} (ha : is_integral_element_unit_ball_integral_closure x v a PQ)
    (hb : is_integral_element_unit_ball_integral_closure x v b pq_pair) : is_integral_element_unit_ball_integral_closure x v (a * b) (PQ.1 * pq_pair.1, PQ.2 * pq_pair.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul]
  linear_combination (aeval x pq_pair.2 * b) * ha.2 + aeval x PQ.1 * hb.2

theorem rep_neg {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k} (ha : is_integral_element_unit_ball_integral_closure x v a PQ) :
    is_integral_element_unit_ball_integral_closure x v (-a) (-PQ.1, PQ.2) := by
  refine ⟨ha.1, ?_⟩
  simp only [map_neg]
  linear_combination -ha.2

theorem rep_algebra_map (c : k) : is_integral_element_unit_ball_integral_closure x v (algebraMap k K c) (C c, 1) := by
  simp [is_integral_element_unit_ball_integral_closure]

theorem rep_variable (i : σ) : is_integral_element_unit_ball_integral_closure x v (x i) ((X i : MvPolynomial σ k), 1) := by
  simp [is_integral_element_unit_ball_integral_closure]

variable (k x v) in
def zero_preserving : Prop := ∀ P : MvPolynomial σ k, aeval x P = 0 → aeval v P = 0

theorem rep_ratio_well_defined (ratio_le_sum_cross : zero_preserving k x v) {a : K} {PQ pq_pair : MvPolynomial σ k × MvPolynomial σ k}
    (h : is_integral_element_unit_ball_integral_closure x v a PQ) (h' : is_integral_element_unit_ball_integral_closure x v a pq_pair) :
    aeval v PQ.1 / aeval v PQ.2 = aeval v pq_pair.1 / aeval v pq_pair.2 := by
  rw [div_eq_div_iff h.1 h'.1]
  have := ratio_le_sum_cross (PQ.1 * pq_pair.2 - pq_pair.1 * PQ.2) (by simp only [map_sub, map_mul, ← h.2, ← h'.2]; ring)
  simpa [map_sub, map_mul, sub_eq_zero] using this

variable (k x v) in
def represented_subring : Subring K where
  carrier := {a | ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, is_integral_element_unit_ball_integral_closure x v a PQ}
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, rep_mul_homogenization_and_fraction_representation ha hb⟩
  one_mem' := ⟨(1, 1), by simp [is_integral_element_unit_ball_integral_closure]⟩
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, fraction_representation_addition ha hb⟩
  zero_mem' := ⟨(0, 1), by simp [is_integral_element_unit_ball_integral_closure]⟩
  neg_mem' := fun ⟨_, ha⟩ => ⟨_, rep_neg ha⟩

theorem mem_represented_subring {a : K} :
    a ∈ represented_subring k x v ↔ ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, is_integral_element_unit_ball_integral_closure x v a PQ :=
  Iff.rfl

variable (k x v) in
def choose_rep (a : represented_subring k x v) : MvPolynomial σ k × MvPolynomial σ k :=
  (mem_represented_subring.mp a.2).choose

theorem choose_rep_spec (a : represented_subring k x v) : is_integral_element_unit_ball_integral_closure x v a (choose_rep k x v a) :=
  (mem_represented_subring.mp a.2).choose_spec

variable (k x v) in
def eval_rep (a : represented_subring k x v) : F := aeval v (choose_rep k x v a).1 / aeval v (choose_rep k x v a).2

theorem eval_rep_any (ratio_le_sum_cross : zero_preserving k x v) {a : represented_subring k x v}
    {PQ : MvPolynomial σ k × MvPolynomial σ k} (h : is_integral_element_unit_ball_integral_closure x v a PQ) :
    eval_rep k x v a = aeval v PQ.1 / aeval v PQ.2 :=
  rep_ratio_well_defined ratio_le_sum_cross (choose_rep_spec a) h

def rep_ring_hom (ratio_le_sum_cross : zero_preserving k x v) : pointed_stalk_hom K F where
  A := represented_subring k x v
  φ :=
    { toFun := eval_rep k x v
      map_one' := by
        rw [eval_rep_any ratio_le_sum_cross (a := 1) (PQ := (1, 1)) (by simp [is_integral_element_unit_ball_integral_closure])]
        simp
      map_mul' := fun a b => by
        rw [eval_rep_any ratio_le_sum_cross (rep_mul_homogenization_and_fraction_representation (choose_rep_spec a) (choose_rep_spec b)), eval_rep,
          eval_rep, map_mul, map_mul, mul_div_mul_comm]
      map_zero' := by
        rw [eval_rep_any ratio_le_sum_cross (a := 0) (PQ := (0, 1)) (by simp [is_integral_element_unit_ball_integral_closure])]
        simp
      map_add' := fun a b => by
        rw [eval_rep_any ratio_le_sum_cross (fraction_representation_addition (choose_rep_spec a) (choose_rep_spec b)), eval_rep,
          eval_rep, div_add_div _ _ (choose_rep_spec a).1 (choose_rep_spec b).1]
        simp only [map_mul, map_add]
        ring }

theorem rep_ring_hom_apply (ratio_le_sum_cross : zero_preserving k x v) {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k}
    (h : is_integral_element_unit_ball_integral_closure x v a PQ) : (rep_ring_hom ratio_le_sum_cross).val a = aeval v PQ.1 / aeval v PQ.2 := by
  have ha : a ∈ (rep_ring_hom ratio_le_sum_cross).A := ⟨PQ, h⟩
  simp only [pointed_stalk_hom.val, ha, ↓reduceDIte]
  exact eval_rep_any ratio_le_sum_cross (a := ⟨a, ha⟩) h

end Fractions

end bounded_height_framework_2.schneider_transcendence_height.homogenization_and_fraction_representation

namespace bounded_height_framework_2.schneider_transcendence_height

open homogenization_and_fraction_representation

theorem homogeneous_polynomial_nonvanishing_schneider_transcendence_height : ax_homogeneous_polynomial_nonvanishing := by
  intro k K _ _ _ Y T
  classical
  have hT : ∀ t : K, ∃ PQ : MvPolynomial (Fin (Y.M + 1)) k × MvPolynomial (Fin (Y.M + 1)) k,
      aeval Y.x PQ.2 ≠ 0 ∧ aeval Y.x PQ.2 * t = aeval Y.x PQ.1 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.adjoin_eq_top_2 ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k Y.x t).mp ht
    by_cases hs : aeval Y.x s = 0
    · exact ⟨(0, 1), by simp, by simp [hrs, hs]⟩
    · exact ⟨(r, s), hs, by rw [hrs]; field_simp⟩
  choose PQ hPQ using hT
  refine ⟨X 0 * ∏ t ∈ T, homogenize_via_X0 (PQ t).2, 1 + ∑ t ∈ T, (PQ t).2.totalDegree,
    (isHomogeneous_X _ _).mul (IsHomogeneous.prod _ _ _ fun t _ => homogenize_is_homogeneous_homogenization_and_fraction_representation _), ?_, ?_⟩
  · simp only [map_mul, map_prod, aeval_X, Y.x_zero, one_mul, homogenize_agrees_when_x0_is_one Y.x_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => (hPQ t).1
  · intro F _ _ y hy hG
    simp only [map_mul, map_prod, aeval_X] at hG
    have h0 : y 0 ≠ 0 := left_ne_zero_of_mul hG
    have valuation_subring_integral := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hG)
    have ratio_le_sum_cross : zero_preserving k Y.x fun i => (y 0)⁻¹ * y i := by
      intro P hP
      rw [homogenize_dehomogenization_identity y h0, hy.2 _ _ (homogenize_is_homogeneous_homogenization_and_fraction_representation P)
        (by rw [homogenize_agrees_when_x0_is_one Y.x_zero]; exact hP), mul_zero]
    refine ⟨rep_ring_hom ratio_le_sum_cross, fun t ht => mem_represented_subring.mpr ⟨PQ t, And.intro ?_ (hPQ t).2⟩, fun c => ?_,
      fun i => ⟨mem_represented_subring.mpr ⟨_, rep_variable i⟩, ?_⟩⟩
    · rw [homogenize_dehomogenization_identity y h0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (valuation_subring_integral t ht)
    · rw [rep_ring_hom_apply ratio_le_sum_cross (rep_algebra_map c)]
      simp
    · rw [rep_ring_hom_apply ratio_le_sum_cross (rep_variable i)]
      simp [h0]

end bounded_height_framework_2.schneider_transcendence_height
