module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices.weight_predicate_ideal
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework.height_bound_implications.Core (matrix_system_scalar)

section Weight
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

theorem constant_has_weight_zero (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) : weighted_homogeneous_support_condition p m 0 P :=
  fun _ _ => Nat.zero_le _

theorem weighted_homogeneous_support_condition.mono {w w' : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (h : w ≤ w')
    (hP : weighted_homogeneous_support_condition p m w' P) : weighted_homogeneous_support_condition p m w P :=
  fun a ha => h.trans (hP a ha)

theorem weighted_homogeneous_support_condition.add {w : ℕ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hP : weighted_homogeneous_support_condition p m w P)
    (hQ : weighted_homogeneous_support_condition p m w Q) : weighted_homogeneous_support_condition p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (MvPolynomial.support_add ha) with h | h
  exacts [hP a h, hQ a h]

theorem weighted_homogeneous_support_condition.mul {w w' : ℕ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hP : weighted_homogeneous_support_condition p m w P)
    (hQ : weighted_homogeneous_support_condition p m w' Q) : weighted_homogeneous_support_condition p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q ha)
  rw [map_add]
  exact add_le_add (hP b hb) (hQ c hc)

theorem weighted_homogeneous_support_condition.neg_2 {w : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hP : weighted_homogeneous_support_condition p m w P) :
    weighted_homogeneous_support_condition p m w (-P) := by
  intro a ha
  exact hP a (by simpa using ha)

def single_weight_ideal (w : ℕ) : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) where
  carrier := {P | weighted_homogeneous_support_condition p m w P}
  add_mem' := weighted_homogeneous_support_condition.add
  zero_mem' := fun a ha => by simp at ha
  smul_mem' c P hP := by
    simpa using weighted_homogeneous_support_condition.mul (constant_has_weight_zero (p := p) c) hP

theorem weight_of_nonzero_finsupp [Fact p.Prime] {a : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) →₀ ℕ} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => finsupp_p_weight p m v.1.2) a := by
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.ne_iff.1 ha
  have hw : 1 ≤ finsupp_p_weight p m v.1.2 := by
    have : v.1.2 < m + 1 := v.2
    unfold finsupp_p_weight
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (by omega))
  have := Finsupp.le_weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => finsupp_p_weight p m v.1.2)
    (s := v) (by omega) a
  have hv' : a v ≠ 0 := by simpa using boolean_component_weight
  omega

theorem zero_constant_coeff_is_weight_one [Fact p.Prime] {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : weighted_homogeneous_support_condition p m 1 P := by
  intro a ha
  refine weight_of_nonzero_finsupp (p := p) fun h0 => ?_
  subst h0
  exact (MvPolynomial.mem_support_iff.1 ha) (by simpa [constantCoeff_eq] using h)

theorem positive_weight_implies_zero_constant_coeff {w : ℕ} (hw : 0 < w) {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (hP : weighted_homogeneous_support_condition p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h
  have := hP 0 (MvPolynomial.mem_support_iff.2 h)
  simp at this
  omega

end Weight

section Unit
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι Ω : Type} [Field Ω]

theorem weighted_homogeneous_support_condition.approx_le_of_scaled {t : ℕ} {s q : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : ι => m + 1} (hs : constantCoeff s ≠ 0)
    (h : weighted_homogeneous_support_condition p m t (s * q)) : weighted_homogeneous_support_condition p m t q := by
  set c := constantCoeff s
  set n := s - C c
  have hn : weighted_homogeneous_support_condition p m 1 n := zero_constant_coeff_is_weight_one (by simp [n, c])
  have hq : q = C c⁻¹ * (s * q) - C c⁻¹ * (n * q) := by
    simp only [n]
    rw [← mul_sub, sub_mul, sub_sub_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]
  suffices ∀ k ≤ t, weighted_homogeneous_support_condition p m k q from this t le_rfl
  intro k
  induction k with
  | zero => exact fun _ => constant_has_weight_zero q
  | succ k ih =>
    intro hk
    have h1 : weighted_homogeneous_support_condition p m (k + 1) (C c⁻¹ * (s * q)) := by
      simpa using weighted_homogeneous_support_condition.mul (constant_has_weight_zero (p := p) (C c⁻¹)) (weighted_homogeneous_support_condition.mono hk h)
    have h2 : weighted_homogeneous_support_condition p m (k + 1) (C c⁻¹ * (n * q)) := by
      have := weighted_homogeneous_support_condition.mul (constant_has_weight_zero (p := p) (C c⁻¹)) (weighted_homogeneous_support_condition.mul hn (ih (by omega)))
      simpa [add_comm] using this
    rw [hq, sub_eq_add_neg]
    exact weighted_homogeneous_support_condition.add h1 (weighted_homogeneous_support_condition.neg_2 h2)

end Unit

section Local
variable {Ω V : Type} [Field Ω]

theorem eval_minus_const_in_span (a : V → Ω) (q : MvPolynomial V Ω) :
    q - C (eval a q) ∈ Ideal.span (Set.range fun w => X w - C (a w)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr =>
    rw [map_add, C_add, add_sub_add_comm]
    exact Ideal.add_mem _ hq hr
  | mul_X q v hq =>
    have e : q * X v - C (eval a (q * X v)) =
        (q - C (eval a q)) * X v + C (eval a q) * (X v - C (a v)) := by
      simp only [map_mul, eval_X]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩))

theorem jacobian_nonvanishing_implies_ideal_membership [Fintype V] [DecidableEq V] (E : V → MvPolynomial V Ω)
    (a : V → Ω) (hE : ∀ v, eval a (E v) = 0)
    (differentiability_of_matrix_determinant : (Matrix.of fun v w => eval a (pderiv w (E v))).det ≠ 0) :
    ∃ s, eval a s ≠ 0 ∧ ∀ q, eval a q = 0 → s * q ∈ Ideal.span (Set.range E) := by
  set D : V → MvPolynomial V Ω := fun w => X w - C (a w)
  have hD : ∀ q, eval a q = 0 → q ∈ Ideal.span (Set.range D) := fun q hq => by
    simpa [hq] using eval_minus_const_in_span a q
  choose G hG using fun v => (Ideal.mem_span_range_iff_exists_fun).1 (hD (E v) (hE v))
  have w_analytic_at : ∀ v u, eval a (pderiv u (E v)) = eval a (G v u) := by
    intro v u
    rw [← hG v, map_sum, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, D, map_sub, pderiv_X, pderiv_C,
      sub_zero, eval_X, eval_C, sub_self]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp
  refine ⟨(Matrix.of G).det, ?_, fun q hq => ?_⟩
  · rw [RingHom.map_det]
    convert differentiability_of_matrix_determinant using 2
    ext v w
    simp [w_analytic_at]
  · have hDE : ∀ w, (Matrix.of G).det * D w ∈ Ideal.span (Set.range E) := by
      intro w
      have e : (Matrix.of G).det * D w =
          ∑ v, (Matrix.of G).adjugate w v * E v := by
        have h1 : (Matrix.of G).adjugate.mulVec ((Matrix.of G).mulVec D) =
            (Matrix.of G).det • D := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 := congrFun h1 w
        have h3 : (Matrix.of G).mulVec D = E := by
          funext v
          simp [Matrix.mulVec, dotProduct, hG v]
        rw [h3] at h2
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
        exact h2.symm
      rw [e]
      exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hD q hq)
    rw [← hc, Finset.mul_sum]
    refine Ideal.sum_mem _ fun w _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hDE w)

end Local

section Eval
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι : Type} [Field K]

theorem ev_witt_map_coeff_commute {S : Type} [CommRing S] [Algebra K S] (x : triplet_structure p ι S)
    (F : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < m + 1) :
    ev K (fun _ : ι => m + 1) x ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) F).coeff j) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K x F).coeff j := by
  set analytic_eval_hom := (ev K (fun _ : ι => m + 1) x).toRingHom
  have h1 : ev K (fun _ : ι => m + 1) x ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) F).coeff j) =
      (WittVector.map analytic_eval_hom (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) F)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  have hf : ((WittVector.truncate (p := p) (m + 1)).comp (WittVector.map analytic_eval_hom)).comp
      (WittVector.map (algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1))) =
      (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map (algebraMap K S)) := by
    refine RingHom.ext fun w => TruncatedWittVector.ext fun i => ?_
    simp only [RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact (ev K (fun _ : ι => m + 1) x).commutes _
  have hg : (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map analytic_eval_hom) ∘
      teichm_ller_lift p (fun _ : ι => m + 1) K = (WittVector.truncate (p := p) (m + 1)) ∘ x := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, RingHom.comp_apply, WittVector.coeff_truncate,
      WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, dite_eq_left i.2]
    exact aeval_X _ _
  have key : WittVector.truncate (p := p) (m + 1) (WittVector.map analytic_eval_hom
      (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) F)) =
      WittVector.truncate (m + 1) (witt_eval_hom_witt_vector_polynomial_idioms p K x F) := by
    simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom]
    rw [← RingHom.comp_apply, MvPolynomial.eval₂_comp_left, hf, hg, MvPolynomial.eval₂_comp_left]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem constant_coeff_preserved_under_lift_weight_predicate_ideal {Ω κ : Type} [CommRing Ω] [Fintype κ] {x : triplet_structure p ι Ω}
    {J : ι → κ → Ω} {x' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1)} (h : diophantine_height_bounds p m x J x') (l : ι) {j : ℕ}
    (hj : j < m + 1) : constantCoeff ((x' l).coeff j) = (x l).coeff j := by
  set d := x' l - WittVector.map C (x l)
  have hd : ∀ j < m + 1, constantCoeff (d.coeff j) = 0 := by
    intro j hj
    have h0 := positive_weight_implies_zero_constant_coeff (Nat.succ_pos _) (h ⟨(l, j), hj⟩)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, linear_combination_of_evaluations]
    erw [aeval_X]
    simp only [map_sum, map_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    erw [constantCoeff_X]
    exact mul_zero _
  have hx : WittVector.map constantCoeff (x' l) =
      x l + WittVector.map (constantCoeff : (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) →+* Ω) d := by
    have e : x' l = WittVector.map C (x l) + d := by simp [d]
    rw [e, map_add]
    congr 1
    ext n
    simp [WittVector.map_coeff]
  have ht : WittVector.truncate (m + 1) (WittVector.map constantCoeff (x' l)) =
      WittVector.truncate (m + 1) (x l) := by
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (constantCoeff : (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1) →+* Ω) d) = 0 := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.map_coeff, hd i i.2]
      simp
    rw [hx, map_add, h0, add_zero]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) ht
  simpa only [WittVector.coeff_truncate, WittVector.map_coeff] using this

theorem constant_coeff_commutes_with_evaluation {Ω κ : Type} [CommRing Ω] [Algebra K Ω] [Fintype κ]
    {x : triplet_structure p ι Ω} {J : ι → κ → Ω} {x' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1)} (h : diophantine_height_bounds p m x J x')
    (f : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    constantCoeff (ev K (fun _ : ι => m + 1) x' f) = ev K (fun _ : ι => m + 1) x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [ev, aeval_X]
    exact constant_coeff_preserved_under_lift_weight_predicate_ideal h v.1.1 v.2

end Eval

end bounded_height_framework.V.four_distinct_indices.weight_predicate_ideal
