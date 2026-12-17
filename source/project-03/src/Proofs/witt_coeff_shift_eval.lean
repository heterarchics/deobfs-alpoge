module

public import Proofs.witt_bounded_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

namespace main_structure_prop
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : main_structure_prop ι κ c p)
  (K : Type) [Field K]

omit [Fintype ι] [Fact p.Prime] in
private theorem reflect_eval_sum_identity (d r : witt_mv_polynomial K 2 ι) (Q q : Polynomial (Polynomial (witt_mv_polynomial K 2 ι))) :
    ∑ j ∈ Finset.range p, Polynomial.eval d (Polynomial.reflect (2 * p)
      ((algebraMap _ (Polynomial (Polynomial _)) r * Q + Polynomial.X ^ p * q).coeff j)) =
      r * ∑ j ∈ Finset.range p, Polynomial.eval d (Polynomial.reflect (2 * p) (Q.coeff j)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : ¬p ≤ j := not_le.2 (Finset.mem_range.1 hj)
  simp [Polynomial.coeff_X_pow_mul', hj, Polynomial.algebraMap_apply, Polynomial.reflect_C_mul]

omit [Fact p.Prime] in
private theorem ev_coeff_zero_eq {L A : Type} [CommRing A] [Algebra K A] (z : tree_truncation_data p L A) (l : L) :
    ev K _ z ((teichm_ller_lift p (fun _ : L => 2) K l).coeff 0) = (z l).coeff 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  exact aeval_X _ _

private theorem X_divides_ev_coeff (l : ι) :
    Polynomial.X ∣ ev K _ (S.lifted_witt_vector_map K) ((def_witt_eval_poly p K (S.η l)).coeff 0) := by
  have hη : S.η l ∈ Ideal.span ((X : ι ⊕ Option κ → MvPolynomial _ ℤ) ''
      Set.range fun i => .inr (some i)) := by
    refine mem_ideal_span_X_image.2 fun m hm => ?_
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 (S.support l m hm).1)
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  let φ : MvPolynomial (ι ⊕ Option κ) ℤ →+* Polynomial (Polynomial (witt_mv_polynomial K 2 ι)) :=
    (ev K (fun _ : ι ⊕ Option κ => 2) (S.lifted_witt_vector_map K)).toRingHom.comp
      (WittVector.constantCoeff.comp (aeval (teichm_ller_lift p (fun _ : ι ⊕ Option κ => 2) K)).toRingHom)
  have hle : Ideal.span ((X : ι ⊕ Option κ → MvPolynomial _ ℤ) ''
      Set.range fun i => .inr (some i)) ≤ Ideal.comap φ (Ideal.span {Polynomial.X}) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.mem_span_singleton.2 ⟨Polynomial.C (Polynomial.C
      ((def_witt_eval_poly p K (S.ρ i)).coeff 0)), ?_⟩
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      WittVector.constantCoeff_apply, ev_coeff_zero_eq]
    dsimp only [lifted_witt_vector_map]
    rw [WittVector.teichmuller_coeff_zero]
  exact Ideal.mem_span_singleton.1 (hle hη)

private theorem ev_shift_decomposition (l : ι) :
    ev K _ (S.lifted_witt_vector_map K) (S.shift K ((teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0)) =
      algebraMap _ _ ((teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0) +
        ev K _ (S.lifted_witt_vector_map K) ((def_witt_eval_poly p K (S.η l)).coeff 0) := by
  rw [shift, ev_coeff_zero_eq, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero,
    map_add, ev_coeff_zero_eq]
  simp [lifted_witt_vector_map, Polynomial.algebraMap_apply, WittVector.map_coeff]

private theorem ev_shift_mod_X_pow_p [CharP K p] (h : MvPolynomial ι ℤ) :
    ∃ q, ev K _ (S.lifted_witt_vector_map K) (S.shift K (def_witt_coeff_power p K h)) =
      algebraMap _ _ (def_witt_coeff_power p K h) + Polynomial.X ^ p * q := by
  set I : Ideal (Polynomial (Polynomial (witt_mv_polynomial K 2 ι))) := Ideal.span {Polynomial.X}
  let Φ : witt_mv_polynomial K 2 ι →+* Polynomial (Polynomial (witt_mv_polynomial K 2 ι)) :=
    ((ev K _ (S.lifted_witt_vector_map K)).comp (S.shift K)).toRingHom
  let Ψ : witt_mv_polynomial K 2 ι →+* Polynomial (Polynomial (witt_mv_polynomial K 2 ι)) := algebraMap _ _
  have key : ((Ideal.Quotient.mk I).comp Φ).comp (aeval (R := ℤ) fun l =>
      (teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0).toRingHom =
      ((Ideal.Quotient.mk I).comp Ψ).comp (aeval (R := ℤ) fun l =>
        (teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun l => ?_
    obtain ⟨e, he⟩ := S.X_divides_ev_coeff K l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Ideal.Quotient.eq]
    change ev K _ (S.lifted_witt_vector_map K) (S.shift K _) - algebraMap _ _ _ ∈ I
    rw [ev_shift_decomposition, he, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg (· h) key))
  refine ⟨r ^ p, ?_⟩
  have hb : def_witt_coeff_power p K h = aeval (fun l => (teichm_ller_lift p (fun _ : ι => 2) K l).coeff 0) h ^ p := by
    rw [def_witt_coeff_power, def_witt_eval_poly]
    congr 1
    change (WittVector.constantCoeff (p := p) (R := witt_mv_polynomial K 2 ι)).toIntAlgHom (aeval _ h) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have hr' := sub_eq_iff_eq_add'.1 hr
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr'
  change Φ (def_witt_coeff_power p K h) = Ψ (def_witt_coeff_power p K h) + _
  rw [hb, map_pow, map_pow, hr', add_pow_char, mul_pow]

end main_structure_prop

open main_structure_prop in
theorem main_polynomial_operator_linearity : operator_linearity_property := by
  intro ι κ _ _ c p _ S K _ _
  refine ⟨⟨fun A B => ?_, fun a A => ?_⟩, fun h A => ?_⟩
  · simp [frobenius_like_operator, Polynomial.reflect_add, Finset.sum_add_distrib]
  · have ha := reflect_eval_sum_identity (p := p) K ((def_witt_eval_poly p K S.Δ).coeff 0) (algebraMap K _ a)
      (ev K _ (S.lifted_witt_vector_map K) (S.shift K A)) 0
    rw [mul_zero, add_zero, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
      ← Algebra.smul_def] at ha
    simpa [frobenius_like_operator] using ha
  · obtain ⟨q, hq⟩ := S.ev_shift_mod_X_pow_p K h
    rw [frobenius_like_operator, map_mul, map_mul, hq, add_mul, mul_assoc, reflect_eval_sum_identity, frobenius_like_operator]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
