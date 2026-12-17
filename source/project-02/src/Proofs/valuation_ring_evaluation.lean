import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_filtration_transcendence
open valuation_derivation_degree.V Polynomial IntermediateField IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def eval_witt_poly (W : ValuationSubring K) (f : L) : W[X] →+* L :=
  (aeval f : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom (algebraMap W K))

theorem valuation_subring_eval_hom_unfold (f : L) (P : W[X]) : eval_witt_poly W f P = aeval f (P.map (algebraMap W K)) := rfl

def eval_poly_into_adjoin (W : ValuationSubring K) (f : L) : W[X] →+* K⟮f⟯ :=
  (aeval (AdjoinSimple.gen K f) : K[X] →ₐ[K] K⟮f⟯).toRingHom.comp (mapRingHom (algebraMap W K))

theorem eval_adjoin_coheres (f : L) (P : W[X]) : (eval_poly_into_adjoin W f P : L) = eval_witt_poly W f P :=
  (aeval_algHom_apply K⟮f⟯.val (AdjoinSimple.gen K f) (P.map (algebraMap W K))).symm

theorem eval_preserves_valuation (V : lifted_valuation L W) {f : L} (hf : f ∈ V.V) (P : W[X]) :
    eval_witt_poly W f P ∈ V.V ∧ V.subgroup_map (eval_witt_poly W f P) = aeval (V.subgroup_map f) (P.map (residue W)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [V.cast_zmod_add hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a =>
    have h1 : eval_witt_poly W f (monomial n a) = algebraMap K L a * f ^ n := by
      rw [valuation_subring_eval_hom_unfold, Polynomial.map_monomial, aeval_monomial]; rfl
    have ha : algebraMap K L a ∈ V.V := (V.above a).2 a.2
    rw [h1, Polynomial.map_monomial, aeval_monomial]
    refine ⟨mul_mem ha (pow_mem hf n), ?_⟩
    rw [V.cast_zmod_mul ha (pow_mem hf n), V.red_pow_nat hf, V.extend_valuation_algebra_map]

theorem red_sum_integral (V : lifted_valuation L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    (∑ i ∈ s, g i) ∈ V.V ∧ V.subgroup_map (∑ i ∈ s, g i) = ∑ i ∈ s, V.subgroup_map (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simp [V.extend_valuation_zero]⟩
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem h1 h2.1, by rw [V.cast_zmod_add h1 h2.1, h2.2]⟩

theorem transcendental_valuation_nonzero_image (V : lifted_valuation L W) {f : L} (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.subgroup_map f))
    {P : W[X]} (hP : P.map (residue W) ≠ 0) : V.subgroup_map (eval_witt_poly W f P) ≠ 0 := by
  rw [(eval_preserves_valuation V hf P).2]; exact fun h => hT ⟨_, hP, h⟩

theorem valuation_vanishing_via_basis {f : L} {d : ℕ} (β : Module.Basis (Fin d) K⟮f⟯ L) (p : Matrix (Fin d) (Fin d) W[X])
    (hp : ∀ a a', trace_represented_by_polynomial f (β a * β a') ((p a a').map (algebraMap W K)))
    (V : lifted_valuation L W) (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.subgroup_map f))
    (hD : p.det.map (residue W) ≠ 0) (hβ : ∀ a, β a ∈ V.V) {w : L} (hw : w ∈ V.V) (q : Fin d → W[X])
    (hq : ∀ a, trace_represented_by_polynomial f (w * β a) ((q a).map (algebraMap W K))) (zero_character_bounded_denominator : ∀ a, (q a).map (residue W) = 0) :
    V.subgroup_map w = 0 := by
  classical
  set ι := eval_poly_into_adjoin W f with hι
  have pred_trace : ∀ a a', Algebra.trace K⟮f⟯ L (β a * β a') = ι (p a a') := fun a a' =>
    Subtype.ext ((hp a a').trans (eval_adjoin_coheres f _).symm)
  have helper_prop_in_P : ∀ a, Algebra.trace K⟮f⟯ L (w * β a) = ι (q a) := fun a =>
    Subtype.ext ((hq a).trans (eval_adjoin_coheres f _).symm)
  set c := β.repr w with hc
  have hw' : w = ∑ a, c a • β a := (β.sum_repr w).symm
  have h1 : ∀ a', ι (q a') = ∑ a, ι (p a a') * c a := fun a' => by
    rw [← helper_prop_in_P, hw', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, pred_trace, smul_eq_mul, mul_comm]
  set M : Matrix (Fin d) (Fin d) K⟮f⟯ := (p.map ι).transpose with hM
  have combined_geometry_hyp : M.mulVec (fun a => c a) = fun a' => ι (q a') := funext fun a' => by
    rw [h1]; rfl
  have h2 : (ι p.det) • (fun a => c a) = fun a => ι (∑ a', p.transpose.adjugate a a' * q a') := by
    have e1 : M.adjugate.mulVec (M.mulVec (fun a => c a)) = M.det • (fun a => c a) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 : M.det = ι p.det := by
      rw [hM, Matrix.det_transpose, RingHom.map_det]; rfl
    have eval_one_neg_three_sum_twelve : M.adjugate = p.transpose.adjugate.map ι := by
      rw [hM, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    rw [← e2, ← e1, combined_geometry_hyp, eval_one_neg_three_sum_twelve]
    funext a
    simp [Matrix.mulVec, dotProduct, map_sum]
  set R : Fin d → W[X] := fun a => ∑ a', p.transpose.adjugate a a' * q a' with hR
  have h3 : eval_witt_poly W f p.det * w = ∑ a, eval_witt_poly W f (R a) * β a := by
    conv_lhs => rw [hw', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun h2 a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Algebra.smul_def, ← mul_assoc, ← eval_adjoin_coheres, ← eval_adjoin_coheres]
    change ((ι p.det : K⟮f⟯) : L) * ((c a : K⟮f⟯) : L) * β a = _
    rw [← IntermediateField.coe_mul, this]
  have r_nonneg : ∀ a, (R a).map (residue W) = 0 := fun a => by
    simp [hR, Polynomial.map_sum, Polynomial.map_mul, zero_character_bounded_denominator]
  have hD' := eval_preserves_valuation V hf p.det
  have hlhs := V.cast_zmod_mul hD'.1 hw
  rw [h3] at hlhs
  have log_height_bound : ∀ a, eval_witt_poly W f (R a) * β a ∈ V.V ∧ V.subgroup_map (eval_witt_poly W f (R a) * β a) = 0 := fun a => by
    have hr := eval_preserves_valuation V hf (R a)
    refine ⟨mul_mem hr.1 (hβ a), ?_⟩
    rw [V.cast_zmod_mul hr.1 (hβ a), hr.2, r_nonneg, map_zero, zero_mul]
  rw [(red_sum_integral V _ _ fun a _ => (log_height_bound a).1).2, Finset.sum_eq_zero fun a _ => (log_height_bound a).2] at hlhs
  exact (mul_eq_zero.1 hlhs.symm).resolve_left (transcendental_valuation_nonzero_image V hf hT hD)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_filtration_transcendence
