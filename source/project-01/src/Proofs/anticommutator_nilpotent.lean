import Proofs.nondegenerate_polynomial
set_option autoImplicit false

noncomputable section
open MvPolynomial
namespace derivation_frame_existence.spectral_sl2_analytic
namespace residue_ring_homomorphism
variable {R ι : Type} [Ring R] [Fintype ι] {s f : ι → R} {t x : R}
theorem sq_bound_via_sum [Algebra ℂ R] (a : ∀ i j, s i * s j + s j * s i = 0) (c : ∀ i j, Commute (s i) (f j)) (k : ∀ i j, Commute (f i) (f j)) :
    (∑ i, s i * f i) * ∑ i, s i * f i = 0 := by
  refine smul_right_injective R (two_ne_zero (α := ℂ)) (((two_smul ℂ _).trans ?_).trans (smul_zero _).symm)
  rw [Finset.sum_mul_sum]
  nth_rw 2 [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [(c j i).symm.mul_mul_mul_comm, (c i j).symm.mul_mul_mul_comm, (k j i).eq, ← add_mul, a, zero_mul]
theorem lift_mv_poly (a : ∀ i, Commute (s i) x) (b : ∀ i, Commute (f i) x) : Commute (∑ i, s i * f i) x := .sum_left _ _ _ fun i _ => (a i).mul_left (b i)
theorem single_element (a : ∀ i, Commute (s i) x) : (∑ i, s i * f i) * x - x * ∑ i, s i * f i = ∑ i, s i * (f i * x - x * f i) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_sub, mul_assoc, ← mul_assoc x, ← (a i).eq, mul_assoc]
theorem and_of_pred (a : ∀ i, Commute t (f i)) : (∑ i, s i * f i) * t + t * ∑ i, s i * f i = ∑ i, (s i * t + t * s i) * f i := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_mul, mul_assoc, mul_assoc, mul_assoc, (a i).eq]
end residue_ring_homomorphism
open residue_ring_homomorphism

theorem box_twist_len_implies_additive_decomposition : entropy_admissibility → nonvanishing_conjecture := by
  intro h n S _ _ M F ζ
  have L := h n S M
  refine ⟨⟨M.ring_hom_preserves_adjoin_membership ζ, (L.mm ζ ζ).2.1, fun u v => ?_, (lift_mv_poly (fun _ => (L.em _ ζ).1) fun _ => (L.mm _ ζ).1).sub_left (lift_mv_poly (fun _ => (L.em _ ζ).1) fun i => (L.pm i ζ).2.1),
    (lift_mv_poly (fun _ => (L.em _ ζ).2.2.2) fun _ => (L.mm _ ζ).2.2).sub_left (lift_mv_poly (fun _ => (L.em _ ζ).2.2.2) fun i => (L.pm i ζ).2.2.1),
    (lift_mv_poly (fun _ => (L.em _ ζ).2.2.1) fun i => (L.pm i ζ).2.1).add_left (lift_mv_poly (fun _ => (L.em _ ζ).2.2.1) fun _ => (L.mm _ ζ).1),
    (lift_mv_poly (fun _ => (L.em _ ζ).2.1) fun i => (L.pm i ζ).2.2.1).add_left (lift_mv_poly (fun _ => (L.em _ ζ).2.1) fun _ => (L.mm _ ζ).2.2), ?_, ?_,
    sq_bound_via_sum (fun _ _ => M.eval_shift_hom.anti _ _) (fun _ _ => (L.em _ _).1) fun _ _ => (L.mm _ _).1,
    sq_bound_via_sum (fun _ _ => M.eval_shift_hom.anticomm_relation _ _) (fun _ _ => (L.em _ _).2.2.2) fun _ _ => (L.mm _ _).2.2⟩, ?_, ?_, fun i => ?_, fun u => ?_⟩
  · rw [cone_data_transcendence_cone_existence.A, cone_data_transcendence_cone_existence.A', LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.em _ _).1.eq]; exact (M.ring_hom_preserves_adjoin_membership _ _ _).trans (M.eval_shift_hom.adj _ _ _)
  · rw [cone_data_transcendence_cone_existence.P, add_mul, mul_add, (lift_mv_poly (fun _ => (L.em _ ζ).1) fun _ => (L.mm ζ _).2.1.symm).eq, add_sub_add_right_eq_sub, single_element fun _ => (L.em _ ζ).1]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.pm i ζ).1]
  · rw [cone_data_transcendence_cone_existence.P', add_mul, mul_add, (lift_mv_poly (fun _ => (L.em _ ζ).2.2.2) fun _ => (L.mm _ ζ).2.1).eq, add_sub_add_right_eq_sub, ← neg_sub, single_element fun _ => (L.em _ ζ).2.2.2,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← (L.pm i ζ).2.2.2, ← mul_neg, neg_sub]
  · simp only [cone_data_transcendence_cone_existence.D, cone_data_transcendence_cone_existence.A, map_add, mul_add, Finset.sum_add_distrib, add_sub_right_comm]
  · simp only [cone_data_transcendence_cone_existence.D', cone_data_transcendence_cone_existence.A', map_add, L.add', mul_add, Finset.sum_add_distrib, add_sub_right_comm]
  · rw [cone_data_transcendence_cone_existence.D, cone_data_transcendence_cone_existence.A, sub_mul, mul_sub, ← add_sub_add_comm, and_of_pred fun _ => (L.em _ _).2.2.1, and_of_pred fun _ => (L.poly_range_in_domain _ _).2.2.2]
    simp [M.eval_shift_hom.eval_shift_hom]
  · rw [cone_data_transcendence_cone_existence.D, cone_data_transcendence_cone_existence.A, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sub, map_sum, map_sum]
    refine sub_eq_zero.2 ((Finset.sum_eq_zero fun i _ => M.vanishes_on_inl i _).trans (Finset.sum_eq_zero fun i _ => ?_).symm)
    rw [(L.poly_range_in_domain _ _).2.1.eq]
    simp [cone_data_transcendence_cone_existence.p', M.l_eq_x]

end derivation_frame_existence.spectral_sl2_analytic
