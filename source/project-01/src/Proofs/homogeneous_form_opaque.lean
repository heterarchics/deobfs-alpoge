import Proofs.gauge_data_framework
import Proofs.divisibility_composition
import Proofs.denominator_clearing_transfer
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open MvPolynomial derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B residue_ring_homomorphism
open Filter hiding map

theorem eventual_homogeneous_form_implies_opaque : structure_gauge_data → eventual_homogeneous_form_property := by
  intro o N n d p ι K R J _ _ _ _ _ _ φ y τ G x top hG ge specialized_dimension fourier_transform_sum_b_identity
  obtain ⟨t, χ, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := o.exists_derivation_on_quotient_by_principal_ideal n p _ R _ specialized_dimension fourier_transform_sum_b_identity
  letI := φ.toAlgebra
  have ev : ∀ {V : Type} (z : V → ℂ) (f : MvPolynomial V (AlgebraicClosure K)), eval z (map φ f) = aeval z f := fun z f => eval_map φ z f
  obtain ⟨e, a, f, a1, a2, a3⟩ := rational_point_extension (S := ℂ) ge.1.1 ge.2 t1 (Z := valuation_ring_structure (span_2 φ G)) (fun f m h z w q => by
      obtain ⟨l, n0⟩ := Function.ne_iff.1 q.1
      obtain ⟨s, u⟩ := (ge.1.2 f m h).2 z l
      have := (Ideal.span_le (I := RingHom.ker (aeval w : exponential_map_posdef N _ →ₐ[AlgebraicClosure K] ℂ))).2 (Set.range_subset_iff.2 fun j => (ev w _).symm.trans (q.2 j)) u
      rw [RingHom.mem_ker, map_mul, map_pow, aeval_X] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ n0))
    (fun z n0 h => ⟨n0, fun j => (ev z _).trans (h _ ((homogeneous_valuation_membership.on hG ge.1).2 _ (Ideal.subset_span ⟨j, rfl⟩)))⟩) bound_on_bind_one_pow_height_bound_parameters
  obtain ⟨M, m0, hM⟩ := den χ
  have al : ∀ {V : Type} (q : MvPolynomial V (AlgebraicClosure K)), ∀ᶠ k in atTop, closure_under_ops_analytic_closure_operations {s | polynomial_data_structure k (φ ∘ algebraMap K _ ∘ y) s} k (map φ q) := fun q =>
    coeff_property_eventually_with_degree_bound _ (Z := fun k s => polynomial_data_structure k (φ ∘ algebraMap K _ ∘ y) s) fun α => by rw [coeff_map]; exact ((o.sized ι ℂ _ _).2 (adjoin_algebraic_of_algebraically_independent φ top _)).1
  filter_upwards [eventually_ge_atTop e, eventually_all.2 fun i => al (a i), eventually_all.2 fun i => al (f i),
    coeff_property_eventually_with_degree_bound (C (M : ℂ) * map φ (map (aeval (algebraMap K (AlgebraicClosure K) ∘ τ) : _ →ₐ[ℚ] _).toRingHom χ)) (Z := fun k s => primcodable_structure.Val k (φ ∘ algebraMap K _ ∘ τ) s) fun α => by
      obtain ⟨P, h⟩ := hM α
      refine (o.bounded_coeff_char _ P 0).2.1.mono fun k w => ⟨P, w, ?_⟩
      rw [coeff_C_mul, coeff_map, coeff_map, ← aeval_map_algebraMap ℚ, h, map_mul, map_intCast]
      exact congrArg _ (comp_aeval_apply _ φ.toRatAlgHom _).symm] with k nat_index_eq pair_two_eq_add pair_three_eq_mul pair_four_eq_neg
  refine ⟨e, nat_index_eq, _, _, _, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 m0)) fun z => t2 (map_injective φ φ.injective (z.trans (map_zero _).symm)), pair_four_eq_neg,
    fun i => ⟨(a1 i).map φ, pair_two_eq_add i⟩, pair_three_eq_mul, ?_, ?_⟩
  · simp only [map_mul, ev]
    exact fun z s u v w => (a2 z s u v w).imp_left fun r => by rw [r, mul_zero]
  · simp only [ev]
    exact a3

end ideal_saturation_main_theorems.C
