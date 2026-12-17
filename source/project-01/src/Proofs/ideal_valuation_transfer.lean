import Proofs.irreducibility_framework
import Proofs.polynomial_growth_valuation

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial

theorem implication_chain_13 : auxiliary_data_spectral_sl2_analytic → prop_valuation_transfer_condition → prop_ideal_valuation_transfer_condition := by
  intro o fb N n d a b K _ _ I 𝒯 a0 index_three equiv_fin_to_finsupp ln fin subring_of_pairs
  have gl_integral_lift := o.h_invariance_props
  rcases o.ideal_saturation N n d a b K I a0 equiv_fin_to_finsupp ln with rfl | ⟨t, -, F, holds_commutation_under_algebra_map, rfl⟩
  · refine ⟨0, 0, Fin.elim0, fun _ => 1, 1, ∅, algebraicIndependent_empty_type, fun z => one_ne_zero (congrFun z Fin.elim0), fun _ h => h.elim, fun f => ?_,
      fun O _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i J => ?_⟩⟩
    · have s0 : saturation_2 (⊥ : Ideal (exponential_map_posdef N K)) = ⊥ := le_bot_iff.1 fun f h => (equiv_fin_to_finsupp.cut f).2 ((o.sat N K ⊥).2.2.1 _ bot_le h)
      have s1 := (o.field N K (AlgebraicClosure K) ⊥).2.1
      rw [s0, Ideal.map_bot] at s1
      rw [(o.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
      exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
    · refine O.mul_mem _ _ ?_ (by simpa [rel_prod_x] using O.one_mem)
      refine Fin.cases ?_ (fun i => i.elim0) i
      exact O.one_mem
  obtain ⟨q, q0, hq⟩ := o.stable_form_bound_2 t N d
  have h_convex_comb_2 := ((gl_integral_lift t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 holds_commutation_under_algebra_map
  obtain ⟨p, m, τ, π, h, h1, h2, h3, h4⟩ := fb t N n d a b K F 𝒯 a0 index_three holds_commutation_under_algebra_map fin fun T hT O hO image_subset_2 => by
    obtain ⟨g₁, m₁⟩ := subring_of_pairs T hT O hO image_subset_2
    obtain ⟨r₁, i₁⟩ := ((gl_integral_lift t N n d a b K F).1 holds_commutation_under_algebra_map).1 g₁
    obtain ⟨u, pu⟩ := ((o.stable_form_prop t N n d a b K O _ r₁.additive_map_vanishes_on_closure).1 r₁.ne).1
    obtain ⟨r₂, i₂⟩ := ((gl_integral_lift t N n d a b K _).1 r₁).2.1 u
    have v : O.valuation (q : K) = 1 := (derivation_frame_existence.approximation_valuation_bounds.valuation_eq_one_iff_unit_polynomial_growth_valuation O _).2 ⟨Nat.cast_ne_zero.2 q0.ne', natCast_mem O q, by simpa using hO (q : ℚ)⁻¹⟩
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos holds_commutation_under_algebra_map.pos)
    have product_triple_homomorphism : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos holds_commutation_under_algebra_map.pos).ne'])
    refine ⟨_, Units.mk0 ρ product_triple_homomorphism • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
      hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
    rw [map_mul, map_C, ((o.matrix_substitution_polynomial t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
    exact (((o.matrix_substitution_polynomial t N _ _).2.2.2.1 d h_convex_comb_2.additive_map_vanishes_on_closure).2.1 ρ _).symm
  obtain ⟨j, -, hj⟩ := (o.logHeight_sum_bound t N d).1
  refine ⟨p, m, τ, π, h, Set.range (logHeight_sum_bound d (matrix_substitution_polynomial h.val (map (algebraMap K (AlgebraicClosure K)) F))), h1, h2, ?_, fun f => ?_, h4⟩
  · rintro _ ⟨β, rfl⟩ α
    rw [hj]
    exact h3 _
  · have e₁ : logHeight_sum_bound d (map (algebraMap K (AlgebraicClosure K)) F) = span_2 (algebraMap K _) (logHeight_sum_bound d F) :=
      _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, span_2, coeff_map, coeff_map, hj]
    have e₂ : (witt_ideal d F).map (map (algebraMap K (AlgebraicClosure K))) = witt_ideal d (map (algebraMap K (AlgebraicClosure K)) F) := by
      rw [witt_ideal, witt_ideal, e₁, ((o.gen N K _ (logHeight_sum_bound d F)).2.2.2 _ _).1, (o.field N K _ _).2.1]
    rw [e₂, ← (((gl_integral_lift t N n d a b _ _).1 h_convex_comb_2).1 h).2]
    exact Iff.rfl

end ideal_saturation_main_theorems
