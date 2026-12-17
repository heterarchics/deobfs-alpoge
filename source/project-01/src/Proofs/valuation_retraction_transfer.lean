import Proofs.good_valuation_transfer
import Proofs.integral_closure_derivations
import Proofs.valuation_subring_integrality_3

set_option autoImplicit false
namespace ideal_saturation_main_theorems.B
open valuation_subring_integrality_5
theorem valuation_membership_via_retractions_ambient_hypotheses_valuation_transfer_3 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → descent_data_frobenius_lifting → scaled_increment_density := by
  intro o sec K Ω _ _ _ _ _ _ p τ E fg ind hE σ _ _ A _ z D D' B ι _ s theta_composed_with_alpha spec_inclusion_to_invertible_subalgebra G_composition threshold_k scaled_product_param sc_from_ack_two
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := mk_word _ E hE
  obtain ⟨φ₀⟩ := weighted_pair_construction B spec_inclusion_to_invertible_subalgebra
  have := (Subalgebra.fg_iff_finiteType A).1 theta_composed_with_alpha
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  have : Module.Finite A (integralClosure A K) := o.noetherian_prop ℚ K A theta_composed_with_alpha
  have := IsNoetherianRing.of_finite A (integralClosure A K)
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed (integralClosure A K) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  obtain ⟨T, f, hT⟩ : ∃ T : (B →ₐ[E] E) → Set Ω, (∀ φ, (T φ).Finite) ∧ ∀ φ (O : ValuationSubring Ω), T φ ⊆ O ↔ ∀ a, (φ (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ (s a) : Ω) ∈ O :=
    ⟨fun φ => Set.range (fun a => (φ (s a) : Ω)) ∪ Set.range fun q : ι × σ => D' q.2 (φ (s q.1) : Ω), fun _ => (Set.finite_range _).union (Set.finite_range _), fun φ O => by
      simp only [Set.union_subset_iff, Set.range_subset_iff, Prod.forall, forall_and, SetLike.mem_coe]⟩
  obtain ⟨F, main_upper_bound_expression, hF⟩ := submatrix_top_left_sum_type (R := integralClosure A K) (K := K) φ₀ T (f φ₀) (fun q h => o.dvr_characterization_of_range _ K q fun O a b => h O ⟨a, b⟩) (fun S => o.finite_cover_val_subring Ω _ S T f) fun O l => by
    have scalar_mul_filtration_step := fun b => (integral_closure_and_derivations.implies_loc A (D b) (o.derivation_preserves_integral_2 ℚ K A theta_composed_with_alpha _ (threshold_k b)) _ l.2).2
    refine (o.div_valuation_eq_one ℚ K fg σ z D G_composition _ ⟨l.1, (integral_closure_and_derivations.implies_loc A 0 (fun _ _ => isIntegral_zero) _ l.2).1⟩).imp (fun h a => ?_) fun ⟨u, i, d, _⟩ => ?_
    · obtain ⟨u, h1, h2⟩ := h a
      have j : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D u ∈ O.comap (algebraMap K Ω) := by
        rw [transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2, Matrix.det_apply']
        exact sum_mem fun t _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => scalar_mul_filtration_step (t i) _ (h1 i))
      rw [one_mul, pow_one] at h2
      exact (ValuationSubring.valuation_le_one_iff (O.comap (algebraMap K Ω)) a).1 (h2.trans ((ValuationSubring.valuation_le_one_iff _ _).2 j))
    · obtain ⟨φ, h⟩ := sec K Ω p τ E fg ind hE σ O u i B ι s spec_inclusion_to_invertible_subalgebra d fun a => by
        obtain ⟨x, m, e⟩ := sc_from_ack_two a
        rw [← e]
        exact ⟨l.sub_2 (algebraMap A _ ⟨x, m⟩), x, rfl⟩
      refine ⟨φ, (hT φ O).2 fun a => ⟨(h a).1, fun b => (h a).2 _ ?_⟩⟩
      rintro _ ⟨x, rfl⟩ m
      rw [scaled_product_param]
      exact scalar_mul_filtration_step b x m
  obtain ⟨q, φ, -, rfl⟩ := main_upper_bound_expression.fin_param
  refine ⟨q, φ, fun c h O u => mem_2 (R := integralClosure A K) O (fun r => mem_2 (R := A) (O.comap (algebraMap K Ω)) (fun a => u ⟨a, a.2, rfl⟩) r.2) (hF c ?_)⟩
  rintro V _ ⟨j, rfl⟩ a b
  exact h V j (Set.image_subset_iff.2 fun x m => a (algebraMap A _ ⟨x, m⟩)) ((hT _ V).1 b)
end ideal_saturation_main_theorems.B
