module
public import Proofs.subspace_theorem_height
import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
  bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

variable {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}

omit [NumberField k] in
theorem nonvanishing_on_dense {D : V.divisor_data} {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1)
    (hf : D.ratio_regular_on_affine U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

theorem sigma_times_power_in_valuation_subring {A : V.divisor_data} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.auxiliary_sequence_condition m σ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s) {i : Fin (q + 1)} {a : V.K}
    (ha : A.ratio_regular_on_affine (𝒜.U i) a) (O : ValuationSubring V.K)
    (hO : rationals_and_elements_in_valuation_subring O (𝒜.t i)) (l : Fin (V.dim + 1)) : σ l * a ^ m ∈ O := by
  refine hO.adjoin_subset_intermediate_field (((𝒜.psi_eval_dense_set_cover_map i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.divisor_eqn_nonzero x
  have hsplit : σ l * a ^ m = σ l * A.eqn x ^ m * (a / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (stalk_image_subring x).mul_mem (hA.2.2.1 l x) ((stalk_image_subring x).pow_mem (ha x hx).2.1 m)

theorem algebraic_independent_ratios {A : V.divisor_data} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.auxiliary_sequence_condition m σ) : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 := by
  exact hA.2.2.2.restrictScalars (algebraMap ℚ k).injective

end bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
