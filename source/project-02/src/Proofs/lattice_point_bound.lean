module
public import Proofs.integral_basis_quotient_bound
public import Proofs.place_basis_comap
import all Proofs.place_basis_comap

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem good_basis_structure_linear_recurrence_and_polynomial_bounds.existence_lattice_point_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {b m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ}
    {u : Fin m → K} (h : good_basis_structure_linear_recurrence_and_polynomial_bounds E Λ N M u) (hd : finrank ℚ F ≤ b) (hm : m ≤ b)
    (bound_add_diophantine_approximation_bounds_7 : ∀ v s t, N v (s + t) ≤ N v s + N v t) (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ v (a : F) s, N v (a • s) = v a * N v s) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ),
      reduced_basis_structure E Λ N ((iterated_99_composition G b : ℕ) * ((discr F).natAbs : ℝ) ^ iterated_99_composition G b) f lam := by
  have : FiniteDimensional F E := Module.Finite.of_basis (basis_from_span h)
  have tau_eval_bound : finrank F E = m := by simpa using Module.finrank_eq_card_basis (basis_from_span h)
  obtain ⟨b', lam, N₀, C, hmem, hN₀, hint, hnorm, hypothesis_name, n0_le_n, h_extend_scalars⟩ :=
    quotient_norm_decomposition.existence_integral_basis_bound hG hd (tau_eval_bound ▸ hm) (place_instance_construction h bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence) (comap_integral_fg h)
      (comap_integral_spans_top h)
  subst tau_eval_bound
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, n0_le_n, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ comap_integral_submodule E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := hypothesis_name a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right h_extend_scalars (norm_nonneg_linear_recurrence_and_polynomial_bounds bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence v _)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
