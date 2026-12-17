import Proofs.diophantine_implication_chains
import Proofs.algebraic_independence_finite
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
open MvPolynomial IntermediateField ideal_saturation_main_theorems.B.reindex_chart_construction in
theorem witt_vector_field_separation_implication : extended_hypotheses_bundle → minimal_prime_specialization := by
  intro _ N n K _ χ 𝓘 h
  classical
  let Ω := AlgebraicClosure K
  let Q := fun (P : Ideal (MvPolynomial (Fin (n + 1)) Ω)) (I : Ideal (exponential_map_posdef N K)) => I ∈ 𝓘 ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (x : Fin N → R) (t : Fin (n + 1) → R),
    bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I.map (MvPolynomial.map (algebraMap K Ω))) x ∧ adjoin Ω (Set.range t) = ⊤ ∧ RingHom.ker (aeval t : _ →ₐ[Ω] R) = P
  have F := (Ideal.span {MvPolynomial.map (algebraMap K Ω) χ}).finite_minimalPrimes_of_isNoetherianRing.image fun P => Classical.epsilon (Q P)
  refine ⟨F.toFinset, fun I m => ?_⟩
  obtain ⟨c0, R, _, _, x, t, f, r, g, z⟩ := h I m
  obtain ⟨m₁, R₁, _, _, x₁, t₁, f₁, g₁, k₁⟩ := Classical.epsilon_spec (p := Q _) ⟨I, m, R, _, _, _, _, f, g, rfl⟩
  obtain ⟨η, w⟩ := main_assembly t₁ _ g₁ g k₁
  exact ⟨_, F.mem_toFinset.2 ⟨_, kernel_in_minimal_primes t g r ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K Ω).injective)).2 c0) z, rfl⟩, m₁, R, _, _, _, _, f, ideal_saturation_main_theorems.B.reindex_chart_construction.eval_sum_elim_poly f₁ η w⟩
end ideal_saturation_main_theorems.D
