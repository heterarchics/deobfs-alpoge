import Proofs.graded_trace_commutator

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

namespace finite_rank_trace_algebra

variable {k X Y W : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup W] [Module k W]

theorem finite_rank_comp_right (hf : trace_axioms) {E : X →ₗ[k] Y} (E' : Y →ₗ[k] W) (h : finite_range_endomorphism E) : finite_range_endomorphism (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inl h)

theorem finite_rank_comp_left (hf : trace_axioms) (E : X →ₗ[k] Y) {E' : Y →ₗ[k] W} (h : finite_range_endomorphism E') : finite_range_endomorphism (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inr h)

theorem finite_rank_add (hf : trace_axioms) {E E' : X →ₗ[k] Y} (h : finite_range_endomorphism E) (h' : finite_range_endomorphism E') : finite_range_endomorphism (E + E') :=
  ((hf k X Y).1 E E' h h').1

theorem finite_rank_sub (hf : trace_axioms) {E E' : X →ₗ[k] Y} (h : finite_range_endomorphism E) (h' : finite_range_endomorphism E') : finite_range_endomorphism (E - E') :=
  ((hf k X Y).1 E E' h h').2

theorem trace_add_finite_rank (hf : trace_axioms) {E E' : End k X} (h : finite_range_endomorphism E) (h' : finite_range_endomorphism E') :
    trace_of_endomorphism (E + E') = trace_of_endomorphism E + trace_of_endomorphism E' :=
  ((hf k X X).2.2.1 E E' 0 h h').1

theorem trace_sub_finite_rank (hf : trace_axioms) {E E' : End k X} (h : finite_range_endomorphism E) (h' : finite_range_endomorphism E') :
    trace_of_endomorphism (E - E') = trace_of_endomorphism E - trace_of_endomorphism E' :=
  ((hf k X X).2.2.1 E E' 0 h h').2.1

theorem trace_comp_swap (hf : trace_axioms) (u : X →ₗ[k] Y) (v : Y →ₗ[k] X) (hu : finite_range_endomorphism u) :
    trace_of_endomorphism (u ∘ₗ v) = trace_of_endomorphism (v ∘ₗ u) :=
  (hf k X Y).2.2.2.1 u v hu

end finite_rank_trace_algebra

open finite_rank_trace_algebra in
theorem trace_axioms_imply_intertwiner_properties : trace_axioms_imply_intertwiner := by
  intro hf k A V _ _ _ _ _ p s T T' U U' hps hT hT'
  obtain ⟨he, coroot_commutes_with_other_e⟩ := hps
  have lifting_condition_main : ∀ (T : End k A) (U : End k V), finite_range_endomorphism (p ∘ₗ T - U ∘ₗ p) → finite_range_endomorphism (p ∘ₗ T ∘ₗ s - U) := by
    intro T U h
    have eq : p ∘ₗ T ∘ₗ s - U = (p ∘ₗ T - U ∘ₗ p) ∘ₗ s - U ∘ₗ (LinearMap.id - p ∘ₗ s) := by
      ext x; simp
    rw [eq]
    exact finite_rank_sub hf (finite_rank_comp_left hf s h) (finite_rank_comp_right hf U coroot_commutes_with_other_e)
  have key : ∀ (T T' : End k A) (U U' : End k V), finite_range_endomorphism (p ∘ₗ T - U ∘ₗ p) → finite_range_endomorphism (p ∘ₗ T' - U' ∘ₗ p) →
      finite_range_endomorphism (p ∘ₗ (T * T') ∘ₗ s - U * U') ∧
      modified_trace_pair p s (T * T') (U * U') = trace_of_endomorphism ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') +
        trace_of_endomorphism ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        trace_of_endomorphism (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) +
        trace_of_endomorphism ((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) + trace_of_endomorphism ((p ∘ₗ T ∘ₗ s - U) ∘ₗ U') +
        trace_of_endomorphism (U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) := by
    intro T T' U U' h h'
    have hE := lifting_condition_main T U h
    have h_k_exists := lifting_condition_main T' U' h'
    have eq : p ∘ₗ (T * T') ∘ₗ s - U * U' = (((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U') +
        (p ∘ₗ T ∘ₗ s - U) ∘ₗ U') + U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) +
        (p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) := by
      ext x; simp; abel
    have h1 := finite_rank_comp_left hf (p ∘ₗ T' ∘ₗ s - U') hE
    have h2 := finite_rank_comp_left hf U' hE
    have h3 := finite_rank_comp_right hf U h_k_exists
    have h4 := finite_rank_comp_left hf (T' ∘ₗ s) he
    have h5 := finite_rank_comp_right hf (p ∘ₗ T) h4
    refine ⟨eq ▸ finite_rank_add hf (finite_rank_add hf (finite_rank_add hf h1 h2) h3) h5, ?_⟩
    have swap_fin_two_bounded_poly_construction : trace_of_endomorphism ((p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s)) =
        trace_of_endomorphism ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        trace_of_endomorphism (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) := by
      rw [← trace_comp_swap hf _ _ h4]
      have truncated_expansion : ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) ∘ₗ (p ∘ₗ T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T -
          ((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T) := by
        ext x; simp; abel
      rw [truncated_expansion, trace_sub_finite_rank hf (finite_rank_comp_left hf (T' ∘ₗ T) he)
        (finite_rank_comp_right hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T') (finite_rank_comp_left hf T he))]
    show trace_of_endomorphism ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') + trace_of_endomorphism (p ∘ₗ (T * T') ∘ₗ s - U * U') = _
    rw [eq, trace_add_finite_rank hf (finite_rank_add hf (finite_rank_add hf h1 h2) h3) h5, trace_add_finite_rank hf (finite_rank_add hf h1 h2) h3,
      trace_add_finite_rank hf h1 h2, swap_fin_two_bounded_poly_construction]
    ring
  obtain ⟨ceiling_quotient_formula, r1⟩ := key T T' U U' hT hT'
  obtain ⟨degree_formula_local_embedding_approximation, r2⟩ := key T' T U' U hT' hT
  have hE := lifting_condition_main T U hT
  have h_k_exists := lifting_condition_main T' U' hT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have lsub : modified_trace_pair p s (T * T' - T' * T) (U * U' - U' * U) =
        modified_trace_pair p s (T * T') (U * U') - modified_trace_pair p s (T' * T) (U' * U) := by
      unfold modified_trace_pair
      have q_bracket_bound : (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T' - T' * T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T') - (LinearMap.id - s ∘ₗ p) ∘ₗ (T' * T) :=
        LinearMap.comp_sub _ _ _
      have pm_identity : p ∘ₗ (T * T' - T' * T) ∘ₗ s - (U * U' - U' * U) =
          (p ∘ₗ (T * T') ∘ₗ s - U * U') - (p ∘ₗ (T' * T) ∘ₗ s - U' * U) := by
        ext x; simp; abel
      rw [q_bracket_bound, pm_identity, trace_sub_finite_rank hf (finite_rank_comp_left hf _ he) (finite_rank_comp_left hf _ he), trace_sub_finite_rank hf ceiling_quotient_formula degree_formula_local_embedding_approximation]
      ring
    have s1 := trace_comp_swap hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T) ((LinearMap.id - s ∘ₗ p) ∘ₗ T')
      (finite_rank_comp_left hf T he)
    have s2 := trace_comp_swap hf (p ∘ₗ T' ∘ₗ s - U') (p ∘ₗ T ∘ₗ s - U) h_k_exists
    have main_theorem_chain_2_main_implication_chains := trace_comp_swap hf (p ∘ₗ T ∘ₗ s - U) U' hE
    have main_theorem_chain_3_main_implication_chains := trace_comp_swap hf (p ∘ₗ T' ∘ₗ s - U') U h_k_exists
    rw [lsub, r1, r2, s1, s2, ← main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains]
    ring
  · have eq : p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p =
        ((p ∘ₗ T - U ∘ₗ p) ∘ₗ T' + U ∘ₗ (p ∘ₗ T' - U' ∘ₗ p)) -
        ((p ∘ₗ T' - U' ∘ₗ p) ∘ₗ T + U' ∘ₗ (p ∘ₗ T - U ∘ₗ p)) := by
      ext x; simp; abel
    rw [eq]
    exact finite_rank_sub hf (finite_rank_add hf (finite_rank_comp_left hf T' hT) (finite_rank_comp_right hf U hT'))
      (finite_rank_add hf (finite_rank_comp_left hf T hT') (finite_rank_comp_right hf U' hT))
  · unfold modified_trace_pair
    have q_bracket_bound : (LinearMap.id - s ∘ₗ p) ∘ₗ (T + T') =
        (LinearMap.id - s ∘ₗ p) ∘ₗ T + (LinearMap.id - s ∘ₗ p) ∘ₗ T' := LinearMap.comp_add _ _ _
    have pm_identity : p ∘ₗ (T + T') ∘ₗ s - (U + U') = (p ∘ₗ T ∘ₗ s - U) + (p ∘ₗ T' ∘ₗ s - U') := by
      ext x; simp; abel
    rw [q_bracket_bound, pm_identity, trace_add_finite_rank hf (finite_rank_comp_left hf _ he) (finite_rank_comp_left hf _ he), trace_add_finite_rank hf hE h_k_exists]
    ring
  · intro u_sub h
    unfold modified_trace_pair
    have q : p ∘ₗ T ∘ₗ s - u_sub = (p ∘ₗ T ∘ₗ s - U) + (U - u_sub) := by abel
    rw [q, trace_add_finite_rank hf hE h]
    ring

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
