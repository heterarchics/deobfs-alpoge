module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open _root_.bounded_height_framework_2.gaussian_theta_transformations.Dual _root_.bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems IntermediateField

namespace algebraic_adjoin_transitivity

theorem algebraic_preserved_under_extension_algebraic_closure_countability_3 [Algebra dual_algebraic_closure_Q ℂ] {X Y : Set ℂ} (h : X ⊆ Y) {y : ℂ}
    (hy : IsAlgebraic (adjoin dual_algebraic_closure_Q X) y) : IsAlgebraic (adjoin dual_algebraic_closure_Q Y) y := by
  have hle : adjoin dual_algebraic_closure_Q X ≤ adjoin dual_algebraic_closure_Q Y := adjoin.mono _ _ _ h
  let : Algebra (adjoin dual_algebraic_closure_Q X) (adjoin dual_algebraic_closure_Q Y) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoin dual_algebraic_closure_Q X) (adjoin dual_algebraic_closure_Q Y) ℂ := .of_algebraMap_eq fun _ => rfl
  exact hy.extendScalars (IntermediateField.inclusion hle).injective

theorem is_algebraic_adjoin_transitive [Algebra dual_algebraic_closure_Q ℂ] {X S : Set ℂ} (h : ∀ s ∈ S, IsAlgebraic (adjoin dual_algebraic_closure_Q X) s)
    {y : ℂ} (hy : y ∈ adjoin dual_algebraic_closure_Q S) : IsAlgebraic (adjoin dual_algebraic_closure_Q X) y := by
  have hle : adjoin dual_algebraic_closure_Q S ≤ (algebraicClosure (adjoin dual_algebraic_closure_Q X) ℂ).restrictScalars dual_algebraic_closure_Q :=
    adjoin_le_iff.2 fun s hs => (mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 (h s hs))
  exact mem_algebraicClosure_iff.1 ((mem_restrictScalars _).1 (hle hy))

theorem algebraic_independent_via_character [Algebra dual_algebraic_closure_Q ℂ] (k : verification_structure_A) {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {g : ℕ}
    {x : Fin g → A.function_field_adjoin} (hx : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K x) {P : A.morphism_group (lift_to_extended_index K)} {χ : A.function_field_adjoin →+* ℂ}
    (hP : prime_avoids_spec_image P χ) : AlgebraicIndependent dual_algebraic_closure_Q (χ ∘ x) := by
  have hc : χ.comp (algebraMap K A.function_field_adjoin) = lift_to_extended_index K := ((k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).2.1 P χ hP).1
  let χ' : A.function_field_adjoin →ₐ[K] ℂ := { χ with commutes' := fun c => RingHom.congr_fun hc c }
  have h1 : AlgebraicIndependent K (χ' ∘ x) := hx.1.map' χ'.toRingHom.injective
  exact h1.extendScalars dual_algebraic_closure_Q

end algebraic_adjoin_transitivity

public theorem public_main_theorem_implication_chain : verification_structure_A → auxiliary_system_monotonicity → valuation_filter_properties → derivation_sum_sign_property := by
  intro k fderiv_of_smooth_map_differentiable hex _ K _ A g φ x R I _ _ t P χ hx pred_trace hind hP
  classical
  have key : ∀ s : Finset R, ∃ ζ : A.function_field_adjoin →+* ℂ, prime_avoids_spec_image (P none + ∑ r ∈ s, P (some r)) ζ ∧
      (∀ y, algebraic_over_adjoined (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)
        (ζ y)) ∧ ∀ D : Fin g → Derivation dual_algebraic_closure_Q ℂ ℂ, (∀ k, ∀ r ∈ s, ∀ i, D k (t (some r) i) = 0) →
          pullback_section_to_ring φ x ζ D = pullback_section_to_ring φ x (χ none) D ∨ pullback_section_to_ring φ x ζ D = -pullback_section_to_ring φ x (χ none) D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨χ none, by simpa using (hP none).1, fun y => ?_, fun D _ => Or.inl rfl⟩
      refine algebraic_adjoin_transitivity.algebraic_preserved_under_extension_algebraic_closure_countability_3 ?_ ((hP none).2 y)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(none, i), Or.inl rfl⟩, rfl⟩
    | insert r₀ s hr₀ ih =>
      obtain ⟨ζ, h_log_house_bound_8, zeta_prop_2, h_inductive_result_3⟩ := ih
      have hB : ∀ y ∈ adjoin dual_algebraic_closure_Q (Set.range (χ (some r₀))), algebraic_over_adjoined (t (some r₀)) y := fun y hy =>
        algebraic_adjoin_transitivity.is_algebraic_adjoin_transitive (by rintro _ ⟨z, rfl⟩; exact (hP (some r₀)).2 z) hy
      have hinj : Function.Injective (Sum.elim (fun i : I => (some r₀, i))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => p.1)) := by
        have hout : ∀ i : I, ¬((some r₀, i).1 = none ∨ ∃ r ∈ s, (some r₀, i).1 = some r) := by
          rintro i (hq | ⟨r, hr, hq⟩)
          · simp at hq
          · simp only [Option.some.injEq] at hq
            subst hq
            exact hr₀ hr
        rintro (i | ⟨p, hp⟩) (j | ⟨q, hq⟩) h
        · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at h
          rw [h]
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hq (hout i)
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hp (hout j)
        · simp only [Sum.elim_inr] at h
          subst h
          rfl
      have hsum : AlgebraicIndependent dual_algebraic_closure_Q (Sum.elim (t (some r₀))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)) := by
        convert hind.comp _ hinj using 1
        funext z
        cases z <;> rfl
      have h_generic : AlgebraicIndependent (adjoin dual_algebraic_closure_Q (Set.range (χ (some r₀)))) (ζ ∘ x) :=
        (hex I _ (t (some r₀)) _ _ hsum).1 hB (Fin g) (ζ ∘ x)
          (algebraic_adjoin_transitivity.algebraic_independent_via_character k hx h_log_house_bound_8) fun j => zeta_prop_2 (x j)
      obtain ⟨ζ', h_zeta_prime, h_zeta_prime_2, pred_trace_exists⟩ := pred_trace.2 _ _ ζ (χ (some r₀)) (adjoin dual_algebraic_closure_Q (Set.range (χ (some r₀)))) h_log_house_bound_8 (hP (some r₀)).1
        (fun y => subset_adjoin _ _ ⟨y, rfl⟩) h_generic
      refine ⟨ζ', ?_, fun y => ?_, fun D hD => ?_⟩
      · rw [Finset.sum_insert hr₀]
        convert h_zeta_prime using 1
        abel
      · refine algebraic_adjoin_transitivity.is_algebraic_adjoin_transitive ?_ (h_zeta_prime_2 y)
        rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
        · refine algebraic_adjoin_transitivity.algebraic_preserved_under_extension_algebraic_closure_countability_3 ?_ (zeta_prop_2 z)
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          exact ⟨⟨p, hp.imp id fun ⟨r, hr, h⟩ => ⟨r, Finset.mem_insert_of_mem hr, h⟩⟩, rfl⟩
        · refine algebraic_adjoin_transitivity.algebraic_preserved_under_extension_algebraic_closure_countability_3 ?_ ((hP (some r₀)).2 z)
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨(some r₀, i), Or.inr ⟨r₀, Finset.mem_insert_self _ _, rfl⟩⟩, rfl⟩
      · have h1 : ∀ k y, D k (χ (some r₀) y) = 0 := fun k y =>
          ((fderiv_of_smooth_map_differentiable I (t (some r₀))).2 (D k) _ ((hP (some r₀)).2 y)).1 (hD k r₀ (Finset.mem_insert_self _ _))
        rcases pred_trace_exists D h1 with h | h <;>
          rcases h_inductive_result_3 D (fun k r hr i => hD k r (Finset.mem_insert_of_mem hr) i) with h' | h' <;>
          simp [h, h']
  obtain ⟨ζ, h_log_house_bound_8, -, h_inductive_result_3⟩ := key Finset.univ
  exact ⟨ζ, by rwa [Fintype.sum_option], fun D hD => h_inductive_result_3 D fun k r _ i => hD k r i⟩

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
