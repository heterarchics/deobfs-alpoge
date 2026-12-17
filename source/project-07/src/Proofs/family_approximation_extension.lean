module
public import Proofs.derivation_extension_bounds
public import Proofs.algebraic_closure_entropy
public import Proofs.poly_coefficient_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.main_implication_framework
open Fintype (card)

private def extend_family_with_finite_set {E : alg_indep_data_algebraic_independence_bounding} {γ : Type} (c : γ → E.K) (s : Finset E.τ) : γ ⊕ s → E.K :=
  Sum.elim c fun i => E.y i

private theorem iterate_strictly_increasing_iterate_growth_and_height_nonneg {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

private theorem iterate_bound_two_b_plus_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  calc 2 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem approximation_condition_subsingleton {E : alg_indep_data_algebraic_independence_bounding} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L L' : Set E.K} {g g' : ℕ} (h : derivation_vanishes_on_set E O strict D L g) (hL : L' ⊆ L) (hg : g' ≤ g) :
    derivation_vanishes_on_set E O strict D L' g' :=
  fun f hf hs => h f (hL hf) (approximation_monotone_in_degree_approximation_ring_operations hg hs)

private theorem extended_family_approximates {E : alg_indep_data_algebraic_independence_bounding} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.good_tuple_structure_truncated_gauge_approximation g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) (l : γ ⊕ s) : bounded_dependence_with_constant m E.y (extend_family_with_finite_set c s l) := by
  rcases l with i | ⟨j, -⟩
  · exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (hF.2.2 i)
  · exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (size_bound_class.coefficient_norm_option_reindexing.interpolant_base_case E.y j)

private theorem extended_family_approximation_property {E : alg_indep_data_algebraic_independence_bounding} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.good_tuple_structure_truncated_gauge_approximation g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) : E.good_tuple_structure_truncated_gauge_approximation m (extend_family_with_finite_set c s) := by
  refine ⟨hF.1.trans (by omega), ?_, extended_family_approximates hF hm s⟩
  rw [Fintype.card_sum, Fintype.card_coe]
  have := hF.2.1
  have := hF.1
  have := Finset.card_le_univ s
  omega

private theorem option_elim_approximation_property {E : alg_indep_data_algebraic_independence_bounding} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.good_tuple_structure_truncated_gauge_approximation g c)
    (hm : 2 * g + 1 ≤ m) [DecidableEq E.τ] {a : E.τ} {s : Finset E.τ} (ha : a ∉ s) :
    E.good_tuple_structure_truncated_gauge_approximation m (fun o : Option (γ ⊕ s) => o.elim (E.y a) (extend_family_with_finite_set c s)) := by
  refine ⟨hF.1.trans (by omega), ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    have := hF.2.1
    have := hF.1
    have h := Finset.card_le_univ (insert a s)
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  · rintro (_ | l)
    · exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (size_bound_class.coefficient_norm_option_reindexing.interpolant_base_case E.y a)
    · exact extended_family_approximates hF hm s l

private theorem gen_monotone_under_extension {E : alg_indep_data_algebraic_independence_bounding} {γ : Type} (c : γ → E.K) (s : Finset E.τ) :
    gen c ≤ gen (extend_family_with_finite_set c s) :=
  IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, hi⟩

private theorem gen_empty_extension_le_gen {E : alg_indep_data_algebraic_independence_bounding} {γ : Type} (c : γ → E.K) :
    gen (extend_family_with_finite_set c ∅) ≤ gen c := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · exact absurd hj (Finset.notMem_empty j)

private theorem gen_insert_le_option_elim {E : alg_indep_data_algebraic_independence_bounding} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] (a : E.τ)
    (s : Finset E.τ) : gen (extend_family_with_finite_set c (insert a s)) ≤ gen (fun o : Option (γ ⊕ s) => o.elim (E.y a) (extend_family_with_finite_set c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inl i), rfl⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inr ⟨j, hj⟩), rfl⟩

private theorem gen_insert_le_algebraic_closure {E : alg_indep_data_algebraic_independence_bounding} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] {a : E.τ}
    {s : Finset E.τ} (ha : IsAlgebraic (gen (extend_family_with_finite_set c s)) (E.y a)) :
    gen (extend_family_with_finite_set c (insert a s)) ≤ algebraic_closure_restrict (gen (extend_family_with_finite_set c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact le_algebraic_closure _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension.2 ha
    · exact le_algebraic_closure _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

private theorem interpolated_element_is_algebraic {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} {w : ι → E.K} (hy : ∀ i, E.y i ∈ gen w) {g : ℕ}
    {f : E.K} (hf : bounded_dependence_with_constant g E.y f) : IsAlgebraic (gen w) f := by
  have h0 : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) f := by
    obtain ⟨H, h_alg_indep_apply, -, hH⟩ := hf
    by_contra hna
    have hind : AlgebraicIndependent ℚ fun o : Option E.τ => o.elim f E.y :=
      AlgebraicIndependent.option_iff.2 ⟨E.indep, hna⟩
    have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
      (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
    exact h_alg_indep_apply (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_preserved_under_ring_map))
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸ hy i
  exact IsAlgebraic.tower_top_of_subalgebra_le hle h0

theorem opaque_lift_preserves_property_g : lift_preserves_property_g_approximation_derivation_extension := by
  intro G G' left_kernel_of_one_minus_eps hA hS E _ O g γ _ c hq hF strict D hB
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hlt : ∀ x, x < G x := iterate_strictly_increasing_iterate_growth_and_height_nonneg hG
  have key : ∀ s : Finset E.τ, ∀ ℓ, 2 * g + 1 ≤ ℓ → G^[2 * s.card] ℓ ≤ G' g →
      ∃ D₁ : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D₁ x = D x) ∧
        derivation_vanishes_on_set E O strict D₁ (gen (extend_family_with_finite_set c s)) ℓ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ℓ _ hℓ
      exact ⟨D, fun _ _ => rfl, approximation_condition_subsingleton hB (gen_empty_extension_le_gen c) (by simpa using hℓ)⟩
    | insert a s ha ih =>
      intro ℓ h_ell hℓ
      have h1 : ℓ ≤ G ℓ := (hlt ℓ).le
      have h2 : G ℓ ≤ G (G ℓ) := (hlt _).le
      have h_mem_prime_factors : G^[2 * s.card] (G (G ℓ)) ≤ G' g := by
        rw [Finset.card_insert_of_notMem ha, show 2 * (s.card + 1) = 2 * s.card + 1 + 1 by ring,
          Function.iterate_succ_apply, Function.iterate_succ_apply] at hℓ
        exact hℓ
      obtain ⟨D₁, obtain_extra, hB₁⟩ := ih (G (G ℓ)) (h_ell.trans (h1.trans h2)) h_mem_prime_factors
      by_cases halg : IsAlgebraic (gen (extend_family_with_finite_set c s)) (E.y a)
      · refine ⟨D₁, obtain_extra, ?_⟩
        have hC := hA E O ℓ _ (extend_family_with_finite_set c s) hq (extended_family_approximation_property hF h_ell s) strict D₁ (approximation_condition_subsingleton hB₁ le_rfl h2)
        exact approximation_condition_subsingleton hC (fun x hx => mem_algebraic_closure_iff_is_algebraic_derivation_valuation_extension.1 (gen_insert_le_algebraic_closure c halg hx)) le_rfl
      · have hC := hA E O (G ℓ) _ (extend_family_with_finite_set c s) hq (extended_family_approximation_property hF (h_ell.trans h1) s) strict D₁ hB₁
        obtain ⟨D₂, d_bound, hB₂⟩ := hS E O ℓ (γ ⊕ s) (fun o => o.elim (E.y a) (extend_family_with_finite_set c s))
          (option_elim_approximation_property hF h_ell ha) halg strict D₁ hC
        exact ⟨D₂, fun x hx => (d_bound x (gen_monotone_under_extension c s hx)).trans (obtain_extra x hx),
          approximation_condition_subsingleton hB₂ (gen_insert_le_option_elim c a s) le_rfl⟩
  have hmono : Monotone fun n => G^[n] g := hG.1.monotone_iterate_of_le_map (hlt g).le
  have hn : card E.τ ≤ g := hF.1
  have hfin : G^[2 * (Finset.univ : Finset E.τ).card] (G (2 * g + 1)) ≤ G' g := by
    rw [Finset.card_univ, ← Function.iterate_succ_apply]
    calc G^[(2 * card E.τ).succ] (2 * g + 1) ≤ G^[(2 * card E.τ).succ] (G g) :=
          (hG.1.iterate _) (by have := iterate_bound_two_b_plus_two hG g; omega)
      _ = G^[2 * card E.τ + 2] g := (Function.iterate_succ_apply _ _ _).symm
      _ ≤ G^[G^[99] g] g := hmono (by
          have h_iterate_bound_26 : G^[1] g ≤ G^[99] g := hmono (by norm_num)
          have := iterate_bound_two_b_plus_two hG g
          simp only [Function.iterate_one] at h_iterate_bound_26
          omega)
      _ = iterated_99_composition G g := rfl
      _ ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g
  obtain ⟨D₁, obtain_extra, hB₁⟩ := key Finset.univ (G (2 * g + 1)) (hlt _).le hfin
  have hC := hA E O (2 * g + 1) _ (extend_family_with_finite_set c Finset.univ) hq (extended_family_approximation_property hF le_rfl _) strict D₁ hB₁
  refine ⟨D₁, obtain_extra, fun f _ hf => hC f ?_ (approximation_monotone_in_degree_approximation_ring_operations (by omega) hf)⟩
  exact interpolated_element_is_algebraic
    (fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨i, Finset.mem_univ i⟩, rfl⟩) hf

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
