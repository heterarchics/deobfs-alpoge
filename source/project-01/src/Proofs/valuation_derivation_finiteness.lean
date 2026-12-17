import Proofs.diophantine_axiom_framework
import Proofs.valuation_integral_decomposition
set_option autoImplicit false

open MvPolynomial
namespace ideal_saturation_main_theorems
open derivation_frame_existence (Over)
open derivation_frame_existence.valuation_integral_decomposition
theorem valuation_derivation_decomposition.one_2 (el : nullstellensatz_certificates_exist) (pointwise_subset_of_family_eq : polynomial_action_properties) (gi : valuation_GL_invariance) (pointwise_eq_of_set_family : valuation_reduction) (sl : derivation_coefficient_control) {s n c₀ d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : approximate_eigen_valuation s n L} (hF : support_bounded_by_degree_ideal_saturation_main_theorems d F) {O : ValuationSubring L} (o : Over k O) {F' : approximate_eigen_valuation s n K} {g' : GL (Fin n) L}
    (gt_implies_trivial_gt : ramification_condition_ramification_uniformization c₀ d (O.comap j) F') (e : map j F' = matrix_substitution_polynomial g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, good_reduction_over_subfield k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → ramification_condition_ramification_uniformization c₀ d O' (matrix_substitution_polynomial g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((matrix_substitution_polynomial g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el s n c₀ d
  have h1 : support_bounded_by_degree_ideal_saturation_main_theorems d (map j F') := e ▸ ((pointwise_subset_of_family_eq s n L F).2.2.2.1 d hF).1 _
  have g1 : ramification_condition_ramification_uniformization c₀ d O (map j F') := by
    obtain ⟨u, l, v⟩ := (ε.good K _ F' ((support_map_of_injective F' j.injective).ge.trans h1)).1 gt_implies_trivial_gt
    obtain ⟨v0, v1, v2⟩ := mem_and_inv_mem_implies_reduction_nonzero.1 v
    refine (ε.good L O _ h1).2 ⟨fun α => (congrArg (· ∈ O) (coeff_map j F' α)).mpr (u α), l, ?_⟩
    rw [((pointwise_subset_of_family_eq s n K F').2.2.2.2.2.1 L j).2.2.2.1]
    exact mem_and_inv_mem_implies_reduction_nonzero.2 ⟨(_root_.map_ne_zero j).2 v0, v1, (congrArg (· ∈ O) (map_inv₀ j _)).mp v2⟩
  obtain ⟨g, I, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := pointwise_eq_of_set_family s n c₀ d k L O _ o g1
  have h2 := ((pointwise_subset_of_family_eq s n L _).2.2.2.1 d h1).1 g.val
  obtain ⟨c2, l, hl⟩ := (ε.good L O _ h2).1 (gi s n c₀ d L O _ g h1 s1 g1)
  have gb_result : matrix_substitution_polynomial (g' * g).val F = matrix_substitution_polynomial g.val (map j F') := by rw [e, (pointwise_subset_of_family_eq s n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := mem_and_inv_mem_implies_reduction_nonzero.1 main_theorem_chain_2_main_implication_chains
  obtain ⟨index_three, box_power, box_scalar_multiple⟩ := mem_and_inv_mem_implies_reduction_nonzero.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (matrix_substitution_polynomial g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [gb_result]; exact s2, by rw [gb_result]; exact mem_and_inv_mem_implies_reduction_nonzero.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((ε.good L O _ h1).1 g1).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset box_power box_scalar_multiple)),
    fun O' _ m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, rho_inv_mul_eq_one⟩, implication_chain_14, galois_division_valuation⟩, transfer_integral_closure, galois_analytic_div⟩ := m
  rw [gb_result]
  obtain ⟨q, z, term_one_x, total_scale⟩ := derivation_integral_decomposition (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(ε.good L O' _ h2).2 ⟨rho_inv_mul_eq_one, l, mem_and_inv_mem_implies_reduction_nonzero.2 ⟨index_three, galois_analytic_div⟩⟩, q, z, term_one_x, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl s n k L O' _ g I ⟨fun a b => ⟨implication_chain_14 (a, b), galois_division_valuation (a, b)⟩, s2, mem_and_inv_mem_implies_reduction_nonzero.2 ⟨a0, transfer_integral_closure⟩⟩ m1).1 α
  exact (total_scale c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem finite_family_valuation_decomposition_implication : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist → valuation_GL_invariance → valuation_reduction → derivation_coefficient_control → derivation_frame_existence.finite_cover_valuation_subring → reduction_to_finite_valuation_sets := by
  intro index_degree el gi pointwise_eq_of_set_family sl complex_norm_bound s n c₀ d k K _ _ _ _ F 𝒯 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ generic_integral_reduction c₀ d (O.comap (algebraMap K _)) F} =>
    valuation_derivation_decomposition.one_2 el index_degree.matrix_substitution_polynomial gi pointwise_eq_of_set_family sl (algebraMap K (AlgebraicClosure K)) (((index_degree.matrix_substitution_polynomial s n K F).2.2.2.2.2.1 _ _).2.2.2.2 d hF) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := exp_linear_map f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine complex_norm_bound _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end ideal_saturation_main_theorems
