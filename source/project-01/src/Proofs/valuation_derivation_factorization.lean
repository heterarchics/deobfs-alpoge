import Proofs.derivation_quadratic_form
import Proofs.valuation_integral_decomposition
set_option autoImplicit false

open MvPolynomial
namespace derivation_frame_existence
open valuation_integral_decomposition
theorem valuation_integral_decomposition.one_2 (el : nullstellensatz_certificates_exist) (pointwise_subset_of_family_eq : subst_operational_identities) (gi : integral_model_coefficient_characterization) (pointwise_eq_of_set_family : valuation_reduction) (sl : derivation_coefficient_control) {n d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : MvPolynomial (Fin n) L} (d3 : 3 ≤ d) (hF : F.IsHomogeneous d) {O : ValuationSubring L} (o : Over k O) {F' : MvPolynomial (Fin n) K} {g' : GL (Fin n) L}
    (gt_implies_trivial_gt : ramification_condition_ramification_uniformization (O.comap j) F') (e : map j F' = subst g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, good_reduction_over_subfield k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → ramification_condition_ramification_uniformization O' (subst g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((subst g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el n d
  have adjugate_times_eval : ∀ O : ValuationSubring L, Over k O → O.valuation (d : L) = 1 := fun O o => by
    rw [← map_natCast (algebraMap k L)]
    exact mem_and_inv_mem_implies_reduction_nonzero.2 ⟨(_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega)), o _, (congrArg (· ∈ O) (map_inv₀ _ _)).mp (o _)⟩
  have h1 : (map j F').IsHomogeneous d := e ▸ (pointwise_subset_of_family_eq n L F).2.2.1 _ d hF
  obtain ⟨F₀, e₀, s₀⟩ : ramification_condition_ramification_uniformization O (map j F') := by
    obtain ⟨F₀, rfl, s₀⟩ := gt_implies_trivial_gt
    exact ⟨map ((j.comp (O.comap j).subtype).codRestrict O fun a => a.2) F₀, by rw [map_map, map_map]; rfl, ((pointwise_subset_of_family_eq n _ F₀).2.2.2.2.2.1 _ _).2.2.2.2 s₀⟩
  obtain ⟨g, I, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := pointwise_eq_of_set_family n d k L O _ d3 o h1 ⟨F₀, e₀, s₀⟩
  have h2 := (pointwise_subset_of_family_eq n L _).2.2.1 g.val d h1
  obtain ⟨g₀, eg⟩ := gl_integral_lift s1
  obtain ⟨c2, l, hl⟩ := (gi n d ε L O _ h2 (adjugate_times_eval O o)).1 ⟨subst g₀.val F₀, by rw [((pointwise_subset_of_family_eq n _ F₀).2.2.2.2.2.1 _ _).1, eg, e₀], (pointwise_subset_of_family_eq n _ F₀).2.2.2.2.1 g₀ s₀⟩
  have gb_result : subst (g' * g).val F = subst g.val (map j F') := by rw [e, (pointwise_subset_of_family_eq n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := mem_and_inv_mem_implies_reduction_nonzero.1 main_theorem_chain_2_main_implication_chains
  obtain ⟨index_three, box_power, box_scalar_multiple⟩ := mem_and_inv_mem_implies_reduction_nonzero.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (subst g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [gb_result]; exact s2, by rw [gb_result]; exact mem_and_inv_mem_implies_reduction_nonzero.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((gi n d ε L O _ h1 (adjugate_times_eval O o)).1 ⟨F₀, e₀, s₀⟩).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset box_power box_scalar_multiple)),
    fun O' o' m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, rho_inv_mul_eq_one⟩, implication_chain_14, galois_division_valuation⟩, transfer_integral_closure, galois_analytic_div⟩ := m
  rw [gb_result]
  obtain ⟨q, z, term_one_x, total_scale⟩ := derivation_integral_decomposition (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(gi n d ε L O' _ h2 (adjugate_times_eval O' o')).2 ⟨rho_inv_mul_eq_one, l, mem_and_inv_mem_implies_reduction_nonzero.2 ⟨index_three, galois_analytic_div⟩⟩, q, z, term_one_x, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl n k L O' _ g I ⟨fun a b => ⟨implication_chain_14 (a, b), galois_division_valuation (a, b)⟩, s2, mem_and_inv_mem_implies_reduction_nonzero.2 ⟨a0, transfer_integral_closure⟩⟩ m1).1 α
  exact (total_scale c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem finite_family_valuation_decomposition_implication : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → valuation_reduction → derivation_coefficient_control → finite_cover_valuation_subring → reduction_to_finite_valuation_sets := by
  intro el pointwise_subset_of_family_eq gi pointwise_eq_of_set_family sl complex_norm_bound n d k K _ _ _ _ F 𝒯 d3 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ generic_integral_reduction (O.comap (algebraMap K _)) F} =>
    valuation_integral_decomposition.one_2 el pointwise_subset_of_family_eq gi pointwise_eq_of_set_family sl (algebraMap K (AlgebraicClosure K)) d3 (hF.map _) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := exp_linear_map f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine complex_norm_bound _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end derivation_frame_existence
