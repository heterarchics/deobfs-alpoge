module

public import Proofs.independent_rename_partition

@[expose] public section

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.coordinate_dependence

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem disjoint_subsets_of_cardinality (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant),
    ∃ J : Fin n → Finset pair_index_type_entropy_decomposition_determinant, (∀ i, Disjoint I (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i, Fintype.card (dependent_fin_family_type (J i)) = q
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, I => by
    obtain ⟨J₀, hJ₀, hc₀⟩ := exists_disjoint_partition_of_cardinality I hq
    obtain ⟨J, left_kernel_of_one_minus_eps, hd, hc⟩ := disjoint_subsets_of_cardinality q hq n (I ∪ J₀)
    refine ⟨Fin.cons (α := fun _ => Finset pair_index_type_entropy_decomposition_determinant) J₀ J, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJ₀
      · simpa using (Finset.disjoint_union_left.1 (left_kernel_of_one_minus_eps i)).1
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (Finset.disjoint_union_left.1 (left_kernel_of_one_minus_eps j)).2
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using ((Finset.disjoint_union_left.1 (left_kernel_of_one_minus_eps i)).2).symm
        | succ j => simpa using hd i j (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hc₀
      · simpa using hc i

theorem card_product_of_coordinate_map (J : Finset pair_index_type_entropy_decomposition_determinant) : Fintype.card (dependent_fin_family_type J) = ∏ n ∈ J, class_with_size_at_least_two.size n := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort J]
  simp

def equiv_of_card_eq_from_coordinates {Γ : Type} [Fintype Γ] (J : Finset pair_index_type_entropy_decomposition_determinant) (h : Fintype.card (dependent_fin_family_type J) = Fintype.card Γ) :
    product_finite_type → Γ :=
  fun ω => Fintype.equivOfCardEq h (coordinate_projection_probabilistic_independence_bounds J ω)

theorem equiv_injective_on_finset {Γ : Type} [Fintype Γ] (J : Finset pair_index_type_entropy_decomposition_determinant)
    (h : Fintype.card (dependent_fin_family_type J) = Fintype.card Γ) (ω ω' : product_finite_type) :
    equiv_of_card_eq_from_coordinates J h ω = equiv_of_card_eq_from_coordinates J h ω' ↔ ∀ n ∈ J, ω n = ω' n := by
  unfold equiv_of_card_eq_from_coordinates
  rw [(Fintype.equivOfCardEq h).injective.eq_iff]
  constructor
  · intro e n hn
    exact congrFun e ⟨n, hn⟩
  · intro e
    funext n
    exact e n n.2

theorem pair_map_agreement_on_union {Γ Δ : Type} {E : product_finite_type → Γ} {F : product_finite_type → Δ} {J K : Finset pair_index_type_entropy_decomposition_determinant}
    (hE : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) (hF : ∀ ω ω', F ω = F ω' ↔ ∀ n ∈ K, ω n = ω' n)
    (ω ω' : product_finite_type) : shifted_pair E F ω = shifted_pair E F ω' ↔ ∀ n ∈ J ∪ K, ω n = ω' n := by
  simp only [shifted_pair, Prod.mk.injEq, hE, hF, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ n (hn | hn)
    exacts [h1 n hn, h2 n hn]
  · intro H
    exact ⟨fun n hn => H n (Or.inl hn), fun n hn => H n (Or.inr hn)⟩

theorem indexed_family_agreement_on_bunion {κ Γ : Type} [Fintype κ] {E : κ → product_finite_type → Γ} {J : κ → Finset pair_index_type_entropy_decomposition_determinant}
    (h : ∀ k ω ω', E k ω = E k ω' ↔ ∀ n ∈ J k, ω n = ω' n) (ω ω' : product_finite_type) :
    (fun k => E k ω) = (fun k => E k ω') ↔ ∀ n ∈ Finset.univ.biUnion J, ω n = ω' n := by
  rw [funext_iff]
  simp only [h, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro H n ⟨k, hk⟩
    exact H k n hk
  · intro H k n hk
    exact H n ⟨k, hk⟩

theorem measurable_wrt_sigma_algebra_of_coordinates {Γ : Type} {E : product_finite_type → Γ} {J : Finset pair_index_type_entropy_decomposition_determinant}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : (partition_block.identity_basis J).Is E := by
  rw [is_iff_ker_eq_independent_family_measure_3]
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, h]
  show _ ↔ Setoid.ker (fun (ω : product_finite_type) (n : J) => ω n) ω ω'
  rw [Setoid.ker_def, funext_iff, Subtype.forall]

theorem depends_on_coordinates {Γ : Type} {E : product_finite_type → Γ} {J : Finset pair_index_type_entropy_decomposition_determinant}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant) :=
  fun ω ω' h' => (h ω ω').2 fun n hn => h' n (Finset.mem_coe.2 hn)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.coordinate_dependence

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.coordinate_dependence

theorem existence_decomposition_with_dependence {r : ℕ} {ν Θ Γ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] [Nonempty Θ]
    [Fintype Γ] [Nonempty Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (X : Fin (r + 1) × ν → product_finite_type → Γ) (T : product_finite_type → Θ) (B : Fin (r + 1) → partition_block) (J : Finset pair_index_type_entropy_decomposition_determinant),
      Disjoint I J ∧ DependsOn (shifted_pair (fun o x => X x o) T) (J : Set pair_index_type_entropy_decomposition_determinant) ∧
      uniform_random_variable (shifted_pair (fun o x => X x o) T) ∧ (∀ l, (B l).I ⊆ J) ∧
      (∀ l, (B l).Is (shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)) ∧
      ∀ l, (B l).is_compatible_with fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o := by
  classical
  obtain ⟨equivalence_invariance_statement, h_subset, h_case⟩ := exists_disjoint_partition_of_cardinality I (Fintype.card_pos (α := Θ))
  obtain ⟨analytic_derivative_formula_analytic_quotient_approximant_constr, h_gen_membership, h_g_bound_2, hcF⟩ := disjoint_subsets_of_cardinality (Fintype.card Γ) Fintype.card_pos
    (Fintype.card (Fin (r + 1) × ν)) (I ∪ equivalence_invariance_statement)
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) × ν ≃ Fin (Fintype.card (Fin (r + 1) × ν))) :=
    ⟨Fintype.equivFin _⟩
  set extended_configuration_data : Fin (r + 1) × ν → Finset pair_index_type_entropy_decomposition_determinant := fun x => analytic_derivative_formula_analytic_quotient_approximant_constr (e x) with hJx
  have hcx : ∀ x, Fintype.card (dependent_fin_family_type (extended_configuration_data x)) = Fintype.card Γ := fun x => hcF (e x)
  have h_prod_ne_zero : ∀ x, Disjoint equivalence_invariance_statement (extended_configuration_data x) := fun x => (Finset.disjoint_union_left.1 (h_gen_membership (e x))).2
  have hxI : ∀ x, Disjoint I (extended_configuration_data x) := fun x => (Finset.disjoint_union_left.1 (h_gen_membership (e x))).1
  have hxx : ∀ x y, x ≠ y → Disjoint (extended_configuration_data x) (extended_configuration_data y) := fun x y h => h_g_bound_2 _ _ (e.injective.ne h)
  let T : product_finite_type → Θ := equiv_of_card_eq_from_coordinates equivalence_invariance_statement h_case
  let X : Fin (r + 1) × ν → product_finite_type → Γ := fun x => equiv_of_card_eq_from_coordinates (extended_configuration_data x) (hcx x)
  have hT : ∀ ω ω', T ω = T ω' ↔ ∀ n ∈ equivalence_invariance_statement, ω n = ω' n := equiv_injective_on_finset equivalence_invariance_statement h_case
  have hX : ∀ x ω ω', X x ω = X x ω' ↔ ∀ n ∈ extended_configuration_data x, ω n = ω' n := fun x => equiv_injective_on_finset _ _
  have hP := pair_map_agreement_on_union (indexed_family_agreement_on_bunion hX) hT
  have h_submodule_pow_le : ((Finset.univ : Finset (Fin (r + 1) × ν)) : Set (Fin (r + 1) × ν)).PairwiseDisjoint extended_configuration_data :=
    fun x _ y _ h => hxx x y h
  have hdU : Disjoint (Finset.univ.biUnion extended_configuration_data) equivalence_invariance_statement :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (h_prod_ne_zero x).symm
  refine ⟨X, T, fun l => partition_block.identity_basis (equivalence_invariance_statement ∪ (Finset.univ : Finset {x : Fin (r + 1) × ν // x.1 < l}).biUnion
    fun x => extended_configuration_data x.1), Finset.univ.biUnion extended_configuration_data ∪ equivalence_invariance_statement, ?_, depends_on_coordinates hP, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun x _ => hxI x, h_subset⟩
  · refine is_and_card_implies_surjective_independent_family_measure_3 (measurable_wrt_sigma_algebra_of_coordinates hP) ?_
    calc Fintype.card (dependent_fin_family_type (Finset.univ.biUnion extended_configuration_data ∪ equivalence_invariance_statement))
        = (∏ x, ∏ n ∈ extended_configuration_data x, class_with_size_at_least_two.size n) * ∏ n ∈ equivalence_invariance_statement, class_with_size_at_least_two.size n := by
          rw [card_product_of_coordinate_map, Finset.prod_union hdU, Finset.prod_biUnion h_submodule_pow_le]
      _ = (∏ _x : Fin (r + 1) × ν, Fintype.card Γ) * Fintype.card Θ := by
          simp only [← card_product_of_coordinate_map, hcx, h_case]
      _ = Fintype.card ((Fin (r + 1) × ν → Γ) × Θ) := by
          rw [Fintype.card_prod, Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  · intro l
    refine Finset.union_subset Finset.subset_union_right ?_
    refine Finset.biUnion_subset.2 fun x _ => ?_
    exact (Finset.subset_biUnion_of_mem extended_configuration_data (Finset.mem_univ x.1)).trans Finset.subset_union_left
  · intro l
    exact measurable_wrt_sigma_algebra_of_coordinates (pair_map_agreement_on_union hT (indexed_family_agreement_on_bunion fun x => hX x.1))
  · intro l
    refine disjoint_dependence_implies_independence (J := (Finset.univ : Finset {x : Fin (r + 1) × ν // l ≤ x.1}).biUnion
      fun x => extended_configuration_data x.1) ?_ (depends_on_coordinates (indexed_family_agreement_on_bunion fun x => hX x.1))
    refine Finset.disjoint_union_left.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun y _ => h_prod_ne_zero y.1, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (Finset.disjoint_biUnion_right _ _ _).2 fun y _ => ?_
    refine hxx _ _ fun h => ?_
    have hx := x.2
    rw [h] at hx
    exact absurd y.2 (not_le.2 hx)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
