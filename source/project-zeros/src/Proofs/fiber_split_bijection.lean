module
public import Proofs.sieve_reindex_partition
public import Proofs.multicomplex_approximation
public import Proofs.box_packing_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_sum_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.partition_equidistribution

section cone_module_product_expansion

variable {Pl h_pl_type σ : Type} (e : root_continuity_and_factorization Pl h_pl_type σ)

def fiber_type_product_sum_tower_bounds (q : σ → ℕ) : Pl ⊕ h_pl_type → Type
  | Sum.inl π => Box fun i : Fin 2 => q (index_pair_from_pi e π i)
  | Sum.inr i => ZMod (q (e (Sum.inr i)))

instance fiber_type_product_sum_tower_bounds.fiber_fintype (q : σ → ℕ) [∀ α, NeZero (q α)] : ∀ x, Fintype (fiber_type_product_sum_tower_bounds e q x)
  | Sum.inl _ => inferInstanceAs (Fintype (Box _))
  | Sum.inr _ => inferInstanceAs (Fintype (ZMod _))

def split (q : σ → ℕ) (X : Box q) : ∀ x, fiber_type_product_sum_tower_bounds e q x
  | Sum.inl π => fun i => X (index_pair_from_pi e π i)
  | Sum.inr i => X (e (Sum.inr i))

private theorem split_map_injective (q : σ → ℕ) : Function.Injective (split e q) := by
  intro X X' h
  funext α
  obtain ⟨y, rfl⟩ := e.surjective α
  rcases y with ⟨π, i⟩ | i
  · have h1 : (fun i => X (index_pair_from_pi e π i)) = fun i => X' (index_pair_from_pi e π i) := congrFun h (Sum.inl π)
    exact congrFun h1 i
  · exact congrFun h (Sum.inr i)

private theorem fiber_card_eq (q : σ → ℕ) [∀ α, NeZero (q α)] (x : Pl ⊕ h_pl_type) :
    Fintype.card (fiber_type_product_sum_tower_bounds e q x) =
      Sum.elim (fun π => ∏ i : Fin 2, q (index_pair_from_pi e π i)) (fun i => q (e (Sum.inr i))) x := by
  rcases x with π | i
  · show Fintype.card (Box fun i : Fin 2 => q (index_pair_from_pi e π i)) = _
    simp [Fintype.card_pi, ZMod.card]
  · show Fintype.card (ZMod (q (e (Sum.inr i)))) = _
    simp [ZMod.card]

theorem split_bijective [Fintype σ] [Fintype Pl] [Fintype h_pl_type] [DecidableEq (Pl ⊕ h_pl_type)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] : Function.Bijective (split e q) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨split_map_injective e q, ?_⟩
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [fiber_card_eq, ZMod.card]
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

theorem split_preserves_property [Fintype σ] [DecidableEq σ] [Fintype Pl] [Fintype h_pl_type] [DecidableEq (Pl ⊕ h_pl_type)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] {X : product_finite_type → Box q} (hX : uniform_random_variable X) : uniform_random_variable fun o => split e q (X o) :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hX (Equiv.ofBijective _ (split_bijective e q))

end cone_module_product_expansion

section binomial_reindexing_identity

variable {Pl h_pl_type σ : Type} (e : root_continuity_and_factorization Pl h_pl_type σ)

private theorem eq_of_mutual_distance {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {A B : w.A.M.F} (hA : inner_product_form A A = inner_product_form A B) (hB : inner_product_form B A = inner_product_form B B) :
    A = B := by
  have h1 : inner_product_form A B = inner_product_form B A := by unfold inner_product_form; rw [dist_comm]; ring
  have exp_cancel : inner_product_form A A = norm_from_origin A ^ 2 := by unfold inner_product_form; simp
  have h_lin_form_bound : inner_product_form B B = norm_from_origin B ^ 2 := by unfold inner_product_form; simp
  have hAB : inner_product_form A B = (norm_from_origin A ^ 2 + norm_from_origin B ^ 2 - dist A B ^ 2) / 2 := rfl
  have hd : dist A B ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd)

private theorem finsum_mem_cone {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {K : Set w.A.M.F} (hK : convex_hull_like_set K) {ι : Type} (s : Finset ι)
    (u : ι → w.A.M.F) (hu : ∀ i ∈ s, u i ∈ K) : span_of_finset_pairwise s u ∈ K := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List ι, (∀ i ∈ l, u i ∈ K) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact hK.zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact hK.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.mp hi)

private theorem mod_projection_compat {Q : σ → ℕ} (u : ℤ) (Y : Box Q) (π : Pl) (i : Fin 2) :
    (unit_empty_equiv_fin_two.rel_update u (fun i => Y (index_pair_from_pi e π i)) i : ZMod (Q (index_pair_from_pi e π i))) =
      e.rel_update u Y (index_pair_from_pi e π i) := by
  show unit_empty_equiv_fin_two.box_shift u (fun i => Y (index_pair_from_pi e π i)) i = e.box_shift u Y (e (Sum.inl (π, i)))
  unfold root_continuity_and_factorization.box_shift
  rw [e.symm_apply_apply]
  fin_cases i
  · rfl
  · rfl

private theorem inr_not_in_range (i : h_pl_type) : ¬ e.is_up (e (Sum.inr i)) := by
  rintro ⟨π, h⟩
  have := e.injective h
  simp at this

end binomial_reindexing_identity

section h_section_19


variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ h_pl_type)] (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]

def linear_combination_val_components (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ) : ∀ x, approximation_data_field_sieve_construction w (fiber_type_product_sum_tower_bounds e Q x)
  | Sum.inl π => lift_zmod_to_box unit_empty_equiv_fin_two (fun i => J (index_pair_from_pi e π i)) u
  | Sum.inr i => J (e (Sum.inr i))

theorem lift_y_compatible (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ) (X : product_finite_type → Box Q) (hX : uniform_random_variable X) :
    (lift_zmod_to_box e J u).Y X = (approximation_data_field_sieve_construction.iInf_mem_x (linear_combination_val_components e J u)).Y fun o => split e Q (X o) := by
  set S : product_finite_type → Box Q := fun o => e.rel_update u (X o) with h_s_def_2
  have hS : uniform_random_variable S := matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) X hX
  have hSc := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := fun α o => S o α)).mp hS
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => S o α with h_x_def
  have hN : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (fun o => S o α) (x α) := fun α =>
    ⟨zero_norm_implies_special_property ((J α).mean _ (hSc.1 α)), (J α).fix _ (hSc.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_normed_set_containing_family hSc.2 hN
  set g : Pl ⊕ h_pl_type → w.A.M.F :=
    Sum.elim (fun π => span_of_finset_pairwise Finset.univ fun i : Fin 2 => x (index_pair_from_pi e π i)) (fun i => x (e (Sum.inr i)))
    with g_def
  have hL : (lift_zmod_to_box e J u).Y X = span_of_finset_pairwise Finset.univ x := rfl
  have hR : (approximation_data_field_sieve_construction.iInf_mem_x (linear_combination_val_components e J u)).Y (fun o => split e Q (X o)) = span_of_finset_pairwise Finset.univ g := by
    show span_of_finset_pairwise _ _ = span_of_finset_pairwise _ _
    apply entropy_decomposition_determinant.probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions
    intro y _
    rcases y with π | i
    · show span_of_finset_pairwise Finset.univ (fun i : Fin 2 =>
          (J (index_pair_from_pi e π i)).Y fun o => unit_empty_equiv_fin_two.rel_update u (fun i => X o (index_pair_from_pi e π i)) i) = _
      apply entropy_decomposition_determinant.probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions
      intro i _
      show (J (index_pair_from_pi e π i)).Y _ = (J (index_pair_from_pi e π i)).Y _
      congr 1
      funext o
      exact mod_projection_compat e u (X o) π i
    · show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y _
      congr 1
      funext o
      exact (e.box_translation_fixes_unconstrained u (X o) _ (inr_not_in_range e i)).symm
  rw [hL, hR]
  have h_le_add : ∀ y, g y ∈ K := by
    intro y
    rcases y with π | i
    · exact finsum_mem_cone hK _ _ fun i _ => hxK _
    · exact hxK _
  have hAK : span_of_finset_pairwise Finset.univ x ∈ K := finsum_mem_cone hK _ _ fun i _ => hxK i
  have hBK : span_of_finset_pairwise Finset.univ g ∈ K := finsum_mem_cone hK _ _ fun y _ => h_le_add y
  have key : ∀ z ∈ K, inner_product_form z (span_of_finset_pairwise Finset.univ x) = inner_product_form z (span_of_finset_pairwise Finset.univ g) := by
    intro z hz
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.pairing_with_sum hK hz (fun i _ => hxK i),
      entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.pairing_with_sum hK hz (fun y _ => h_le_add y)]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    show _ = inner_product_form z (span_of_finset_pairwise Finset.univ fun i : Fin 2 => x (index_pair_from_pi e π i))
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.pairing_with_sum hK hz (fun i _ => hxK _)]
    rfl
  exact eq_of_mutual_distance (key _ hAK) (key _ hBK)

theorem lift_y_compatible_injective {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (X : product_finite_type → Box Q) (hX : uniform_random_variable X) :
    (matrix_word_data.to_multilinear_map hν pt t R fun v => lift_zmod_to_box e J (ν v)).Y X =
      (matrix_word_data.to_multilinear_map hν pt t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (linear_combination_val_components e J (ν v))).Y fun o => split e Q (X o) := by
  show matrix_word_data.scaled_equidistributed_point hν pt t R _ X = matrix_word_data.scaled_equidistributed_point hν pt t R _ _
  unfold matrix_word_data.scaled_equidistributed_point matrix_word_data.construct_approximating_family
  simp only [lift_y_compatible e J _ X hX]

theorem lift_bound_product_sum_tower_bounds {sc : sieve_parameter_context} {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ)
    (x : Pl ⊕ h_pl_type) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : 2 * ((t : ℝ) * sc.G + 2) ≤ R) :
    matrix_word_data.approximable_by_ball (linear_combination_val_components e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u x) (R / t) (2 * sc.e) := by
  have he : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  rcases x with π | i
  · have h := spectral_character_approximation.canonical_submodule_pair.box_packing_bound.box_packing_covering_bound (fun i : Fin 2 => J (index_pair_from_pi e π i))
      (unit_empty_equiv_fin_two.rel_update u) (unit_empty_equiv_fin_two.box_translation_preserves_uniform_fiber_cardinality u) ht (R := R) (by simpa using hR)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h
  · have hG : 0 ≤ (t : ℝ) * sc.G := mul_nonneg t.2 (by linarith [sc.sc_T_lower_bound, sc.t_upper_bound])
    let g : ZMod (Q (e (Sum.inr i))) → Box fun _ : Unit => Q (e (Sum.inr i)) := fun z _ => z
    have hg : uniform_fiber_cardinality g := matrix_word_data.equiv_is_valid (Equiv.funUnique Unit _).symm
    have h := spectral_character_approximation.canonical_submodule_pair.box_packing_bound.box_packing_covering_bound (fun _ : Unit => J (e (Sum.inr i))) g hg ht (R := R)
      (by simp; linarith)
    intro X hX
    obtain ⟨v, boolean_component_weight, hd⟩ := h X hX
    refine ⟨v, boolean_component_weight, ?_⟩
    have hY : (matrix_word_data.preimage_2 g hg (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit => (J (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
        (J (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y X := by
      show span_of_finset_pairwise Finset.univ _ = _
      rw [Finset.univ_unique, entropy_decomposition_determinant.probabilistic_independence_bounds.finprod_singleton]
    rw [hY] at hd
    show dist v ((J (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y X) ≤ 2 * sc.e
    simp at hd
    linarith

end h_section_19

end spectral_character_approximation.product_sum_tower_bounds
