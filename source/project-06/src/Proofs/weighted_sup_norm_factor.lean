module

public import Proofs.dense_data_automorphic
public import Proofs.lattice_valuation_preservation
public import Proofs.finsum_cone_properties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
open normed_smul_metric_space

section Graph
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}
def weighted_sup_norm_scaled_gamma_and_measure_construction {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  finite_strict_complete_distance.log_cubed_bound (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun r => v r i) ((y i).step (a i)))

theorem factorization_through_common_module (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      weighted_sup_norm_scaled_gamma_and_measure_construction v (fun i => (z i).1) a = weighted_sup_norm_scaled_gamma_and_measure_construction v (fun i => (z i).2) a) :
    ∃ (M₀ : finite_strict_complete_distance.{0} K) (φ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
      (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M) (φ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S)
      (hψ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (ψ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S),
      ∀ z ∈ R, ∃ x, finite_strict_complete_distance.cone_maps_to_cone φ hφ x = z.1 ∧ finite_strict_complete_distance.cone_maps_to_cone ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.place_hom_to_valuation 𝒰).app Unit) := fun j =>
    (M.mem_range_iff_mem 𝒰).2 (M.implies_mem 𝒰 (.gen ⟨j, rfl⟩))
  have inj := finite_strict_complete_distance.app_injective_matroid_filtration_valuation (ι := Unit) _ (M.compatible_with_gen 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, h_extension, hψ⟩ := finite_strict_complete_distance.ultraproduct_hom_extension (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le le_rfl))) (step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le le_rfl)
    (fun ι _ => finite_strict_complete_distance.gen_is_univ (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.compatible_with_gen 𝒰, finite_strict_complete_distance.app_preserves_supremum_matroid_filtration_valuation_2]
      simp only [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_commutes_with_smul_span, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.place_hom_to_valuation 𝒰, ψ, M.compatible_with_gen 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := finite_strict_complete_distance.surjective_functor_on_range _ (M.compatible_with_gen 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [finite_strict_complete_distance.isometry_step_commutes, this]
  exact h_extension (some (⟨z, hz⟩, a))
end Graph

theorem graph_of_action_is_subgroup {p : ℕ} [Fact p.Prime] {M₀ M N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (φ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2)
    (ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (hφ) (hψ) : product_cone_class (Set.range fun x => (finite_strict_complete_distance.cone_maps_to_cone φ hφ x, finite_strict_complete_distance.cone_maps_to_cone ψ hψ x)) where
  zero := ⟨0, Prod.ext (isometry_maps_zero_to_zero_matroid_filtration_valuation φ hφ) (isometry_maps_zero_to_zero_matroid_filtration_valuation ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (isometry_preserves_smul_matroid_filtration_valuation φ hφ c x) (isometry_preserves_smul_matroid_filtration_valuation ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (isometry_preserves_addition_matroid_filtration_valuation φ hφ x y) (isometry_preserves_addition_matroid_filtration_valuation ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (linear_map_is_isometry φ hφ).dist_eq, (linear_map_is_isometry ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (onepoint_embedding_zmodp_to_k p), Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) v ∈ C := fun v boolean_component_weight => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
      rwa [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective]
    refine ⟨map_fiber_function p C x s, Prod.ext ?_ ?_⟩
    · exact (agg_commutes_with_hom p _ _ _ φ hφ).symm.trans (congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => congrArg Prod.fst (hx _ (node v boolean_component_weight)))
    · exact (agg_commutes_with_hom p _ _ _ ψ hψ).symm.trans (congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => congrArg Prod.snd (hx _ (node v boolean_component_weight)))

section Power
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem finset_sum_of_disjoint_supports {J : Type} (s : Finset J) (x : J → path_x pair_index_type_entropy_decomposition_determinant) (A : J → Finset pair_index_type_entropy_decomposition_determinant) (h : ∀ j, (x j).is_valid_path (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (path_x.eval_finset_sum_valuation_height_bounds_5 s x) = box_finset_sum s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (path_x.eval_finset_sum_valuation_height_bounds_5 l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, path_x.sup_inf_empty_eq_zero, W.B_F_zero]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, path_x.sup_inf_insert_eq_add, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (path_x.sup_inf_support_union _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, box_finset_sum] using list _ s.nodup_toList

theorem sum_singleton_support {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → path_x pair_index_type_entropy_decomposition_determinant}
    (h : ∀ i ≠ j, x i = path_x.zero_2) : path_x.eval_finset_sum_valuation_height_bounds_5 Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → path_x.eval_finset_sum_valuation_height_bounds_5 s x = path_x.zero_2 := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact path_x.sup_inf_empty_eq_zero x
    | insert i s _ ih =>
      rw [path_x.sup_inf_insert_eq_add, ih fun h' => hs (Finset.mem_insert_of_mem h'), path_x.add_zero_right]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), path_x.sup_inf_insert_eq_add, zero _ (Finset.notMem_erase _ _), path_x.add_zero_right]

theorem pow_update_F_eq_smul_sum {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) (j : Fin m) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .zero_2) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • box_finset_sum Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).is_valid_path (c.I' j k) := fun k => hx.move (c.sieve_swap_invariance j k) (c.h_move_eq j k)
  have disjoint_spans_preserved : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.places_coprime (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [decomposition_data_entropy_decomposition_determinant.pow, path_x.list_sum_eq_finset_sum_admissible_path_inner_product, sum_singleton_support j fun i hi => ?_, Function.update_self, path_x.list_sum_eq_finset_sum_admissible_path_inner_product, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, path_x.sup_inf_support_union _ _ _ (fun k _ => on k) fun _ _ _ _ ne => disjoint_spans_preserved ne⟩,
    finset_sum_of_disjoint_supports _ _ _ on disjoint_spans_preserved]
  · exact congrArg _ (finsum_congr_probabilistic_independence_bounds fun k _ => (group_action_commutes_with_F _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, path_x.move_zero_eq_zero]
    rw [path_x.list_sum_eq_finset_sum_admissible_path_inner_product, sum_singleton_support ⟨0, c.pos i⟩ fun _ _ => rfl, path_x.scale_zero_is_zero (pos i)]

theorem pairwise_disjoint_z_equality {σ : Type} [Fintype σ] {I : σ → Finset pair_index_type_entropy_decomposition_determinant} (disjoint_spans_preserved : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → equiv_relabeling_as_monodromy_matrix} {I' : ∀ α, Fin (q α) → Finset pair_index_type_entropy_decomposition_determinant}
    (sieve_swap_invariance : ∀ α k, (submodule_family_from_aux (I α)).move (g α k).1 = submodule_family_from_aux (I' α k) ∧ (sqrt_2 (I α)).move (g α k).1 = sqrt_2 (I' α k))
    (places_coprime : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, path_x.is_valid_path x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • box_finset_sum Finset.univ fun k => g α k • W.F x)) :
    weighted_sup_norm_scaled_gamma_and_measure_construction v (fun i => (z i).1) a = weighted_sup_norm_scaled_gamma_and_measure_construction v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : decomposition_data_entropy_decomposition_determinant (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => disjoint_spans_preserved (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (sieve_swap_invariance _ k).1, fun j k => (sieve_swap_invariance _ k).2,
    fun _ _ ne => places_coprime (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have ring_component_def : ∀ i, ∃ x : Fin (Fintype.card σ) → path_x pair_index_type_entropy_decomposition_determinant, (∀ j, (x j).is_valid_path (c.I j)) ∧
      (z i).1 = W.F (path_x.list_sum_admissible_path_inner_product (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .zero_2, fun _ => path_x.is_mono, by rw [c.constant_map_is_identity.2, W.B_F_zero], by rw [c.constant_map_is_identity.1, W.B_F_zero]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .zero_2) j x, fun j' => ?_, ?_, (pow_update_F_eq_smul_sum c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact path_x.is_mono
    · rw [path_x.list_sum_eq_finset_sum_admissible_path_inner_product, sum_singleton_support j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using ring_component_def
  simp only [weighted_sup_norm_scaled_gamma_and_measure_construction, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
