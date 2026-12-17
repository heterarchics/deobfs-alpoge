module

public import Proofs.dense_orbit_bracket_invariance
public import Proofs.submodule_lattice_preserve
public import Proofs.finset_sum_cone_lemmas

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (smul_F_eq_F_move)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space

section Graph

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

def weighted_sup_norm_scaled_gamma_and_measure_construction {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  finite_strict_complete_distance.theta_log_map (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) ((y i).step (a i)))

theorem module_relation_factorization (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → weighted_sup_norm_scaled_gamma_and_measure_construction v (fun i => (z i).1) a = weighted_sup_norm_scaled_gamma_and_measure_construction v (fun i => (z i).2) a) :
    ∃ (M₀ : finite_strict_complete_distance.{0} K) (φ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
      (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M) (φ.app Unit S) = finite_strict_complete_distance.theta_log_map S)
      (hψ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (ψ.app Unit S) = finite_strict_complete_distance.theta_log_map S),
      ∀ z ∈ R, ∃ x, finite_strict_complete_distance.lift_filter_from_submodule φ hφ x = z.1 ∧ finite_strict_complete_distance.lift_filter_from_submodule ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let def_dense_subspace_set : Set (M.Sub Unit) := Set.range fun t : T => t.1.1.1.step t.1.2
  let φ := M.place_hom_to_valuation def_dense_subspace_set
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen def_dense_subspace_set).Sub ι), finite_strict_complete_distance.theta_log_map (φ.app ι A) = finite_strict_complete_distance.theta_log_map A :=
    fun _ _ => finite_strict_complete_distance.gen_nakayama_preserved M def_dense_subspace_set
  choose S hS using fun t : T => (finite_strict_complete_distance.range_char_membership M def_dense_subspace_set).2
    (finite_strict_complete_distance.implies_membership_matroid_filtration_valuation M def_dense_subspace_set (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen def_dense_subspace_set).Sub Unit := fun o => o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o => o.elim ⊤ fun t => t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen def_dense_subspace_set).compatible_subring_structure (Set.range U) ι = Set.univ := fun ι _ =>
    finite_strict_complete_distance.gen_generates_universe fun _ ⟨t, ht⟩ => ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o => o.elim (0, 0) fun t => t.1.1
  let level : Option T → ℝ := fun o => o.elim 0 fun t => t.1.2
  have h_lift_preserves_pair : ∀ o, pair o ∈ R := by rintro (_ | t); exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset] using φ.hom_map_top_hom_submodule_lattice_action_3, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  have h_deformation : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι K),
      finite_strict_complete_distance.theta_log_map (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) (U (a i))) =
        finite_strict_complete_distance.theta_log_map (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) (V (a i))) := by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) (U (a i))), finite_strict_complete_distance.app_preserves_supremum_matroid_filtration_valuation_3]
    simp only [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_smul_family, hU, hV]
    exact h t (fun i => pair (a i)) (fun i => level (a i)) fun i => h_lift_preserves_pair (a i)
  obtain ⟨ψ, h_extension_5, hψ⟩ := finite_strict_complete_distance.ultrapower_hom_exists (M.gen def_dense_subspace_set) N U V rfl rfl hgen h_deformation
  refine ⟨M.gen def_dense_subspace_set, φ, ψ, hφ Unit, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := finite_strict_complete_distance.surjectivity_from_range_condition φ (hφ Unit) (y := z.1) fun a => ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (congrArg (ψ.app Unit) (finite_strict_complete_distance.injective_from_compatible_nakayama φ (hφ Unit)
    ((congrArg (step_function_structure_entropy_decomposition_determinant.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (h_extension_5 (some ⟨(z, a), hz⟩)))⟩

end Graph

theorem graph_is_closed {p : ℕ} [Fact p.Prime] {M₀ M N : finite_strict_complete_distance.{0} (positive_valuation_set p)} (φ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
    (ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (hφ) (hψ) :
    closed_convex_cone_pair_with_fib (Set.range fun x => (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x, finite_strict_complete_distance.lift_filter_from_submodule ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ hφ) (finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (finite_strict_complete_distance.map_preserves_smul φ hφ c x) (finite_strict_complete_distance.map_preserves_smul ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨normed_smul_metric_space.box x y, Prod.ext (finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation φ hφ x y) (finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y => by
      rw [Prod.dist_eq, (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation φ hφ).dist_eq, (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v => if h : v ∈ nodes then x v h else 0
    refine ⟨fibonacci_map_zmod_p p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [fibonacci_map_zmod_p, fibonacci_map_zmod_p, ← commorphism_preserves_weighted_sum] <;>
      refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight <;>
      rw [Function.leftInverse_invFun (proportional_entries_from p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}

private theorem finsum_all_zero {J : Type} [DecidableEq J] (s : Finset J) {x : J → path_x pair_index_type_entropy_decomposition_determinant}
    (hx : ∀ i ∈ s, x i = path_x.integrable_zero_2) : path_x.height_sum_le_bounded_arithmetic_instances_3 s x = path_x.integrable_zero_2 := by
  induction s using Finset.induction_on with
  | empty => exact path_x.bind_empty_eq_zero x
  | insert j s hj ih => rw [path_x.bind_insert_eq_add, hx j (Finset.mem_insert_self j s),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi), path_x.add_zero_eq]

private theorem finsum_eq_list_foldr {J : Type} [DecidableEq J] (x : J → path_x pair_index_type_entropy_decomposition_determinant) (l : List J)
    (hl : l.Nodup) : path_x.height_sum_le_bounded_arithmetic_instances_3 l.toFinset x = l.foldr (fun j y => (x j).add y) path_x.integrable_zero_2 := by
  induction l with
  | nil => exact path_x.bind_empty_eq_zero x
  | cons j l ih => rw [List.toFinset_cons, path_x.bind_insert_eq_add, ih hl.of_cons, List.foldr_cons]

private theorem finsum_F_distributes_over_disjoint {J : Type} [DecidableEq J] (x : J → path_x pair_index_type_entropy_decomposition_determinant) (A : J → Finset pair_index_type_entropy_decomposition_determinant)
    (hx : ∀ j, (x j).is_valid_path (A j)) (hA : Pairwise fun i j => Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y => (x j).add y) path_x.integrable_zero_2) =
      (l.map fun j => W.F (x j)).foldr normed_smul_metric_space.box 0 := by
  induction l with
  | nil => exact W.B_F_zero_is_zero
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.1 hl).1
    have h_prod_bound : (l.foldr (fun j y => (x j).add y) path_x.integrable_zero_2).is_valid_path (l.toFinset.biUnion A) := by
      rw [← finsum_eq_list_foldr x l hl.of_cons]
      exact path_x.bind_support_subset _ x A (fun i _ => hx i) fun i _ k _ ne => hA ne
    have hdisj : Disjoint (A j) (l.toFinset.biUnion A) := Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi => hA fun e => hj (e ▸ List.mem_toFinset.1 hi)
    rw [List.foldr_cons, W.add _ _ _ _ (hx j) h_prod_bound hdisj, ih hl.of_cons, List.map_cons,
      List.foldr_cons]

theorem finsum_F_eq_sum_F {J : Type} (s : Finset J) (x : J → path_x pair_index_type_entropy_decomposition_determinant) (A : J → Finset pair_index_type_entropy_decomposition_determinant)
    (h : ∀ j, (x j).is_valid_path (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    W.F (path_x.height_sum_le_bounded_arithmetic_instances_3 s x) = span_of_finset_pairwise s fun j => W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [finsum_eq_list_foldr x _ s.nodup_toList, finsum_F_distributes_over_disjoint x A h hd _ s.nodup_toList]
  rfl

theorem finsum_single_element {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → path_x pair_index_type_entropy_decomposition_determinant}
    (h : ∀ i ≠ j, x i = path_x.integrable_zero_2) : path_x.height_sum_le_bounded_arithmetic_instances_3 Finset.univ x = x j := by
  rw [← Finset.insert_erase (Finset.mem_univ j), path_x.bind_insert_eq_add,
    finsum_all_zero _ fun i hi => h i (Finset.ne_of_mem_erase hi), path_x.add_zero_eq]

theorem pow_update_F_formula {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) (j : Fin m) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .integrable_zero_2) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • span_of_finset_pairwise Finset.univ fun k => c.g j k • W.F x := by
  have house_pow_le_pow_house : c.pow (Function.update (fun _ => path_x.integrable_zero_2) j x) =
      (path_x.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun k => x.move (c.g j k).1).scaling (1 / √(c.q j : ℝ)) := by
    rw [decomposition_data_entropy_decomposition_determinant.pow, path_x.list_ofFn_bind_eq_finset_bind, finsum_single_element j fun i hi => ?_]
    · rw [Function.update_self, path_x.list_ofFn_bind_eq_finset_bind]
    · rw [Function.update_of_ne hi, path_x.list_ofFn_bind_eq_finset_bind]
      simp only [path_x.move_zero_fixed]
      rw [finsum_all_zero _ fun _ _ => rfl, path_x.scale_zero_fixed
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have sigma_moves_point : ∀ k, (x.move (c.g j k).1).is_valid_path (c.I' j k) := fun k =>
    hx.move (c.sieve_swap_invariance j k) (c.h_move_eq j k)
  have hd : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.places_coprime (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [house_pow_le_pow_house, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, path_x.bind_support_subset _ _ _ (fun k _ => sigma_moves_point k) fun k _ k' _ ne => hd ne⟩,
    finsum_F_eq_sum_F _ _ (c.I' j) sigma_moves_point hd]
  congr 2
  funext k
  exact (smul_F_eq_F_move (c.g j k) ⟨_, hx⟩).symm

private noncomputable def config_from_pairwise_disjoint {σ : Type} [Fintype σ] {I : σ → Finset pair_index_type_entropy_decomposition_determinant}
    (hI : Pairwise fun α β => Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → equiv_relabeling_as_monodromy_matrix}
    {I' : ∀ α, Fin (q α) → Finset pair_index_type_entropy_decomposition_determinant}
    (hg : ∀ α k, (submodule_family_from_aux (I α)).move (g α k).1 = submodule_family_from_aux (I' α k) ∧
      (identity_lift_in_equivalence_class (I α)).move (g α k).1 = identity_lift_in_equivalence_class (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    decomposition_data_entropy_decomposition_determinant (Fintype.card σ) where
  I j := I ((Fintype.equivFin σ).symm j)
  disjoint_spans_preserved j j' ne := hI ((Fintype.equivFin σ).symm.injective.ne ne)
  q j := q ((Fintype.equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  sieve_swap_invariance j k := (hg _ k).1
  h_move_eq j k := (hg _ k).2
  places_coprime := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e => ne ?_
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := (Fintype.equivFin σ).symm.injective e₁
    rw [eq_of_heq e₂]

theorem pairwise_disjoint_move_equality {σ : Type} [Fintype σ] {I : σ → Finset pair_index_type_entropy_decomposition_determinant}
    (disjoint_spans_preserved : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → equiv_relabeling_as_monodromy_matrix} {I' : ∀ α, Fin (q α) → Finset pair_index_type_entropy_decomposition_determinant}
    (sieve_swap_invariance : ∀ α k, (submodule_family_from_aux (I α)).move (g α k).1 = submodule_family_from_aux (I' α k) ∧
      (identity_lift_in_equivalence_class (I α)).move (g α k).1 = identity_lift_in_equivalence_class (I' α k))
    (places_coprime : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, path_x.is_valid_path x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • span_of_finset_pairwise Finset.univ fun k => g α k • W.F x)) :
    weighted_sup_norm_scaled_gamma_and_measure_construction v (fun i => (z i).1) a = weighted_sup_norm_scaled_gamma_and_measure_construction v (fun i => (z i).2) a := by
  classical
  set c := config_from_pairwise_disjoint disjoint_spans_preserved pos sieve_swap_invariance places_coprime
  have h_valid_paths : ∀ i, ∃ x : Fin (Fintype.card σ) → path_x pair_index_type_entropy_decomposition_determinant, (∀ j, (x j).is_valid_path (c.I j)) ∧
      z i = (W.F (path_x.list_sum_admissible_path_inner_product (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with house_zero_eq_zero_house_function_and_theta_polynomials | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ => path_x.integrable_zero_2, fun _ => path_x.monotone_on_empty, ?_⟩
      rw [house_zero_eq_zero_house_function_and_theta_polynomials, c.pow_zero_is_zero.1, c.pow_zero_is_zero.2, W.B_F_zero_is_zero]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨Function.update (fun _ => path_x.integrable_zero_2) j x, fun j' => ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, path_x.monotone_on_empty]
        exact hx
      · rw [hzi, path_x.list_ofFn_bind_eq_finset_bind, finsum_single_element j fun i hi => Function.update_of_ne hi _ _,
          Function.update_self, pow_update_F_formula c j hx]
        rfl
  choose x hx hzx using h_valid_paths
  simp only [hzx]
  exact (W.power c v x a hx).symm

end Power

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
