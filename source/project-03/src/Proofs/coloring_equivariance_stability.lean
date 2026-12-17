module

public import Proofs.approximate_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
open normed_smul_metric_space

variable {Γ Δ : Type}

theorem equiv_map_transitivity [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem equiv_map_preserving_independence [Fintype Γ] {E E' : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : uniform_random_variable E) (h' : uniform_random_variable E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = E' ∧ loc_rename g Z = Z := by
  have law : vector_disagreement_negligible (computable_pair_computable_function_closure_5_2 E Z) (computable_pair_computable_function_closure_5_2 E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.computable_pair_computable_function_closure_5_2 i.2.1) (h'.1.computable_pair_computable_function_closure_5_2 i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem fixing_Z_implies_fixing_E {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Γ} {E : product_finite_type → Δ} (h : measurable_wrt E Z) (hg : loc_rename g Z = Z) : loc_rename g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem reindex_depends_on (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => funext fun n => h n n.2

theorem disjoint_complement_coloring (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (E : product_finite_type → Γ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧ uniform_random_variable E ∧ DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨E, J, hd, hE, hB⟩ := exists_disjoint_surjective_is Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (coordinate_projection_probabilistic_independence_bounds J) := hB.trans (rename_ker_eq_move 1 (coordinate_projection_probabilistic_independence_bounds J)).symm
  have : Setoid.ker E ω ω' := ker ▸ reindex_depends_on J h
  exact this

theorem shift_equivalence_existence [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (hi : Indep E Z) :
    ∃ (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : ℕ → product_finite_type → Γ) (g : ℕ → equiv_relabeling_as_monodromy_matrix), artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation 0 = E ∧ moving_independent_sequence Z artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.computable_pair_computable_function_closure_5_2 hi.2.1
  obtain ⟨f, hf, disjoint_spans_preserved⟩ := exists_seq_of_forall_finset_exists
    (fun x : (product_finite_type → Γ) × Finset pair_index_type_entropy_decomposition_determinant => uniform_random_variable x.1 ∧ DependsOn x.1 (x.2 : Set pair_index_type_entropy_decomposition_determinant) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, h_k_exists_2, dep⟩ := disjoint_complement_coloring Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨h_k_exists_2, dep, hd.1⟩, hd.2⟩
  let artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : ℕ → product_finite_type → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have pair_AD_satisfies : ∀ l, uniform_random_variable (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation i) (computable_pair_computable_function_closure_5_2 Z fun ω (l : Fin i) => artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine indep_of_disjoint_supports_probabilistic_independence_bounds (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (disjoint_spans_preserved l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => equiv_map_preserving_independence hE (pair_AD_satisfies l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem approx_dist_criterion {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : product_finite_type → Γ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : pairwise_approximate_independence δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := equiv_map_transitivity h hF
  obtain rfl : loc_rename g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : loc_rename g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, h_k_exists_2, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  have sum : uniform_random_variable fun ω => E ω + E' ω := (hi.eval_succ_poly hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, smul_add_2, smul_add_2, hx g _ sum, hx g _ hE, hy g _ h_k_exists_2] at hd
  exact hd

theorem equivariance_perturbation_bound [Fintype Δ] {x : (product_finite_type → Γ) → W.M.F} {y : (product_finite_type → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : product_finite_type → Γ} {X : product_finite_type → Δ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : product_finite_type → Δ) (hX' : uniform_random_variable X') :
    approximate_independence_bound δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := equiv_map_transitivity h (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hF, hX', hi'⟩)
  obtain rfl : loc_rename g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : loc_rename g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  have sum : uniform_random_variable fun ω => E ω + f (X ω) := (hi.eval_succ_poly hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, smul_add_2, smul_add_2, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem group_action_distance_inequality {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Δ} (h : measurable_wrt Z (loc_rename g Z)) (h' : measurable_wrt (loc_rename g Z) Z) (v : W.M.F) :
    dist (g • proj_onto_config_range Z v) (proj_onto_config_range Z v) ≤ dist (g • v) v := by
  rw [barycenter_equivariance_probabilistic_independence_bounds_2, ← barycenter_well_defined h h']
  simpa [proj_onto_config_range] using (katet_metric_space.proj_lipschitz_one_convex_geometry_busemann ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2)).dist_le_mul (g • v) v

theorem projection_is_fixed_point (Z : product_finite_type → Δ) (v : W.M.F) : stabilizer_of_fixed_point Z (proj_onto_config_range Z v) := (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed Z).1 (config_range_nonempty_closed Z).2 v).1

theorem fixed_point_implies_projection_identity {Z : product_finite_type → Δ} {v : W.M.F} (h : stabilizer_of_fixed_point Z v) : proj_onto_config_range Z v = v :=
  katet_metric_space.proj_of_mem_eq_self ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2) h

theorem cond_set_closed_add {Z : product_finite_type → Δ} {x y : W.M.F} (hx : stabilizer_of_fixed_point Z x) (hy : stabilizer_of_fixed_point Z y) : stabilizer_of_fixed_point Z (x ⊞₂ y) :=
  (config_range_nonempty_closed Z).1.box x hx y hy

theorem cond_set_closed_smul {Z : product_finite_type → Δ} {x : W.M.F} (hx : stabilizer_of_fixed_point Z x) (c : ℝ≥0) : stabilizer_of_fixed_point Z (c • x) := (config_range_nonempty_closed Z).1.smul c x hx

end entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
