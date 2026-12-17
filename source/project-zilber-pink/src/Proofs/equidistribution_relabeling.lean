module

public import Proofs.probabilistic_independence_bounds_6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

variable {Γ Δ : Type}

theorem equimeasurable_implies_relabeling [Fintype Γ] {E E' : saturation_set → Γ} (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' :=
  conj' h.1 h'.1 fun c => by rw [h.2, h'.2]

theorem equimeasurable_with_independence_relabeling [Fintype Γ] {E E' : saturation_set → Γ} {Z : saturation_set → Δ} (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E')
    (i : Indep E Z) (i' : Indep E' Z) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' ∧ loc_action g Z = Z :=
  independent_family_measure.exists_equiv_pair (i.1.pair_height_add i.2.1) (i'.1.pair_height_add i'.2.1) fun c => by
    simp only [Prod.ext_iff]; rw [i.2.2, i'.2.2, h.2, h'.2]

theorem rename_invariant_implies_equal {g : equiv_relabeling_as_monodromy_matrix} {Z : saturation_set → Γ} {E : saturation_set → Δ} (h : measurable_wrt E Z) (hg : loc_action g Z = Z) :
    loc_action g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem depends_on_projection (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  independent_family_measure.depends_on_projection I

theorem exists_independent_complement (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (E : saturation_set → Γ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧ proper_analytic_action_data E ∧ DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant) :=
  let ⟨E, J, hd, hE, left_kernel_of_one_minus_eps⟩ := setup_instance_with_nezero_nat Γ I
  ⟨E, J, hd, hE, independent_family_measure.is_implies_depends_on_independent_family_measure_3 left_kernel_of_one_minus_eps⟩

theorem exists_shifted_independent [Fintype Γ] {E : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E) (hi : Indep E Z) :
    ∃ (joint_eigenvector : ℕ → saturation_set → Γ) (g : ℕ → equiv_relabeling_as_monodromy_matrix), joint_eigenvector 0 = E ∧ independent_shift_structure Z joint_eigenvector g := by
  obtain ⟨A, hA⟩ := hi.2.1
  obtain ⟨B, hB⟩ := hi.1
  have : Nonempty Γ := ⟨E (Classical.arbitrary _)⟩
  choose F J hd hF left_kernel_of_one_minus_eps using exists_independent_complement Γ
  let U : ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun n => Nat.rec (A ∪ B) (fun _ S => S ∪ J S) n
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let joint_eigenvector : ℕ → saturation_set → Γ := fun i => Nat.casesOn i E fun k => F (U k)
  have hu : ∀ i, proper_analytic_action_data (joint_eigenvector i) := fun i => by cases i; exacts [hE, hF _]
  have ind : ∀ i, Indep (joint_eigenvector i) (pair_height_add Z fun ω (l : Fin i) => joint_eigenvector l ω) := fun i => by
    cases i with
    | zero => exact hi.mono (fun _ _ e => e) fun _ _ e => Prod.ext e (funext fun l => l.elim0)
    | succ k =>
      have hU : A ∪ B ⊆ U k := mono (Nat.zero_le k)
      refine indep_of_disjoint_index_sets (left_kernel_of_one_minus_eps (U k)) (fun x y hxy => Prod.ext ?_ (funext fun l => ?_))
        (hd _).symm
      · exact hA fun n hn => hxy n (hU (Finset.mem_union_left _ hn))
      · obtain ⟨_ | m, hm⟩ := l
        · exact hB fun n hn => hxy n (hU (Finset.mem_union_right _ hn))
        · exact left_kernel_of_one_minus_eps (U m) fun n hn =>
            hxy n (mono (show m + 1 ≤ k by omega) (Finset.mem_union_right _ hn))
  choose g hg using fun i =>
    equimeasurable_with_independence_relabeling hE (hu i) hi ((ind i).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e)
  exact ⟨joint_eigenvector, g, rfl, fun i => (hg i).2, fun i => (hg i).1, ind⟩

private theorem add_group_shift_preserves_property [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] {E : saturation_set → Γ} {X : saturation_set → Δ}
    (f : Δ → Γ) (h : proper_analytic_action_data (pair_height_add E X)) : proper_analytic_action_data fun ω => E ω + f (X ω) :=
  independent_family_measure.joint_valid_implies_component_valid (E' := X) (independent_family_measure.equiv_preserves_valid_config h
    { toFun := fun p => (p.1 + f p.2, p.2), invFun := fun p => (p.1 - f p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp })

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem equiv_dist_bound_under_addition {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : saturation_set → Γ}
    (h : proper_analytic_action_data (pair_height_add E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : approx_pair_shift_probabilistic_independence_bounds_2 δ x y := by
  intro F F' hF
  obtain ⟨g, e1, e2⟩ := independent_family_measure.exists_equiv_pair h.1 hF.1 fun c => by rw [h.2, hF.2]
  have twisted_eval_hom : loc_action g (fun ω => E ω + E' ω) = fun ω => F ω + F' ω := by rw [← e1, ← e2]; rfl
  rw [← twisted_eval_hom, ← e1, ← e2, ← hx g (fun ω => E ω + E' ω) (add_group_shift_preserves_property id h),
    ← hx g _ (independent_family_measure.joint_valid_implies_component_valid h), ← hy g _ (independent_family_measure.pairwise_indep_proj_right h), ← smul_add_distributive,
    ← smul_add_distributive, _root_.dist_smul]
  exact hd

theorem transfer_distance_bound_to_new_variable [Fintype Δ] {x : (saturation_set → Γ) → W.M.F} {y : (saturation_set → Δ) → W.M.F} (hx : Eqv x)
    (hy : Eqv y) {f : Δ → Γ} {E : saturation_set → Γ} {X : saturation_set → Δ} (h : proper_analytic_action_data (pair_height_add E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : saturation_set → Δ)
    (hX' : proper_analytic_action_data X') : approx_shift_invariance δ x X' f (y X') := by
  intro F hF hi
  have hp : proper_analytic_action_data (pair_height_add F X') := ⟨hF.1.pair_height_add hi.2.1, fun c => by
    simp only [Prod.ext_iff]
    rw [hi.2.2, hF.2, hX'.2, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]⟩
  obtain ⟨g, e1, e2⟩ := independent_family_measure.exists_equiv_pair h.1 hp.1 fun c => by rw [h.2, hp.2]
  have twisted_eval_hom : loc_action g (fun ω => E ω + f (X ω)) = fun ω => F ω + f (X' ω) := by rw [← e1, ← e2]; rfl
  rw [← twisted_eval_hom, ← e1, ← e2, ← hx g _ (add_group_shift_preserves_property f h), ← hx g _ (independent_family_measure.joint_valid_implies_component_valid h),
    ← hy g _ (independent_family_measure.pairwise_indep_proj_right h), ← smul_add_distributive, ← smul_add_distributive, _root_.dist_smul]
  exact hd

theorem permutation_distance_nonincrease {g : equiv_relabeling_as_monodromy_matrix} {Z : saturation_set → Δ} (h : measurable_wrt Z (loc_action g Z)) (h' : measurable_wrt (loc_action g Z) Z)
    (v : W.M.F) : dist (g • preserves_truncation Z v) (preserves_truncation Z v) ≤ dist (g • v) v := by
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, barycenter_eq_of_equivalent h' h]
  simpa [preserves_truncation] using (katet_metric_space.proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2)).dist_le_mul (g • v) v

theorem holds_for_shifted (Z : saturation_set → Δ) (v : W.M.F) : stabilizer_of_coloring Z (preserves_truncation Z v) :=
  katet_metric_space.proj_mem ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) v

theorem fixed_point_implies_projection_identity {Z : saturation_set → Δ} {v : W.M.F} (h : stabilizer_of_coloring Z v) : preserves_truncation Z v = v :=
  katet_metric_space.proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) h

theorem predicate_closed_under_addition_sieve_projection_bounds {Z : saturation_set → Δ} {x y : W.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_add_distributive, hx g hg, hy g hg]

theorem measurable_smul_closed {Z : saturation_set → Δ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
