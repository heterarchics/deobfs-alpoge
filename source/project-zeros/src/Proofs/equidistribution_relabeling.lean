module

public import Proofs.probabilistic_independence_bounds_5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step
open normed_smul_metric_space

variable {Γ Δ : Type}

theorem equimeasurable_implies_relabeling [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' :=
  conj' h.1 h'.1 fun c => by rw [h.2, h'.2]

theorem equimeasurable_with_independence_relabeling [Fintype Γ] {E E' : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : uniform_random_variable E) (h' : uniform_random_variable E')
    (i : Indep E Z) (i' : Indep E' Z) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' ∧ loc_action g Z = Z :=
  independent_family_measure.conj_pair_local (i.1.shifted_pair i.2.1) (i'.1.shifted_pair i'.2.1) fun c => by
    simp only [Prod.ext_iff]; rw [i.2.2, i'.2.2, h.2, h'.2]

theorem rename_invariant_implies_equal {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Γ} {E : product_finite_type → Δ} (h : measurable_wrt E Z) (hg : loc_action g Z = Z) :
    loc_action g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem depends_on_projection (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  independent_family_measure.depends_on_projection I

theorem exists_independent_complement (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (E : product_finite_type → Γ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧ uniform_random_variable E ∧ DependsOn E (J : Set pair_index_type_entropy_decomposition_determinant) :=
  let ⟨E, J, hd, hE, left_kernel_of_one_minus_eps⟩ := exists_power_r_divisors Γ I
  ⟨E, J, hd, hE, independent_family_measure.is_implies_depends_on_independent_family_measure_3 left_kernel_of_one_minus_eps⟩

theorem exists_shifted_independent [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (hi : Indep E Z) :
    ∃ (joint_eigenvector : ℕ → product_finite_type → Γ) (g : ℕ → equiv_relabeling_as_monodromy_matrix), joint_eigenvector 0 = E ∧ independent_shift_structure Z joint_eigenvector g := by
  obtain ⟨A, hA⟩ := hi.2.1
  obtain ⟨B, hB⟩ := hi.1
  have : Nonempty Γ := ⟨E (Classical.arbitrary _)⟩
  choose F J hd hF left_kernel_of_one_minus_eps using exists_independent_complement Γ
  let U : ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun n => Nat.rec (A ∪ B) (fun _ S => S ∪ J S) n
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  let joint_eigenvector : ℕ → product_finite_type → Γ := fun i => Nat.casesOn i E fun k => F (U k)
  have hu : ∀ i, uniform_random_variable (joint_eigenvector i) := fun i => by cases i; exacts [hE, hF _]
  have ind : ∀ i, Indep (joint_eigenvector i) (shifted_pair Z fun ω (l : Fin i) => joint_eigenvector l ω) := fun i => by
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

private theorem add_group_shift_preserves_property [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] {E : product_finite_type → Γ} {X : product_finite_type → Δ}
    (f : Δ → Γ) (h : uniform_random_variable (shifted_pair E X)) : uniform_random_variable fun ω => E ω + f (X ω) :=
  independent_family_measure.indep_fst (E' := X) (independent_family_measure.indep_equiv_map h
    { toFun := fun p => (p.1 + f p.2, p.2), invFun := fun p => (p.1 - f p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp })

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem equiv_dist_bound_under_addition {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : product_finite_type → Γ}
    (h : uniform_random_variable (shifted_pair E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : approx_pair_shift_probabilistic_independence_bounds_2 δ x y := by
  intro F F' hF
  obtain ⟨g, e1, e2⟩ := independent_family_measure.conj_pair_local h.1 hF.1 fun c => by rw [h.2, hF.2]
  have e_image_finset : loc_action g (fun ω => E ω + E' ω) = fun ω => F ω + F' ω := by rw [← e1, ← e2]; rfl
  rw [← e_image_finset, ← e1, ← e2, ← hx g (fun ω => E ω + E' ω) (add_group_shift_preserves_property id h),
    ← hx g _ (independent_family_measure.indep_fst h), ← hy g _ (independent_family_measure.pair_independent_snd h), ← smul_add_distributive,
    ← smul_add_distributive, _root_.dist_smul]
  exact hd

theorem transfer_distance_bound_to_new_variable [Fintype Δ] {x : (product_finite_type → Γ) → W.M.F} {y : (product_finite_type → Δ) → W.M.F} (hx : Eqv x)
    (hy : Eqv y) {f : Δ → Γ} {E : product_finite_type → Γ} {X : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : product_finite_type → Δ)
    (hX' : uniform_random_variable X') : approx_shift_invariance δ x X' f (y X') := by
  intro F hF hi
  have hp : uniform_random_variable (shifted_pair F X') := ⟨hF.1.shifted_pair hi.2.1, fun c => by
    simp only [Prod.ext_iff]
    rw [hi.2.2, hF.2, hX'.2, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]⟩
  obtain ⟨g, e1, e2⟩ := independent_family_measure.conj_pair_local h.1 hp.1 fun c => by rw [h.2, hp.2]
  have e_image_finset : loc_action g (fun ω => E ω + f (X ω)) = fun ω => F ω + f (X' ω) := by rw [← e1, ← e2]; rfl
  rw [← e_image_finset, ← e1, ← e2, ← hx g _ (add_group_shift_preserves_property f h), ← hx g _ (independent_family_measure.indep_fst h),
    ← hy g _ (independent_family_measure.pair_independent_snd h), ← smul_add_distributive, ← smul_add_distributive, _root_.dist_smul]
  exact hd

theorem permutation_distance_nonincrease {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Δ} (h : measurable_wrt Z (loc_action g Z)) (h' : measurable_wrt (loc_action g Z) Z)
    (v : W.M.F) : dist (g • preserves_truncation Z v) (preserves_truncation Z v) ≤ dist (g • v) v := by
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, barycenter_eq_of_equivalent h' h]
  simpa [preserves_truncation] using (katet_metric_space.proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2)).dist_le_mul (g • v) v

theorem holds_for_shifted (Z : product_finite_type → Δ) (v : W.M.F) : stabilizer_of_coloring Z (preserves_truncation Z v) :=
  katet_metric_space.proj_mem ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) v

theorem fixed_point_implies_projection_identity {Z : product_finite_type → Δ} {v : W.M.F} (h : stabilizer_of_coloring Z v) : preserves_truncation Z v = v :=
  katet_metric_space.proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) h

theorem indep_add_mem {Z : product_finite_type → Δ} {x y : W.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_add_distributive, hx g hg, hy g hg]

theorem scalar_mul_preserves_vanishing {Z : product_finite_type → Δ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step
