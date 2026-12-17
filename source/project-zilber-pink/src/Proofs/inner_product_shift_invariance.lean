module

public import Proofs.truncation_kernel_membership

public import Proofs.asymptotic_relation_properties

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (probability_of_true_event)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (field_ext_property_implies)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set (inner_normed_atom_zero)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc (iInf_mem_x)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data (dep_surjective_index)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (dist_weighted_avg_le_sum_dist shifted_distance_infimum busemann_nonneg digit_sum_cocycle convex_hull_of_two_points norm_add_nonneg_smul)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (le_implies_shift_invariance scalar_mul_diameter busemann_as_limit_of_shifted_dist)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

section Products

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {σ : Type} [Fintype σ]
  {Γ : σ → Type} {Z : ∀ α, saturation_set → Γ α} {x y V : σ → W.M.F}

theorem sum_smul_distrib (h : mutually_independent Z) (hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (Z α) (x α))
    (hV : ∀ α, is_nonpositive_on_special_set (V α) ∧ stabilizer_of_coloring (Z α) (V α)) (hs : ∀ α, is_nonpositive_on_special_set (x α ⊞₂ V α)) (t : ℝ≥0) :
    span_of_finset_pairwise Finset.univ x ⊞₂ t • span_of_finset_pairwise Finset.univ V = span_of_finset_pairwise Finset.univ fun α => x α ⊞₂ t • V α := by
  have hinv : ∀ α (q : W.M.F), global_stabilizer q → fin_sum_inclusion (x α) q = 0 ∧ fin_sum_inclusion (V α) q = 0 := fun α q hq =>
    ⟨is_nonpositive_on_special_set.inner_normed_atom_zero (hx α).1 (stabilizer_of_coloring.field_ext_property_implies (hx α).2 (h.1 α)) hq,
      is_nonpositive_on_special_set.inner_normed_atom_zero (hV α).1 (stabilizer_of_coloring.field_ext_property_implies (hV α).2 (h.1 α)) hq⟩
  have hind : Indep (fun ω α => Z α ω) (fun _ : saturation_set => ()) := by
    refine ⟨Loc.iInf_mem_x h.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    simp [independent_family_measure.probability_of_true_event (fun _ => trivial : ∀ _ : saturation_set, True)]
  let C : σ → Set W.M.F := fun α => {y | ∃ a b : NNReal, y = a • x α ⊞₂ b • V α}
  have hC : ∀ α, ∀ y ∈ C α, is_nonpositive_on_special_set y ∧ stabilizer_of_coloring (Z α) y := by
    rintro α y ⟨a, b, rfl⟩
    exact ⟨norm_add_nonneg_smul (hx α).1 (hV α).1 (hs α) (hinv α) a b,
      (fixed_set_of_cocycle_nonempty_closed _).1.box _ ((fixed_set_of_cocycle_nonempty_closed _).1.smul a _ (hx α).2) _ ((fixed_set_of_cocycle_nonempty_closed _).1.smul b _ (hV α).2)⟩
  rw [scalar_mul_diameter]
  exact (full_fold_box_metric_identities h hind (fun α => let hf := convex_hull_of_two_points (x α) (V α); ⟨hf.zero, hf.smul, hf.box⟩) hC
    (fun α => ⟨1, 0, by rw [one_smul, normed_smul_metric_space.zero_smul', op_zero_right]⟩)
    (fun α => ⟨0, t, by rw [normed_smul_metric_space.zero_smul', midpoint_zero_left]⟩) (fixed_set_of_cocycle_nonempty_closed _).1.zero
    (fixed_set_of_cocycle_nonempty_closed _).1.zero).2.2.2

theorem sum_inner_product_bilinear (h : mutually_independent Z) (hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (Z α) (x α))
    (hy : ∀ α, is_nonpositive_on_special_set (y α) ∧ stabilizer_of_coloring (Z α) (y α)) (hV : ∀ α, is_nonpositive_on_special_set (V α) ∧ stabilizer_of_coloring (Z α) (V α))
    (sum_x_coords : ∀ α, is_nonpositive_on_special_set (x α ⊞₂ V α)) (witt_trunc_lift : ∀ α, is_nonpositive_on_special_set (y α ⊞₂ V α)) (Z_satisfies_relation : ∀ α, witt_congruence_pair (V α) (x α) (y α)) :
    witt_congruence_pair (span_of_finset_pairwise Finset.univ V) (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ y) := by
  have hsum :
      Tendsto (fun t : NNReal => ∑ α, dist (x α ⊞₂ t • V α) (y α ⊞₂ t • V α)) atTop (𝓝 0) := by
    rw [← Finset.sum_eq_zero (s := Finset.univ) fun α _ => Z_satisfies_relation α]
    exact tendsto_finsetSum Finset.univ fun α _ => busemann_as_limit_of_shifted_dist (V α) (x α) (y α)
  refine le_antisymm (le_of_tendsto_of_tendsto' (busemann_as_limit_of_shifted_dist _ _ _) hsum fun t => ?_)
    (busemann_nonneg _ _ _)
  rw [sum_smul_distrib h hx hV sum_x_coords t, sum_smul_distrib h hy hV witt_trunc_lift t]
  exact dist_weighted_avg_le_sum_dist _ _ _

theorem inner_product_indep_collapse {Δ Θ : Type} {Y : saturation_set → Δ} {Y' : saturation_set → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F}
    (hN : is_nonpositive_on_special_set V) (hV : stabilizer_of_coloring Y V) (h_stabilizer_15 : stabilizer_of_coloring Y' Ξ) (hx : stabilizer_of_coloring Y' x) (hy : stabilizer_of_coloring Y' y) :
    shifted_distance_infimum (V ⊞₂ Ξ) x y = shifted_distance_infimum Ξ x y := by
  have hc := fun (t : ℝ≥0) {a b : W.M.F} (ha : stabilizer_of_coloring Y' a) (hb : stabilizer_of_coloring Y' b) =>
    dist_add_indep_eq h (hN.smul t) ((fixed_set_of_cocycle_nonempty_closed Y).1.smul t _ hV) ha hb
  have key : ∀ t : ℝ≥0, ∀ z, stabilizer_of_coloring Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
    rw [box_equivariant, op_commutativity z, ← (hc t ((fixed_set_of_cocycle_nonempty_closed Y').1.smul t _ h_stabilizer_15) hz).2, op_commutativity (t • Ξ)]
  unfold shifted_distance_infimum
  refine iInf_congr fun t => ?_
  rw [key t x hx, key t y hy]
  exact (hc t ((fixed_set_of_cocycle_nonempty_closed Y').1.box _ hx _ ((fixed_set_of_cocycle_nonempty_closed Y').1.smul t _ h_stabilizer_15))
    ((fixed_set_of_cocycle_nonempty_closed Y').1.box _ hy _ ((fixed_set_of_cocycle_nonempty_closed Y').1.smul t _ h_stabilizer_15))).1

end Products

private theorem double_sum_smul_distrib {K : Type} [Field K] {M : finite_strict_complete_distance K} {σ : Type} [Fintype σ]
    {𝒦 : Set M.F} (h : convex_hull_like_set 𝒦) (s : Finset ℕ) {a : σ → ℕ → M.F} {F : ℕ → M.F}
    (ha : ∀ α, ∀ i ∈ s, a α i ∈ 𝒦) (hF : ∀ i ∈ s, F i ∈ 𝒦) (ϱ : ℝ≥0) :
    ((span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise s (a α)) ⊞₂ ((Fintype.card σ * ϱ : ℝ≥0) • span_of_finset_pairwise s F)) =
      span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise s fun i => a α i ⊞₂ ϱ • F i := by
  have hS := h.smul ϱ _ (h.finsum_mem_cone hF)
  simp only [h.finset_sum_distributes_over_binary_op (ha _) fun i hi => h.smul ϱ _ (hF i hi), ← scalar_mul_diameter]
  rw [h.finset_sum_distributes_over_binary_op (fun α _ => h.finsum_mem_cone (ha α)) fun _ _ => hS, finsum_const, Finset.card_univ,
    mul_smul]

private theorem dense_shift_invariance {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {E : σ → saturation_set → ZMod (p ^ (n + 1))}
    (hE : proper_analytic_action_data fun ω α => E α ω) (a : σ → ZMod (p ^ (n + 1))) {i : ℕ} (hi : i < n + 1)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) {ϱ : ℝ≥0} (h_kernel_cond : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ ≤ ϱ)
    (hu : proper_analytic_action_data (mod_p_linear_combination i a E)) :
    D.convolution_decomposition_under_partition γ (distribution_concentration_property p i ∘ linear_combination_of_evaluations a E) ⊞₂ ϱ • gamma_condition W (truncation_to_zmod i E) =
      D.convolution_decomposition_under_partition γ (mod_p_linear_combination i a E) ⊞₂ ϱ • gamma_condition W (truncation_to_zmod i E) := by
  obtain ⟨κ, hκ⟩ := digit_sum_cocycle hi a
  have e : distribution_concentration_property p i ∘ linear_combination_of_evaluations a E = fun ω => mod_p_linear_combination i a E ω + κ (truncation_to_zmod i E ω) :=
    funext fun ω => hκ fun β => E β ω
  have hind : Indep (mod_p_linear_combination i a E) (truncation_to_zmod i E) :=
    indep_from_predicate_partition (multivariate_to_univariate hE) (fun b => (b.2 : ℕ) = i)
      (fun ω ω' h => Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (h (β, ⟨i, hi⟩) rfl))
      (fun ω ω' h => funext fun β =>
        (zmod_truncation_iff_digitwise hi.le _ _).2 fun k hk => h (β, ⟨k, by omega⟩) (by simp only; omega))
  rw [e]
  exact le_implies_shift_invariance (D.eqv γ hγ) (dense_data_structure.eval_le_constant_bound D hγ h_kernel_cond) hu hind κ

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {σ : Type} [Fintype σ]
  [DecidableEq σ] {n : ℕ}

theorem measurable_and_measurable_set {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) : is_nonpositive_on_special_set (weighted_sum_construction_probabilistic_independence_bounds W n E) ∧ stabilizer_of_coloring E (weighted_sum_construction_probabilistic_independence_bounds W n E) := by
  obtain ⟨D⟩ := dirichlet_data_nonempty (W := W)
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := proper_analytic_action_data.dep_surjective_index hE (indep_of_disjoint_index_sets (Z' := fun _ : saturation_set => ()) (I' := ∅) hI
    (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  exact (main_decomposition_properties (D := D) hE hB).2.1

theorem inner_product_embedding_invariance {E : σ → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ) {x y : W.M.F} (hx : stabilizer_of_coloring (fun ω β => E (i β) ω) x)
    (hy : stabilizer_of_coloring (fun ω β => E (i β) ω) y) :
    shifted_distance_infimum (multilinear_form_from_evaluations W n E) x y = shifted_distance_infimum (multilinear_form_from_evaluations W n (E ∘ i)) x y := by
  classical
  have hu := (indep_pi_iff.1 hE).1
  obtain ⟨𝒦, cone_indep_bounds, hm, hN⟩ := exists_normed_set_containing_family (W := W) (indep_pi_iff.1 hE).2 fun α => measurable_and_measurable_set (hu α)
  set s := Finset.univ.filter fun α => α ∉ Set.range i
  set V := span_of_finset_pairwise s fun α => weighted_sum_construction_probabilistic_independence_bounds W n (E α)
  have hV : V ∈ 𝒦 := cone_indep_bounds.finsum_mem_cone fun α _ => hm α
  have h_stabilizer_15 : multilinear_form_from_evaluations W n (E ∘ i) ∈ 𝒦 := cone_indep_bounds.finsum_mem_cone fun β _ => hm (i β)
  have hsplit : multilinear_form_from_evaluations W n E = V ⊞₂ multilinear_form_from_evaluations W n (E ∘ i) := by
    have hu : Finset.univ = s ∪ Finset.univ.map i := by
      ext α; by_cases h : α ∈ Set.range i <;> simp_all [s]
    rw [multilinear_form_from_evaluations, multilinear_form_from_evaluations, hu, cone_indep_bounds.sum_disjoint_union_cone_finite_sum (Finset.disjoint_left.2 fun α (h1 : α ∈ s) h2 =>
      (Finset.mem_filter.1 h1).2 (by simpa using h2))
      fun α _ => hm α, cone_indep_bounds.sum_embedding_map i fun β _ => hm (i β)]
    rfl
  let Y := fun ω (α : {α // α ∉ Set.range i}) => E α ω
  rw [hsplit, inner_product_indep_collapse (Y := Y) (indep_from_predicate_partition hE (fun α => α ∉ Set.range i)
      (fun ω ω' e => funext fun a => e a a.2) fun ω ω' e => funext fun β => e (i β) (by simp))
      (hN _ hV) ?_ ?_ hx hy]
  · exact (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun α hα =>
      stabilizer_of_coloring.mono (measurable_and_measurable_set (hu α)).2 fun _ _ e => congrFun e ⟨α, (Finset.mem_filter.1 hα).2⟩
  · exact (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun β _ => stabilizer_of_coloring.mono (measurable_and_measurable_set (hu (i β))).2 fun _ _ e => congrFun e β

theorem inner_product_matrix_transform {E : σ → saturation_set → ZMod (p ^ (n + 1))} (hE : proper_analytic_action_data fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, measurable_bdd_above_on_Ico p (γ α i)) :
    witt_congruence_pair (multilinear_form_from_evaluations W (n + 1) E) (span_of_finset_pairwise Finset.univ fun α => digit_weighted_sum D (n + 1) (γ α) (linear_combination_of_evaluations (g α) E))
      (span_of_finset_pairwise Finset.univ fun α => digit_weighted_sum D (n + 1) (γ α) (zmod_digitwise_reconstruction (g α) E)) := by
  choose ρ hρ using fun α i => let ⟨b, hb⟩ := (hγ α i).2
    (⟨b, fun μ hμ => hb ⟨μ, hμ, rfl⟩⟩ : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ ϱ)
  set ϱ : ℝ≥0 := ∑ x ∈ Finset.univ ×ˢ Finset.range (n + 1), ρ x.1 x.2
  have h_kernel_cond : ∀ α, ∀ i ∈ Finset.range (n + 1), ∀ μ ∈ Set.Ico 1 (p : ℝ), γ α i μ ≤ ϱ :=
    fun α i hi μ hμ => (hρ α i μ hμ).trans
      (Finset.single_le_sum (f := fun x => ρ x.1 x.2) (a := (α, i)) (fun _ _ => zero_le)
        (Finset.mem_product.2 ⟨Finset.mem_univ α, hi⟩))
  have mk : ∀ L : σ → saturation_set → ZMod (p ^ (n + 1)), equivalence_of_kernels E L →
      ((span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise (Finset.range (n + 1)) fun i =>
          D.convolution_decomposition_under_partition (γ α i) (distribution_concentration_property p i ∘ L α)) ⊞₂
        ((Fintype.card σ * ϱ : ℝ≥0) • span_of_finset_pairwise (Finset.range (n + 1)) fun i => gamma_condition W (truncation_to_zmod i E))) =
      span_of_finset_pairwise Finset.univ fun α => span_of_finset_pairwise (Finset.range (n + 1)) fun i =>
        D.convolution_decomposition_under_partition (γ α i) (distribution_concentration_property p i ∘ L α) ⊞₂ ϱ • gamma_condition W (truncation_to_zmod i E) := fun L hL => by
    obtain ⟨𝒦, cone_indep_bounds⟩ := existence_of_kernel_family D (equivalence_of_kernels.equiv_extension_preserves_injectivity hL hE)
    exact double_sum_smul_distrib cone_indep_bounds.flat _ (F := fun i => gamma_condition W (truncation_to_zmod i E))
      (fun α i hi => cone_indep_bounds.convolution_decomposition_under_partition (hγ α i) α i (Finset.mem_range.1 hi)) (fun i hi => by
        rw [← hL.equivalent_truncations_equal (Finset.mem_range.1 hi).le]; exact cone_indep_bounds.low (Finset.mem_range.1 hi).le) ϱ
  have hu' := multivariate_to_univariate (equivalence_of_kernels.equiv_extension_preserves_injectivity (unit_matrix_equiv_extension_mod_p_pow E hg) hE)
  refine busemann_parallel_from_shifted_eq (t := (Fintype.card σ * ϱ : ℝ≥0)) ?_
  rw [full_family_decomposition hE]
  refine (mk _ (unit_matrix_gives_equiv_extension E hg)).trans ((finite_sum_congruence_scaled_grid_lattice_3 fun α _ => finite_sum_congruence_scaled_grid_lattice_3 fun i hi => ?_).trans
    (mk _ (unit_matrix_equiv_extension_mod_p_pow E hg)).symm)
  have hi' := Finset.mem_range.1 hi
  have hu : proper_analytic_action_data (mod_p_linear_combination i (g α) E) := by
    rw [← teichmuller_lift_compose_eq (g α) E hi']; exact (indep_pi_iff.1 hu').1 (α, ⟨i, hi'⟩)
  rw [teichmuller_lift_compose_eq (g α) E hi']
  exact dense_shift_invariance hE (g α) hi' (hγ α i) (h_kernel_cond α i hi) hu

theorem inner_product_matrix_transform_extended {E : σ → saturation_set → ZMod (p ^ (n + 1))} (hE : proper_analytic_action_data fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, measurable_bdd_above_on_Ico p (γ α i)) {x : σ → W.M.F} (hx : ∀ α, stabilizer_of_coloring (linear_combination_of_evaluations (g α) E) (x α))
    (h : ∀ α, witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (n + 1) (linear_combination_of_evaluations (g α) E)) (x α) (digit_weighted_sum D (n + 1) (γ α) (linear_combination_of_evaluations (g α) E)))
    (hp : 3 ≤ p) :
    witt_congruence_pair (multilinear_form_from_evaluations W (n + 1) E) (span_of_finset_pairwise Finset.univ x)
      (span_of_finset_pairwise Finset.univ fun α => digit_weighted_sum D (n + 1) (γ α) (zmod_digitwise_reconstruction (g α) E)) := by
  have hL : proper_analytic_action_data fun ω α => linear_combination_of_evaluations (g α) E ω := equivalence_of_kernels.equiv_extension_preserves_injectivity (unit_matrix_gives_equiv_extension E hg) hE
  have lift_property := (indep_pi_iff.1 hL).1
  have h_bit_decode_eq := fun α => witt_congruence_pair.distribution_concentration_property (lift_property α) hp (hγ α) (h α)
  have homogeneous_component_id := fun α => witt_congruence_pair.distribution_concentration_property (D := D) (lift_property α) hp (hγ α) (busemann_parallel_from_shifted_eq (t := 0) rfl)
  have hy : ∀ α, is_nonpositive_on_special_set (digit_weighted_sum D (n + 1) (γ α) (linear_combination_of_evaluations (g α) E)) ∧
      stabilizer_of_coloring (linear_combination_of_evaluations (g α) E) (digit_weighted_sum D (n + 1) (γ α) (linear_combination_of_evaluations (g α) E)) := fun α => by
    obtain ⟨𝒦, cone_indep_bounds⟩ := existence_of_kernel_family D (E := fun (_ : Unit) => linear_combination_of_evaluations (g α) E)
      (independent_family_measure.equiv_preserves_valid_config (lift_property α) (Equiv.funUnique Unit _).symm)
    have hm := filtration_structure_probabilistic_independence_bounds.digit_weighted_sum cone_indep_bounds (hγ α) ()
    exact ⟨cone_indep_bounds.valid_implies_well_formed _ hm, stabilizer_of_coloring.mono (cone_indep_bounds.fix _ hm) fun _ _ e => funext fun _ => e⟩
  have hA := sum_inner_product_bilinear (Z := fun α => linear_combination_of_evaluations (g α) E) (x := x)
    (y := fun α => digit_weighted_sum D (n + 1) (γ α) (linear_combination_of_evaluations (g α) E))
    (V := fun α => weighted_sum_construction_probabilistic_independence_bounds W (n + 1) (linear_combination_of_evaluations (g α) E)) (indep_pi_iff.1 hL).2
    (fun α => ⟨by simpa only [zero_smul', op_zero_right] using (h_bit_decode_eq α).1 0, hx α⟩) hy
    (fun α => measurable_and_measurable_set (lift_property α)) (fun α => by simpa only [one_smul] using (h_bit_decode_eq α).1 1)
    (fun α => by simpa only [one_smul] using (homogeneous_component_id α).1 1) h
  rw [show (span_of_finset_pairwise Finset.univ fun α => weighted_sum_construction_probabilistic_independence_bounds W (n + 1) (linear_combination_of_evaluations (g α) E)) = multilinear_form_from_evaluations W (n + 1) E from
    equivalence_of_kernels.eval_generator (unit_matrix_gives_equiv_extension E hg) hE] at hA
  exact hA.trans (inner_product_matrix_transform hE hg hγ)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
