module

public import Proofs.stochastic_independence

@[expose] public section

open Filter Topology

open scoped NNReal

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections

open normed_smul_metric_space katet_metric_space

section Cone

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X}

theorem proj_norm_monotone (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, inner_product_form z u ≤ inner_product_form z' u) :
    norm_from_origin (proj 𝒦 z) ≤ norm_from_origin (proj 𝒦 z') := by
  obtain ⟨hp, h₁, -⟩ := projection_properties_probabilistic_independence_bounds_3 h hc z
  obtain ⟨-, -, h₂', -⟩ := projection_properties_probabilistic_independence_bounds_3 h hc z'
  nlinarith [e _ hp, h₂' _ hp, norm_nonneg_normed_cone_structure_3 (proj 𝒦 z'),
    (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 (proj 𝒦 z') (proj 𝒦 z))]

theorem projection_uniqueness (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦)
    (e : ∀ v ∈ 𝒦, inner_product_form z v ≤ inner_product_form u v) (e' : norm_from_origin u ^ 2 ≤ inner_product_form z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := projection_properties_probabilistic_independence_bounds_3 h hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [dist_sq_expansion_normed_cone_structure]; linarith [e _ hp, h₂ u hu, inner_symm_normed_cone_structure (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

theorem projection_pythagorean (h : convex_cone_with_addition 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm_from_origin z ^ 2 = norm_from_origin (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_expansion_normed_cone_structure]; linarith [(projection_properties_probabilistic_independence_bounds_3 h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]
  [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X] {Δ : Type}

def renaming_subgroup_2 (Z : product_finite_type → Δ) (J : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup equiv_relabeling_as_monodromy_matrix :=
  stab_u_alpha (Setoid.ker Z) ⊓ (renaming_subgroup J).subgroupOf (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)

theorem mem_renaming_subgroup_iff {Z : product_finite_type → Δ} {J : Finset pair_index_type_entropy_decomposition_determinant} {g : equiv_relabeling_as_monodromy_matrix} :
    g ∈ renaming_subgroup_2 Z J ↔ loc_action g Z = Z ∧ Renaming g.1 J := by
  rw [renaming_subgroup_2, Subgroup.mem_inf, Subgroup.mem_subgroupOf, ← action_fix_iff_stabilizer]; rfl

theorem lift_finite_index_set (Z : product_finite_type → Δ) (J : Finset pair_index_type_entropy_decomposition_determinant) : Finite (renaming_subgroup_2 Z J) := by
  have := renaming_set_finite J
  exact Finite.of_injective (fun g : renaming_subgroup_2 Z J => (⟨g.1.1, (mem_renaming_subgroup_iff.1 g.2).2⟩ : renaming_subgroup J))
    fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

private def disjoint_renaming_subgroup (Z : product_finite_type → Δ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup equiv_relabeling_as_monodromy_matrix where
  carrier := {g | ∃ J : Finset pair_index_type_entropy_decomposition_determinant, loc_action g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, h_u_mem_2, gj_nonneg, hgd⟩ ⟨J', z_fourth_power_bound, h_choose_5, h_div_case⟩ =>
    ⟨J ∪ J', show loc_action g (loc_action h Z) = Z by rw [z_fourth_power_bound, h_u_mem_2],
      (gj_nonneg.mono Finset.subset_union_left).mul (h_choose_5.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hgd, h_div_case⟩⟩
  one_mem' := ⟨∅, rfl, Renaming.stab_one ∅, Finset.disjoint_empty_left _⟩
  inv_mem' := fun {g} ⟨J, h_u_mem_2, gj_nonneg, hgd⟩ => ⟨J,
    (congrArg (loc_action g⁻¹) h_u_mem_2).symm.trans (congrArg (loc_action · Z) (inv_mul_cancel g)), gj_nonneg.renaming_inv, hgd⟩

private theorem proj_fixed_set_in_convex_renaming_stabilizer_and_projections (H : Subgroup equiv_relabeling_as_monodromy_matrix) {C : Set X} (hC : closed_convex_nonempty C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ h ∈ H, h • y = y} u ∈ C := by
  set F := {y : X | ∀ h ∈ H, h • y = y}
  set D := {z : X | ∀ h ∈ H, h • z ∈ C}
  have hF : closed_convex_nonempty F := (common_fixed_set_nonempty_closed (H : Set equiv_relabeling_as_monodromy_matrix)).1.closed_convex_cone_implies_closed_convex_nonempty (common_fixed_set_nonempty_closed (H : Set equiv_relabeling_as_monodromy_matrix)).2
  have hD : closed_convex_nonempty D := by
    refine ⟨?_, fun x hx y hy t ht h hH => ?_, ⟨u, hu⟩⟩
    · simp only [D, Set.ofPred_forall]; exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [geodesic_smul_comm h x y ht]; exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  have hfix : proj D (proj F u) ∈ F := fun h hH => by
    rw [isometry_commutes_with_projection_convex_geometry_busemann (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (proj_mem hF u) h hH]
  rw [← proj_unique_by_distance hF hfix
    (by simpa [proj_of_mem_eq_self hD hu] using (proj_is_lipschitz_one hD).dist_le_mul u (proj F u))]
  simpa using proj_mem hD (proj F u) 1 H.one_mem

theorem canonical_representative_in_set {I I₀ : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I₀) {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) {y : X} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) {A : Set X} (hA : closed_convex_nonempty A)
    (h : ∀ (g : equiv_relabeling_as_monodromy_matrix) (J : Finset pair_index_type_entropy_decomposition_determinant), loc_action g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    preserves_truncation Z y ∈ A := by
  rw [← proj_renaming_fixed_eq_averaging hd one_point_weighted_sum_probabilistic_independence_bounds hy]
  convert proj_fixed_set_in_convex_renaming_stabilizer_and_projections (disjoint_renaming_subgroup Z I₀) hA fun g ⟨J, h_u_mem_2, gj_nonneg, hgd⟩ => h g J h_u_mem_2 gj_nonneg hgd using 2
  exact Set.ext fun z => ⟨fun hz g ⟨J, h_u_mem_2, gj_nonneg, hgd⟩ => hz g J h_u_mem_2 gj_nonneg hgd,
    fun hz g J h_u_mem_2 gj_nonneg hgd => hz g ⟨J, h_u_mem_2, gj_nonneg, hgd⟩⟩

end Hull

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type} {I I' : Finset pair_index_type_entropy_decomposition_determinant}

theorem translation_preserves_distance_renaming_stabilizer_and_projections {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (hy : all_steps_in_complement_family W I y)
    (hy' : all_steps_in_complement_family W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' :=
  (dist_add_complement_eq (B := ⟨1, I⟩) hN (by simpa [partition_block.is_pull_family] using hx) (by simpa [partition_block.twisted_all_steps_in_complement] using hy)
    (by simpa [partition_block.twisted_all_steps_in_complement] using hy')).1

theorem ball_is_closed_under_translation {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (hy : all_steps_in_complement_family W I y)
    (u : W.M.F) : closed_convex_nonempty {w | all_steps_in_complement_family W I w ∧ inner_product_form (x ⊞₂ y) u ≤ inner_product_form (x ⊞₂ w) u} := by
  have hK := (indexed_set_is_open_and_closed (W := W) I).1.closed_convex_cone_implies_closed_convex_nonempty (indexed_set_is_open_and_closed I).2
  refine ⟨(indexed_set_is_open_and_closed I).2.inter (isClosed_le continuous_const (continuous_inner_product_identities_2.comp
    ((op_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))),
    fun w hw w' hw' t ht => ?_, ⟨y, hy, le_rfl⟩⟩
  have hg := hK.convex w hw.1 w' hw'.1 t ht
  refine ⟨hg, ?_⟩
  have e : x ⊞₂ convex_comb_preserved w w' t = convex_comb_preserved (x ⊞₂ w) (x ⊞₂ w') t := geodesic_uniqueness ht
    (by rw [translation_preserves_distance_renaming_stabilizer_and_projections hN hx hw.1 hg, translation_preserves_distance_renaming_stabilizer_and_projections hN hx hw.1 hw'.1, geodesic_distance_property w w' ht])
    (by rw [translation_preserves_distance_renaming_stabilizer_and_projections hN hx hg hw'.1, translation_preserves_distance_renaming_stabilizer_and_projections hN hx hw.1 hw'.1, geodesic_dist_to_endpoint w w' ht])
  have := bregman_is_convex_function u (x ⊞₂ w) (x ⊞₂ w') t ht
  rw [inner_symm_normed_cone_structure u (x ⊞₂ w), inner_symm_normed_cone_structure u (x ⊞₂ w'), inner_symm_normed_cone_structure u] at this; rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hw'.2 ht.1]

theorem canonicalization_reduces_distance (hd : Disjoint I I') {Z' : product_finite_type → Δ} (hZ' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant))
    {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' y)
    (hu : ∀ (g : equiv_relabeling_as_monodromy_matrix) (J : Finset pair_index_type_entropy_decomposition_determinant), loc_action g Z' = Z' → Renaming g.1 J → Disjoint J I →
      g • u = u) :
    inner_product_form (x ⊞₂ y) u ≤ inner_product_form (x ⊞₂ preserves_truncation Z' y) u := by
  have hy' : all_steps_in_complement_family W I y := hy.sqrt_2 hd
  refine (canonical_representative_in_set hd.symm hZ' hy (ball_is_closed_under_translation hN hx hy' u) fun g J hg left_kernel_of_one_minus_eps hJI =>
    ⟨hy'.g left_kernel_of_one_minus_eps hJI.symm, le_of_eq ?_⟩).2
  conv_rhs => rw [← hx g J left_kernel_of_one_minus_eps hJI.symm, ← hu g J hg left_kernel_of_one_minus_eps hJI, ← smul_add_distributive, smul_preserves_distance]

theorem support_decomposition_under_disjointness (hd : Disjoint I I') {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' y) : proj_onto_indexed_set_probabilistic_independence_bounds_3 I (x ⊞₂ y) = x ⊞₂ proj_onto_set y := by
  obtain ⟨hp, hyp, -⟩ := projection_properties_probabilistic_independence_bounds_3 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := W.M.F)).1 special_set_nonempty_closed_probabilistic_independence_bounds_3.2 y
  have hp' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 ∅ (proj_onto_set y) := fun g _ _ _ => hp g
  have h0 := inner_disjoint_support_zero (Finset.disjoint_empty_right I) hN hx hp'
  refine projection_uniqueness (indexed_fixed_set_nonempty_closed I).1 (indexed_fixed_set_nonempty_closed I).2
    ((indexed_fixed_set_nonempty_closed I).1.box _ hx _ fun g J left_kernel_of_one_minus_eps _ => hp g) (fun v boolean_component_weight => ?_) ?_
  · simpa [barycenter_constant_eq_projection] using canonicalization_reduces_distance (Z' := fun _ : product_finite_type => ()) hd (fun _ _ _ => rfl) hN hx hy
      fun g J _ left_kernel_of_one_minus_eps hJI => boolean_component_weight g J left_kernel_of_one_minus_eps hJI.symm
  · have := additive_pairing (x ⊞₂ proj_onto_set y) x y; have := additive_pairing x x (proj_onto_set y); have := additive_pairing y x (proj_onto_set y)
    rw [norm_sq_expansion, h0, inner_symm_normed_cone_structure (x ⊞₂ proj_onto_set y) x, inner_symm_normed_cone_structure (x ⊞₂ proj_onto_set y) y,
      inner_symm_normed_cone_structure (x ⊞₂ y)] at *
    rw [norm_sq_eq_sq_norm, h0] at *
    linarith [inner_disjoint_support_zero hd hN hx hy, inner_symm_normed_cone_structure y x, show inner_product_form y (proj_onto_set y) = norm_from_origin (proj_onto_set y) ^ 2 from hyp]

end entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections
