module

public import Proofs.finset_measure_support
public import Proofs.transport_cost_inner_product
import Proofs.gaussian_step_meet_valuation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ : Type}

theorem is_nonpositive_on_special_set.step_mean {x : W.M.F} (h : is_nonpositive_on_special_set x) : x.step_mean = 0 := vanishing_component h
theorem implies_probabilistic_independence_bounds_2 {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : is_nonpositive_on_special_set (W.F x) := f_preserves_property h
theorem loc_implies_of_map {Z : product_finite_type → Γ} (h : Loc Z) : is_nonpositive_on_special_set (kernel_quotient_path_construction W Z) := implies_probabilistic_independence_bounds_2 (kernel_F_is_valid_point h)
theorem partition_block.phi_satisfies_property (B : partition_block) : is_nonpositive_on_special_set (B.top W) ∧ is_nonpositive_on_special_set (B.tag_negate W) := by
  refine ⟨implies_probabilistic_independence_bounds_2 ?_, (implies_probabilistic_independence_bounds_2 ⟨B.I, path_x.renaming_preserves_support_admissible_path_inner_product le_top⟩).g B.g⟩
  rw [partition_block.block_to_move, ← path_x.move_f_eq_smul]
  exact path_x.is_admissible_path_admissible_path_inner_product.move ⟨B.I, path_x.F_preserves_support le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem preserved_under_nonneg_combination {x x' : W.M.F} (h : is_nonpositive_on_special_set x) (h' : is_nonpositive_on_special_set x') (h'' : is_nonpositive_on_special_set (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, pointwise_stabilizer p → inner_product_form x p = 0 ∧ inner_product_form x' p = 0) (a b : ℝ≥0) : is_nonpositive_on_special_set (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [dist_symm_normed_cone_structure] at this ⊢
  exact (weight_vanishes_on_cone_of_zero_weight_elements ((dist_symm_normed_cone_structure _ _).trans (h0 p hp).1) ((dist_symm_normed_cone_structure _ _).trans (h0 p hp).2) this a b).le

private theorem filter_map_of_rel_and_mem {a a' x : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a a' x) : sieve_parameter_conditions a a' x :=
  (h.step_decomposition_iff x).1 hx
private theorem additive_on_probabilistic_independence_bounds {a a' x p : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (hx : sieve_parameter_conditions a a' x) (hp : sieve_parameter_conditions a a' p) (c : ℝ≥0) :
    inner_product_form (x ⊞₂ c • a) p = inner_product_form x p + c * inner_product_form a p := by
  rw [dist_symm_normed_cone_structure, sieve_parameter_conditions.inner_add_le_right (dist_zero_scalar_mul h c) (hx.subrelation_scalar_mult c) (hp.subrelation_scalar_mult c), bregman_smul_right, dist_symm_normed_cone_structure p, dist_symm_normed_cone_structure p]
theorem witt_congruence_pair.phi_satisfies_property {Ξ h_dense_subspace x y : W.M.F} (h_stabilizer_3 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y) (h : witt_congruence_pair Ξ x y) (hN : is_nonpositive_on_special_set y)
    (hk : ∀ p : W.M.F, pointwise_stabilizer p → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace p ∧ inner_product_form Ξ p = 0) (t : ℝ≥0) : is_nonpositive_on_special_set (x ⊞₂ t • Ξ) := fun p hp => by
  have one_point_to_pair_snd := filter_map_of_rel_and_mem h_stabilizer_3 hy
  have eval_with_bound : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (y ⊞₂ t • Ξ) := (h_stabilizer_3.step_decomposition_iff _).2 (sieve_parameter_conditions.box h_stabilizer_3 one_point_to_pair_snd ((zero_mem_congruence_set h_stabilizer_3).smul t))
  have of_target : transport_cost_probabilistic_independence_bounds Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (seminorm_as_limit_of_shifted_distances Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (seminorm_as_limit_of_shifted_distances Ξ _ _) ?_
    simpa only [translation_additivity, Function.comp_def] using lim
  have := triangle_inequality_with_weight (x := x ⊞₂ t • Ξ) h_stabilizer_3 eval_with_bound (hk p hp).1
  rw [of_target, zero_mul, add_zero, additive_on_probabilistic_independence_bounds h_stabilizer_3 one_point_to_pair_snd (filter_map_of_rel_and_mem h_stabilizer_3 (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem ite_one_zero {I : Finset pair_index_type_entropy_decomposition_determinant} {U : W.M.Sub Unit} (hU : U ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : in_complement_family W I S) :
    finite_strict_complete_distance.log_cubed_bound (M := W.M) (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι U) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound U := meet_measure_multiplicative_for_span hU hS
theorem inner_prod_orthogonal_ball {B : partition_block} {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.twisted_all_steps_in_complement W y) : inner_product_form x y = 0 := by
  rw [← smul_invariant_pairing B.g⁻¹, orthogonality_vanishing_probabilistic_independence_bounds (hN.g _) hx hy]
theorem inner_prod_disjoint_supports {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x)
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I' y) : inner_product_form x y = 0 := orthogonality_vanishing_probabilistic_independence_bounds hN hx (hy.sqrt_2 hd)
theorem inner_prod_independent_families {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x)
    (hy : stabilizer_of_fixed_point Z' y) : inner_product_form x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.indep_exists_block
  inner_prod_orthogonal_ball hN (hx.on hB) (hy.sqrt_2 hB')
omit [W.IsDense] in
private theorem pointwise_stabilizer.atom_in_empty_support {p : W.M.F} (hp : pointwise_stabilizer p) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 ∅ p := fun g _ _ _ => hp g
private theorem pointwise_stabilizer.sqrt_2 {p : W.M.F} (hp : pointwise_stabilizer p) (B : partition_block) : B.twisted_all_steps_in_complement W p := by
  rw [partition_block.twisted_all_steps_in_complement, hp]
  exact hp.atom_in_empty_support.sqrt_2 (Finset.disjoint_empty_right _)
theorem is_nonpositive_on_special_set.inner_prod_null_atom {x p : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : exists_renaming_stabilizer_probabilistic_independence_bounds_2 x) (hp : pointwise_stabilizer p) : inner_product_form x p = 0 :=
  let ⟨I, hI⟩ := hx
  inner_prod_disjoint_supports (Finset.disjoint_empty_right I) hN hI hp.atom_in_empty_support
omit [W.IsDense] in
private theorem ray_is_convex_cone (x : W.M.F) : cone_structure_probabilistic_independence_bounds (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (midpoint_smul_add a b x).symm⟩
private theorem indep_pairing_bilinear_expansion {B : partition_block} {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.twisted_all_steps_in_complement W y) (hy' : B.twisted_all_steps_in_complement W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (a • x ⊞₂ y) (b • x ⊞₂ y') = inner_product_form (a • x) (b • x) + inner_product_form y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  orthogonal_decomposition_properties_probabilistic_independence_bounds (ray_is_convex_cone x) B.membership_set_is_closed_and_compact.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [bregman_smul_left, inner_prod_orthogonal_ball hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem inner_prod_shift_orthogonal {B : partition_block} {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.twisted_all_steps_in_complement W y) (hu : B.twisted_all_steps_in_complement W u) :
    inner_product_form (x ⊞₂ y) u = inner_product_form y u := by simpa using (indep_pairing_bilinear_expansion hN hx hy hu 1 0).2.1
theorem isometry_and_assoc_shift {B : partition_block} {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.twisted_all_steps_in_complement W y) (hy' : B.twisted_all_steps_in_complement W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (indep_pairing_bilinear_expansion hN hx hy hy' 1 1).1),
    by simpa using (indep_pairing_bilinear_expansion hN hx hy hy' 1 0).2.2.symm⟩
theorem isometry_and_assoc_independent {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x)
    (hy : stabilizer_of_fixed_point Z' y) (hy' : stabilizer_of_fixed_point Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.indep_exists_block
  isometry_and_assoc_shift hN (hx.on hB) (hy.sqrt_2 hB') (hy'.sqrt_2 hB')
theorem null_closed_under_shift {B : partition_block} {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.twisted_all_steps_in_complement W y) (hN' : is_nonpositive_on_special_set y) :
    is_nonpositive_on_special_set (x ⊞₂ y) := fun p hp => (inner_prod_shift_orthogonal hN hx hy (hp.sqrt_2 B)).trans_le (hN' p hp)
theorem norm_and_null_independent_shift {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x)
    (hy : stabilizer_of_fixed_point Z' y) : proj_onto_special_set (x ⊞₂ y) = proj_onto_special_set y ∧ (is_nonpositive_on_special_set y → is_nonpositive_on_special_set (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.indep_exists_block
  ⟨projection_unique_by_inner_product special_set_nonempty_closed_probabilistic_independence_bounds_2.1 special_set_nonempty_closed_probabilistic_independence_bounds_2.2 fun _ hp => inner_prod_shift_orthogonal hN (hx.on hB) (hy.sqrt_2 hB') (pointwise_stabilizer.sqrt_2 hp B),
    null_closed_under_shift hN (hx.on hB) (hy.sqrt_2 hB')⟩
theorem pythagorean_convex_set {B : partition_block} {𝒦 : Set W.M.F} (cone_indep_bounds : cone_structure_probabilistic_independence_bounds 𝒦) (hN : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ B.is_pull_family x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.twisted_all_steps_in_complement W y) (hy' : B.twisted_all_steps_in_complement W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  orthogonal_decomposition_properties_probabilistic_independence_bounds cone_indep_bounds B.membership_set_is_closed_and_compact.1 (fun x hx _ hy => inner_prod_orthogonal_ball (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem pythagorean_independent_families {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hN' : is_nonpositive_on_special_set x')
    (big_ineq_result : is_nonpositive_on_special_set (x ⊞₂ x')) (hx : stabilizer_of_fixed_point Z x) (hx' : stabilizer_of_fixed_point Z x') (hy : stabilizer_of_fixed_point Z' y) (hy' : stabilizer_of_fixed_point Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.indep_exists_block
  have flat := cone_span_is_submonoid x x'
  refine pythagorean_convex_set (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.sqrt_2 hB')
    (hy'.sqrt_2 hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨preserved_under_nonneg_combination hN hN' big_ineq_result (fun p hp => ⟨hN.inner_prod_null_atom (hx.fixes_implies_periodic h.1) hp, hN'.inner_prod_null_atom (hx'.fixes_implies_periodic h.1) hp⟩) a b,
    (ball_nonempty_closed B).1.box _ ((ball_nonempty_closed B).1.smul a _ (hx.on hB)) _ ((ball_nonempty_closed B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem exists_support_disjoint_decomposition {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : mutually_independent Z) :
    ∃ B : σ → partition_block, ∀ α, (∀ x : W.M.F, stabilizer_of_fixed_point (Z α) x → (B α).is_pull_family x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, stabilizer_of_fixed_point (Z β) x → ∃ J, Disjoint (B α).I J ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.pairwise_disjoint_renamings
  have on : ∀ α (x : W.M.F), stabilizer_of_fixed_point (Z α) x → renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).atom_in_empty_support (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def list_sum_of_functions {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem list_sum_smul_distributes {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • list_sum_of_functions l u = list_sum_of_functions l fun α => c • u α := by
  induction l with
  | nil => exact normed_smul_metric_space.norm_smul_zero c
  | cons a l ih => exact (smul_sup_x c (u a) (list_sum_of_functions l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem list_sum_mem_convex_set {σ : Type} {𝒦 : Set W.M.F} (h : cone_structure_probabilistic_independence_bounds 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : list_sum_of_functions l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem list_sum_single_nonzero {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → list_sum_of_functions l u = u a) ∧ (a ∉ l → list_sum_of_functions l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : list_sum_of_functions (b :: l) u = u b ⊞₂ list_sum_of_functions l u := rfl
    rcases eq_or_ne b a with rfl | kernel_nonzero
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, infop_zero_right], by simp⟩
    · simpa [e, hu b kernel_nonzero, kernel_nonzero.symm] using ih hl

private theorem list_sum_distance_inner_product {σ : Type} {B : σ → partition_block} {𝒦 : σ → Set W.M.F} (cone_indep_bounds : ∀ α, cone_structure_probabilistic_independence_bounds (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, is_nonpositive_on_special_set x ∧ (B α).is_pull_family x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).twisted_all_steps_in_complement W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    is_nonpositive_on_special_set (list_sum_of_functions l x) ∧ dist (list_sum_of_functions l x) (list_sum_of_functions l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      inner_product_form (list_sum_of_functions l x) (list_sum_of_functions l x') = (l.map fun α => inner_product_form (x α) (x' α)).sum ∧
      list_sum_of_functions l x ⊞₂ list_sum_of_functions l x' = list_sum_of_functions l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (inner_zero_right_normed_cone_structure_2 p).le, by simp [list_sum_of_functions], inner_zero_right_normed_cone_structure_2 _, infop_zero_right _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have lower_step_map : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).twisted_all_steps_in_complement W (list_sum_of_functions l u) := fun u hu =>
      list_sum_mem_convex_set (B a).membership_set_is_closed_and_compact.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := pythagorean_convex_set (cone_indep_bounds a) (hN a) (hx a) (hx' a) (lower_step_map x hx) (lower_step_map x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨null_closed_under_shift (hN a _ (hx a)).1 (hN a _ (hx a)).2 (lower_step_map x hx) i₁, p₁, p₂, p₃⟩

private theorem finset_univ_sum_distance_inner_product {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : mutually_independent Z)
    {𝒦 : σ → Set W.M.F} (cone_indep_bounds : ∀ α, cone_structure_probabilistic_independence_bounds (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    is_nonpositive_on_special_set (box_finset_sum Finset.univ x) ∧ dist (box_finset_sum Finset.univ x) (box_finset_sum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      inner_product_form (box_finset_sum Finset.univ x) (box_finset_sum Finset.univ x') = ∑ α, inner_product_form (x α) (x' α) ∧
      box_finset_sum Finset.univ x ⊞₂ box_finset_sum Finset.univ x' = box_finset_sum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := exists_support_disjoint_decomposition (W := W) h
  simp only [← Finset.sum_map_toList]
  exact list_sum_distance_inner_product cone_indep_bounds (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, left_kernel_of_one_minus_eps⟩ := (hB α).2 β hβ y (hN β y hy).2; left_kernel_of_one_minus_eps.sqrt_2 hd) hx hx'
    (Finset.nodup_toList _)

private theorem finset_univ_sum_set_convex {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : mutually_independent Z)
    {𝒦 : σ → Set W.M.F} (cone_indep_bounds : ∀ α, cone_structure_probabilistic_independence_bounds (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point (Z α) x) :
    cone_structure_probabilistic_independence_bounds {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = box_finset_sum Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • box_finset_sum Finset.univ x = box_finset_sum Finset.univ fun α => c • x α :=
    fun c x => list_sum_smul_distributes _ x c
  refine ⟨⟨fun _ => 0, fun α => (cone_indep_bounds α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (cone_indep_bounds α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (cone_indep_bounds α).box _ (hx α) _ (hx' α), (finset_univ_sum_distance_inner_product h cone_indep_bounds hN hx hx').2.2.2⟩

theorem independent_sum_with_external_distance {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} {Z' : product_finite_type → Δ} (h : mutually_independent Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (cone_indep_bounds : ∀ α, cone_structure_probabilistic_independence_bounds (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : stabilizer_of_fixed_point Z' y) (hy' : stabilizer_of_fixed_point Z' y') :
    is_nonpositive_on_special_set (box_finset_sum Finset.univ x) ∧
    dist (box_finset_sum Finset.univ x ⊞₂ y) (box_finset_sum Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (box_finset_sum Finset.univ x ⊞₂ y) (box_finset_sum Finset.univ x' ⊞₂ y') = ∑ α, inner_product_form (x α) (x' α) + inner_product_form y y' ∧
    box_finset_sum Finset.univ x ⊞₂ box_finset_sum Finset.univ x' = box_finset_sum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.indep_exists_block
  obtain ⟨i₁, i₂, i₃, i₄⟩ := finset_univ_sum_distance_inner_product h cone_indep_bounds hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = box_finset_sum Finset.univ x}, is_nonpositive_on_special_set z ∧ B.is_pull_family z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(finset_univ_sum_distance_inner_product h cone_indep_bounds hN hu hu).1, (ball_nonempty_closed B).1.box_finset_sum fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := pythagorean_convex_set (finset_univ_sum_set_convex h cone_indep_bounds hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.sqrt_2 hB') (hy'.sqrt_2 hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem exists_convex_set_containing_family {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : mutually_independent Z) {x : σ → W.M.F}
    (hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_fixed_point (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, is_nonpositive_on_special_set y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, is_nonpositive_on_special_set y ∧ stabilizer_of_fixed_point (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (config_range_nonempty_closed (Z α)).1.smul c _ (hx α).2⟩
  have upper_set := fun α => ray_is_convex_cone (x α)
  have cone := finset_univ_sum_set_convex h upper_set hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, boolean_component_weight, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(finset_univ_sum_distance_inner_product h upper_set hN hu boolean_component_weight).2.2.2, (finset_univ_sum_distance_inner_product h upper_set hN hw fun α => (upper_set α).box _ (hu α) _ (boolean_component_weight α)).2.2.1,
      (finset_univ_sum_distance_inner_product h upper_set hN hw hu).2.2.1, (finset_univ_sum_distance_inner_product h upper_set hN hw boolean_component_weight).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := boolean_component_weight α
    rw [← ha, ← hb, midpoint_smul_add, bregman_smul_right, bregman_smul_right, bregman_smul_right, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (upper_set β).zero]
    · exact (((list_sum_single_nonzero (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (finset_univ_sum_distance_inner_product h upper_set hN hu hu).1
theorem orthogonal_complement_inner_zero {B : partition_block} {a a' y : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (ha : is_nonpositive_on_special_set a ∧ B.is_pull_family a) (ha' : is_nonpositive_on_special_set a' ∧ B.is_pull_family a')
    (hy : B.twisted_all_steps_in_complement W y) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a a' y ∧ inner_product_form a y = 0 ∧ inner_product_form a' y = 0 := by
  have e := inner_prod_orthogonal_ball ha.1 ha.2 hy
  have e' := inner_prod_orthogonal_ball ha'.1 ha'.2 hy
  exact ⟨(h.step_decomposition_iff y).2 (by rw [dist_symm_normed_cone_structure y, dist_symm_normed_cone_structure y, e, e', add_zero]), e, e'⟩
theorem orthogonal_complement_projection_zero {a a' p : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (ha : is_nonpositive_on_special_set a ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 a) (ha' : is_nonpositive_on_special_set a' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 a')
    (hp : pointwise_stabilizer p) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a a' p ∧ inner_product_form a p = 0 ∧ inner_product_form a' p = 0 := by
  have e := ha.1.inner_prod_null_atom ha.2 hp
  have e' := ha'.1.inner_prod_null_atom ha'.2 hp
  exact ⟨(h.step_decomposition_iff p).2 (by rw [dist_symm_normed_cone_structure p, dist_symm_normed_cone_structure p, e, e', add_zero]), e, e'⟩
theorem orthogonal_complement_add_preserves_norm {a a' x : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (ha : is_nonpositive_on_special_set a ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 a) (ha' : is_nonpositive_on_special_set a' ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_2 a')
    (hx : is_nonpositive_on_special_set x) (hk : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a a' x) (c : ℝ≥0) : is_nonpositive_on_special_set (x ⊞₂ c • a) ∧ is_nonpositive_on_special_set (x ⊞₂ c • a') := by
  have h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a' a := (add2_comm a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := orthogonal_complement_projection_zero h ha ha' hp
  · rw [additive_on_probabilistic_independence_bounds h (filter_map_of_rel_and_mem h hk) (filter_map_of_rel_and_mem h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [additive_on_probabilistic_independence_bounds h' (filter_map_of_rel_and_mem h hk).symm (filter_map_of_rel_and_mem h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem swap_sum_components {B : partition_block} {x witt_index_inr_inr_inr_inl : W.M.F} (hx : is_nonpositive_on_special_set x ∧ B.is_pull_family x) (hxc : is_nonpositive_on_special_set witt_index_inr_inr_inr_inl ∧ B.is_pull_family witt_index_inr_inr_inr_inl) (h : x ⊞₂ witt_index_inr_inr_inr_inl = B.top W) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) ∧ is_nonpositive_on_special_set (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) ∧ B.is_pull_family (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) ∧
    ∀ u, B.is_pull_family u → (step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) u ↔ inner_product_form u (B.top W) ≤ inner_product_form u x + inner_product_form u witt_index_inr_inr_inr_inl) := by
  have H_dominates_image : B.tag_negate W ⊞₂ B.top W = 0 := (add2_comm _ _).trans B.H_dominates_image
  have par : ∀ u : W.M.F, B.is_pull_family u → sieve_parameter_conditions (B.tag_negate W) (B.top W) u := fun u hu =>
    (filter_map_of_rel_and_mem B.H_dominates_image (partition_block.implies_top_relation hu)).symm
  have f_h_orthogonality_nonzero_coeff : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x (witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) := by
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← sieve_parameter_conditions.shift_assoc H_dominates_image (par x hx.2) (par witt_index_inr_inr_inr_inl hxc.2), h]
    exact B.H_dominates_image
  refine ⟨f_h_orthogonality_nonzero_coeff, ?_, (ball_nonempty_closed B).1.box _ hxc.2 _ B.top_and.2, fun u hu => ?_⟩
  · simpa using (orthogonal_complement_add_preserves_norm B.H_dominates_image ⟨B.phi_satisfies_property.1, B.top_and.1.fixes_implies_periodic⟩ ⟨B.phi_satisfies_property.2, B.top_and.2.fixes_implies_periodic⟩ hxc.1
      (partition_block.implies_top_relation hxc.2) 1).2
  · have h₁ := inner_add_le_right u x witt_index_inr_inr_inr_inl
    have h₂ : inner_product_form u (B.tag_negate W) + inner_product_form u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [f_h_orthogonality_nonzero_coeff.step_decomposition_iff, sieve_parameter_conditions.inner_add_le_right H_dominates_image (par witt_index_inr_inr_inr_inl hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem zero_norm_implies_norm_one (h : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product W.F) {x : W.M.F} (hx : x.step_mean = 0) : is_nonpositive_on_special_set x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.approximable_set_matroid_filtration_valuation W.step_family Unit := fun S =>
    admissible_structure_entropy_decomposition_determinant.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.shift_by_neg_mean.bounded_shift p.step_mean := by rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, neg_add_cancel, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
  rw [e, W.invariant_element_is_zero h dense p hp, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, hx, inner_zero_left_normed_cone_structure_2, mul_zero, add_zero]

end entropy_decomposition_determinant.probabilistic_independence_bounds
