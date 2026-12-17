module

public import Proofs.jacobian_normalization_convergence
import Proofs.finsum_manipulation_lemmas
import Proofs.divisor_density_filter

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space divisor_weight_renamings
set_option warn.classDefReducibility false
universe u

section boundedness_implies_weighted_bound_for_all_models
variable (P : valuation_model_structure_entropy_decomposition_determinant) {f : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hf : is_upper_bound_valuation path_x.is_admissible_path_admissible_path_inner_product P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v) (β : κ → ℝ)
include hf boolean_component_weight

private theorem disjoint_support_perturbation_bound {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {a b : κ → path_x pair_index_type_entropy_decomposition_determinant}
    (ha : ∀ i, (a i).is_valid_path I) (hb : ∀ i, (b i).is_valid_path I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).is_admissible_path_admissible_path_inner_product := fun i => ⟨I, ha i⟩
  have det_intersection_formula : ∀ i, ((a i).add (b i)).is_admissible_path_admissible_path_inner_product := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, dist_self_add_eq_norm, (P.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.le_supr_of_le_singleton is_closed_entropy_decomposition_determinant_3 P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨det_intersection_formula, boolean_component_weight⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.pairing_bound_from_hypothesis is_closed_entropy_decomposition_determinant_3 P.model (det_intersection_formula i) (plus i)
  · refine (hf.le_supr_of_le_singleton is_closed_entropy_decomposition_determinant_3 P.model ⟨v, a, β⟩ _ ⟨plus, boolean_component_weight⟩ det_intersection_formula).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.pairing_bound_from_hypothesis is_closed_entropy_decomposition_determinant_3 P.model (plus i) (det_intersection_formula i)

private theorem embedding_comparison_bound {m : ℕ} {I : Fin m → Finset pair_index_type_entropy_decomposition_determinant} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : decomposition_data_divisor_weight_renamings I A) (𝓖 : decomposition_data_divisor_weight_renamings I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ i j, (x i j).is_valid_path (I j))
    (total : ∀ i, (𝓕.frame_sum 𝓕.s (x i)).norm = (𝓖.frame_sum 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.frame_sum 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.frame_sum 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.frame_sum (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, multi_poly_index_map, hg⟩ := 𝓕.renaming_exists_move 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.frame_sum_support (hx i) ht
  have h_valid_index := fun i => 𝓖.frame_sum_support (hx i) mem
  have off := fun i => 𝓕.frame_sum_support (hx i) (Finset.sdiff_subset (t := t))
  have character_orthogonality_2 := fun i => 𝓖.frame_sum_support (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.frame_sum (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.frame_sum t (x i), β⟩ := by
    simpa only [zeta_function_structure.map_tuples, fun i => hg (x i) (hx i)] using
      hf.f_is_additive.move ⟨v, fun i => 𝓕.frame_sum t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, boolean_component_weight⟩ multi_poly_index_map
  have lower_step_map : ∀ i, (𝓖.frame_sum (𝓖.s \ t.image e) (x i)).norm = (𝓕.frame_sum (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.frame_sum_additivity ht, 𝓖.frame_sum_additivity mem] at sq
    rw [path_x.norm_add_disjoint_pythagorean (on i) (off i) (𝓕.frame_blocks_disjoint ht),
      path_x.norm_add_disjoint_pythagorean (h_valid_index i) (character_orthogonality_2 i) (𝓖.frame_blocks_disjoint mem), ← hg (x i) (hx i),
      path_x.is_admissible_path_admissible_path_inner_product.norm_perm_invariant_admissible_path_inner_product_2 ⟨_, on i⟩ multi_poly_index_map, add_right_inj] at sq
    exact (sq_eq_sq₀ (path_x.norm_nonneg_admissible_path_inner_product_2 _) (path_x.norm_nonneg_admissible_path_inner_product_2 _)).1 sq.symm
  have left := disjoint_support_perturbation_bound P hf boolean_component_weight β (𝓕.frame_blocks_disjoint ht) on off
  have right := disjoint_support_perturbation_bound P hf boolean_component_weight β (𝓖.frame_blocks_disjoint mem) h_valid_index character_orthogonality_2
  simp only [← 𝓕.frame_sum_additivity ht, ← 𝓖.frame_sum_additivity mem, matched, lower_step_map] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.frame_sum 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.frame_sum t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.frame_sum 𝓖.s (x i), β⟩)]

omit hf boolean_component_weight in
private theorem tail_weighted_norm_bound {m : ℕ} {W : weighted_finset_structure} (c : decomposition_data_entropy_decomposition_determinant m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ j, (x j).is_valid_path (c.I j)) :
    ((curried_module W c).frame_sum ((curried_module W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have lower_step_map : ((curried_module W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [curried_module]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(curried_module W c).frame_sum_norm_sq_frame_sum_constructions_2 hx Finset.sdiff_subset, lower_step_map, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [curried_module, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem product_vs_sum_approximation_bound {m : ℕ} {W : weighted_finset_structure} (c : decomposition_data_entropy_decomposition_determinant m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, approximation_data_divisor_weight_renamings W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant}
    (hx : ∀ i j, (x i j).is_valid_path (c.I j)) :
    |f ⟨v, fun i => W.frame_sum (c.pow (x i)), β⟩ - f ⟨v, fun i => W.frame_sum (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := embedding_comparison_bound P hf boolean_component_weight β (curried_module W c) (delta_family W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [sigma_frame_sum_eq W c (hx _), product_frame_sum_eq W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact tail_weighted_norm_bound c hδ (fun j => (h j).lower_step_map) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← sigma_frame_sum_eq W c (hx i), ← product_frame_sum_eq W c (hx i), W.isometry_preserves_norm_entropy_decomposition_determinant (c.pow_and_list_preserve_property (hx i)).1,
      W.isometry_preserves_norm_entropy_decomposition_determinant (c.pow_and_list_preserve_property (hx i)).2, c.pow_norm_eq_list_norm (hx i)]
end boundedness_implies_weighted_bound_for_all_models

private theorem limit_function_is_well_behaved (P : valuation_model_structure_entropy_decomposition_determinant) {f f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant} (hf : is_upper_bound_valuation path_x.is_admissible_path_admissible_path_inner_product P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ),
      s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product → Tendsto (fun i => f (s.map_tuples (product_eval i).frame_sum)) l (𝓝 (f' s))) : jacobian_polynomial_compatibility f' := by
  intro m c ρ κ _ _ _ v x β boolean_component_weight hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.pow_and_list_preserve_property (hx i)).1, boolean_component_weight⟩).sub
    (lim ⟨v, fun i => path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)), β⟩ ⟨fun i => (c.pow_and_list_preserve_property (hx i)).2, boolean_component_weight⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => approximation_exists_eventually_divisor_weight_renamings (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => product_vs_sum_approximation_bound P hf boolean_component_weight β c hδ.le h hx
  have h_tendsto_inv : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto h_tendsto_inv (eventually_mem_nhdsWithin.mono small)))

theorem ultrafilter_convergence_existence : ∃ W : ℕ → weighted_finset_structure, weighted_finset_structure.approximation_conditions_one_point_action_gl_transform W ∧ ∀ (P : valuation_model_structure_entropy_decomposition_determinant) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.convergence_property_convolution_measure_ultrafilter_convergence W 𝒰 J Δ → jacobian_polynomial_compatibility J ∧ ∀ ℓ, ℓ.Prime → jacobian_polynomial_compatibility (Δ ℓ) :=
  ⟨product_eval, weighted_set_property, fun P _ _ _ h𝒰 lim => ⟨limit_function_is_well_behaved P P.model.derivative_region h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => limit_function_is_well_behaved P (P.model.prime_power_valuation_bound hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end entropy_decomposition_determinant
