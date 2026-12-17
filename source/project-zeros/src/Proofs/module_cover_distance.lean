module
public import Proofs.indep_bilinear_inequality
public import Proofs.rational_approx_sum_2
public import Proofs.quotient_seminorm_projection
public import Proofs.field_ext_coprime_decomposition
public import Proofs.projection_contraction_props
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.finset_sum_pair_ops
public import Proofs.disjoint_extension_existence
public import Proofs.convex_foldr_approximation

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace module_cover_support_distance

theorem span_monotone_in_submodule_span_decomposition_and_domain_preservation {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem exists_finite_support_decomposition (h : Ext L) {y : h.W.M.F} (hy : h.finite_step_range_condition y) : ∃ I : Finset pair_index_type_entropy_decomposition_determinant, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y := by
  classical
  let f : h.W.M.Sub Unit → Finset pair_index_type_entropy_decomposition_determinant := fun S =>
    if hS : h.W.sub_module_closure_inductive S then (exists_finite_index_realization (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, step_in_sub_implies_predicate fun t => finite_strict_complete_distance.cover_membership_implies_cover_op ?_⟩
  have hw : h.W.sub_module_closure_inductive (y.step t) := hy.2 t
  have hf : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, dif_pos hw]; exact (exists_finite_index_realization (W := h.W) hw).choose_spec
  exact span_monotone_in_submodule_span_decomposition_and_domain_preservation (membership_monotone_in_index_probabilistic_independence_bounds (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem orthogonality_of_special_elements (h : Ext L) {a : h.W.M.F} (ha : is_nonpositive_on_special_set a) (c : h.W.M.F) : inner_product_form (proj_onto_set a) (proj_onto_set c) = 0 := by
  rw [← h.quotient_map_preserves_seminorm_on_positive a (proj_onto_set c) (h.quotient_map_is_additive_and_homogeneous c c 0 1).1]
  exact (h.zero_iff_projection_zero a).1 ha _ (h.quotient_map_is_additive_and_homogeneous c c 0 1).1

theorem pythagorean_distance_on_disjoint_supports_module_cover_support_distance (h : Ext L) {I J : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I J) {x x' u u' : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x') (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J u) (hu' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J u') (hN : is_nonpositive_on_special_set x) (hN' : is_nonpositive_on_special_set x') :
    dist (x ⊞₂ u) (x' ⊞₂ u') ^ 2 = dist x x' ^ 2 + dist u u' ^ 2 := by
  have e1 := (h.field_ext_cross_interaction I J hIJ x x u u hx hx hu hu).2.2
  have e2 := (h.field_ext_cross_interaction I J hIJ x' x' u' u' hx' hx' hu' hu').2.2
  have eval_rename_sum_inr_eq_aeval_map := (h.field_ext_cross_interaction I J hIJ x x' u u' hx hx' hu hu').2.2
  simp only [orthogonality_of_special_elements h hN, orthogonality_of_special_elements h hN', add_zero] at e1 e2 eval_rename_sum_inr_eq_aeval_map
  rw [dist_sq_expansion_normed_cone_structure (x ⊞₂ u), dist_sq_expansion_normed_cone_structure x x', dist_sq_expansion_normed_cone_structure u u', ← norm_sq_eq_sq_norm (x ⊞₂ u), ← norm_sq_eq_sq_norm (x' ⊞₂ u'),
    ← norm_sq_eq_sq_norm x, ← norm_sq_eq_sq_norm x', ← norm_sq_eq_sq_norm u, ← norm_sq_eq_sq_norm u', e1, e2, eval_rename_sum_inr_eq_aeval_map]
  ring

theorem foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

end module_cover_support_distance

theorem pairwise_disjoint_foldr_pythagorean {h : masking_structure L} {σ : Type} [DecidableEq σ] (index_pair_type_circuit_complexity_encoding : σ → Finset pair_index_type_entropy_decomposition_determinant) (y b : σ → h.W.M.F)
    (hy : ∀ k, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (index_pair_type_circuit_complexity_encoding k) (y k)) (hb : ∀ k, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (index_pair_type_circuit_complexity_encoding k) (b k)) (hy0 : ∀ k, is_nonpositive_on_special_set (y k))
    (corollary_Q : ∀ k, is_nonpositive_on_special_set (b k)) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (index_pair_type_circuit_complexity_encoding a) (index_pair_type_circuit_complexity_encoding c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (index_pair_type_circuit_complexity_encoding j) (l.toFinset.biUnion index_pair_type_circuit_complexity_encoding) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → h.W.M.F, (∀ k, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (index_pair_type_circuit_complexity_encoding k) (u k)) →
        renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (l.toFinset.biUnion index_pair_type_circuit_complexity_encoding) ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu =>
      additive_combinatorics_sieve.foldr_preserves_convex_set (indexed_fixed_set_nonempty_closed _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem index_pair_type_circuit_complexity_encoding (List.mem_toFinset.mpr hk))
    rw [← ih hp.2]
    exact module_cover_support_distance.pythagorean_distance_on_disjoint_supports_module_cover_support_distance h.toExt hjl (hy j) (hb j) (hon y hy) (hon b hb) (hy0 j) (corollary_Q j)

variable (w : main_construction_data_additive_combinatorics_sieve L)

theorem approximation_with_independence_field_galois_approximation {Γ type_2 : Type} [Fintype Γ] [Fintype type_2] (param_index_for_constant : (product_finite_type → Γ) → w.W.M.F) (h_diag_eq_pow : Eqv param_index_for_constant)
    (h_ring_int_ne_zero : ∀ X, uniform_random_variable X → is_nonpositive_on_special_set (param_index_for_constant X)) {R D ε' δ : ℝ}
    (hy₀ : ∀ X, uniform_random_variable X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (param_index_for_constant X) ≤ ε' ∧ norm_from_origin (proj_onto_set y₀) ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) (is_bounded_element_bounded_integer_matrix_constructions : Fin N → product_finite_type → Γ) (h_matrix_map : Fin N → product_finite_type → type_2)
    (hU : uniform_random_variable fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω))
    (I : Fin N → Finset pair_index_type_entropy_decomposition_determinant) (hIn : ∀ i, DependsOn (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (I i : Set pair_index_type_entropy_decomposition_determinant))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.W.M.F, (∀ i, w.IsRat (y i) R D) ∧ (∀ i, dist (y i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ ε') ∧
      (∀ i, norm_from_origin (proj_onto_set (y i)) ≤ δ) ∧
      dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ε' + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, is_nonpositive_on_special_set u → stabilizer_of_coloring (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions j) (h_matrix_map j)) u → inner_product_form (y i) u = 0 := by
  classical
  obtain ⟨h_indep_subset, -⟩ := (indep_pi_iff (E := fun i => shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))).mp hU
  have h_det_unit : ∀ i, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions i) := fun i => (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset i)).1
  have h_deriv_continuous : ∀ i, DependsOn (is_bounded_element_bounded_integer_matrix_constructions i) (I i : Set pair_index_type_entropy_decomposition_determinant) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose residual_vector h_residual h_residual_prop h_residual_vector using fun i => hy₀ (is_bounded_element_bounded_integer_matrix_constructions i) (h_det_unit i)
  choose K hK using fun i => module_cover_support_distance.exists_finite_support_decomposition w.toExt (h_residual i).fin
  obtain ⟨g, J, gj_nonneg, h_period_domain_exists⟩ := disjoint_extension_existence Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have h_ideal_power_bound : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (gj_nonneg i (Finset.mem_univ i)).2).2).mono_right (h_ideal_power_bound j)
  have h_nonneg_product_37 : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have h_aeval_eq_5 : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (gj_nonneg i (Finset.mem_univ i)).1.renaming.1
  have h_reindex_fixes : ∀ i, loc_action (g i) (is_bounded_element_bounded_integer_matrix_constructions i) = is_bounded_element_bounded_integer_matrix_constructions i := fun i => Renaming.renaming_fixes_independent_probabilistic_independence_bounds (h_aeval_eq_5 i) (h_nonneg_product_37 i) (h_deriv_continuous i)
  have hBg : ∀ i, g i • param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) = param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) := fun i => by rw [h_diag_eq_pow (g i) (is_bounded_element_bounded_integer_matrix_constructions i) (h_det_unit i), h_reindex_fixes i]
  have hyL : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I i ∪ J i) (g i • residual_vector i) := fun i =>
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (gj_nonneg i (Finset.mem_univ i)).1 (h_nonneg_product_37 i).symm
  have h_alg_indep_basis : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I i ∪ J i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) := fun i =>
    (h_diag_eq_pow.span_implies (h_det_unit i)).indep_implies_determined ((h_deriv_continuous i).mono (by exact_mod_cast Finset.subset_union_left))
  have h_reg_cond : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, h_period_domain_exists i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have h_directed : ∀ i, dist (g i • residual_vector i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact h_residual_prop i
  have hyp : ∀ i, proj_onto_set (g i • residual_vector i) = proj_onto_set (residual_vector i) := fun i => (projection_idempotent_invariant (g i) (residual_vector i)).1
  have hB0 : ∀ i, is_nonpositive_on_special_set (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) := fun i => h_ring_int_ne_zero _ (h_det_unit i)
  have log_sum_eq : ∀ f : Fin N → ℝ, ((Finset.univ.toList).map f).sum = ∑ i, f i := fun f => Finset.sum_map_toList _ _
  refine ⟨fun i => g i • residual_vector i, fun i => main_construction_data_additive_combinatorics_sieve.IsRat.g w (h_residual i) (g i), h_directed, fun i => (hyp i) ▸ h_residual_vector i, ?_, ?_⟩
  · have h1 : dist (span_of_finset_pairwise Finset.univ fun i => g i • residual_vector i) (span_of_finset_pairwise Finset.univ fun i => w.frobenius_power_apply (g i • residual_vector i)) ≤
        N * δ := by
      refine (module_cover_support_distance.foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity _ _ _).trans ?_
      rw [log_sum_eq]
      have : ∀ i, dist (g i • residual_vector i) (w.frobenius_power_apply (g i • residual_vector i)) ≤ δ := fun i => by
        rw [dist_comm, (w.orthogonal_decomposition_properties_field_ext_galois_submodule (g i • residual_vector i)).2.2, hyp i]; exact h_residual_vector i
      calc ∑ i, dist (g i • residual_vector i) (w.frobenius_power_apply (g i • residual_vector i)) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
        _ = N * δ := by simp
    have hsq := pairwise_disjoint_foldr_pythagorean (h := w.tomasking_structure) (fun i => I i ∪ J i) (fun i => w.frobenius_power_apply (g i • residual_vector i))
      (fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) (fun i => (w.projection_preserves_membership (g i • residual_vector i) (I i ∪ J i) (is_bounded_element_bounded_integer_matrix_constructions i)).1 (hyL i)) h_alg_indep_basis
      (fun i => (w.orthogonal_decomposition_properties_field_ext_galois_submodule (g i • residual_vector i)).1) hB0 Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_reg_cond hac)
    have hrd : ∀ i, dist (w.frobenius_power_apply (g i • residual_vector i)) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ ε' := fun i => by
      calc dist (w.frobenius_power_apply (g i • residual_vector i)) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) = dist (w.frobenius_power_apply (g i • residual_vector i)) (w.frobenius_power_apply (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i))) := by
            rw [w.projection_fixes_nilpotent _ (hB0 i)]
        _ ≤ dist (g i • residual_vector i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) := w.projection_contractive_field_ext_galois_submodule _ _
        _ ≤ ε' := h_directed i
    have hs : (Finset.univ.toList.map fun k => dist (w.frobenius_power_apply (g k • residual_vector k)) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [log_sum_eq]
      calc ∑ i, dist (w.frobenius_power_apply (g i • residual_vector i)) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ^ 2 ≤ ∑ _i : Fin N, ε' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hrd i) 2
        _ = N * ε' ^ 2 := by simp
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_directed ⟨0, hN⟩)
    have dist_sq_le_bound : dist (span_of_finset_pairwise Finset.univ fun i => w.frobenius_power_apply (g i • residual_vector i)) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (span_of_finset_pairwise Finset.univ fun i => w.frobenius_power_apply (g i • residual_vector i)) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ^ 2 = _
        from hsq) ▸ hs
    have h2 := abs_le_of_sq_le_sq' dist_sq_le_bound (by positivity) |>.2
    linarith [dist_triangle (span_of_finset_pairwise Finset.univ fun i => g i • residual_vector i)
      (span_of_finset_pairwise Finset.univ fun i => w.frobenius_power_apply (g i • residual_vector i)) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i))]
  · intro i j hij u hu hfix
    have m_log_q_le_k : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I j) u := hfix.indep_implies_determined (hIn j)
    have hd : Disjoint (I i ∪ J i) (I j) := (h_reg_cond hij).mono_right Finset.subset_union_left
    rw [(w.field_ext_cross_interaction (I i ∪ J i) (I j) hd (g i • residual_vector i) 0 u 0 (hyL i) (indexed_fixed_set_nonempty_closed _).1.zero m_log_q_le_k
      (indexed_fixed_set_nonempty_closed _).1.zero).2.1, inner_symm_normed_cone_structure (proj_onto_set (g i • residual_vector i)) (proj_onto_set u)]
    exact module_cover_support_distance.orthogonality_of_special_elements w.toExt hu _

end additive_combinatorics_sieve.Field.field_galois_approximation
