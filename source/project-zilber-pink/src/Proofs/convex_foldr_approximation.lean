module

public import Proofs.independent_poly_bilinear
public import Proofs.additive_comb_sieve
public import Proofs.probabilistic_independence_bounds_6
public import Proofs.finset_sum_pair_ops
public import Proofs.disjoint_extension_existence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

theorem foldr_preserves_convex_set {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {K : Set X} (hK : convex_cone_with_addition K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons j l ih => exact hK.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem pairwise_disjoint_foldr_pythagorean {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [DecidableEq σ] (L : σ → Finset pair_index_type_entropy_decomposition_determinant) (y b : σ → A.M.F)
    (hy : ∀ k, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (L k) (y k)) (hb : ∀ k, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (L k) (b k)) (hy0 : ∀ k, (y k).step_mean = 0)
    (corollary_Q : ∀ k, (b k).step_mean = 0) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (L a) (L c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (L j) (l.toFinset.biUnion L) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → A.M.F, (∀ k, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (L k) (u k)) →
        (partition_block.image_finset_under_embedding_dense_module_evaluation (L j)).bounded_prime_predicate A.toadmissible_structure_entropy_decomposition_determinant ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu => by
      show all_steps_in_complement_family _ (L j) ((1 : equiv_relabeling_as_monodromy_matrix)⁻¹ • (l.map u).foldr (· ⊞₂ ·) 0)
      rw [inv_one, one_smul]
      exact renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class (foldr_preserves_convex_set (indexed_fixed_set_nonempty_closed _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem L (List.mem_toFinset.mpr hk))) hjl
    have hK : convex_cone_with_addition {x : A.M.F | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (L j) x ∧ x.step_mean = 0} :=
      ⟨⟨(indexed_fixed_set_nonempty_closed _).1.zero, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩, fun c u hu => ⟨(indexed_fixed_set_nonempty_closed _).1.smul c u hu.1, by
        rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hu.2, mul_zero]⟩, fun u hu v boolean_component_weight => ⟨(indexed_fixed_set_nonempty_closed _).1.box u hu.1 v boolean_component_weight.1, by
        rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hu.2, boolean_component_weight.2, add_zero]⟩⟩
    have h := (pythagorean_set_decomposition (B := partition_block.image_finset_under_embedding_dense_module_evaluation (L j)) hK (fun x hx => ⟨zero_norm_implies_special_property hx.2, modular_pair_constructions.membership_iff_modular_pair_constructions.mpr hx.1⟩)
      (x := y j) (x' := b j) ⟨hy j, hy0 j⟩ ⟨hb j, corollary_Q j⟩ (hon y hy) (hon b hb)).1
    rw [h, ih hp.2]

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem approximation_with_independence_field_galois_approximation {Γ type_2 : Type} [Fintype Γ] [Fintype type_2] (param_index_for_constant : (saturation_set → Γ) → w.A.M.F) (h_diag_eq_pow : Eqv param_index_for_constant)
    (h_ring_int_ne_zero : ∀ X, proper_analytic_action_data X → (param_index_for_constant X).step_mean = 0) {R D ε' : ℝ}
    (hy₀ : ∀ X, proper_analytic_action_data X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (param_index_for_constant X) ≤ ε')
    {N : ℕ} (hN : 1 ≤ N) (is_bounded_element_bounded_integer_matrix_constructions : Fin N → saturation_set → Γ) (h_matrix_map : Fin N → saturation_set → type_2)
    (hU : proper_analytic_action_data fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω))
    (I : Fin N → Finset pair_index_type_entropy_decomposition_determinant) (hIn : ∀ i, DependsOn (pair_height_add (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (I i : Set pair_index_type_entropy_decomposition_determinant))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.A.M.F, (∀ i, IsRat w.d (y i) R D) ∧ (∀ i, dist (y i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ ε') ∧
      dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ε' ∧
      ∀ i j, i ≠ j → ∀ u : w.A.M.F, stabilizer_of_coloring (pair_height_add (is_bounded_element_bounded_integer_matrix_constructions j) (h_matrix_map j)) u → fin_sum_inclusion (y i) u = 0 := by
  classical
  obtain ⟨h_indep_subset_3, -⟩ := (indep_pi_iff (E := fun i => pair_height_add (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))).mp hU
  have h_det_unit : ∀ i, proper_analytic_action_data (is_bounded_element_bounded_integer_matrix_constructions i) := fun i => (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset_3 i)).1
  have h_deriv_continuous : ∀ i, DependsOn (is_bounded_element_bounded_integer_matrix_constructions i) (I i : Set pair_index_type_entropy_decomposition_determinant) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose y0_in_domain_X h_residual h_residual_prop using fun i => hy₀ (is_bounded_element_bounded_integer_matrix_constructions i) (h_det_unit i)
  choose K hK using fun i => exists_finite_support_decomposition (h_residual i).fin
  obtain ⟨g, J, gj_nonneg, h_period_domain_exists⟩ := disjoint_extension_existence Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have h_ideal_power_bound : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (gj_nonneg i (Finset.mem_univ i)).2).2).mono_right (h_ideal_power_bound j)
  have h_nonneg_product_32 : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have h_aeval_eq_13 : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (gj_nonneg i (Finset.mem_univ i)).1.renaming.1
  have h_reindex_fixes : ∀ i, loc_action (g i) (is_bounded_element_bounded_integer_matrix_constructions i) = is_bounded_element_bounded_integer_matrix_constructions i := fun i => Renaming.renaming_fixes_independent_probabilistic_independence_bounds (h_aeval_eq_13 i) (h_nonneg_product_32 i) (h_deriv_continuous i)
  have hBg : ∀ i, g i • param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) = param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) := fun i => by rw [h_diag_eq_pow (g i) (is_bounded_element_bounded_integer_matrix_constructions i) (h_det_unit i), h_reindex_fixes i]
  have hyL : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I i ∪ J i) (g i • y0_in_domain_X i) := fun i =>
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (gj_nonneg i (Finset.mem_univ i)).1 (h_nonneg_product_32 i).symm
  have h_alg_indep_basis : ∀ i, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I i ∪ J i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) := fun i =>
    (h_diag_eq_pow.span_implies (h_det_unit i)).indep_implies_determined ((h_deriv_continuous i).mono (by exact_mod_cast Finset.subset_union_left))
  have h_reg_cond : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, h_period_domain_exists i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have h_directed : ∀ i, dist (g i • y0_in_domain_X i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact h_residual_prop i
  refine ⟨fun i => g i • y0_in_domain_X i, fun i => IsRat.g w.f_prime_additive (h_residual i) (g i), h_directed, ?_, ?_⟩
  · have hsq := pairwise_disjoint_foldr_pythagorean (fun i => I i ∪ J i) (fun i => g i • y0_in_domain_X i) (fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) hyL h_alg_indep_basis
      (fun i => (IsRat.g w.f_prime_additive (h_residual i) (g i)).mean) (fun i => h_ring_int_ne_zero _ (h_det_unit i)) Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_reg_cond hac)
    have hs : (Finset.univ.toList.map fun k => dist (g k • y0_in_domain_X k) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [Finset.sum_map_toList (s := Finset.univ) (f := fun k => dist (g k • y0_in_domain_X k) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions k)) ^ 2)]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ dist_nonneg (h_directed i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_directed ⟨0, hN⟩)
    have h2 : dist (span_of_finset_pairwise Finset.univ fun i => g i • y0_in_domain_X i) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (span_of_finset_pairwise Finset.univ fun i => g i • y0_in_domain_X i) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ^ 2 = _
        from hsq) ▸ hs
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  · intro i j hij u hu
    exact inner_disjoint_support_zero ((h_reg_cond hij).mono_right Finset.subset_union_left) (zero_norm_implies_special_property (IsRat.g w.f_prime_additive (h_residual i) (g i)).mean)
      (hyL i) (hu.indep_implies_determined (hIn j))

end additive_combinatorics_sieve
