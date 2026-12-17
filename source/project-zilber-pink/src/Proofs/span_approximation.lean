module
public import Proofs.fixed_submodule_decomposition
public import Proofs.witt_vector_rat_approx
public import Proofs.vojta_integral_functional
public import Proofs.near_identity_matrix
public import Proofs.generated_sublattice_closure
public import Proofs.bounded_step_support
public import Proofs.sum_eval_submodule
public import Proofs.step_bound_product
public import Proofs.probability_rename_factorization
public import Proofs.setoid_kernel_lattice
public import Proofs.renaming_dependent_functions
public import Proofs.convex_cone_partial_sums
public import Proofs.joint_measure_shifts
public import Proofs.distinguished_subset_steps
public import Proofs.projection_orth_decomp
public import Proofs.submodule_lattice_preserve

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace span_decomposition_and_domain_preservation
open entropy_decomposition_determinant

theorem span_monotone_in_submodule_span_decomposition_and_domain_preservation {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive U ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem span_preserved_under_hom {R : Type} [CommRing R] {M N : matroid_structure_entropy_decomposition_determinant_4 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive U ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.eval_map_commutes_group_action_estimates]; exact .map t ha
  | comap t _ hb => rw [φ.reindex_t_app]; exact .comap t hb

theorem exists_group_element_satisfying_dual_pair (I : Finset pair_index_type_entropy_decomposition_determinant) : ∀ (k : ℕ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant),
    ∃ (g : Fin k → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (J : Fin k → Finset pair_index_type_entropy_decomposition_determinant),
      (∀ j, ∃ I', I ⊆ I' ∧ (submodule_family_from_aux I').move (g j).1 = submodule_family_from_aux (J j) ∧ (identity_lift_in_equivalence_class I').move (g j).1 = identity_lift_in_equivalence_class (J j)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ j, Disjoint (J j) I₀
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, I₀ => by
    obtain ⟨g, J, hm, hd, h0⟩ := exists_group_element_satisfying_dual_pair I k I₀
    obtain ⟨I', g', hdisj, -, hf, ho⟩ :=
      entropy_decomposition_determinant.renaming_invariance_probability.disjoint_rename_move (I ∪ I₀ ∪ Finset.univ.biUnion J)
    have left_kernel_of_one_minus_eps : ∀ j, Disjoint (J j) I' := fun j =>
      Finset.disjoint_of_subset_left
        ((Finset.subset_biUnion_of_mem J (Finset.mem_univ j)).trans Finset.subset_union_right) hdisj
    refine ⟨Fin.snoc (α := fun _ => exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) g g', Fin.snoc (α := fun _ => Finset pair_index_type_entropy_decomposition_determinant) J I', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ⟨_, Finset.subset_union_left.trans Finset.subset_union_left, by simpa using hf,
          by simpa using ho⟩
      · simpa using hm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (left_kernel_of_one_minus_eps j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using left_kernel_of_one_minus_eps i
        | cast j =>
          simpa using hd i j (fun e => hij (by rw [e]))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using (Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_left) hdisj).symm
      · simpa using h0 j

theorem additive_map_preserves_sum {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (f : X → ℝ) (h0 : f 0 = 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (span_of_finset_pairwise s u) = ∑ i ∈ s, f (u i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList s (fun i => f (u i))]
  generalize s.toList = l
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, bound_add_diophantine_approximation_bounds_7, ih]

theorem step_preserves_domain {L' : Type} [valued_complete_lattice L'] {D : Set L'} (hD : distinguished_subset D) {S : L'} (hS : S ∈ D) (t : ℝ) :
    (step_function_structure_entropy_decomposition_determinant.lift_equiv S).step t ∈ D := by
  rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value]
  split_ifs
  exacts [hD.top, hS, hD.bot]

theorem step_preserves_domain_finite_family {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)
    {D : Set (h.W.M.Sub Unit)} (hD : distinguished_subset D) {k : ℕ} (u : Fin k → h.W.M.F)
    (hu : ∀ j t, (u j).step t ∈ D) (t : ℝ) : (span_of_finset_pairwise Finset.univ u).step t ∈ D := by
  have hc : convex_cone_with_addition {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨fun t => hD.zero_step_in_distinguished_subset t, fun c y hy => hD.smul_step_eq_apply c hy, fun x hx y hy => hD.add_step_in_D hx hy⟩
  exact (hc.span_of_finset_pairwise (fun j _ => hu j)) t

end span_decomposition_and_domain_preservation

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem exists_uniform_bound_decomposition {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.is_fixed_decomposition k A) :
    ∃ supported_by_K_only : ℝ, ∀ I₀ : Finset pair_index_type_entropy_decomposition_determinant, ∃ (T : Fin k → h.W.M.Sub Unit) (J : Fin k → Finset pair_index_type_entropy_decomposition_determinant),
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (∀ j, Disjoint (J j) I₀) ∧
      ∀ j, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F (J j)) Unit (T j) ∧
        valued_lattice.D1_lt_d (T j) (A j) ≤ 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) ∧ -h.normalized_degree (T j) ≤ supported_by_K_only := by
  have hε : (0 : ℝ) < 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    positivity
  choose spec_condition_a h_valuation_subring h_valuation_bound_16 using fun j => h.dense Unit (A j) _ hε
  choose I hI using fun j => exists_finite_index_realization (W := h.W) (h_valuation_subring j)
  refine ⟨∑ j, |h.normalized_degree (spec_condition_a j)|, fun I₀ => ?_⟩
  obtain ⟨g, J, hm, hdisj, h0⟩ := span_decomposition_and_domain_preservation.exists_group_element_satisfying_dual_pair (Finset.univ.biUnion I) k I₀
  refine ⟨fun j => (h.W.act.hom (g j)).app Unit (spec_condition_a j), J, hdisj, h0, fun j => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨I', h_param, hf, ho⟩ := hm j
    refine span_decomposition_and_domain_preservation.span_preserved_under_hom _ (fun S hS => membership_preserved_under_move hf ho hS) ?_
    exact span_decomposition_and_domain_preservation.span_monotone_in_submodule_span_decomposition_and_domain_preservation
      (membership_monotone_in_index_probabilistic_independence_bounds ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans h_param)) (hI j)
  · have hfix := hA.fixed j (g j)
    calc valued_lattice.D1_lt_d ((h.W.act.hom (g j)).app Unit (spec_condition_a j)) (A j)
        = valued_lattice.D1_lt_d ((h.W.act.hom (g j)).app Unit (spec_condition_a j)) ((h.W.act.hom (g j)).app Unit (A j)) := by
          rw [hfix]
      _ ≤ valued_lattice.D1_lt_d (spec_condition_a j) (A j) :=
          valued_lattice.sub_map_inequality (OrderHomClass.mono _)
            (fun a => by rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]; exact h.W.log_bound_invariant _ _ _) _ _
      _ = valued_lattice.D1_lt_d (A j) (spec_condition_a j) := valued_lattice.dist_comm_modular_lattice_metric_3 _ _
      _ ≤ _ := (h_valuation_bound_16 j).le
  · have total_coeff_degree : h.normalized_degree ((h.W.act.hom (g j)).app Unit (spec_condition_a j)) = h.normalized_degree (spec_condition_a j) := by
      simp only [Ext.normalized_degree]
      rw [h.equiv_invariant_under_linear_map, h.deg.act _ _ (h.free_implies_ext_free _ (h_valuation_subring j))]
    rw [total_coeff_degree]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |h.normalized_degree (spec_condition_a i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

theorem exists_approximation_with_bound_field_ext_galois_submodule : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset pair_index_type_entropy_decomposition_determinant), x.step_mean = 0 →
    ∃ (φ : h.W.M.F) (J : Finset pair_index_type_entropy_decomposition_determinant), h.finite_step_range_condition φ ∧ φ.step_mean = 0 ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J φ ∧ Disjoint J I₀ ∧
      step_function_threshold_probabilistic_independence_bounds φ (8 * (Fintype.card h.D : ℝ) ^ 2 * p_adic_norm_formula (proj_onto_set x)) ∧ is_nonpositive_on_special_set (x ⊞₂ φ) ∧
      h.conductor_sum φ ≤ c * p_adic_norm_formula (proj_onto_set x) := by
  classical
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    exact_mod_cast this
  generalize hd : (Fintype.card h.D : ℝ) = d at moller_column_decomposition ⊢
  have moller_character_formula : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.maximal_orthogonal_family_exists
  have factorial_divisibility_preservation : (k : ℝ) ≤ d := by rw [← hd]; exact_mod_cast hk
  obtain ⟨supported_by_K_only, hT⟩ := h.exists_uniform_bound_decomposition hA
  obtain ⟨T, J, -, -, hsn_consequence⟩ := hT ∅
  rw [hd] at hsn_consequence
  set finset_image_x := Finset.univ.biUnion J with h_jacobian_bounds
  have h_degree : step_function_set path_x.exact_normal_structure h.W.F finset_image_x ⊆ h.W.step_family := by
    rintro U ⟨y, a, hy, -, rfl⟩
    exact ⟨y, a, hy, rfl⟩
  have h_bilinear_action : ∀ j, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F finset_image_x) Unit (T j) := fun j =>
    span_decomposition_and_domain_preservation.span_monotone_in_submodule_span_decomposition_and_domain_preservation (membership_monotone_in_index_probabilistic_independence_bounds (Finset.subset_biUnion_of_mem J (Finset.mem_univ j))) (hsn_consequence j).1
  have height_bound_witness : ∀ j, h.W.sub_module_closure_inductive (T j) := fun j => span_decomposition_and_domain_preservation.span_monotone_in_submodule_span_decomposition_and_domain_preservation h_degree (h_bilinear_action j)
  obtain ⟨F, h_nested_poly_bounded, hF⟩ := finite_scaled_step_finiteness.finite_finset_of_scaled_steps h T height_bound_witness
  set c' : ℝ := ∑ U ∈ F, |h.normalized_degree U| with hc'
  have h_ratio_bound_10 : 0 ≤ c' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_approx_7 : ∀ U ∈ F, -h.normalized_degree U ≤ c' := fun U hU =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun U => |h.normalized_degree U|) (fun _ _ => abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx => ?_⟩
  set θ := p_adic_norm_formula (proj_onto_set x) with hθ
  have h_siegel_exists : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i => by
    rw [finite_strict_complete_distance.val_unfold, ← hd]; exact h.weight_lower_bound_field_ext_galois_submodule _ (hA.fixed i) (hA.ne_bot i)
  have h_rank_nonneg : ∀ i, 0 < val (A i) := fun i => lt_of_lt_of_le (by positivity) (hlg i)
  have log_cubed_identity : ∀ i, 1 ≤ val (A i) * d := fun i => (div_le_iff₀ moller_character_formula).1 (hlg i)
  have h_deriv_on_ratfunc : ∀ i, |fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i))| ≤ θ := fun i => (h.coordinate_eval_additivity_and_bound hA x x).2.2 i
  have hb : ∀ i, |fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i)) / val (A i)| ≤ d * θ := by
    intro i
    rw [abs_div, abs_of_pos (h_rank_nonneg i), div_le_iff₀ (h_rank_nonneg i)]
    calc |fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i))| ≤ θ * 1 := by rw [mul_one]; exact h_deriv_on_ratfunc i
      _ ≤ θ * (val (A i) * d) := mul_le_mul_of_nonneg_left  (log_cubed_identity i) h_siegel_exists
      _ = d * θ * val (A i) := by ring
  have height_bound_bilinear : ∀ i j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
      valued_lattice.D1_lt_d (T j) (A j) / val (A i) := by
    intro i j
    have hl := h_rank_nonneg i
    rw [Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hmono : val (T i ⊓ A i) ≤ val (A i) := valued_lattice.strict.monotone inf_le_right
      have hrel : val (A i) - val (T i ⊓ A i) ≤ valued_lattice.D1_lt_d (T i) (A i) := by
        have : val (A i) ≤ val (T i ⊔ A i) := valued_lattice.strict.monotone le_sup_right
        unfold valued_lattice.D1_lt_d; linarith
      rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hl]; exact hmono),
        one_sub_div hl.ne']
      exact div_le_div_of_nonneg_right hrel hl.le
    · rw [sub_zero, abs_of_nonneg (div_nonneg (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 _) hl.le)]
      apply div_le_div_of_nonneg_right _ hl.le
      have hbot : T j ⊓ A i ⊓ A j = ⊥ := by rw [inf_assoc, hA.disjoint_spans_preserved i j hij, inf_bot_eq]
      have infimum_related_value := valued_lattice.val_add_modular (T j ⊓ A i) (A j)
      rw [hbot, valued_complete_lattice.val_bot] at infimum_related_value
      have h1 : val (T j ⊓ A i ⊔ A j) ≤ val (T j ⊔ A j) :=
        valued_lattice.strict.monotone (sup_le_sup_right inf_le_left _)
      have h2 : val (T j ⊓ A j) ≤ val (A j) := valued_lattice.strict.monotone inf_le_right
      unfold valued_lattice.D1_lt_d; linarith
  have h_val_sum_bound : ∀ i, ∑ j, |(fun i j => val (T j ⊓ A i) / val (A i) : Matrix (Fin k) (Fin k) ℝ) i j -
      (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    intro i
    have log_height_bound_2 : ∀ j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
        d * (1 / (10 * d ^ 2)) := by
      intro j
      refine (height_bound_bilinear i j).trans ?_
      rw [div_le_iff₀ (h_rank_nonneg i)]
      calc valued_lattice.D1_lt_d (T j) (A j) ≤ 1 / (10 * d ^ 2) * 1 := by rw [mul_one]; exact (hsn_consequence j).2.1
        _ ≤ 1 / (10 * d ^ 2) * (val (A i) * d) := mul_le_mul_of_nonneg_left (log_cubed_identity i) (by positivity)
        _ = d * (1 / (10 * d ^ 2)) * val (A i) := by ring
    calc _ ≤ ∑ _j : Fin k, d * (1 / (10 * d ^ 2)) := Finset.sum_le_sum fun j _ => log_height_bound_2 j
      _ = k * (d * (1 / (10 * d ^ 2))) := by simp
      _ ≤ d * (d * (1 / (10 * d ^ 2))) := mul_le_mul_of_nonneg_right factorial_divisibility_preservation (by positivity)
      _ = 1 / 10 := by
          have := moller_character_formula.ne'
          first | (field_simp; done) | (field_simp; ring)
  obtain ⟨c, h_n_ne_zero_2, hc⟩ := near_identity_matrix.exists_solution_of_nonzero _ h_val_sum_bound
    (fun i => fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i)) / val (A i)) (mul_nonneg moller_character_formula.le h_siegel_exists) hb
  set cc : Fin k → ℝ≥0 := fun j => ⟨c j, (hc j).1⟩ with hcc
  have h_cc_eq_c : ∀ j, (cc j : ℝ) = c j := fun j => rfl
  set range_characterization_of_embedding : h.W.M.F := span_of_finset_pairwise Finset.univ fun j => cc j • step_function_structure_entropy_decomposition_determinant.lift_equiv (T j) with h_adjoin_ratio
  have h_inner_prod_zero : ∀ z : h.W.M.F, fin_sum_inclusion (0 : h.W.M.F) z = 0 := fun z => by
    simp [normed_smul_metric_space.fin_sum_inclusion, normed_smul_metric_space.p_adic_norm_formula, dist_comm]
  have h_lin_indep_smul : ∀ i, fin_sum_inclusion range_characterization_of_embedding (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i)) = -fin_sum_inclusion x (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [h_adjoin_ratio, span_decomposition_and_domain_preservation.additive_map_preserves_sum (fun y => fin_sum_inclusion y (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i))) (h_inner_prod_zero _)
      (fun y z => (h.coordinate_eval_additivity_and_bound hA y z).2.1 i)]
    have hi := h_n_ne_zero_2 i
    beta_reduce at hi
    simp only [inner_smul_left_nnreal, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, h_cc_eq_c]
    have hl := (h_rank_nonneg i).ne'
    have : ∑ j, c j * val (T j ⊓ A i) =
        val (A i) * ∑ j, val (T j ⊓ A i) / val (A i) * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    rw [this, hi]
    first | (field_simp; done) | (field_simp; ring)
  have sum_swap : ∑ i, val (A i) = 1 := by
    have := hA.sum ⊤
    simp only [top_inf_eq] at this
    have hm1 : finite_strict_complete_distance.theta_log_map (⊤ : h.W.M.Sub Unit) = 1 := h.W.mass
    simp only [finite_strict_complete_distance.val_unfold]
    rw [this, hm1]
  have hμ : range_characterization_of_embedding.step_mean = 2 * (d * θ) := by
    rw [← inner_product_step_eval.sum_eval_eq_value h hA range_characterization_of_embedding]
    simp only [h_lin_indep_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_swap,
      inner_product_step_eval.sum_eval_eq_value h hA x, hx]
    ring
  have height_sum_bound_7 : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ := by
    calc ∑ j, (cc j : ℝ) ≤ ∑ _j : Fin k, 4 * (d * θ) := Finset.sum_le_sum fun j _ => (hc j).2
      _ = k * (4 * (d * θ)) := by simp
      _ ≤ d * (4 * (d * θ)) := mul_le_mul_of_nonneg_right factorial_divisibility_preservation (by positivity)
      _ = 4 * d ^ 2 * θ := by ring
  obtain ⟨hr0, hr1⟩ := bounded_step_support.weighted_sum_bounded_step_support h T cc
  have h_finite_step_range_2 : h.finite_step_range_condition range_characterization_of_embedding := by
    unfold Ext.finite_step_range_condition
    exact ⟨F.finite_toSet.subset (by rintro _ ⟨a, rfl⟩; exact hF cc a), fun a => h_nested_poly_bounded _ (hF cc a)⟩
  have h_val_ideal : range_characterization_of_embedding.is_rat_of = ((1 : ℝ≥0) • range_characterization_of_embedding).translate_step (-range_characterization_of_embedding.step_mean) := by rw [one_smul]; rfl
  have h_span_finite : h.finite_step_range_condition range_characterization_of_embedding.is_rat_of := by rw [h_val_ideal]; exact h.smul_trunc_preserves_validity 1 _ h_finite_step_range_2
  have top_val_eq : entropy_decomposition_determinant.lift_sum_formula (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  have step_periodicity : ∀ t, range_characterization_of_embedding.is_rat_of.step t = range_characterization_of_embedding.step (t + 2 * (d * θ)) := fun t => by
    rw [h_val_ideal, one_smul, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, hμ, sub_neg_eq_add]
  have hD := unit_sub_is_top (W := h.W) (step_function_set path_x.exact_normal_structure h.W.F finset_image_x)
  have h_indep_bound : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 finset_image_x range_characterization_of_embedding.is_rat_of := by
    apply step_in_sub_implies_predicate
    intro t
    rw [step_periodicity]
    rw [h_adjoin_ratio]
    exact span_decomposition_and_domain_preservation.step_preserves_domain_finite_family h hD _ (fun j t => hD.smul_step_eq_apply (cc j)
      (span_decomposition_and_domain_preservation.step_preserves_domain hD
        (finite_strict_complete_distance.implies_membership_matroid_filtration_valuation (M := h.W.M) (𝒰 := step_function_set path_x.exact_normal_structure h.W.F finset_image_x) (h_bilinear_action j))) t) _
  obtain ⟨g, I', g_renaming, qj_le_kappa_qu⟩ := exists_disjoint_extension finset_image_x I₀
  refine ⟨g • range_characterization_of_embedding.is_rat_of, I', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact h.admissible_under_W_action g h_span_finite
  · rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2]; exact step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero top_val_eq range_characterization_of_embedding
  · have := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property (I := ∅) (by simpa using h_indep_bound) qj_le_kappa_qu (Finset.disjoint_empty_left _)
    simpa using this
  · exact Finset.disjoint_of_subset_right Finset.subset_union_right g_renaming
  · unfold step_function_threshold_probabilistic_independence_bounds
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 : (0 : ℝ) ≤ 4 * d - 1 := by linarith
      have hle : -(8 * d ^ 2 * θ) + 2 * (d * θ) ≤ 0 := by
        nlinarith [mul_nonneg moller_character_formula.le h_siegel_exists, mul_nonneg (mul_nonneg moller_character_formula.le h_siegel_exists) h4]
      rw [step_commutes_with_action_probabilistic_independence_bounds, step_periodicity, hr0 _ hle, map_top]
    · have hlt : ∑ j, (cc j : ℝ) < a + 2 * (d * θ) := by
        nlinarith [height_sum_bound_7, ha, mul_nonneg (sq_nonneg d) h_siegel_exists, mul_nonneg moller_character_formula.le h_siegel_exists]
      rw [step_commutes_with_action_probabilistic_independence_bounds, step_periodicity, hr1 _ hlt, map_bot]
  · refine (h.coordinate_eval_additivity_and_bound hA (x ⊞₂ g • range_characterization_of_embedding.is_rat_of) x).1.2 fun i => ?_
    have hfix : g • step_function_structure_entropy_decomposition_determinant.lift_equiv (A i) = step_function_structure_entropy_decomposition_determinant.lift_equiv (A i) := by
      refine step_function_structure_entropy_decomposition_determinant.ext (funext fun t => ?_)
      rw [step_commutes_with_action_probabilistic_independence_bounds, step_function_structure_entropy_decomposition_determinant.indicator_step_value]
      split_ifs
      · exact map_top ((h.W.act.hom g).app Unit)
      · exact hA.fixed i g
      · exact map_bot ((h.W.act.hom g).app Unit)
    have filter_eval_clear_denominator : fin_sum_inclusion (g • range_characterization_of_embedding.is_rat_of) (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i)) = fin_sum_inclusion range_characterization_of_embedding.is_rat_of (step_function_structure_entropy_decomposition_determinant.lift_equiv (A i)) := by
      conv_lhs => rw [← hfix]
      rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3]
    rw [(h.coordinate_eval_additivity_and_bound hA x (g • range_characterization_of_embedding.is_rat_of)).2.1 i, filter_eval_clear_denominator, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, h_lin_indep_smul, hμ]
    ring
  · rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, h.functional_invariant_under_W g h_span_finite, h_val_ideal, h.measure_scales_under_smul, NNReal.coe_one, one_mul]
    have r_nonneg : 0 ≤ ∑ j, (cc j : ℝ) := Finset.sum_nonneg fun j _ => (cc j).2
    have hR : step_function_threshold_probabilistic_independence_bounds range_characterization_of_embedding (∑ j, (cc j : ℝ)) := by
      unfold step_function_threshold_probabilistic_independence_bounds
      exact ⟨hr0 _ (neg_nonpos.2 r_nonneg), fun a ha => hr1 a ha⟩
    refine (step_function_variation_bound.step_bound_product h range_characterization_of_embedding h_finite_step_range_2 r_nonneg h_ratio_bound_10 hR fun a => h_approx_7 _ (hF cc a)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right height_sum_bound_7 h_ratio_bound_10, mul_nonneg (mul_nonneg (sq_nonneg d) h_siegel_exists) h_ratio_bound_10]

end Ext

end additive_combinatorics_sieve.Field
