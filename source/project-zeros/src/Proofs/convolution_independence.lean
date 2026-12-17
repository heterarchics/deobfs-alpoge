module

public import Proofs.automorphism_energy
public import Proofs.cone_inner_product_split
public import Proofs.omega_v_split
public import Proofs.projection_contraction_props
public import Proofs.perm_group_action_commutes
public import Proofs.cone_decomposition_validity
public import Proofs.cone_cross_entropy_bound
public import Proofs.cone_algebra_closure
public import Proofs.norm_lattice_join
public import Proofs.convex_finsum_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.convolution_independence_reindexing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

section Aux
open entropy_decomposition_determinant.module_map_teichmuller

theorem sum_of_zero_is_zero_additive_combinatorics_sieve {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {σ : Type} (s : Finset σ) :
    span_of_finset_pairwise s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, normed_smul_metric_space.op_zero_right]

theorem independent_shift_preserves_sum_and_independence {T κ Δ : Type} [Fintype T] [DecidableEq T] {m : ℕ} [NeZero m] {Z : product_finite_type → Δ}
    (E' : Unit × T → product_finite_type → ZMod m) (h_k_exists_2 : uniform_random_variable (fun o i => E' i o)) (hi : Indep (fun o i => E' i o) Z)
    (g : κ × T → Δ → ZMod m) (i : κ × T) :
    uniform_random_variable (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z := by
  have hc : uniform_random_variable (E' ((), i.2)) := ((indep_pi_iff (E := E')).1 h_k_exists_2).1 ((), i.2)
  have h_intro_13 : Indep (E' ((), i.2)) Z :=
    Indep.mono hi (fun ω ω' h => congrFun h ((), i.2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self Z)
  exact Indep.rel_update hc h_intro_13 fun d => Equiv.addRight (g i d)

theorem sum_of_valid_parameters_is_valid {n : ℕ} {κ : Type} [DecidableEq κ] (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, decreasing_truncated_sequence_prop n (b k))
    (s : Finset κ) : decreasing_truncated_sequence_prop n (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := hb k
    obtain ⟨g1, ⟨B, hB⟩, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (eta2_over_eta3_cubed m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, analytic_zeta_polynomial_dependence_result m hm, add_zero]

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

theorem independent_random_variables_orthogonal {Γ Δ : Type} {Z₁ : product_finite_type → Γ} {Z₂ : product_finite_type → Δ} (h : Indep Z₁ Z₂) {x u : W.M.F}
    (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z₁ x) (hu : stabilizer_of_coloring Z₂ u) : inner_product_form u x = 0 := by
  have h1 := convex_finset_sum_and_digit_independence.inner_bary_indep h hN hx hu hu
  have h2 := Top.norm_addition_formula u x
  rw [normed_smul_metric_space.op_commutativity u x, inner_symm_normed_cone_structure u (x ⊞₂ u), h1, norm_sq_eq_sq_norm] at h2
  linarith

theorem sum_decomposition_of_weighted_count [NeZero (p ^ n)] {κ : Type} [DecidableEq κ] {ℒ : Set W.M.F} (convex_set_exists : convex_hull_like_set ℒ)
    {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (hmem : ∀ c, decreasing_truncated_sequence_prop n c → mollifier_function_construction S n c E ∈ ℒ)
    (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, decreasing_truncated_sequence_prop n (b k)) (s : Finset κ) :
    mollifier_function_construction S n (∑ k ∈ s, b k) E = span_of_finset_pairwise s fun k => mollifier_function_construction S n (b k) E := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, additive_combinatorics_sieve.Cone.P_zero_eq_zero S hE]
    simp [span_of_finset_pairwise]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, additive_combinatorics_sieve.Cone.cone_construction_additive S (hb k) (sum_of_valid_parameters_is_valid b hb s) hE, ih,
      entropy_decomposition_determinant.probabilistic_independence_bounds.independent_sum_insert convex_set_exists hk fun i _ => hmem _ (hb i)]

theorem convolution_reindexing_identity [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) (imaginary_part_inequality : ∀ i j μ, a i j μ ≤ 1)
    (h_trace_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (E' : Unit × T → product_finite_type → ZMod (p ^ n)) (h_k_exists_2 : uniform_random_variable (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (left_kernel_of_one_minus_eps : uniform_random_variable (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o)))
    (hip : inner_product_form (span_of_finset_pairwise Finset.univ fun i => mollifier_function_construction S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (kernel_quotient_path_construction W Z) ≤ 0) :
    (span_of_finset_pairwise Finset.univ fun i => mollifier_function_construction S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ⊞₂ kernel_quotient_path_construction W Z =
      (span_of_finset_pairwise Finset.univ fun q : Unit × T => mollifier_function_construction S n (∑ k, a (k, q.2)) (E' q)) ⊞₂ kernel_quotient_path_construction W Z := by
  classical
  set F : W.M.F := kernel_quotient_path_construction W Z with hF
  set y : W.M.F := span_of_finset_pairwise Finset.univ fun i => mollifier_function_construction S n (a i) fun o => E' ((), i.2) o + g i (Z o) with hy
  set R : W.M.F := span_of_finset_pairwise Finset.univ fun q : Unit × T => mollifier_function_construction S n (∑ k, a (k, q.2)) (E' q) with hR
  have hs : ∀ q : Unit × T, decreasing_truncated_sequence_prop n (∑ k, a (k, q.2)) := fun q =>
    sum_of_valid_parameters_is_valid (fun k => a (k, q.2)) (fun k => ha _) _
  have h_analytic_at_2 : ∀ i, uniform_random_variable (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z :=
    fun i => independent_shift_preserves_sum_and_independence E' h_k_exists_2 hi g i
  have h_special_derivation : ∀ q, uniform_random_variable (E' q) := fun q => ((indep_pi_iff (E := E')).1 h_k_exists_2).1 q
  obtain ⟨ℒ, convex_set_exists, hmem, hNF, -⟩ := S.existence_orthogonal_cone_family (E := E') h_k_exists_2
  have h_t2_in_e : ∀ q c, decreasing_truncated_sequence_prop n c → mollifier_function_construction S n c (E' q) ∈ ℒ := fun q c hc => hmem q _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S hc)
  have stabilizer_fixed_point_4 : stabilizer_of_coloring Z F := W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds
  have h_rank_function : is_nonpositive_on_special_set F := loc_implies_of_construction one_point_weighted_sum_probabilistic_independence_bounds
  have h_inner_product_zero_3 : ∀ x ∈ ℒ, inner_product_form F x = 0 := fun x hx => independent_random_variables_orthogonal hi (hNF x hx).1 (hNF x hx).2 stabilizer_fixed_point_4
  have cone_mem : R ∈ ℒ := convex_set_exists.cone_mem_cone.span_of_finset_pairwise fun q _ => h_t2_in_e q _ (hs q)
  have hny : norm_from_origin y ^ 2 = ∑ i, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a i) (a i) := by
    rw [← norm_sq_eq_sq_norm]
    exact additive_combinatorics_sieve.Cone.transform_inner_product_formula S ha ha left_kernel_of_one_minus_eps
  have hgs : ∀ q : Unit × T, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) =
      ∑ k, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (k, q.2)) (a (k, q.2)) := by
    intro q
    rw [← additive_combinatorics_sieve.Cone.cone_inner_product_formula S (hs q) (hs q) (h_special_derivation q),
      sum_decomposition_of_weighted_count S convex_set_exists (h_special_derivation q) (h_t2_in_e q) (fun k => a (k, q.2)) (fun k => ha _) Finset.univ,
      convex_set_exists.pairing_of_sums_expansion (fun k _ => h_t2_in_e q _ (ha _)) (fun k _ => h_t2_in_e q _ (ha _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => ?_) (by simp)]
    · exact additive_combinatorics_sieve.Cone.cone_inner_product_formula S (ha _) (ha _) (h_special_derivation q)
    · rw [additive_combinatorics_sieve.Cone.cone_inner_product_formula S (ha _) (ha _) (h_special_derivation q)]
      exact h_trace_zero k l q.2 (Ne.symm hlk)
  have hnR : norm_from_origin R ^ 2 = ∑ i, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a i) (a i) := by
    rw [← norm_sq_eq_sq_norm, show inner_product_form R R = ∑ q : Unit × T, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) from
      additive_combinatorics_sieve.Cone.transform_inner_product_formula S hs hs h_k_exists_2]
    simp only [hgs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_comm
  have h_intro_55 : inner_product_form R F = 0 := by rw [inner_symm_normed_cone_structure]; exact h_inner_product_zero_3 R cone_mem
  have h_le_hi : inner_product_form (R ⊞₂ F) F = norm_from_origin F ^ 2 := by
    rw [convex_finset_sum_and_digit_independence.inner_bary_indep hi (hNF R cone_mem).1 (hNF R cone_mem).2 stabilizer_fixed_point_4 stabilizer_fixed_point_4, norm_sq_eq_sq_norm]
  have hci : ∀ i, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a i) (a i) ≤
      inner_product_form (mollifier_function_construction S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (R ⊞₂ F) := by
    rintro ⟨k, τ⟩
    have zero_character_bounded_denominator := h_special_derivation ((), τ)
    have h_indep_38 : Indep (E' ((), τ)) Z :=
      Indep.mono hi (fun ω ω' h => congrFun h ((), τ)) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self Z)
    set c := mollifier_function_construction S n (a (k, τ)) fun o => E' ((), τ) o + g (k, τ) (Z o) with hc
    set c' := mollifier_function_construction S n (a (k, τ)) (E' ((), τ)) with hc'
    set r1 := span_of_finset_pairwise (Finset.univ.erase k) fun l => mollifier_function_construction S n (a (l, τ)) (E' ((), τ)) with hr1
    set r2 := span_of_finset_pairwise (Finset.univ.erase ((), τ)) fun q : Unit × T => mollifier_function_construction S n (∑ l, a (l, q.2)) (E' q) with norm_inv_two_real_le_one
    have h_c_prime_in_l : c' ∈ ℒ := h_t2_in_e _ _ (ha _)
    have r1_in_cone : r1 ∈ ℒ := convex_set_exists.cone_mem_cone.span_of_finset_pairwise fun l _ => h_t2_in_e _ _ (ha _)
    have h_mem_cone : r2 ∈ ℒ := convex_set_exists.cone_mem_cone.span_of_finset_pairwise fun q _ => h_t2_in_e q _ (hs q)
    have e1 : R = mollifier_function_construction S n (∑ l, a (l, τ)) (E' ((), τ)) ⊞₂ r2 := by
      rw [hR, norm_inv_two_real_le_one]
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ((), τ))]
      rw [entropy_decomposition_determinant.probabilistic_independence_bounds.independent_sum_insert convex_set_exists (by simp) fun q _ => h_t2_in_e q _ (hs q)]
    have e2 : mollifier_function_construction S n (∑ l, a (l, τ)) (E' ((), τ)) = c' ⊞₂ r1 := by
      rw [sum_decomposition_of_weighted_count S convex_set_exists zero_character_bounded_denominator (h_t2_in_e _) (fun l => a (l, τ)) (fun l => ha _) Finset.univ, hr1, hc']
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
      rw [entropy_decomposition_determinant.probabilistic_independence_bounds.independent_sum_insert convex_set_exists (by simp) fun l _ => h_t2_in_e _ _ (ha _)]
    have hr : r1 ⊞₂ r2 ∈ ℒ := convex_set_exists.box _ r1_in_cone _ h_mem_cone
    have hsplit : R = c' ⊞₂ (r1 ⊞₂ r2) := by
      rw [e1, e2, additive_combinatorics_sieve.Cone.sub_4.cone_box_operation_associative convex_set_exists h_c_prime_in_l r1_in_cone h_mem_cone]
    set r := r1 ⊞₂ r2 with h_def_3
    have h_approx_cond_14 : c ⊞₂ F = c' ⊞₂ F := by
      have key := le_implies_shift_invariance (additive_combinatorics_sieve.Cone.cone_construction_is_cone S (ha (k, τ))).eqv
        (additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_3 S (ha (k, τ)) (ϱ := 1) fun μ _ => imaginary_part_inequality _ 0 μ) zero_character_bounded_denominator h_indep_38 (g (k, τ))
      rw [one_smul] at key
      exact key
    have hx : inner_product_form F (r ⊞₂ c') ≤ inner_product_form F r + inner_product_form F c' := by
      rw [h_inner_product_zero_3 _ (convex_set_exists.box _ hr _ h_c_prime_in_l), h_inner_product_zero_3 _ hr, h_inner_product_zero_3 _ h_c_prime_in_l]; norm_num
    have hy' : inner_product_form r (F ⊞₂ c') ≤ inner_product_form r F + inner_product_form r c' := by
      rw [inner_symm_normed_cone_structure r (F ⊞₂ c'), convex_finset_sum_and_digit_independence.inner_bary_indep hi.symm h_rank_function stabilizer_fixed_point_4 (hNF _ h_c_prime_in_l).2 (hNF _ hr).2,
        inner_symm_normed_cone_structure r F, h_inner_product_zero_3 _ hr, inner_symm_normed_cone_structure c' r]
      linarith
    have hcomm : R ⊞₂ F = r ⊞₂ (c ⊞₂ F) := by
      rw [hsplit, h_approx_cond_14]
      calc (c' ⊞₂ r) ⊞₂ F = F ⊞₂ (r ⊞₂ c') := by rw [normed_smul_metric_space.op_commutativity, normed_smul_metric_space.op_commutativity c' r]
        _ = r ⊞₂ (F ⊞₂ c') := Top.lattice_swap_under_triangle_inequality hx      hy'
        _ = r ⊞₂ (c' ⊞₂ F) := by rw [normed_smul_metric_space.op_commutativity F c']
    have hcF : inner_product_form c F = 0 := by
      rw [inner_symm_normed_cone_structure]
      exact independent_random_variables_orthogonal (h_analytic_at_2 (k, τ)).2 ((additive_combinatorics_sieve.Cone.cone_construction_is_cone S (ha _)).apply_satisfies _ (h_analytic_at_2 (k, τ)).1)
        ((additive_combinatorics_sieve.Cone.cone_construction_is_cone S (ha _)).eqv.span_implies (h_analytic_at_2 (k, τ)).1) stabilizer_fixed_point_4
    have h_basis_ext : 0 ≤ inner_product_form c r := additive_combinatorics_sieve.Cone.S_P_pos S (ha _) (h_analytic_at_2 (k, τ)).1 ((hNF _ hr).2.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_k_exists_2.1)
    have hcc : inner_product_form c c = additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (k, τ)) (a (k, τ)) := additive_combinatorics_sieve.Cone.cone_inner_product_formula S (ha _) (ha _) (h_analytic_at_2 (k, τ)).1
    rw [hcomm]
    have h1 := normed_smul_metric_space.additive_pairing c r (c ⊞₂ F)
    have h2 := Top.norm_addition_formula c F
    rw [← norm_sq_eq_sq_norm, hcc] at h2
    linarith
  have h_psi_sub_deriv : ∑ i, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a i) (a i) + norm_from_origin F ^ 2 ≤ inner_product_form (y ⊞₂ F) (R ⊞₂ F) := by
    rw [inner_symm_normed_cone_structure]
    have h1 := normed_smul_metric_space.additive_pairing (R ⊞₂ F) y F
    have h2 : ∑ i, inner_product_form (R ⊞₂ F) (mollifier_function_construction S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ≤ inner_product_form (R ⊞₂ F) y :=
      entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum _ _ _
    have h3 : ∑ i, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a i) (a i) ≤
        ∑ i, inner_product_form (R ⊞₂ F) (mollifier_function_construction S n (a i) fun o => E' ((), i.2) o + g i (Z o)) :=
      Finset.sum_le_sum fun i _ => by rw [inner_symm_normed_cone_structure]; exact hci i
    linarith
  apply Top.norm_separation_implies_equality
  · rw [normed_smul_metric_space.norm_sq_expansion, hny]
    linarith
  · rw [normed_smul_metric_space.norm_sq_expansion, hnR, h_intro_55]
    linarith

end Aux

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_low_eq_up (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) (imaginary_part_inequality : ∀ i j μ, a i j μ ≤ 1) (height_zero_one_bound_2 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_trace_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (E' : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (h_k_exists_2 : uniform_random_variable (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (left_kernel_of_one_minus_eps : uniform_random_variable (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    (span_of_finset_pairwise Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
        w.omega_is_good.parallel_set P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) ⊞₂ w.residual_map P (kernel_quotient_path_construction w.W Z) =
      (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P n (∑ k, a (k, p.2)) (E' p)) ⊞₂
        w.residual_map P (kernel_quotient_path_construction w.W Z) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hip := cone_insert_inner_product.sum_le_zero_specialized w hP a ha imaginary_part_inequality height_zero_one_bound_2 h_trace_zero one_point_weighted_sum_probabilistic_independence_bounds E' h_k_exists_2 hi g left_kernel_of_one_minus_eps
    rw [w.projection_commutes_with_limit hP one_point_weighted_sum_probabilistic_independence_bounds.1] at hip
    erw [← (w.omega_is_good.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds.1] at hip
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7] at hip
    rw [← additive_combinatorics_sieve.core_linear_map, ((w.omega_is_good.core P).embedding_preserves_gram_and_norm _ _).1] at hip
    have key := convolution_reindexing_identity (w.omega_is_good.sys P h7) a ha imaginary_part_inequality h_trace_zero one_point_weighted_sum_probabilistic_independence_bounds.1 E' h_k_exists_2 hi g left_kernel_of_one_minus_eps hip
    have F_a_relation := congrArg (w.omega_is_good.core P).core_morphism_map key
    erw [(w.omega_is_good.core P).additive_probabilistic_independence_bounds, (w.omega_is_good.core P).additive_probabilistic_independence_bounds, (w.omega_is_good.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds.1] at F_a_relation
    simp only [additive_combinatorics_sieve.core_linear_map] at F_a_relation
    rw [w.projection_commutes_with_limit hP one_point_weighted_sum_probabilistic_independence_bounds.1]
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
    exact F_a_relation
  · simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_neg h7, sum_of_zero_is_zero_additive_combinatorics_sieve]

theorem vanishing_of_convolution_over_number_field (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) (imaginary_part_inequality : ∀ i j μ, a i j μ ≤ 1) (height_zero_one_bound_2 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_trace_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (E' : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (h_k_exists_2 : uniform_random_variable (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (left_kernel_of_one_minus_eps : uniform_random_variable (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    inner_product_form (span_of_finset_pairwise Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
                        w.omega_is_good.parallel_set P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.residual_map P (kernel_quotient_path_construction w.W Z)) = 0 := by
  refine le_antisymm (cone_insert_inner_product.sum_le_zero_specialized w hP a ha imaginary_part_inequality height_zero_one_bound_2 h_trace_zero one_point_weighted_sum_probabilistic_independence_bounds E' h_k_exists_2 hi g left_kernel_of_one_minus_eps) ?_
  have hc := inner_symm_normed_cone_structure (span_of_finset_pairwise Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
      w.omega_is_good.parallel_set P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.residual_map P (kernel_quotient_path_construction w.W Z))
  have h := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (w.residual_map P (kernel_quotient_path_construction w.W Z)) Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
    w.omega_is_good.parallel_set P n (a i) (fun o => E' ((), i.2) o + g i (Z o))
  have h0 : ∑ i : κ × (L ≃ₐ[ℚ] L), inner_product_form (w.residual_map P (kernel_quotient_path_construction w.W Z))
      (w.omega_is_good.parallel_set P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hu, hind⟩ := independent_shift_preserves_sum_and_independence E' h_k_exists_2 hi g i
    rw [w.projection_commutes_with_limit hP one_point_weighted_sum_probabilistic_independence_bounds.1]
    exact w.zeta_vanishing_mod_p_power P (ha i) hu hind
  exact le_of_le_of_eq ((le_of_eq h0.symm).trans h) hc.symm

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.convolution_independence_reindexing
