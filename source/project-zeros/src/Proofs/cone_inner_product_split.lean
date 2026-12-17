module

public import Proofs.automorphism_energy
public import Proofs.cone_key_modification
public import Proofs.finite_sum_admissibility
public import Proofs.omega_v_split
public import Proofs.projection_contraction_props
public import Proofs.perm_group_action_commutes
public import Proofs.cone_decomposition_validity
public import Proofs.cone_cross_entropy_bound
public import Proofs.norm_lattice_join
public import Proofs.convex_finsum_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_insert_inner_product
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation
open spectral_character_approximation.sieve_data_structure_spectral_character_approximation.key_modification_cone_invariance spectral_character_approximation.sieve_data_structure_spectral_character_approximation.finite_index_sum_cone_inner_product

section zeta_measure_structure

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

theorem insert_decomposition_cone_insert_inner_product {κ : Type} [DecidableEq κ] {k : κ} {B : Finset κ} (h_orthogonal_8 : k ∉ B) (i : κ) :
    insert i (insert k B) = insert i B ∪ (if i = k then ∅ else {k}) ∧
      Disjoint (insert i B) (if i = k then ∅ else {k}) := by
  by_cases h : i = k
  · subst h
    simp
  · rw [if_neg h]
    refine ⟨?_, Finset.disjoint_singleton_right.2 ?_⟩
    · ext l
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    · simp [h_orthogonal_8, Ne.symm h]

include S in
theorem cone_insert_split [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i))
    (h_trace_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → product_finite_type → ZMod (p ^ n)} (hE : ∀ τ, uniform_random_variable (E τ)) {X : product_finite_type → κ × T → ZMod (p ^ n)} (hX : uniform_random_variable X)
    (k : κ) (B : Finset κ) (h_orthogonal_8 : k ∉ B) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 (insert k B)) α.2) X =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 B) α.2) X ⊞₂
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (if α.1 = k then ∅ else {k}) α.2) (param_matrix k X) := by
  have hs : ∀ (C : κ × T → Finset κ) α, decreasing_truncated_sequence_prop n (step_at_integer a (C α) α.2) := fun C α => from_bounded_monotone a ha _ _
  have h_extra_hypothesis_4 := cone_invariant_under_projection S k hX (A := fun α => step_at_integer a {k} α.2) (fun α => from_bounded_monotone a ha _ _) fun _ _ _ _ _ => le_rfl
  have hU : uniform_random_variable (param_matrix k X) := h_extra_hypothesis_4.1
  set U := additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 B) α.2) X with pairwise_disjoint_x
  set vanishing_ideal_cone_geometry := additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (if α.1 = k then ∅ else {k}) α.2) (param_matrix k X) with h_vanishing_cone
  set graded_module_and_diophantine_approximation := additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (if α.1 = k then ∅ else {k}) α.2) X with h_graded_module
  set x := additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 (insert k B)) α.2) X with hxd
  have hx : x = U ⊞₂ graded_module_and_diophantine_approximation := by
    rw [hxd, pairwise_disjoint_x, h_graded_module, ← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S (fun α => from_bounded_monotone a ha _ _) (fun α => from_bounded_monotone a ha _ _) hX]
    congr 1
    funext α
    simp only [Pi.add_apply]
    rw [(insert_decomposition_cone_insert_inner_product h_orthogonal_8 α.1).1, sum_additive_over_disjoint_union a (insert_decomposition_cone_insert_inner_product h_orthogonal_8 α.1).2]
  have h_inner_prod_zero_2 : inner_product_form U graded_module_and_diophantine_approximation = 0 := by
    rw [pairwise_disjoint_x, h_graded_module, cone_inner_product_bilinear_expansion S a ha h_trace_zero hE hX]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.disjoint_iff_inter_eq_empty.1 (insert_decomposition_cone_insert_inner_product h_orthogonal_8 α.1).2, Finset.sum_empty]
  have hQ : inner_product_form graded_module_and_diophantine_approximation graded_module_and_diophantine_approximation = inner_product_form vanishing_ideal_cone_geometry vanishing_ideal_cone_geometry := by
    rw [h_graded_module, h_vanishing_cone, cone_inner_product_bilinear_expansion S a ha h_trace_zero hE hX, cone_inner_product_bilinear_expansion S a ha h_trace_zero hE hU]
  have inner_product_nonpos : inner_product_form U vanishing_ideal_cone_geometry ≤ 0 := by
    have hVs : ∀ i, insert i B ⊆ (if i = k then Finset.univ else Finset.univ.erase k) := by
      intro i
      by_cases h : i = k
      · rw [if_pos h]
        exact Finset.subset_univ _
      · rw [if_neg h]
        intro l hl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_insert.1 hl with h' | h'
        · exact h h'.symm
        · exact h_orthogonal_8 h'
    have prime_spec : additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) X =
        U ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n
          (fun α => step_at_integer a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X := by
      rw [pairwise_disjoint_x, ← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S (fun α => from_bounded_monotone a ha _ _) (fun α => from_bounded_monotone a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← sum_additive_over_disjoint_union a Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hVs α.1)]
    have h_cone_invariant := (cone_invariant_under_projection S k hX
      (A := fun α => step_at_integer a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (fun α => from_bounded_monotone a ha _ _)
      fun i τ m μ _ => sum_monotone_in_index_set a (by rw [if_pos rfl]; exact Finset.subset_univ _) τ m μ).2
    have h0 : inner_product_form vanishing_ideal_cone_geometry (additive_combinatorics_sieve.Cone.cone_module_from_family S n
        (fun α => step_at_integer a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (param_matrix k X)) = 0 := by
      rw [h_vanishing_cone, cone_inner_product_bilinear_expansion S a ha h_trace_zero hE hU]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases h : α.1 = k
      · rw [if_pos h, if_pos h, Finset.empty_inter, Finset.sum_empty]
      · rw [if_neg h, if_neg h, Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), Finset.sum_empty]
    have hR : 0 ≤ inner_product_form vanishing_ideal_cone_geometry (additive_combinatorics_sieve.Cone.cone_module_from_family S n
        (fun α => step_at_integer a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X) :=
      cone_pair_nonneg S (fun α => from_bounded_monotone a ha _ _) (fun α => from_bounded_monotone a ha _ _) hU hX
    have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.additive_pairing vanishing_ideal_cone_geometry U (additive_combinatorics_sieve.Cone.cone_module_from_family S n
      (fun α => step_at_integer a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X)
    rw [← prime_spec, ← h_cone_invariant, h0] at height_product_bound_height_invariance_and_dependence
    rw [inner_symm_normed_cone_structure]
    linarith
  have inner_prod_le : inner_product_form vanishing_ideal_cone_geometry vanishing_ideal_cone_geometry ≤ inner_product_form x vanishing_ideal_cone_geometry := by
    have hsplit : x = additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a {k} α.2) X ⊞₂
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a ((insert α.1 (insert k B)).erase k) α.2) X := by
      rw [hxd, ← additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S (fun α => from_bounded_monotone a ha _ _) (fun α => from_bounded_monotone a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← sum_additive_over_disjoint_union a (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), ← Finset.insert_eq,
        Finset.insert_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self k B))]
    have h1 : inner_product_form vanishing_ideal_cone_geometry (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a {k} α.2) (param_matrix k X)) = inner_product_form vanishing_ideal_cone_geometry vanishing_ideal_cone_geometry := by
      rw [h_vanishing_cone, cone_inner_product_bilinear_expansion S a ha h_trace_zero hE hU, cone_inner_product_bilinear_expansion S a ha h_trace_zero hE hU]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α.1 = k <;> simp [h]
    have hR : 0 ≤ inner_product_form vanishing_ideal_cone_geometry (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a ((insert α.1 (insert k B)).erase k) α.2) X) :=
      cone_pair_nonneg S (fun α => from_bounded_monotone a ha _ _) (fun α => from_bounded_monotone a ha _ _) hU hX
    have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.additive_pairing vanishing_ideal_cone_geometry (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a {k} α.2) X)
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a ((insert α.1 (insert k B)).erase k) α.2) X)
    rw [← hsplit, ← h_extra_hypothesis_4.2, h1] at height_product_bound_height_invariance_and_dependence
    rw [inner_symm_normed_cone_structure x vanishing_ideal_cone_geometry]
    linarith
  have hnx : norm_from_origin x ^ 2 = norm_from_origin U ^ 2 + inner_product_form vanishing_ideal_cone_geometry vanishing_ideal_cone_geometry := by
    rw [hx, normed_smul_metric_space.norm_sq_expansion, h_inner_prod_zero_2, ← norm_sq_eq_sq_norm graded_module_and_diophantine_approximation, hQ]
    ring
  have hxU : inner_product_form x U = norm_from_origin U ^ 2 := by
    rw [hx, inner_symm_normed_cone_structure, Top.norm_addition_formula, h_inner_prod_zero_2, add_zero]
  have hy : norm_from_origin (U ⊞₂ vanishing_ideal_cone_geometry) ^ 2 = norm_from_origin U ^ 2 + inner_product_form vanishing_ideal_cone_geometry vanishing_ideal_cone_geometry + 2 * inner_product_form U vanishing_ideal_cone_geometry := by
    rw [normed_smul_metric_space.norm_sq_expansion, ← norm_sq_eq_sq_norm vanishing_ideal_cone_geometry]
  have hxy := normed_smul_metric_space.additive_pairing x U vanishing_ideal_cone_geometry
  apply Top.norm_separation_implies_equality
  · linarith
  · linarith

include S in
theorem sum_le_zero [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i))
    (h_trace_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (E' : Unit × T → product_finite_type → ZMod (p ^ n)) (h_k_exists_2 : uniform_random_variable (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (left_kernel_of_one_minus_eps : uniform_random_variable (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o))) :
    inner_product_form (span_of_finset_pairwise Finset.univ fun i => mollifier_function_construction S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (kernel_quotient_path_construction W Z) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [show (Finset.univ : Finset (κ × T)) = ∅ from Finset.univ_eq_empty]
    simp [span_of_finset_pairwise]
  set X : product_finite_type → κ × T → ZMod (p ^ n) := fun o i => E' ((), i.2) o + g i (Z o) with h_deriv_continuous
  have h_special_derivation : ∀ τ : T, uniform_random_variable (E' ((), τ)) := fun τ => ((indep_pi_iff (E := E')).1 h_k_exists_2).1 ((), τ)
  have h_kernel_bound_2 : stabilizer_of_coloring Z (kernel_quotient_path_construction W Z) := W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds.1
  have hdiff : ∀ k (α : κ × T), α.1 ≠ k → ∀ ω, param_matrix k X ω α = g α (Z ω) - g (k, α.2) (Z ω) := by
    intro k α h ω
    simp only [param_matrix, if_neg h, h_deriv_continuous]
    ring
  have h_d_exists : ∀ k (α : κ × T), α.1 ≠ k → measurable_wrt (fun ω => param_matrix k X ω α) Z := by
    intro k α h ω ω' e
    simp only [hdiff k α h, e]
  have proper_analytic_3 : ∀ k, uniform_random_variable (param_matrix k X) := fun k =>
    (cone_invariant_under_projection S k left_kernel_of_one_minus_eps (A := fun α => step_at_integer a {k} α.2) (fun α => from_bounded_monotone a ha _ _)
      fun _ _ _ _ _ => le_rfl).1
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ k (α : κ × T), mollifier_function_construction S n (step_at_integer a ∅ α.2) (fun ω => param_matrix k X ω α) = 0 := by
    intro k α
    rw [show step_at_integer a (∅ : Finset κ) α.2 = 0 by simp [step_at_integer], additive_combinatorics_sieve.Cone.P_zero_eq_zero S (a_measurable (proper_analytic_3 k) α)]
  have hind : ∀ B : Finset κ, inner_product_form (kernel_quotient_path_construction W Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 ∅) α.2) X) +
      ∑ k ∈ B, inner_product_form (kernel_quotient_path_construction W Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (if α.1 = k then ∅ else {k}) α.2) (param_matrix k X)) ≤
        inner_product_form (kernel_quotient_path_construction W Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 B) α.2) X) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert k B hk ih =>
      rw [Finset.sum_insert hk, cone_insert_split S a ha h_trace_zero h_special_derivation left_kernel_of_one_minus_eps k B hk]
      have h1 := normed_smul_metric_space.additive_pairing (kernel_quotient_path_construction W Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 B) α.2) X)
        (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (if α.1 = k then ∅ else {k}) α.2) (param_matrix k X))
      linarith
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else additive_combinatorics_sieve.Cone.top_val p n (a (k, α.2))) ≤
      inner_product_form (kernel_quotient_path_construction W Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (if α.1 = k then ∅ else {k}) α.2) (param_matrix k X)) := by
    intro k
    have hb := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (kernel_quotient_path_construction W Z) (Finset.univ : Finset (κ × T))
      fun α => mollifier_function_construction S n (step_at_integer a (if α.1 = k then ∅ else {k}) α.2) fun ω => param_matrix k X ω α
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k
    · rw [if_pos h, if_pos h, house_zero_eq_zero_house_function_and_theta_polynomials, inner_zero_right_normed_cone_structure_3]
    · rw [if_neg h, if_neg h, show step_at_integer a {k} α.2 = a (k, α.2) by simp [step_at_integer]]
      exact (cone_equality_via_witness S one_point_weighted_sum_probabilistic_independence_bounds (ha _) (a_measurable (proper_analytic_3 k) α) (h_d_exists k α h)).symm
  have htop : inner_product_form (kernel_quotient_path_construction W Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 Finset.univ) α.2) X) =
      ∑ α : κ × T, (if α.1 = k₀ then 0 else additive_combinatorics_sieve.Cone.top_val p n (step_at_integer a Finset.univ α.2)) := by
    have e1 : (fun α : κ × T => step_at_integer a (insert α.1 Finset.univ) α.2) = fun α => step_at_integer a Finset.univ α.2 := by
      funext α
      rw [Finset.insert_eq_of_mem (Finset.mem_univ _)]
    have e2 := (cone_invariant_under_projection S k₀ left_kernel_of_one_minus_eps (A := fun α => step_at_integer a Finset.univ α.2) (fun α => from_bounded_monotone a ha _ _)
      fun _ _ _ _ _ => le_rfl).2
    have eval_rename_sum_inr_eq_aeval_map : (fun α : κ × T => step_at_integer a Finset.univ α.2) =
        (fun α => step_at_integer a (if α.1 = k₀ then Finset.univ else ∅) α.2) +
          fun α => step_at_integer a (if α.1 = k₀ then ∅ else Finset.univ) α.2 := by
      funext α
      simp only [Pi.add_apply]
      by_cases h : α.1 = k₀ <;> simp [h, step_at_integer]
    rw [e1, ← e2, eval_rename_sum_inr_eq_aeval_map, additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S (fun α => from_bounded_monotone a ha _ _) (fun α => from_bounded_monotone a ha _ _) (proper_analytic_3 k₀)]
    set global_reachable_set : product_finite_type → Unit × T → ZMod (p ^ n) := fun ω q => E' q ω + g (k₀, q.2) (Z ω) with reachable_set_def
    have hypothesis_15 : uniform_random_variable global_reachable_set ∧ Indep global_reachable_set Z :=
      Indep.rel_update h_k_exists_2 hi fun d => Equiv.addRight fun q : Unit × T => g (k₀, q.2) d
    have hfx : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        stabilizer_of_coloring global_reachable_set (mollifier_function_construction S n (step_at_integer a (if α.1 = k₀ then Finset.univ else ∅) α.2) fun ω => param_matrix k₀ X ω α) := by
      rintro ⟨i, τ⟩ -
      by_cases h : i = k₀
      · subst h
        rw [if_pos rfl]
        refine stabilizer_of_coloring.mono ((additive_combinatorics_sieve.Cone.cone_construction_is_cone S (from_bounded_monotone a ha _ _)).eqv.span_implies (a_measurable (proper_analytic_3 i) (i, τ))) ?_
        intro ω ω' e
        have e' := congrFun e ((), τ)
        simp only [reachable_set_def] at e'
        simp only [param_matrix, if_pos rfl, h_deriv_continuous]
        exact e'
      · rw [if_neg h]
        have hz := house_zero_eq_zero_house_function_and_theta_polynomials k₀ (i, τ)
        rw [hz]
        exact fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
    have hfy : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        stabilizer_of_coloring Z (mollifier_function_construction S n (step_at_integer a (if α.1 = k₀ then ∅ else Finset.univ) α.2) fun ω => param_matrix k₀ X ω α) := by
      intro α _
      by_cases h : α.1 = k₀
      · rw [if_pos h, house_zero_eq_zero_house_function_and_theta_polynomials]
        exact fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
      · rw [if_neg h]
        exact stabilizer_of_coloring.mono ((additive_combinatorics_sieve.Cone.cone_construction_is_cone S (from_bounded_monotone a ha _ _)).eqv.span_implies (a_measurable (proper_analytic_3 k₀) α)) (h_d_exists k₀ α h)
    have hx := additive_combinatorics_sieve.Cone.cone_fold_sum_decomposition hypothesis_15.1 _ _ hfx
    have hy := additive_combinatorics_sieve.Cone.cone_fold_sum_decomposition one_point_weighted_sum_probabilistic_independence_bounds _ _ hfy
    have hN := (additive_combinatorics_sieve.Cone.transform_preserves_validity S (fun α => from_bounded_monotone a ha (if α.1 = k₀ then Finset.univ else ∅) α.2)).apply_satisfies _
      (proper_analytic_3 k₀)
    simp only [additive_combinatorics_sieve.Cone.cone_module_from_family, span_of_finset_pairwise] at hN ⊢
    rw [inner_symm_normed_cone_structure, convex_finset_sum_and_digit_independence.inner_bary_indep hypothesis_15.2 hN hx.1 hy.1 h_kernel_bound_2, inner_symm_normed_cone_structure]
    refine hy.2.trans ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k₀
    · rw [if_pos h, if_pos h, house_zero_eq_zero_house_function_and_theta_polynomials, inner_zero_right_normed_cone_structure_3]
    · rw [if_neg h, if_neg h]
      exact cone_equality_via_witness S one_point_weighted_sum_probabilistic_independence_bounds (from_bounded_monotone a ha _ _) (a_measurable (proper_analytic_3 k₀) α) (h_d_exists k₀ α h)
  set M : T → ℝ := fun τ => ∑ l, additive_combinatorics_sieve.Cone.top_val p n (a (l, τ)) with h_det_eq_2
  have h_in_ideal_prod : inner_product_form (kernel_quotient_path_construction W Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 Finset.univ) α.2) X) =
      (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ := by
    have hm : ∀ τ, additive_combinatorics_sieve.Cone.top_val p n (step_at_integer a Finset.univ τ) = M τ := fun τ => cone_energy_distributes_over_sum S a ha (h_special_derivation τ) Finset.univ τ
    rw [htop]
    simp only [hm]
    exact eq_sub_of_add_eq (sum_split_by_index k₀ M)
  have hsum : (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ ≤
      ∑ k, inner_product_form (kernel_quotient_path_construction W Z) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (if α.1 = k then ∅ else {k}) α.2) (param_matrix k X)) := by
    have hk : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else additive_combinatorics_sieve.Cone.top_val p n (a (k, α.2))) =
        (Fintype.card κ : ℝ) * ∑ τ, additive_combinatorics_sieve.Cone.top_val p n (a (k, τ)) - ∑ τ, additive_combinatorics_sieve.Cone.top_val p n (a (k, τ)) :=
      fun k => eq_sub_of_add_eq (sum_split_by_index k fun τ => additive_combinatorics_sieve.Cone.top_val p n (a (k, τ)))
    have hc : ∑ k, ∑ τ, additive_combinatorics_sieve.Cone.top_val p n (a (k, τ)) = ∑ τ, M τ := Finset.sum_comm
    calc (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ =
        ∑ k, ((Fintype.card κ : ℝ) * ∑ τ, additive_combinatorics_sieve.Cone.top_val p n (a (k, τ)) - ∑ τ, additive_combinatorics_sieve.Cone.top_val p n (a (k, τ))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      _ = ∑ k, ∑ α : κ × T, (if α.1 = k then 0 else additive_combinatorics_sieve.Cone.top_val p n (a (k, α.2))) :=
          Finset.sum_congr rfl fun k _ => (hk k).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => implies_hecke_eigenvec_and_sl2_triple_3 k
  have h0 := hind Finset.univ
  have hu0 : additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (insert α.1 ∅) α.2) X =
      span_of_finset_pairwise Finset.univ fun i => mollifier_function_construction S n (a i) fun o => X o i := by
    simp only [additive_combinatorics_sieve.Cone.cone_module_from_family]
    congr 1
    funext α
    simp [step_at_integer]
  rw [hu0] at h0
  rw [inner_symm_normed_cone_structure]
  linarith

end zeta_measure_structure

theorem sum_zero_is_zero_cone_insert_inner_product {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {σ : Type} (s : Finset σ) :
    span_of_finset_pairwise s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, normed_smul_metric_space.op_zero_right]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_le_zero_specialized (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) (imaginary_part_inequality : ∀ i j μ, a i j μ ≤ 1) (height_zero_one_bound_2 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_trace_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (E' : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (h_k_exists_2 : uniform_random_variable (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (left_kernel_of_one_minus_eps : uniform_random_variable (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    inner_product_form (span_of_finset_pairwise Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
                        w.omega_is_good.parallel_set P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤ 0 := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · rw [w.projection_commutes_with_limit hP one_point_weighted_sum_probabilistic_independence_bounds.1]
    erw [← (w.omega_is_good.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds.1]
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
    rw [← additive_combinatorics_sieve.core_linear_map, ((w.omega_is_good.core P).embedding_preserves_gram_and_norm _ _).1]
    exact sum_le_zero (w.omega_is_good.sys P h7) a ha h_trace_zero one_point_weighted_sum_probabilistic_independence_bounds E' h_k_exists_2 hi g left_kernel_of_one_minus_eps
  · simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_neg h7, sum_zero_is_zero_cone_insert_inner_product]
    exact le_of_eq (zero_cone_shift_subtraction_properties _)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_insert_inner_product
