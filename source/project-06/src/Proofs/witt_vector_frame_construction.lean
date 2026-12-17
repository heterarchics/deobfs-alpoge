import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

section Blocks
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Dg : dense_data_structure W} [W.IsDense] (S : zeta_function_structure Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam)
include ok

private theorem g_smul_identity {m : ℕ} (ι : ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a i) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (loc_rename g (teichmuller_rep_eval ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a i), S.lift_of_component ok.pf ha hi, (S.S_G_is ok.pf hi).eqv g _ (single_eval_is_measurable ha)]

private theorem sweep_map_orthogonality {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : cost_structure p m} {N' : cost_structure p m'}
    (hN : fg_or_eventually N) (hN' : fg_or_eventually N') : inner_product_form (S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι N) (S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.fg_satisfaction_and_bound ok hN
  let ⟨_, _, h_valid_index⟩ := S.fg_satisfaction_and_bound ok hN'
  probabilistic_independence_bounds.inner_prod_disjoint_supports (disjoint_supports_for_distinct_embeddings h _ _ _ _) (S.fg_satisfaction_and_bound ok hN).1 on h_valid_index

variable [NeZero p]

private theorem sweep_map_G_identity {m n : ℕ} (hm : m < n) {L : product_finite_type → ZMod (p ^ n)} (hL : uniform_random_variable fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (i + 1) (probabilistic_independence_bounds.subgroup_map p (m + 1) ∘ L) =
      S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.fst_divisor_height_single ok.pf hL, ← S.S_G_up_compatibility (Nat.succ_le_succ hi) hm]

private def construct_instance_witt_vector_fundamentals {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : uniform_random_variable fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, loc_rename g (probabilistic_independence_bounds.single_entry_row (p ^ (j β + 1)) (ι β (Bool.toNat b))) = probabilistic_independence_bounds.subgroup_map p (j β + 1) ∘ E (β, b))
    (Ω : σ → finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X : ∀ β, equivariant_zeta_structure (j β) (Ω β) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : ∀ β, (Ω β).tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ β, finite_strict_complete_distance.preserves_length (φ β))
    (e : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone (φ β) (hφ β Unit) ((X β).ζ N) = S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam (ι β) N) :
    multi_block_zeta_structure (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) n) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) j E :=
  have val : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.log_bound_invariant g)) Unit) ((X β).ζ N) =
      g • S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), log_cubed_bound := fun β => (hφ β).comp (W.log_bound_invariant g)
    greedy_orthogonal_outside := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', smul_invariant_pairing]
      exact sweep_map_orthogonality S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    h_index_le_j := fun β y i hi => by
      rw [val β _ (.inl (component_is_fg _ _)), g_smul_identity S ok _ g (linear_element_satisfies_property _) (Nat.succ_le_succ hi),
        ← sweep_map_G_identity S ok (hj β) (linear_combination_preserves_independence_module_map_teichmuller hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [teichmuller_rep_eval, eval_poly_add_gl2_transform_polynomials, eval_smul_probabilistic_independence_bounds_2, eval_single_basis, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        probabilistic_independence_bounds.cast_zmod_add (hj β), probabilistic_independence_bounds.cast_zmod_mul (hj β), Z, X]
    pair_element_is_X := fun β i hi => by
      rw [val β _ (.inl (component_is_fg _ _)), g_smul_identity S ok _ g one_satisfies_property_module_map_teichmuller (Nat.succ_le_succ hi),
        ← sweep_map_G_identity S ok (hj β) (projection_preserves_independence_module_map_teichmuller hE β) hi, teichmuller_rep_eval, eval_single_basis, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem of_witt_vector_fundamentals_2 (z : witt_vector_over_Zp p) : matrix_submodule_retraction (embedding_matrix z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [embedding_matrix] at this

private theorem teichmuller_diag_property {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_over_Zp p) :
    matrix_submodule_retraction (single_entry_matrix_algebraic_number_theory_minkowski β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [single_entry_matrix_algebraic_number_theory_minkowski] at this

private def matrix_selector {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem indicator_matrix_multiplication_identity {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_over_Zp p) :
    embedding_matrix z * (matrix_selector β).map (Int.cast : ℤ → witt_vector_over_Zp p) = single_entry_matrix_algebraic_number_theory_minkowski β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, embedding_matrix, single_entry_matrix_algebraic_number_theory_minkowski, matrix_selector, h]

private theorem indicator_matrix_sum_eq {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → product_finite_type → ZMod q)
    (b : Bool) (ω : product_finite_type) : ∑ α, ((matrix_selector β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [matrix_selector]

end Action

theorem witt_inductive_existence_witt_vector_fundamentals_2 : witt_inductive_existence_witt_vector_fundamentals_3 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree uniform_height_bound_for_genus_at_least_two ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := pairwise_disjoint_renamings hj hE
  choose Ω X φ hφ e using fun β => S.sweep_map_factorization hU hI ok (j β) (ι β)
  refine ⟨construct_instance_witt_vector_fundamentals S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨index_map_x, neg_varpi_le_xi⟩ := full (j β)
  obtain ⟨c, hc⟩ := uniform_height_bound_for_genus_at_least_two (j β) index_map_x (ι β) (Ω β) (X β) (φ β) (hφ β) neg_varpi_le_xi (e β) z
  have morphism_evaluation_at_points : uniform_random_variable fun ω α => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω) := teichmuller_lift_preserves_independence hE fun _ => hj β
  have h_lift_preserves_pair : uniform_random_variable fun ω b => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E (β, b) ω) :=
    morphism_evaluation_at_points.comp (probabilistic_independence_bounds.surj_hom_preserves_independence (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have h_point_eq : ∀ b ω, bool_indexed_family_zmod (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j β))) (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) 0 b (g.1.symm ω) =
      probabilistic_independence_bounds.subgroup_map p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [bool_indexed_family_zmod, teichmuller_rep_eval, probabilistic_independence_bounds.eval_single_basis] using this
  have hV0 : uniform_random_variable fun ω b => bool_indexed_family_zmod (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j β))) (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) 0 b ω := by
    convert h_lift_preserves_pair.loc_rename g⁻¹ using 1
    funext ω b
    simp [← h_point_eq, Equiv.Perm.inv_def]
  have rhs : ξ E (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • index_map_x (bool_indexed_family_zmod (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j β))) (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) 0) (embedding_matrix z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω)) (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ index_map_x hξ neg_varpi_le_xi E (single_entry_matrix_algebraic_number_theory_minkowski β z) hE (teichmuller_diag_property β z) trivial).symm
      _ = index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω)) (embedding_matrix z * (matrix_selector β).map (Int.cast : ℤ → witt_vector_over_Zp p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [indicator_matrix_multiplication_identity]
      _ = index_map_x (fun b ω => ∑ α, ((matrix_selector β b α : ℤ) : ZMod (p ^ (j β + 1))) * probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω))
          (embedding_matrix z) (Pi.single ((), Fin.last (j β)) 1) :=
          (neg_varpi_le_xi.2.pull _ _ _ _ morphism_evaluation_at_points (by convert h_lift_preserves_pair using 1; funext ω b; exact indicator_matrix_sum_eq β (fun α ω => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω)) b ω) (of_witt_vector_fundamentals_2 z)).symm
      _ = index_map_x (fun b => loc_rename g (bool_indexed_family_zmod (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p (j β))) (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) 0 b))
          (embedding_matrix z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (indicator_matrix_sum_eq β (fun α ω => probabilistic_independence_bounds.subgroup_map p (j β + 1) (E α ω)) b ω).trans (h_point_eq b ω).symm
      _ = _ := (neg_varpi_le_xi.2.r_equivariance_under_sl2z _ _ _ g hV0 (of_witt_vector_fundamentals_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have of_target := (preserved_under_map_module_map_teichmuller_2 (W.log_bound_invariant g)).2 (hD x hx)
  rw [map_field_element_smul_units (W.log_bound_invariant g), witt_poly_commutes_hom _ _ (W.log_bound_invariant g)] at of_target
  beta_reduce
  rw [rhs]
  exact of_target

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
