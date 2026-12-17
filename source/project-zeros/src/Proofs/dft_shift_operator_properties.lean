module

public import Proofs.witt_vector_conditions
public import Proofs.involutive_renaming_permutation
public import Proofs.independent_projections
public import Proofs.teichmuller_lift_properties
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zmod_digit_extraction
public import Proofs.level_set_submodule
public import Proofs.normed_cone_structure
public import Proofs.finitely_generated_submodule
public import Proofs.independent_uniform_measure
public import Proofs.renaming_subgroup
public import Proofs.teichmuller_rep_linear_map
public import Proofs.dense_module_construction
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.convex_cone_partial_sums
public import Proofs.zmod_gauss_sum_decomposition_2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace dft_shift_operator

variable {p m : ℕ}

theorem dft_linear_map_coefficient (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → finsupp_zmod_p_pow p m) :
    teichmuller_rep_eval ι (∑ k, c k • u k) = fun ω => ∑ k, c k * teichmuller_rep_eval ι (u k) ω := by
  funext ω
  let L : finsupp_zmod_p_pow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => teichmuller_rep_eval ι a ω
      map_add' := fun a b => congrFun (probabilistic_independence_bounds.binary_form_additive ι a b) ω
      map_smul' := fun r a => congrFun (probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_3 ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem index_ne_zero_2 {A : Type} [Fintype A] (k : A) : decode_node A k ≠ 0 := by
  simp [decode_node]

theorem dft_basis_evaluation {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • single_finsupp_probabilistic_independence_bounds (j k') : finsupp_zmod_p_pow p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem dft_weighted_sum_at_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (index_ne_zero_2 k).symm]

theorem dft_shift_off_diagonal {a b : ℕ} (u : finsupp_zmod_p_pow p m) (h : b ≠ a) : (unit_from_truncation a u).1 (single_finsupp_probabilistic_independence_bounds b) = single_finsupp_probabilistic_independence_bounds b := by
  rw [elementary_row_equiv_apply]
  simp [h]

theorem dft_shift_diagonal_identity {a : ℕ} {u : finsupp_zmod_p_pow p m} (h : u a = 1) : (unit_from_truncation a u).1 (single_finsupp_probabilistic_independence_bounds a) = u := by
  rw [elementary_row_equiv_apply]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem dft_shift_preserves_hyp (a : ℕ) (u : finsupp_zmod_p_pow p m) : cyclic_permutation (unit_from_truncation a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [cyclic_permutation, Submodule.mem_map, hyp_one_iff_vanishes]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((unit_from_truncation a u).1 x) a = 0
    rw [elementary_row_equiv_apply]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (unit_from_truncation a u).1 w = w; rw [elementary_row_equiv_apply, hw, zero_smul, add_zero]⟩

theorem dft_shift_zero_preserves_hyp {a : ℕ} {u : finsupp_zmod_p_pow p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    cyclic_permutation (unit_from_truncation a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [cyclic_permutation, Submodule.mem_map, hyp_one_iff_vanishes]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((unit_from_truncation a u).1 x) 0 = 0
    rw [elementary_row_equiv_apply]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(unit_from_truncation a (-u)).1 w, ?_, ?_⟩
    · rw [elementary_row_equiv_apply]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (unit_from_truncation a u).1 ((unit_from_truncation a (-u)).1 w) = w
      rw [elementary_row_equiv_apply, elementary_row_equiv_apply]
      simp

variable [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem spectral_gap_equality (S : zeta_measure_structure D) {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : finsupp_zmod_p_pow p m} (hu : is_initial_value u) :
    S.modular_filter_def γ lam ι (q0_pow_2b_minus_1 u) = S.G γ (m + 1) (m + 1) (teichmuller_rep_eval ι u) := by
  rw [show q0_pow_2b_minus_1 u = span_scaled_element u (m + 1) from (span_scaled_succ_eq_span u).symm, S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _), S.constructed_object_at_coordinate_equals_G hγ hu le_rfl]

end dft_shift_operator

open dft_shift_operator in
theorem main_result_witt_vector_fundamentals_2 : dft_shift_operator := by
  intro p_adic_reconstruction_prop_instance move transitive_via smul_approx_ghost hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : finsupp_zmod_p_pow p m := ∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) with h_val_lt_one_6
  set v' : finsupp_zmod_p_pow p m := ∑ k, c k • single_finsupp_probabilistic_independence_bounds (decode_node A k) with v_def_x
  have boolean_component_weight : v (i l) = 1 := by rw [h_val_lt_one_6, dft_basis_evaluation, hc]
  have hv' : v' (decode_node A l) = 1 := by rw [v_def_x, dft_basis_evaluation, hc]
  have extend_apply : ∀ k, Function.extend (decode_node A) (fun k => ι (i k)) id (decode_node A k) = ι (i k) :=
    fun k => (decode_node A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : pair_index_type_entropy_decomposition_determinant => (n.1, Function.extend (decode_node A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => probabilistic_independence_bounds.index_split (p ^ (m + 1)) (decode_node A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [probabilistic_independence_bounds.index_split, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, h_cov_result, threshold_x⟩ := renaming_permutation_actions.exists_extension_inj_on_finset _ _ inj fun _ _ => rfl
  have sigma_index_shift : ∀ k, σ (probabilistic_independence_bounds.index_split (p ^ (m + 1)) (decode_node A k)) = probabilistic_independence_bounds.index_split (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [h_cov_result _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, h_aeval_eq_5, happ, homogeneous_component_preserved_under_move⟩ := size_preserving_perm_gives_renaming σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T threshold_x
  let h : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix := ⟨h₀, ⟨T, h_aeval_eq_5⟩⟩
  have h_homogeneous : ∀ k, probabilistic_independence_bounds.loc_action h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k)) := by
    intro k
    funext ω
    simp only [teichmuller_rep_eval, single_finsupp_probabilistic_independence_bounds, probabilistic_independence_bounds.eval_single_probabilistic_independence_bounds, probabilistic_independence_bounds.loc_action, Function.comp_apply, probabilistic_independence_bounds.crt_push_filter,
      Function.Embedding.refl_apply]
    rw [← sigma_index_shift k, ← happ (h₀.symm ω)]
    simp
  have group_convolution_form : probabilistic_independence_bounds.loc_action h (teichmuller_rep_eval (Function.Embedding.refl ℕ) v') = teichmuller_rep_eval ι v := by
    rw [v_def_x, h_val_lt_one_6, dft_linear_map_coefficient, dft_linear_map_coefficient]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_homogeneous k]
    rfl
  set g : transfer_structure_congruence p m := unit_from_truncation (decode_node A l) v'
  have hg0 : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 := dft_shift_off_diagonal v' (index_ne_zero_2 l).symm
  have hg1 : cyclic_permutation g (hyp 1 0) = hyp 1 0 := dft_shift_zero_preserves_hyp (index_ne_zero_2 l) (by rw [v_def_x]; exact dft_weighted_sum_at_zero c)
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, probabilistic_independence_bounds.loc_action h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) =
      Function.update (fun k => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) l (teichmuller_rep_eval ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [dft_shift_diagonal_identity hv', Function.update_self, group_convolution_form]
    · rw [dft_shift_off_diagonal v' ((decode_node A).injective.ne hk), Function.update_of_ne hk, h_homogeneous k]
  have h_mem_z : probabilistic_independence_bounds.uniform_random_variable (fun ω α => Function.update (fun k => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) l (teichmuller_rep_eval ι v) α ω) := by
    have := (probabilistic_independence_bounds.index_pairing_independence.independent_proj_composed_embedding (Function.Embedding.refl ℕ) g (decode_node A)).loc_action h
    convert this using 1
    funext ω α
    rw [← one_point_weighted_sum_probabilistic_independence_bounds α]
    rfl
  refine ⟨def_witt_vector_rep R h g (decode_node A l), ⟨transitive_via p W D S U lam m hU hI ok R _ h g l h_mem_z hg0 hg1 one_point_weighted_sum_probabilistic_independence_bounds,
    smul_approx_ghost p_adic_reconstruction_prop_instance move p W D S U lam m hU hI ok R _ h g l h_mem_z hg0 hg1 one_point_weighted_sum_probabilistic_independence_bounds⟩, ?_, ?_⟩
  · change h • transported_element R.hφ (R.X.a g • (R.X.coordinate_cell (decode_node A l)).up) = _
    rw [equivariant_zeta_structure.coordinate_cell_up_is_zeta, R.X.zeta_mul_action g (.inl (Submodule.fg_span_singleton _)), q0_pow_2b_minus_1, map_span_eq_span_image, Set.image_singleton,
      dft_shift_diagonal_identity hv', R.val _ (.inl (Submodule.fg_span_singleton _)), spectral_gap_equality S ok.pf lam _ (unit_digit_implies_property hv'),
      spectral_gap_equality S ok.pf lam _ (unit_digit_implies_property boolean_component_weight), (S.G_satisfies_property ok.pf le_rfl).eqv h _ (coordinate_of_element_is_polynomial (unit_digit_implies_property hv')), group_convolution_form]
  · change h • transported_element R.hφ (R.X.a g • (R.X.coordinate_cell (decode_node A l)).eval_composed_with_w_nonzero) = _
    have hneg : h • probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m (Function.Embedding.refl ℕ) (decode_node A l)} =
        probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m ι (i l)} := by
      have e := probabilistic_independence_bounds.partition_block.congr_block_move_decomposition_3 (W := W) (B := ⟨h, {combined_selection p m (Function.Embedding.refl ℕ) (decode_node A l)}⟩)
        (B' := probabilistic_independence_bounds.partition_block.identity_basis {combined_selection p m ι (i l)}) (by
          show tree_node_tree_pullback_submodule.move h₀ (sqrt_2 _) = tree_node_tree_pullback_submodule.move (1 : Equiv.Perm product_finite_type) (sqrt_2 _)
          rw [(homogeneous_component_preserved_under_move _).2, Finset.image_singleton, tree_node_tree_pullback_submodule.move_identity]
          exact congrArg (fun n => sqrt_2 ({n} : Finset pair_index_type_entropy_decomposition_determinant)) (sigma_index_shift l))
      simpa [probabilistic_independence_bounds.partition_block.tag_negate, probabilistic_independence_bounds.partition_block.identity_basis] using e
    rw [equivariant_zeta_structure.single_index_downward_eq_zeta, R.X.zeta_mul_action g (.inr (hyp_satisfies_property 1 _)), dft_shift_preserves_hyp, R.val _ (.inr (hyp_satisfies_property 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (decode_node A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, probabilistic_independence_bounds.smul_add_distributive, smul_comm h lam,
      (S.co_is_convolution ok.pf lam (m + 1)).eqv h _ (coordinate_of_element_is_polynomial elements_satisfy_condition), h_homogeneous l, hneg]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
