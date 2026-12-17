module

public import Proofs.witt_vector_shift
public import Proofs.witt_vector_commutation
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.step_function_symmetry
public import Proofs.zmod_digit_extraction

@[expose] public section

open Filter
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace equivariant_action_on_point

open witt_vector_ghost_map_congruence

theorem ultrametric_scalar_mul {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (h : exists_renaming_subgroup) {x y : W.M.F} {c : ℝ}
    (hn : corner_distance_structure x y c) : corner_distance_structure (h • x) (h • y) c :=
  (transported_distance_eq (W.log_bound_invariant h)).2 hn


theorem embedding_construction {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : exists_renaming_subgroup} {g : transfer_structure_congruence p m} {i k c : ℕ} {w : witt_vector_finsupp p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : cyclic_permutation g (hyp 1 0) = hyp 1 0) (hgi : g.1 (single_finsupp_probabilistic_independence_bounds k) i = 0)
    (h_val_lt_one_4 : loc_action h (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k : finsupp_zmod_p_pow p m)) = teichmuller_rep_eval ι (g.1 (single_finsupp_probabilistic_independence_bounds k))) :
    let a : finsupp_zmod_p_pow p m := (p : ZMod (p ^ (m + 1))) ^ c • single_finsupp_probabilistic_independence_bounds k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ loc_action h (teichmuller_rep_eval ι a) = teichmuller_rep_eval ι (g.1 a) := by
  intro a
  have transition_matrix_existence : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm transition_matrix_existence), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact fixes_zero_component_implies_zero_action hH (off 0 (Ne.symm transition_matrix_existence))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, teichmuller_rep_eval, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_3]
    funext ω
    have e := congrFun h_val_lt_one_4 ω
    simp only [loc_action, Function.comp_apply, teichmuller_rep_eval] at e ⊢
    rw [e]

end equivariant_action_on_point

open equivariant_action_on_point witt_vector_ghost_map_congruence in
theorem main_result_6 : equivariant_action_on_point := by
  intro lim feasible_set_def h_teichmuller_cocycle hz h_equivariant_shift p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs kernel_preservation_bounded_height_polynomials_and_eigenform_exi hw0 hwi hg0 hH
    alg_hom_result h_homogeneous hfix
  obtain ⟨u, hu, huw⟩ := feasible_set_def p m w
  have lift_to_zmod_power : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      loc_action h (teichmuller_rep_eval ι l.1) = teichmuller_rep_eval ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact embedding_construction hw0 hwi hk hH (alg_hom_result k hk).1 (alg_hom_result k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have h_u_prime_ne_zero : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (lift_to_zmod_power y hy).2.2.1
  have hc' : (witt_vector_word_sum u').SubmoduleRelation (m + 1) (witt_vector_group_action g w) :=
    congruence_transitive (congruence_symmetric (ghost_map_commutes_with_trunc_witt_vector_ghost_map_congruence g u)) (frobenius_map_respects_congruence g huw)
  have step : ∀ E, h • transported_element hφ (X.a s • X.power_2 E (witt_vector_word_truncate E u)) = transported_element hφ (X.a s • X.power_2 E (witt_vector_word_truncate E u')) :=
    fun E => by
      have e := h_teichmuller_cocycle hz h_equivariant_shift p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (witt_vector_word_truncate E u) hs kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact lift_to_zmod_power y hy) h_homogeneous hfix
      rw [e]
      simp [u', witt_vector_word_truncate, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (lift_to_zmod_power l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (witt_vector_group_action g w) h_u_prime_ne_zero hc'
  have t₁ : cauchy_seq_witt_vector p (fun E => transported_element hφ (X.a s • X.power_2 E (witt_vector_word_truncate E u'))) (h • transported_element hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact ultrametric_scalar_mul h ((transported_distance_eq hφ).2 (hE.smul _))⟩
  have t₂ : cauchy_seq_witt_vector p (fun E => transported_element hφ (X.a s • X.power_2 E (witt_vector_word_truncate E u')))
      (transported_element hφ (X.a s • O.pt (witt_vector_group_action g w))) :=
    ⟨c₂, h₂.mono fun E hE => (transported_distance_eq hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
