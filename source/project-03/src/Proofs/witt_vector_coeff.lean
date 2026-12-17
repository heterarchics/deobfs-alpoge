import Proofs.support_weight_truncation

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem aeval_witt_coeff_pow_identity {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (teichm_ller_lift p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      map_stab p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (computable_with_exp_bound K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (computable_with_exp_bound K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (map_stab p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (computable_with_exp_bound K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (teichm_ller_lift p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((map_stab p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (computable_with_exp_bound K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (teichm_ller_lift p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, map_stab]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem valuation_single_p_pow_eq_one {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ) (v : tree_node_tree_pullback_submodule (fun _ : σ => m + 1))
    (boolean_component_weight : v.1.2 = 0) : field_extension_degree p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [field_extension_degree, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [monomial_weight, boolean_component_weight, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coefficient_power_membership_holds : coefficient_power_membership := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  have scaled_eval_bound_2 := aeval_witt_coeff_pow_identity p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (system_polynomials_witt_vector_weight_filtration (s := s) n k τ ρ u i)
  refine ⟨scaled_eval_bound_2, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have scaled_k_pow8_eq : 1 ≤ scaled_k_pow8 k := by
    have z_sub_x_ne_zero := Nat.one_le_pow 8 k hk
    unfold scaled_k_pow8
    omega
  let v : tree_node_tree_pullback_submodule (fun _ : index_type_v2 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v2 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree := valuation_single_p_pow_eq_one (σ := index_type_v2 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact total_coeff_degree.ge
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [total_coeff_degree]
    exact_mod_cast scaled_k_pow8_eq
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_coeff_at_X, Nat.add_sub_cancel]
    rfl

end bounded_height_framework.E.diophantine_approximation_main_4
