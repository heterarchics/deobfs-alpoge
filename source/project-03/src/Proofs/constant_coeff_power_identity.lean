import Proofs.weight_bound_inductive_step

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

theorem constant_coeff_power_identity_weight_bound_inductive_estimates (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (finite_index_full_lattice r) ℤ) :
    map_stab p (ring_dim_constant r m) K (map (Int.castRingHom K) f) =
      ((aeval (teichm_ller_lift p (ring_dim_constant r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (computable_with_exp_bound K (ring_dim_constant r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (computable_with_exp_bound K (ring_dim_constant r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (map_stab p (ring_dim_constant r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (computable_with_exp_bound K (ring_dim_constant r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (teichm_ller_lift p (ring_dim_constant r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((map_stab p (ring_dim_constant r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (computable_with_exp_bound K (ring_dim_constant r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (teichm_ller_lift p (ring_dim_constant r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, map_stab, ring_dim_constant, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def single_index_construction (m : ℕ) (j : Fin 7) : tree_node_tree_pullback_submodule (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩

theorem finsupp_single_equals_one (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    field_extension_degree p (1 : Fin 7 → ℝ) (Finsupp.single (single_index_construction m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [field_extension_degree, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [monomial_weight, single_index_construction, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem evaluation_membership_main_result : frobenius_coefficient_identities := by
  intro p _ r m k j hk
  haveI : CharP (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  let v := single_index_construction m j
  have hsupp : (X v ^ p ^ m : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree := finsupp_single_equals_one p m j
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact total_coeff_degree.ge
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [total_coeff_degree]
    exact_mod_cast hk
  · rw [constant_coeff_power_identity_weight_bound_inductive_estimates]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_coeff_at_X]
    rfl

end bounded_height_framework.A
