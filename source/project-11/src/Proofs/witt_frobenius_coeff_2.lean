import Proofs.witt_vector_evaluation_2

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

theorem witt_vector_constant_coeff_map_commutes {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S']
    (f : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f w) =
        f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

def mk_succ_index {κ : Type} (m : ℕ) (l : κ) : tree_node_tree_pullback_submodule fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem finsupp_single_p_pow_m_sum_one (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    field_extension_degree p (1 : κ → ℝ) (Finsupp.single (mk_succ_index m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [field_extension_degree, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [monomial_weight, mk_succ_index, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem frobenius_constant_coeff_eval_identity (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    map_stab p (fun _ : ι × κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (map ((iterateFrobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p m).comp ((WittVector.constantCoeff).comp σ))
               (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => teichm_ller_lift p (fun _ : ι × κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  haveI : CharP (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι × κ => m + 1) p :=
      ExpChar.prime (Fact.out : p.Prime)
  have h : (map_stab p (fun _ : ι × κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp
      ((map ((iterateFrobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => teichm_ller_lift p (fun _ : ι × κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, witt_vector_constant_coeff_map_commutes, iterateFrobenius_def, map_stab, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, map_stab, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

theorem frobenius_constant_coeff_ideal_membership_holds : frobenius_constant_coeff_ideal_membership_witt_vector_filtration_2 := by
  intro N q d t u p _ R _ σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ x i hk
  let v := mk_succ_index (squared_base_times_linear_param N q t) (x, i)
  have hsupp : (X v ^ p ^ squared_base_times_linear_param N q t :
      computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_type_height_and_lattice_definitions N q d × Fin d => squared_base_times_linear_param N q t + 1).support =
      {Finsupp.single v (p ^ squared_base_times_linear_param N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree := finsupp_single_p_pow_m_sum_one p (squared_base_times_linear_param N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ squared_base_times_linear_param N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_closed_superlevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact total_coeff_degree.ge
  · refine (mem_closed_sublevel_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [total_coeff_degree]
    exact_mod_cast hk
  · rw [frobenius_constant_coeff_eval_identity]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_witt_X_is_coeff]
    rfl

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
