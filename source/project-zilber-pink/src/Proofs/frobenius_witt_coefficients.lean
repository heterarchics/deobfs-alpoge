import Proofs.witt_vector_divisibility

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework.polynomial_data_structure (twisted_gl_map)

namespace frobenius_coefficient_identities

theorem frobenius_coefficient_identity (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (move_type r) (WittVector p K)) :
    conjugate_tau p (ring_dim r m) K (map (twisted_gl_map p K m) f) =
      (eval₂ (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (teichm_ller_lift p (ring_dim r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (conjugate_tau p (ring_dim r m) K).toRingHom.comp (map (twisted_gl_map p K m)) =
      (iterateFrobenius (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (teichm_ller_lift p (ring_dim r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [twisted_gl_map, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [conjugate_tau, iterateFrobenius_def, WittVector.constantCoeff_apply, ring_dim]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem single_eq_N_mul_omega (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1))
    (boolean_component_weight : v.1.2 = 0) : degree_2 p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [degree_2, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [dvd_map, nsmul_eq_mul, Nat.cast_pow, boolean_component_weight, zero_add]
  field_simp
  ring

end frobenius_coefficient_identities

open frobenius_coefficient_identities in
theorem evaluation_conjugate_membership : frobenius_coefficient_identities := by
  intro p _ K _ _ r m k ρ j hk
  let v : tree_node_tree_pullback_submodule (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : Fin 5 => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have total_coeff_degree := single_eq_N_mul_omega p m v rfl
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
  · rw [frobenius_coefficient_identity]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_coeff]
    rfl

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
