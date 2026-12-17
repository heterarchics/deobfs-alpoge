import Proofs.weighted_poly_irreducibility_2
import Proofs.witt_polynomial_weight

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open D (complex_p_adic_instances witt_vector_generator_root_height_bounds_3_2 uniform_degree_two witt_vector_constant_coeff index_pair_to_var rename_to_witt_poly witt_coeff_extraction_root_height_bounds_3 fin_three_to_fin_five_embedding)

namespace witt_vector_coeff_bounds

section lifted_filtration_polynomial_filtration
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem coeff_extraction (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) (i : ℕ) :
    rename_to_witt_poly K (coeff_eval_irreducibility_height_bounds p K a N G i) = (witt_eval_pair p K a N G m0 0).coeff i := by
  have h : rename_to_witt_poly K (coeff_eval_irreducibility_height_bounds p K a N G i) = (WittVector.map (rename_to_witt_poly K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (weighted_homogenization_irreducibility_height_bounds a N G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (rename_to_witt_poly K).toRingHom ∘ witt_vector_generator_root_height_bounds_3_2 p K = teichm_ller_lift p uniform_degree_two K ∘ fin_three_to_fin_five_embedding :=
    funext fun j => D.witt_vector_map_frobenius_identity j
  rw [h, MvPolynomial.eval₂_comp_left, D.witt_vector_map_composition_of_constants, hu, witt_eval_pair, ← MvPolynomial.eval₂_rename]
  rfl

theorem coeff_zero_explicit_form (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    (witt_eval_pair p K a N G m0 1).coeff 0 = MvPolynomial.C (witt_vector_constant_coeff m0) -
      (MvPolynomial.X (index_pair_to_var 3 0) * MvPolynomial.X (index_pair_to_var 0 0) + MvPolynomial.X (index_pair_to_var 4 0) * MvPolynomial.X (index_pair_to_var 2 0)) := by
  have hc : ∀ x : WittVector p (computable_with_exp_bound K uniform_degree_two), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : density_x a N G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [witt_eval_pair, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

theorem eval_vanishing_under_substitution (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (density_x a N G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (coeff_eval_irreducibility_height_bounds p K a N G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* complex_p_adic_instances K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (coeff_eval_irreducibility_height_bounds p K a N G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ)) (witt_vector_generator_root_height_bounds_3_2 p K j)) (weighted_homogenization_irreducibility_height_bounds a N G)).coeff i := by
    rw [coeff_eval_irreducibility_height_bounds, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ fin_three_to_fin_five_embedding) (weighted_homogenization_irreducibility_height_bounds a N G) = 0 := by
    rw [← MvPolynomial.eval_rename]
    exact hζ
  have eval_rename_sum_inr_eq_aeval_map := D.truncate_eval_depends_only_on_truncated_inputs 2 (weighted_homogenization_irreducibility_height_bounds a N G)
    (fun j => WittVector.map (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ)) (witt_vector_generator_root_height_bounds_3_2 p K j)) (ζ ∘ fin_three_to_fin_five_embedding) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [D.witt_vector_generator_root_height_bounds_3_2, witt_coeff_extraction_root_height_bounds_3]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, eval_rename_sum_inr_eq_aeval_map, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end lifted_filtration_polynomial_filtration

theorem weighted_homogeneous_in_witt_filter {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ) (w : Fin 3 × Fin 2 → ℕ) (c : ℝ)
    (hω : ∀ v : Fin 3 × Fin 2, ω (fin_three_to_fin_five_embedding v.1) * eqn_to_divisor p (index_pair_to_var (fin_three_to_fin_five_embedding v.1) v.2) ≤ (w v : ℝ) / c)
    {e : ℕ} {P : complex_p_adic_instances K} (hP : P.IsWeightedHomogeneous w e) :
    rename_to_witt_poly K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K ω ((e : ℝ) / c) := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => index_pair_to_var (fin_three_to_fin_five_embedding v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, degree_2, D.weight_map_domain_formula, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem weight_times_frobenius_eq_scaled_value (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (hN : (N : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a N (fin_three_to_fin_five_embedding v.1) * eqn_to_divisor p (index_pair_to_var (fin_three_to_fin_five_embedding v.1) v.2) = (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p v : ℝ) / (p * (2 * N)) := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, weight_vector_irreducibility_height_bounds_3, tag_of, fin_three_to_fin_five_embedding, index_pair_to_var, eqn_to_divisor] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem weight_inequality_bound (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (hN : 1 ≤ N) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (fin_three_to_fin_five_embedding v.1) * eqn_to_divisor p (index_pair_to_var (fin_three_to_fin_five_embedding v.1) v.2) ≤ (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p v : ℝ) / p := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < p := lt_of_le_of_ne (Nat.cast_nonneg p) (Ne.symm hp)
  have h0 : ∀ l, eqn_to_divisor p (index_pair_to_var l 0) = 1 / p := fun l => by
    simp only [eqn_to_divisor, index_pair_to_var, D.uniform_degree_two, Fin.val_zero, zero_add, pow_one]; field_simp
  have h1 : ∀ l, eqn_to_divisor p (index_pair_to_var l 1) = 1 := fun l => by
    simp only [eqn_to_divisor, index_pair_to_var, D.uniform_degree_two, Fin.val_one]; field_simp
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [weight_vector_irreducibility_height_bounds_3, tag_of, fin_three_to_fin_five_embedding, h0, h1] <;>
    first | done | (rw [div_le_div_iff_of_pos_right hpos]; nlinarith) | nlinarith |
      (rw [le_div_iff₀ hpos]; nlinarith) | (rw [h_div_3 hpos]; nlinarith) |
      (field_simp; nlinarith)

end witt_vector_coeff_bounds

open witt_vector_coeff_bounds in
theorem cardinality_embedding : witt_vector_coeff_bounds := by
  intro p _ K _ a N G m0 ζ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨fun i _ => coeff_extraction a N G m0 i, coeff_zero_explicit_form a N G m0, D.eval_witt_construction_via_mvpoly_eval ζ,
    fun h i hi => eval_vanishing_under_substitution a N G m0 ζ h i hi, fun ha hN e P hP => ⟨?_, ?_⟩, D.frobenius_of_variable_zero_eq_pth_power⟩
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact weighted_homogeneous_in_witt_filter _ _ _ (fun      v => (weight_times_frobenius_eq_scaled_value a N p hp hN' v).le) hP
  · exact weighted_homogeneous_in_witt_filter _ _ _ (weight_inequality_bound a N p hp ha hN) hP

end bounded_height_framework.irreducibility_height_bounds
