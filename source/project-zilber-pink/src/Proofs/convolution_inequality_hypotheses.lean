import Proofs.convolution_index_submodularity
import Proofs.entropy_step_convolution_2
import Proofs.step_function_convolution

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace index_well_definedness
variable {A : masking_structure}

theorem index_well_defined (good : index_join_meet_identities) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.sub_module_closure_inductive (Y j) ∧ A.sub_module_closure_inductive (Z j)) (i : ℤ) : product_lattice_type.good_function_structure_probabilistic_independence_bounds (conv_sub_convolution r Y Z i) := by
  have kernel_nonzero : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold conv_sub_convolution ideal_norm_height_bounds.conv
  rw [← Finset.sup'_eq_sup kernel_nonzero]
  exact Finset.sup'_induction kernel_nonzero _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1

theorem has_sum_expansion (good : index_join_meet_identities) (eta_decay_rate : norm_convolution_properties) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (successor_x : A.finite_step_range_condition y) (frobenius_lift_degree_bound_result : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.vec_single_of_vanishing ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((index_well_defined good (fun _ => ⟨successor_x.2 _, frobenius_lift_degree_bound_result.2 _⟩) i).fin.log_weighted_summability_dominated
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [eta_decay_rate A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

end index_well_definedness

open index_well_definedness in
theorem main_convolution_inequality_from_hypotheses (good : index_join_meet_identities) (flat_height_bound_with_transform : telescoping_index_inequality) (eta_decay_rate : norm_convolution_properties) : index_well_definedness := by
  intro A y z δ R hδ hR successor_x frobenius_lift_degree_bound_result hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.step_function_finite_support_bound_step_function_discretization_3 hδ le_rfl
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hz'⟩ := hz.step_function_finite_support_bound_step_function_discretization_3 hδ le_rfl
  obtain ⟨q, hq, h_factorization_13⟩ := exists_power_bound_for_floor ((one_le_div hδ).2 hR)
  have h_flat_inequality := flat_height_bound_with_transform A hY one_point_weighted_sum_probabilistic_independence_bounds hq (hy'.trans hz'.symm) (fun _ => ⟨successor_x.2 _, frobenius_lift_degree_bound_result.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have term_atqkkz := mul_le_mul_of_nonneg_left h_flat_inequality hδ.le
  simp only [(has_sum_expansion good eta_decay_rate hδ successor_x frobenius_lift_degree_bound_result hy hz hw).tsum_eq, hy.add_step_in_D hδ hz]
  simp only [ideal_norm_height_bounds.conv, mul_sub, mul_add] at term_atqkkz
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
