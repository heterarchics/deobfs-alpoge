import Proofs.bilinear_energy_pairing
import Proofs.step_function_components
import Proofs.step_function_boundedness
import Proofs.matrix_det_submodule_weight
import Proofs.orthogonal_pair_projection

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

private theorem sum_split_Ioc (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_Ioc_shift (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem shifted_step_function_bilinear_lipschitz_energy {A : adelic_structure} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [measure_minkowski_constructions.parameter_conditions.lower_step_evaluation]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

private theorem integral_shift_decomposition_bilinear_lipschitz_energy {A : adelic_structure} {y : A.M.F} {R : ℕ}
    (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have implies_hecke_eigenvec_and_sl2_triple_3 := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.weight_dominate (by omega : R ≤ N)).integral_discretization χ h₀ h₁,
    ((measure_minkowski_constructions.parameter_conditions.preserves_property_step_function_components a L hy).weight_dominate (by omega : R + L ≤ N)).integral_discretization χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [hy.exists_bounded.high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, shifted_step_function_bilinear_lipschitz_energy, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, shifted_step_function_bilinear_lipschitz_energy, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := sum_Ioc_shift (fun j => χ (y.step (j : ℝ))) a M L
  have := sum_split_Ioc (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := sum_split_Ioc (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L)
    (by omega : a + L ≤ M)
  have := sum_split_Ioc (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M)
    (by omega : M ≤ M + L)
  have := sum_split_Ioc (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

private theorem shift_const_function {A : adelic_structure} (a c : ℝ) (k : ℝ≥0) :
    measure_minkowski_constructions.parameter_conditions.lower_step_map a k (step_function_structure_entropy_decomposition_determinant.const c : A.M.F) = step_function_structure_entropy_decomposition_determinant.const (max (min c a) (c - k)) := by
  ext1
  funext t
  simp only [measure_minkowski_constructions.parameter_conditions.lower_step_evaluation, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

theorem step_extension_bound_holds : step_extension_bound := by
  intro A d q n y R L a hn hfin almost_every hL
  have h_split_result := integral_shift_decomposition_bilinear_lipschitz_energy almost_every a L d.deg d.degree_bot_eq_zero_height_and_prime_bounds_2 d.degree_top_eq_zero_height_and_prime_bounds_2
  have solve_linear_system_for_f := integral_shift_decomposition_bilinear_lipschitz_energy almost_every a L (fun S => A.local_weight_at_prime q S n)
    (eval_bottom_submodule_zero q n) (eval_top_submodule_zero_when_pl_zero q hn)
  set z := measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y
  have hz : A.finite_step_range_condition z := hfin.is_unit_step_domination measure_minkowski_constructions.parameter_conditions.shift_refines_y
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have min_formula : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, measure_minkowski_constructions.parameter_conditions.preserves_property_step_function_components a L almost_every, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [entropy_structure.D]
    linarith
  · have center : dist y (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y)) = norm_from_origin y.shift_by_neg_mean := by
      have e := step_function_structure_entropy_decomposition_determinant.dist_const_sq_decomposition_orthogonal_pair_lattice_steps_2 hm y (step_function_structure_entropy_decomposition_determinant.step_mean y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 e
    calc norm_from_origin z.shift_by_neg_mean
        ≤ dist z (step_function_structure_entropy_decomposition_determinant.const (max (min (step_function_structure_entropy_decomposition_determinant.step_mean y) (a : ℝ)) (step_function_structure_entropy_decomposition_determinant.step_mean y - (L : ℝ≥0)))) :=
          step_function_structure_entropy_decomposition_determinant.proj_norm_le_dist_const_orthogonal_pair_lattice_steps_2 hm _ _
      _ = dist z (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y) : A.M.F)) := by
          rw [shift_const_function]
      _ ≤ dist y (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y)) := measure_minkowski_constructions.parameter_conditions.shift_is_nonexpansive_step_function_components _ _
      _ = norm_from_origin y.shift_by_neg_mean := center
  · ext1
    funext c
    rw [adelic_structure.step_commutes_with_red, measure_minkowski_constructions.parameter_conditions.lower_step_evaluation, measure_minkowski_constructions.parameter_conditions.lower_step_evaluation]
    split_ifs <;> rfl
  · obtain ⟨c, hc, uniform_valuation_bound_valuation_bound_construction⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => phi_function d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ uniform_valuation_bound_valuation_bound_construction
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [phi_function, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [dual_function, phi_function, entropy_structure.D]
    rw [bilinear_form_as_integral_of_step q hz.1 hn, bilinear_form_as_integral_of_step q hfin.1 hn, solve_linear_system_for_f, mul_add]
    linarith

end multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
