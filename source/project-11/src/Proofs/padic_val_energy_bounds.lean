module

public import Proofs.elliptic_mass_height
public import Proofs.padic_matrix_height_bounds
import Proofs.pairing_filtration_bounds
import Proofs.shift_measure_integrability
import Proofs.step_function_structure
import Proofs.step_function_copair_integral

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.padic_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation matrix_step_filtration_foundations adelic_structure normed_smul_metric_space

section theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {z : step_function_structure_entropy_decomposition_determinant 𝔏}

theorem step_scaling_inequality (z : step_function_structure_entropy_decomposition_determinant 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [normed_smul_metric_space.zero_smul', NNReal.coe_zero, zero_mul, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_left le_rfl]
    exact le_top
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem finite_range_step_bound_padic_matrix_height_bounds (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.power_2 (i * q) (v.map_stab (z.step (R - i))) ≤ v.T.power_2 (R * q) (v.step_function_map (q • z)).pt.1 := by
  have mem : ∀ S, v.map_stab S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.range_finite_x _ (step_function_structure_entropy_decomposition_determinant.scalar_mult_preserves_finite_range hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, power_additive_equiv _ _ (mem _),
    shift_le_iff _ (v.T.power_in_span _ _ (mem _)) (v.T.pointwise_bound _ (v.step_function_map (q • z)).pt.2)]
  exact ((shift_le_iff _ (mem _) (mem _)).2 (v.map_stab.mono (step_scaling_inequality z q _))).trans h

theorem sub_step_difference_bound {S : v.T.Sub Unit} (hS : v.T.is_admissible_sub S) (z : step_function_structure_entropy_decomposition_determinant 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.step_mean) * q * v.T.rank_in_subset S - (v.T.rel S (v.T.power_2 (R * q) (v.step_function_map (q • z)).pt.1)).toReal ≤
      v.T.limit_under_at_top_def S (v.scale_selection (q • z)).pt.1 := by
  have hL := (v.step_function_map (q • z)).pt.2
  have eval_le := eval_of_le_member_in_le (R * q) hL
  have h := limit_upper_bound_shift_lift_convexity hS eval_le (φ := 0) (X := S ⊓ v.T.power_2 (R * q) (v.step_function_map (q • z)).pt.1)
    (inf_le_right.trans_eq (ring_like_structure_on_relation.sub_pow_unit_eq_id _).symm) (by rw [neg_zero, shift_zero_eq_id_shift_lift_convexity hS.1]; exact inf_le_left)
    (by rw [v.T.rel_inf_eq_rel]; exact drop_distance_truncation.rank_relation_finite hS.1 eval_le)
  rw [drop_distance_truncation.pair_negation_when_le inf_le_left, v.T.rel_inf_eq_rel] at h
  rw [v.via_negation, step_function_structure_entropy_decomposition_determinant.mass_smul, show q * z.step_mean = -((R - z.step_mean) * q) + R * q by ring, power_additive_equiv _ _ (v.T.pointwise_bound _ hL),
    limit_shift_by_phi hS eval_le]
  linarith
end theory_with_continuous_lub

variable {A : adelic_structure} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem trunc_bilinear_form_bound (e n : ℕ) : mapped_sub (trunc ℤ n e) (E.step_infimum_submodule e) ≤ (E.make_bound_element e).truncation_submodule 1 n := by
  refine le_iSup_of_le e ?_
  rw [charpoly_one_x, sub_comap_one, mapped_sub, trunc_map_to_rat]
  exact sub_map_mono _ (E.single_lower_le_upper_bound le_rfl)

theorem norm_map_divisor_eq (h : E.twisted_all_steps_in_complement (u, 1)) (e : ℕ) : finite_strict_complete_distance.log_cubed_bound (mapped_sub (ev u e) (E.step_infimum_submodule e)) = E.density_x e := by
  rw [mapped_sub, ev_map_to_rat]
  exact E.norm_map_divisor_eq h e

include d in
theorem padic_val_energy_density_inequality (h₀ : E.twisted_all_steps_in_complement (0, 1)) (hu : u ≠ 0) (hoff : E.twisted_all_steps_in_complement (u, 1)) (fin : A.finite_step_range_condition z) (hz : is_step_function_matrix_step_filtration_foundations z R)
    (e : ℕ) : padicValInt ℓ u * ((E.make_bound_element e).local_energy_density 1 z R - z.step_mean * E.density_x e) -
      2 * R * A.local_relative_measure ℓ (ev 0 e) (E.step_infimum_submodule e) ≤
      A.local_weight_at_prime ℓ (mapped_sub (ev u e) (E.step_infimum_submodule e)) ((A.pl ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := combined_inequality_truncation_shift ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.power_2 (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).step_function_map ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.uniform_avg_eq]; exact finite_range_step_bound_padic_matrix_height_bounds (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.step_infimum_submodule e) (by rw [norm_map_divisor_eq E hoff, norm_map_divisor_eq E (by exact_mod_cast h₀)]) (trunc_bilinear_form_bound E e _)
    (by rw [mapped_sub, shift_map_to_rat]; exact (E.make_bound_element e).map_le_self_filtration_winding_number_lattice_2 det _ _)
  have h_smith_invariant_finite := smith_invariant_finite_of_valuation_finite ℓ (d.summable (ev 0 e) _ (mass_le_height_of_z_bound E.tomatrix_step_function_data_structure E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  have fintype_ring := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_smith_invariant_finite,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound ((E.make_bound_element e).truncation_submodule 1 (2 * R)))⟩
  have F_a_relation := ENNReal.toReal_mono fintype_ring key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top fintype_ring (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 fintype_ring).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← smith_invariant_to_real, integral_element_structure.basis_map_formula _ det,
    E.bound_element_second_component] at F_a_relation
  have low := sub_step_difference_bound (A.pl ℓ) (A.approx_dual_basis ℓ (mapped_sub (ev u e) (E.step_infimum_submodule e))).1 z (padicValInt ℓ u) R
  rw [(A.approx_dual_basis ℓ _).2, norm_map_divisor_eq E hoff] at low
  rw [integral_element_structure.local_energy_density, reverse_window_sequence, E.bound_element_second_component, local_weight_at_prime]
  push_cast at F_a_relation low
  linarith

theorem sum_reindex_interval_to_range (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.total_rank_sum : ℤ)) E.total_rank_sum, f (E.top_index i) =
    ∑ e ∈ Finset.range (2 * E.total_rank_sum), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.total_rank_sum - i).toNat) (fun e => E.total_rank_sum - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, matrix_step_function_data_structure.top_index, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_identity_padic_matrix_height_bounds : ∑ e ∈ Finset.range (2 * E.total_rank_sum), E.density_x (e + 1) = E.total_rank_sum + ∑ v, (E.z v).step_mean := by
  have cubic_growth_dominance := E.norm_divisor_shifted_formula_public 0
  have zero : finite_strict_complete_distance.log_cubed_bound (E.step_infimum_submodule 0) = 0 := by rw [submodule_eq_of_isEmpty (E.step_infimum_submodule 0) ⊥, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  rw [zero_add (2 * E.total_rank_sum)] at cubic_growth_dominance
  refine (Finset.sum_range_sub (fun e => finite_strict_complete_distance.log_cubed_bound (E.step_infimum_submodule e)) _).trans ?_
  rw [zero, cubic_growth_dominance, A.mass, Finset.sum_add_distrib]
  simp [matrix_step_function_data_structure.total_rank_sum, add_comm]

theorem at_zero_vanishes_operator_sum_step_decomposition_2 (z : A.M.F) (R : ℕ) : (E.make_bound_element 0).local_energy_density 1 z R = 0 := by
  have e : E.make_bound_element 0 = integral_element_structure.const ⊥ := integral_element_structure.ext (funext fun e' => (E.chain_zero_is_bot e').trans (integral_element_structure.const_bot_eval e').symm)
  rw [e, integral_element_structure.local_energy_density, integral_element_structure.const_theta_identity _ (by simp), integral_element_structure.const_growth_rate, map_bot_family_eq_bot, bot_inf_eq, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation,
    mul_zero, sub_zero]

theorem local_energy_density_stabilizes_for_large_e (hz : is_step_function_matrix_step_filtration_foundations z R) {e : ℕ} (he : 2 * E.total_rank_sum < e) : (E.make_bound_element e).local_energy_density 1 z R = z.step_mean := by
  have top : E.make_bound_element e = integral_element_structure.const ⊤ := integral_element_structure.ext (funext fun e' => (E.chain_large_is_top he e').trans (integral_element_structure.const_top_eval e').symm)
  rw [top, integral_element_structure.local_energy_density, integral_element_structure.const_theta_identity _ (by simp), integral_element_structure.const_growth_rate, pi_submodule_top_eq_top, top_inf_eq, reverse_window_sequence, rank_iSup_family,
    Fin.sum_univ_eq_sum_range fun i => finite_strict_complete_distance.log_cubed_bound (z.step (R - i)), ← hz.F_image_has_zero_mean, finite_strict_complete_distance.top_val, add_sub_cancel_right]

theorem mass_decomposition_padic_matrix_height_bounds_2 (hz : is_step_function_matrix_step_filtration_foundations z R) : (E.h A.mass).local_energy_density 1 z R =
    ∑ e ∈ Finset.range (2 * E.total_rank_sum), (E.make_bound_element (e + 1)).local_energy_density 1 z R - E.total_rank_sum * z.step_mean := by
  have ae : (fun a : ℝ => (E.make_bound_element (E.top_index a)).local_energy_density 1 z R - if a < 0 then z.step_mean else 0) =ᵐ[volume]
      fun a => (E.make_bound_element (E.top_index a)).local_energy_density 1 z R - if a ≤ 0 then z.step_mean else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.total_rank_sum : ℤ)) E.total_rank_sum, (if (i : ℝ) ≤ 0 then z.step_mean else 0) = E.total_rank_sum * z.step_mean := by
    have : (Finset.Ioc (-(E.total_rank_sum : ℤ)) E.total_rank_sum).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.total_rank_sum : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_step_function_as_sum_entropy_decomposition_determinant one_pos (r := E.total_rank_sum) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_reindex_interval_to_range E fun e => (E.make_bound_element e).local_energy_density 1 z R]
  · simp only [div_one, one_mul, matrix_step_function_data_structure.top_index, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.total_rank_sum : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [local_energy_density_stabilizes_for_large_e E hz (by rw [matrix_step_function_data_structure.top_index]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.total_rank_sum : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.top_index a = 0 by rw [matrix_step_function_data_structure.top_index]; omega, at_zero_vanishes_operator_sum_step_decomposition_2,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem padic_val_mass_inequality (h₀ : E.twisted_all_steps_in_complement (0, 1)) (hu : u ≠ 0) (hoff : E.twisted_all_steps_in_complement (u, 1)) (fin : A.finite_step_range_condition z) (hz : is_step_function_matrix_step_filtration_foundations z R) :
    padicValInt ℓ u * ((E.h A.mass).local_energy_density 1 z R - z.step_mean * ∑ v, (E.z v).step_mean) -
      2 * R * ∑ e ∈ Finset.range (2 * E.total_rank_sum), A.local_relative_measure ℓ (ev 0 (e + 1)) (E.step_infimum_submodule (e + 1)) ≤
      (A.pl ℓ).b (E.support_pair (u, 1)) ((A.pl ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have approximation_step_frobenius_approximation_convergence := E.stepped_point_is_nonzero hoff.1
  rw [E.step_identity_on_valid_points hoff] at approximation_step_frobenius_approximation_convergence
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.total_rank_sum)) =>
    padic_val_energy_density_inequality d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [local_bilinear_decomposition ℓ approximation_step_frobenius_approximation_convergence _ ((A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1]
  simp only [E.step_map_divisor_eval hoff, ← ev_map_to_rat]
  rw [sum_reindex_interval_to_range E fun e => A.local_weight_at_prime ℓ (mapped_sub (ev u e) (E.step_infimum_submodule e)) _, mass_decomposition_padic_matrix_height_bounds_2 E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_identity_padic_matrix_height_bounds]
  ring

end entropy_decomposition_determinant.padic_matrix_height_bounds
