module

public import Proofs.node_poly_submodule_lift
public import Proofs.shear_matrix_node_polynomials
public import Proofs.clipped_square_telescoping
public import Proofs.sub_unit_step_measure
public import Proofs.reindex_degree_bounds
public import Proofs.diagram_filtration_steps
public import Proofs.step_projection_volume

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

theorem sum_bound_geometric_exponential {k ν : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.range ν, entropy_bound_m (12 * k * 2 ^ s) ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h_log_12_le : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have log_height_bound : ∀ s ∈ Finset.range ν, entropy_bound_m (12 * k * 2 ^ s) ≤
      12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) := by
    intro s hs
    have hs' : s < ν := Finset.mem_range.1 hs
    have h2s : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := pow_le_pow_right₀ (by norm_num) hs'.le
    unfold entropy_bound_m
    push_cast
    have hle : Real.log (2 * (12 * k * 2 ^ s)) ≤ 5 * Real.log (2 * k * (2 : ℝ) ^ ν) := by
      have e : (2 : ℝ) * (12 * k * 2 ^ s) = 12 * (2 * k * 2 ^ s) := by ring
      rw [e, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (2 * k * 2 ^ s) ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
        Real.log_le_log (by positivity) (by nlinarith)
      linarith
    have h0 : (0 : ℝ) ≤ 12 * k * 2 ^ s := by positivity
    exact mul_le_mul_of_nonneg_left hle h0
  calc ∑ s ∈ Finset.range ν, entropy_bound_m (12 * k * 2 ^ s)
      ≤ ∑ s ∈ Finset.range ν, 12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) :=
        Finset.sum_le_sum log_height_bound
    _ = 60 * k * (∑ s ∈ Finset.range ν, (2 : ℝ) ^ s) * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        have h_geom_sum : ∑ s ∈ Finset.range ν, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := by
          have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) ν
          rw [this]; norm_num
        have h_log_nonneg_59 : 0 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) := le_trans (Real.log_nonneg (by norm_num)) hL
        have : (0 : ℝ) ≤ 60 * k := by positivity
        gcongr

theorem single_term_log_bound {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) : entropy_bound_m (6 * k) ≤ 24 * k * R * Real.log (2 * k * R) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have h_minkowski_approx : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  unfold entropy_bound_m
  push_cast
  have e : (2 : ℝ) * (6 * k) = 6 * (2 * k) := by ring
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (2 * k) ≤ Real.log (2 * k * R) := Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (2 * k * R) := le_trans (Real.log_nonneg (by norm_num)) hL
  have h3 : Real.log 6 + Real.log (2 * k) ≤ 4 * Real.log (2 * k * R) := by linarith
  have h4 : 6 * (k : ℝ) * (Real.log 6 + Real.log (2 * k)) ≤ 6 * k * (4 * Real.log (2 * k * R)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 24 * (k : ℝ) * Real.log (2 * k * R) ≤ 24 * k * R * Real.log (2 * k * R) := by
    have : (0 : ℝ) ≤ 24 * k * Real.log (2 * k * R) := by positivity
    nlinarith
  linarith

theorem distance_bound_with_power_of_two_radius : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (node : Fin k → ℤ) (H R ν : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.parameterized_level_map v = foldr_update (node v)) →
    (∀ v, E.R v = R) → R = 2 ^ ν →
      d.D (E.support_pair (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm_from_origin (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨galois_ring_of_integers, implication_chain, hD⟩ := doubling_step_bound
  obtain ⟨nonarchimedean_absval_properties, nonarch_absval_prop, hB⟩ := main_bound_with_log_factor
  obtain ⟨ring_hom_commutes, hF⟩ := degree_upper_bound_pullback_submodule_and_distance_bounds
  refine ⟨61 * galois_ring_of_integers + 25 * nonarchimedean_absval_properties + |ring_hom_commutes|, fun A d k E node H R ν hk hinj hH hn h_cond mul_inv_cancel_2 h_main_goal_3 => ?_⟩
  subst h_main_goal_3
  have hz : ∀ v, is_step_function_matrix_step_filtration_foundations (E.z v) (2 ^ ν) := fun v => by
    have h := E.int v
    rwa [mul_inv_cancel_2 v] at h
  have hfin : ∀ v, A.finite_step_range_condition (E.z v) := E.fin
  have h_apply_3 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have reduce_polynomial_identity_to_S : ∀ t, degree_drop node d (2 ^ t) (step_sub_module E.z (2 ^ t)) ≤ degree_drop node d 1 (step_sub_module E.z 1) +
      ∑ s ∈ Finset.range t, (galois_ring_of_integers * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (1 - (i : ℝ)))) +
        galois_ring_of_integers * entropy_bound_m (12 * k * 2 ^ s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h := hD A d k node H (2 ^ t) E.z hinj hH hn Nat.one_le_two_pow hfin
      have e : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rw [e]
      linarith [h, ih]
  have hdy : ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
      (finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (1 - (i : ℝ)))) ≤
      ∑ v, norm_from_origin (E.z v) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := dyadic_step_function_bound (hz v) ν
    have e : ∀ t : ℕ, (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := fun t => pow_succ' 2 t
    simp only [e] at h
    simp_rw [← Finset.mul_sum]
    push_cast
    exact h
  have hsplit : ∑ s ∈ Finset.range ν, (galois_ring_of_integers * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (1 - (i : ℝ)))) +
        galois_ring_of_integers * entropy_bound_m (12 * k * 2 ^ s)) =
      galois_ring_of_integers * k * Real.log (2 * H) * ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((E.z v).step (1 - (i : ℝ)))) +
        galois_ring_of_integers * ∑ s ∈ Finset.range ν, entropy_bound_m (12 * k * 2 ^ s) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  have h_deg : (0 : ℝ) ≤ galois_ring_of_integers * k * Real.log (2 * H) := by positivity
  have hA := mul_le_mul_of_nonneg_left hdy h_deg
  have hM := mul_le_mul_of_nonneg_left (sum_bound_geometric_exponential (ν := ν) hk) implication_chain
  have hbase := hB A d k node H (2 ^ ν) E.z hinj hH hn hfin hz
  have single_term_log_mul := mul_le_mul_of_nonneg_left (single_term_log_bound hk (Nat.one_le_two_pow (n := ν))) nonarch_absval_prop
  have threshold_le_u := hF A d k E node (2 ^ ν) hk hinj h_cond mul_inv_cancel_2 Nat.one_le_two_pow
  have total_coeff_degree := degree_pullback_neg_sum d E mul_inv_cancel_2
  have h_poly_eval_2 : degree_drop node d (2 ^ ν) (step_sub_module E.z (2 ^ ν)) =
      d.deg (step_sub_module E.z (2 ^ ν)) - d.deg (pull node (2 ^ ν) (step_sub_module E.z (2 ^ ν))) := rfl
  have hst := reduce_polynomial_identity_to_S ν
  rw [hsplit] at hst
  have hS : (0 : ℝ) ≤ ∑ v, norm_from_origin (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hE : (0 : ℝ) ≤ k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : (0 : ℝ) ≤ Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity
  have valuation_bound_6 : ring_hom_commutes * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) ≤
      |ring_hom_commutes| * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) := by
    rw [show ring_hom_commutes * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) =
      ring_hom_commutes * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self ring_hom_commutes) hE
  have hT : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, norm_from_origin (E.z v) ^ 2 := by positivity
  push_cast at threshold_le_u hA hM hbase single_term_log_mul hst valuation_bound_6 hE ⊢
  nlinarith [threshold_le_u, hA, hM, hbase, single_term_log_mul, hst, valuation_bound_6, hE, hT, total_coeff_degree, h_poly_eval_2, abs_nonneg ring_hom_commutes]

theorem distance_bound_general_radius : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (node : Fin k → ℤ) (H R : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.parameterized_level_map v = foldr_update (node v)) →
    (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.support_pair (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm_from_origin (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C, hC⟩ := distance_bound_with_power_of_two_radius
  refine ⟨4 * |C|, fun A d k E node H R hk hinj hH hn h_cond mul_inv_cancel_2 hR => ?_⟩
  have hR1 : R ≤ 2 ^ (Nat.log 2 R + 1) := (Nat.lt_pow_succ_log_self (by norm_num) R).le
  have valuation_compat : 2 ^ (Nat.log 2 R + 1) ≤ 2 * R := by
    have := Nat.pow_log_le_self 2 (by omega : R ≠ 0)
    rw [pow_succ']
    omega
  have hint : ∀ v, is_step_function_matrix_step_filtration_foundations (E.z v) (2 ^ (Nat.log 2 R + 1)) := fun v => by
    have h := E.int v
    rw [mul_inv_cancel_2 v] at h
    exact h.mono hR1
  let E' : bounded_matrix_family A k := ⟨matrix_step_filtration_foundations.step_data_invariance_submodule.update_rank_function E.tomatrix_step_function_data_structure (fun _ => 2 ^ (Nat.log 2 R + 1)) hint, E.parameterized_level_map, E.cast,
    E.one, E.fin, E.H, E.bound⟩
  have h := hC A d k E' node H (2 ^ (Nat.log 2 R + 1)) (Nat.log 2 R + 1) hk hinj hH hn h_cond (fun _ => rfl) rfl
  have hoff : E.twisted_all_steps_in_complement (1, 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, E.cast v, h_cond v, foldr_update, matrix_map_int_to_ring]
  have last_component_7 : E.support_pair (1, 0) = E'.support_pair (1, 0) := by
    rw [← E.tomatrix_step_function_data_structure.step_id_on_valid hoff, ← matrix_step_filtration_foundations.step_data_invariance_submodule.evaluation_of_lifted_diagram_eq_original E.tomatrix_step_function_data_structure (fun _ => 2 ^ (Nat.log 2 R + 1)) hint (1, 0)]
    exact E'.tomatrix_step_function_data_structure.step_id_on_valid hoff
  have h' : d.D (E.support_pair (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm_from_origin (E.z v) ^ 2 +
      C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by
    rw [last_component_7]
    exact h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_size_bound_5 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp1 : (R : ℝ) ≤ ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) := by exact_mod_cast hR1
  have hp2 : ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast valuation_compat
  have h_apply_3 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hS : (0 : ℝ) ≤ ∑ v, norm_from_origin (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have l_pos : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have nonvanishing_log_representation : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ 2 * Real.log (2 * k * R) := by
    have e1 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ Real.log (2 * (2 * k * R)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (x := 2) (y := 2 * (k : ℝ) * R) (by norm_num) (by positivity)] at e1
    linarith
  have h_log_le_pj : 0 ≤ Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have a1 : C * k * Real.log (2 * H) * ∑ v, norm_from_origin (E.z v) ^ 2 ≤
      4 * |C| * k * Real.log (2 * H) * ∑ v, norm_from_origin (E.z v) ^ 2 := by
    have hX : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, norm_from_origin (E.z v) ^ 2 := by positivity
    have hc : C ≤ 4 * |C| := by linarith [le_abs_self C, abs_nonneg C]
    have := mul_le_mul_of_nonneg_right hc hX
    linarith
  have a2 : C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
      4 * |C| * k * R * Real.log (2 * k * R) := by
    have log_height_nonneg : (0 : ℝ) ≤ k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) *
        Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by positivity
    have hY : k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
        k * (2 * R) * (2 * Real.log (2 * k * R)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) nonvanishing_log_representation h_log_le_pj (by positivity)
    have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_right (le_abs_self C) log_height_nonneg
    have choice_a_n1_bound := mul_le_mul_of_nonneg_left hY (abs_nonneg C)
    nlinarith [choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound]
  linarith [h', a1, a2]

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
