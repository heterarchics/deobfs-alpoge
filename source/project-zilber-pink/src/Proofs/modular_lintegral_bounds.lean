module

public import Proofs.step_function_energy
import Proofs.quadratic_form_energy_3
import Proofs.joint_measure_shifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

private theorem modular_inequality_with_sum_correction (x y : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M) (T : Finset K) :
    transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma (x ⊔ y) + transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (transfer_structure_embedding_tower_proportionality.ev (s : OnePoint K) x ⊓ transfer_structure_embedding_tower_proportionality.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤
      transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma x + transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma y := by
  have h := transfer_structure_embedding_tower_proportionality.drop x y (T.map ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩)
  rw [Finset.sum_map] at h
  exact h

private def push (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) :
    BoundedLatticeHom (transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M) (transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M) where
  toFun := transfer_structure_embedding_tower_proportionality.hom φ hφ
  map_sup' := transfer_structure_embedding_tower_proportionality.sup_ring_hom_unique φ hφ
  map_inf' := transfer_structure_embedding_tower_proportionality.hom_preserves_meet_complete_lattice_valuation_rank_3 φ hφ
  map_top' := transfer_structure_embedding_tower_proportionality.hom_preserves_top φ hφ
  map_bot' := valued_complete_lattice.nonpositive_implies_bot (by rw [transfer_structure_embedding_tower_proportionality.integral_elem_maps_into_valuation_subring, valued_complete_lattice.val_bot])

private theorem step_evaluation_commutes (c : step_function_structure_matrix_step_filtration_foundations M) (s : K) (a : ℝ) :
    transfer_structure_embedding_tower_proportionality.ev (s : OnePoint K) ((c.martingale_from_chain (chain_threshold_structure.one_2 K) 0).step a) = (c.box_sum_over_finite_set (s, 1)).step a := rfl

private theorem lintegral_step_bound_probabilistic_independence_bounds (c : step_function_structure_matrix_step_filtration_foundations M) :
    ∫⁻ a, transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma ((c.martingale_from_chain (chain_threshold_structure.one_2 K) 0).step a) ≤ ENNReal.ofReal c.digit_weighted_with_piecewise_gamma := by
  obtain ⟨fin, le⟩ := c.constructed_map_properties (Λ := chain_threshold_structure.one_2 K) 0
  simp only [chain_threshold_structure.Q, pow_zero, Nat.cast_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem eval_one_point_sub_mul_eq_val_inf (s : OnePoint K) (U : M.Sub Unit) (x : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M) :
    transfer_structure_embedding_tower_proportionality.derivation_image s (step_function_structure_entropy_decomposition_determinant.lift_equiv U) x = val (U ⊓ transfer_structure_embedding_tower_proportionality.ev s x) := by
  rw [transfer_structure_embedding_tower_proportionality.beta_step_support_formula s (a := 0) (step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos U le_rfl)
    (fun b hb => step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one U (by linarith)), step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val]
  exact congrArg val (inf_comm _ _)

private theorem sum_val_inf_bound_for_divisor {k : ℕ} (D : matrix_step_function_data_structure M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)) (hg : ∀ v, D.g v = one_point_matrix_matrix_step_filtration_foundations (c v : OnePoint K))
    {x : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M} (hx : transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma x ≠ ∞) :
    ∑ v, val (U v ⊓ transfer_structure_embedding_tower_proportionality.ev (c v : OnePoint K) x) - (transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma x).toReal ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv x) (D.prime_power_vanishing.martingale_from_chain (chain_threshold_structure.one_2 K) 0) := by
  classical
  set nd : Fin k → OnePoint K := fun v => c v
  have inj : nd.Injective := OnePoint.coe_injective.comp fun v w e => by
    by_contra kernel_nonzero
    exact D.reduced_matrix_construction kernel_nonzero (by rw [hg, hg, e, mul_comm])
  have key : ∀ v, Function.extend nd D.z 0 (nd v) = step_function_structure_entropy_decomposition_determinant.lift_equiv (U v) :=
    fun v => (inj.extend_apply _ _ v).trans (hz v)
  have h := (D.neg_at_zero (chain_threshold_structure.one_2 K) (Finset.univ.image nd) _ nd (by simp)
    (fun v => by rw [matrix_step_function_data_structure.linear_combination_of_evaluations, hg]; exact (one_point_orthogonality_iff_eq _ _).2 rfl)
    fun v => (hz v).trans (key v).symm).energy_minimizer_bound hx
  rw [Finset.sum_image fun v _ w _ e => inj e] at h
  simpa only [key, eval_one_point_sub_mul_eq_val_inf] using h

theorem nonempty_adic_completion_module {K : Type} [Field K] [Infinite K] (M : finite_strict_complete_distance.{0} K) (hM : M.lift_sum_formula = 1) :
    Nonempty (term_znkbkc M hM) :=
  ⟨{ S := transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M, top_val_eq_one := transfer_structure_embedding_tower_proportionality.val_eq_M_val.trans hM
     ev := fun s => transfer_structure_embedding_tower_proportionality.ev (s : OnePoint K)
     elem_val_eq := fun s => transfer_structure_embedding_tower_proportionality.elem_val_eq (s : OnePoint K)
     ev_spec_iso_inv_eq_ring_hom := fun s => transfer_structure_embedding_tower_proportionality.top_eval_is_top_complete_lattice_valuation_rank_3 (s : OnePoint K)
     ring_hom_agreement_on_vanishing_elements := transfer_structure_embedding_tower_proportionality.unit_submodule_bounded_lattice_hom (chain_threshold_structure.one_2 K) M
     ev_nat_seq_eq := fun _ _ => rfl
     dg := transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma
     degree_zero_membership := fun U => transfer_structure_embedding_tower_proportionality.degree_zero_membership U
     volume_le_of_limit := transfer_structure_embedding_tower_proportionality.volume_le_of_limit
     drop := modular_inequality_with_sum_correction
     push := fun φ hφ => ⟨push φ (hφ Unit), transfer_structure_embedding_tower_proportionality.integral_elem_maps_into_valuation_subring φ (hφ Unit), fun _ _ => rfl,
       transfer_structure_embedding_tower_proportionality.hom_decreases_norm φ (hφ Unit)⟩
     hn := fun D => ⟨D.prime_power_vanishing.martingale_from_chain (chain_threshold_structure.one_2 K) 0, fun s a => step_evaluation_commutes _ s a, lintegral_step_bound_probabilistic_independence_bounds _,
       fun U c hz hg _ hx => sum_val_inf_bound_for_divisor D U c hz hg hx⟩ }⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
