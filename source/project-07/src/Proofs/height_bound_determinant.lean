module
public import Proofs.commuting_derivations_height
import Proofs.determinant_height_bound
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois Matrix
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (choose_witness product_formula_axiom)

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : bounded_dependence_with_constant e y x) : bounded_dependence_with_constant e' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hz⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem ht_nonneg_on_rationals_derivation_lift_properties_2 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem mono_exponent_x {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g e e' : ℕ} {J : ℝ} (h : e' ≤ e) (hX : X.valuation_compatibility_state_machine_expansion g e J) :
    X.valuation_compatibility_state_machine_expansion g e' J := by
  obtain ⟨hsize, h_bound_9, ⟨left_kernel_of_one_minus_eps, hc⟩, hgen⟩ := hX
  have h' : (e' : ℝ) ≤ e := Nat.cast_le.2 h
  exact ⟨hsize, h_bound_9, ⟨h'.trans left_kernel_of_one_minus_eps, fun k =>
    (mul_le_mul_of_nonneg_right h' (ht_nonneg_on_rationals_derivation_lift_properties_2 _)).trans (hc k)⟩,
    fun f hf => hgen f (approximation_monotone_in_degree_approximation_ring_operations h hf)⟩

private theorem low_rank_decomp_key_ineq (Λ : ℝ) (w : Option Nat.Primes) : 0 ≤ bound Λ w := by
  cases w <;> simp [bound, Real.exp_nonneg]

private theorem determinant_bound_estimate (option_eval_helper : product_formula_axiom) (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K)
    {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) ℚ) (Λ : ℝ) (w : Option Nat.Primes)
    (h_rho_short : ∀ f ∈ Φ, X.valid_row_add_condition E w f → ∀ a, weighted_norm_adelic_transcendence_setup w ((e *ᵥ X.row v f) a) ≤ bound Λ w) :
    weighted_norm_adelic_transcendence_setup w e.det * X.max_det_norm E Φ v w ≤ defect_quantity (choose_witness w) (r.factorial : ℝ) * bound Λ w ^ r * 1 := by
  classical
  have hw : ∀ x, weighted_norm_adelic_transcendence_setup w x = choose_witness w x := fun x => (option_eval_helper.1 w x).symm
  have hR : 0 ≤ defect_quantity (choose_witness w) (r.factorial : ℝ) * bound Λ w ^ r :=
    mul_nonneg (bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.determinant_height_bound.abs_val_nonneg _ r) (pow_nonneg (low_rank_decomp_key_ineq Λ w) r)
  rw [mul_one, hw, filtration_data_structure_submodule_filtration_floor_decomposition.max_det_norm, max_det_abs, Real.mul_iSup_of_nonneg ((choose_witness w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ b, X.valid_row_add_condition E w (f b).1
  · rw [← map_mul, mul_comm, ← det_transpose e, ← det_mul]
    refine bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.determinant_height_bound.absval_det_bound (choose_witness w) _ fun b c => ?_
    rw [← hw]
    have height_bound_bilinear := h_rho_short _ (f b).2 (cubic_diophantine_bound_for_helper_fn b) c
    convert height_bound_bilinear using 2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      cubic_diophantine_bound_for_helper_fn b, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · obtain ⟨b, hb⟩ := not_forall.1 cubic_diophantine_bound_for_helper_fn
    have hz : (Matrix.of fun b a => (if X.valid_row_add_condition E w (f b).1 then X.row v (f b).1 else 0) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem lift_preserves_height_bound_derivation_lift_properties : lift_preserves_derivation_lift_properties_5 := by
  intro option_eval_helper sum G G' hlift prop_lift_pres_b X E Φ r g v Λ J h_val_compat_2 h_snd_eq_zero h_generic h_rho_short
  obtain ⟨e, he, h_approx_cond_2⟩ := h_rho_short
  have h_thousand_le : G g ≤ G' g := hlift.le (i := 1) le_rfl (by norm_num)
  obtain ⟨hloc, hsupp, -, -⟩ := prop_lift_pres_b X E Φ g (Fin r) v J (mono_exponent_x h_thousand_le h_val_compat_2) h_snd_eq_zero h_generic
  have key := sum (X.max_det_norm E Φ v) (fun _ => 1) Λ (r.factorial : ℝ) r e.det he hsupp (by simp)
    fun w => ⟨(hloc w).1, one_pos, determinant_bound_estimate option_eval_helper X E Φ v e Λ w (h_approx_cond_2 w)⟩
  have hfac : r.factorial ≤ G' r := hlift.le (hlift.1.factorial_le_iterate_succ_iterate_growth_coefficient (i := 0) le_rfl) (by norm_num)
  have h_adjoin_divisibility : (r.factorial : ℝ) ≤ G' r := by exact_mod_cast hfac
  simp only [Real.log_one, finsum_zero, zero_add] at key
  exact key.trans (by linarith)

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
