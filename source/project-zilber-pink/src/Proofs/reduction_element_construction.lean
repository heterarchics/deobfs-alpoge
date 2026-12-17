module
public import Proofs.field_sieve_construction
public import Proofs.field_sieve_separation
public import Proofs.sieve_weight_properties
public import Proofs.measure_lift_carry_bounds
public import Proofs.galois_entropy_invariance

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem predicate_invariant_under_equiv_sieve_weight_properties (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, decreasing_truncated_sequence_prop sc.n (a k)) {V : σ → saturation_set → 𝓞 L} {x : w.W.M.F} (h : w.good_reduction_element sc a V x) :
    w.good_reduction_element sc (fun t : τ × (L ≃ₐ[ℚ] L) => a (e t.1, t.2)) (fun t => V (e t)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, prime_weight_structure.weight_exception_sum_bound.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨trunc_error_bound_2, h_trunc_error_bound⟩ := hE
  let e' : τ × (L ≃ₐ[ℚ] L) ≃ σ × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e (Equiv.refl _)
  have h_k_exists_3 : proper_analytic_action_data fun o k => E (e'.symm k) o := proper_analytic_action_data.indep_family_reindex (by convert trunc_error_bound_2) e'.symm.injective
  have hp' : ∀ α τ', probability_x (fun o => E (e'.symm (α, τ')) o ≠ w.gamma_existence_2 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := h_trunc_error_bound (e.symm α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert h_k_exists_3, hp'⟩
  have hb := additive_combinatorics_sieve.sieve_weight_properties.sum_invariant_under_equiv w.omega_is_good P sc.n e' ha h_k_exists_3
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (span_of_finset_pairwise Finset.univ fun t : τ × (L ≃ₐ[ℚ] L) => w.omega_is_good.span_membership_set P sc.n (a (e t.1, t.2)) (E t)) =
      span_of_finset_pairwise Finset.univ fun k => w.omega_is_good.span_membership_set P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.truncated_composition_in_kernel P x)) hb').le.trans hd

theorem modular_linearity_failure_bound (w : main_construction_data_additive_combinatorics_sieve L) (scaled_ker_projection : L ≃ₐ[ℚ] L) {exponent_bound dehydrate_polynomial : ℕ} [NeZero exponent_bound] [NeZero dehydrate_polynomial]
    {X : saturation_set → uniform_ball w.D exponent_bound} {Y : saturation_set → uniform_ball w.D dehydrate_polynomial} (h : proper_analytic_action_data (pair_height_add X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 * NumberField.house (π : L) * dehydrate_polynomial ≤ τ * exponent_bound) :
    probability_x (fun ω => w.twisted_module_map 1 (w.elementary_row_map scaled_ker_projection X fun o => -(π * w.twisted_module_map scaled_ker_projection Y o)) ω ≠
      w.twisted_module_map 1 X ω + (scaled_ker_projection⁻¹ • (-π)) * w.twisted_module_map 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  have hb := w.entropy_admissible.galois_invariance_of_property scaled_ker_projection
  set t : saturation_set → 𝓞 L := fun o => -(π * w.twisted_module_map scaled_ker_projection Y o) with h_t_def_2
  have hi : Indep X t :=
    hXY.mono (independent_family_measure.Z_independent_of_itself X)
      (independent_family_measure.measurable_function_is_renaming Y (fun y => -(π * inv_apply_2 (w.ext_galois_basis scaled_ker_projection) y)))
  have hc0 : 0 ≤ w.supported_by_K_only ^ 3 * NumberField.house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) (NumberField.house_nonneg _)
  have hB : ∀ o, basis_repr_max_nat_abs (w.ext_galois_basis scaled_ker_projection) (t o) ≤ ⌊w.supported_by_K_only ^ 3 * NumberField.house (π : L) * dehydrate_polynomial⌋₊ := by
    intro o
    apply Nat.le_floor
    have hneg : basis_repr_max_nat_abs (w.ext_galois_basis scaled_ker_projection) (t o) = basis_repr_max_nat_abs (w.ext_galois_basis scaled_ker_projection) (π * w.twisted_module_map scaled_ker_projection Y o) := by
      simp [h_t_def_2, basis_repr_max_nat_abs, map_neg, Int.natAbs_neg]
    rw [hneg]
    refine (hb.field_height_mul_le_c3_house_height π _).trans ?_
    have hY : (basis_repr_max_nat_abs (w.ext_galois_basis scaled_ker_projection) (inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (Y o)) : ℝ) ≤ dehydrate_polynomial := by
      exact_mod_cast (field_repr_coeff_lt_q (w.ext_galois_basis scaled_ker_projection) (Y o)).le
    exact mul_le_mul_of_nonneg_left hY hc0
  have hw := lift_carry_failure_bound (w.ext_galois_basis scaled_ker_projection) hX hi hB
  have hsub : ∀ ω, (w.twisted_module_map 1 (w.elementary_row_map scaled_ker_projection X t) ω ≠ w.twisted_module_map 1 X ω + (scaled_ker_projection⁻¹ • (-π)) * w.twisted_module_map 1 Y ω) →
      inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (add_basis_repr_to_zmod (w.ext_galois_basis scaled_ker_projection) (X ω) (t ω)) ≠ inv_apply_2 (w.ext_galois_basis scaled_ker_projection) (X ω) + t ω := by
    intro ω kernel_nonzero heq
    apply kernel_nonzero
    have h1 : w.twisted_module_map scaled_ker_projection (w.elementary_row_map scaled_ker_projection X t) ω = w.twisted_module_map scaled_ker_projection X ω + t ω := heq
    rw [w.galois_action_equivariance scaled_ker_projection, w.galois_action_equivariance scaled_ker_projection X] at h1
    have h2 := congrArg (fun z => scaled_ker_projection⁻¹ • z) h1
    simp only [inv_smul_smul, smul_add] at h2
    rw [h2, h_t_def_2]
    simp only [w.galois_action_equivariance scaled_ker_projection Y, smul_neg, smul_mul', inv_smul_smul, neg_mul]
  refine (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 hsub).trans (hw.trans ?_)
  have hq : (0 : ℝ) < exponent_bound := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne exponent_bound)
  have hfl : (⌊w.supported_by_K_only ^ 3 * NumberField.house (π : L) * dehydrate_polynomial⌋₊ : ℝ) ≤ w.supported_by_K_only ^ 3 * NumberField.house (π : L) * dehydrate_polynomial :=
    Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg _))
  rw [div_le_iff₀ hq]
  have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hfl hD]

def cone_pair_construction (w : main_construction_data_additive_combinatorics_sieve L) (scaled_ker_projection : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {exponent_bound dehydrate_polynomial : σ → ℕ}
    (A : Finset σ) (U : ∀ α, saturation_set → uniform_ball w.D (exponent_bound α)) (local_index_type : ∀ α, saturation_set → uniform_ball w.D (dehydrate_polynomial α)) :
    ∀ k : σ ⊕ σ, saturation_set → uniform_ball w.D (additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k)
  | .inl β => if β ∈ A then w.elementary_row_map scaled_ker_projection (U β) (fun o => -(π * w.twisted_module_map scaled_ker_projection (local_index_type β) o)) else U β
  | .inr β => local_index_type β

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties
