module
public import Proofs.derivation_basis_jacobian
public import Proofs.derivation_transcendence_basis_4
import Proofs.homogeneous_aeval_scaling_3
import Proofs.algebraic_group_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace number_field_data_structure_derivations_and_power_series_independence
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} (Z : number_field_data_structure_derivations_and_power_series_independence k r)

private theorem derivation_jacobian_formula (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.xi_nonzero, fun i => ⟨hρ i, ?_⟩⟩
  rw [← derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, hρ i, map_zero]

private theorem homogeneous_vanishing_jacobian {deg : ι → ℕ} (total_coeff_degree : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) : bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ Z.ξ Z.ξ := by
  refine ⟨Z.xi_nonzero, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (total_coeff_degree i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

private theorem derivation_zero_on_pair (δ : Derivation ℚ Z.K Z.K) (h : ∀ l, δ (Z.ξ l) = 0) : δ = 0 :=
  derivation_zero_on_generating_set_is_zero Z.ξ Z.adjoin δ h

private theorem derivation_coefficient_formula_derivation_basis_and_jacobian {deg : ι → ℕ} (total_coeff_degree : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : gluing_data ρ) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (a : Fin ω.g) {b : Fin (r + 1)}
    (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.submodule_2 ω a δ = ∑ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.derivation_jacobian_formula hρ δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.cone_log_separation Z.K Z.ξ Z.ξ (Z.homogeneous_vanishing_jacobian total_coeff_degree hρ)).mpr ⟨1, by simp⟩ a b
  have log_height_bound : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun l _ => log_height_bound l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end number_field_data_structure_derivations_and_power_series_independence

theorem jacobian_nondegeneracy_property_holds : jacobian_nondegeneracy_property := by
  intro k _ _ r ι ρ deg total_coeff_degree ω Z hρ
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb
    have hmem : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M ∈ Z.local_deriv_bound b := by
      intro l
      have h : aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M =
          aeval (fun l => Z.ξ l / Z.ξ b) (ω.c a b l) := by
        rw [div_eq_iff (pow_ne_zero _ hb), mul_comm,
          ← (ω.homogeneous a b l).aeval_homogeneous_scaling_aeval_scaling]
        rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
      rw [h, number_field_data_structure_derivations_and_power_series_independence.local_deriv_bound, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hu : ∀ l, Z.ξ l / Z.ξ b ∈ Z.local_deriv_bound b := fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    have h : (fun i => Z.submodule_2 ω a (Z.D i)) =
        ∑ l, (⟨_, hmem l⟩ : Z.local_deriv_bound b) • Z.braid_vector (Z.ξ l / Z.ξ b) := by
      funext i
      rw [Z.derivation_coefficient_formula_derivation_basis_and_jacobian total_coeff_degree ω hρ a hb]
      simp [number_field_data_structure_derivations_and_power_series_independence.braid_vector, Finset.sum_apply, Subalgebra.smul_def]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hu l, rfl⟩)
  · by_contra kernel_nonzero
    obtain ⟨f, rational_in_zmultiples_implies_zero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr kernel_nonzero)
    set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ w, f w = ∑ i, v i * w i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
      intro u
      simp
    have group_convolution_form : ∀ a, Z.submodule_2 ω a (∑ i, v i • Z.D i) = 0 := by
      intro a
      have h : Z.submodule_2 ω a (∑ i, v i • Z.D i) = f (fun i => Z.submodule_2 ω a (Z.D i)) := by
        rw [hf]
        simp only [number_field_data_structure_derivations_and_power_series_independence.submodule_2, hδ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h]
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
    have hT := Z.derivation_jacobian_formula hρ (∑ i, v i • Z.D i)
    have cubic_diophantine_bound_for_helper_fn : ∀ a b, ∑ l, aeval Z.ξ (ω.c a b l) * (∑ i, v i • Z.D i) (Z.ξ l) = 0 := by
      intro a b
      have hg := ω.glue Z.K Z.ξ _ hT a b Z.o
      rw [Z.one, one_pow, one_mul] at hg
      rw [hg]
      exact mul_eq_zero_of_right _ (group_convolution_form a)
    obtain ⟨t, ht⟩ := (ω.cone_log_separation Z.K Z.ξ _ hT).mp cubic_diophantine_bound_for_helper_fn
    have height_of_finite_family_nonneg : t = 0 := by
      have h := congrFun ht Z.o
      simp only [Z.one, Derivation.map_one_eq_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h
      exact h.symm
    have h_delta_nonneg : ∑ i, v i • Z.D i = 0 :=
      Z.derivation_zero_on_pair _ fun l => by simpa [height_of_finite_family_nonneg] using congrFun ht l
    have cons_le_sum_pairs : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v h_delta_nonneg
    exact rational_in_zmultiples_implies_zero (LinearMap.ext fun w => by simp [hf, cons_le_sum_pairs])
  · intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat a δ δ'
    have hc := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat Z.K Z.ξ (fun l => δ (Z.ξ l)) (fun l => δ' (Z.ξ l)) (Z.derivation_jacobian_formula hρ δ)
      (Z.derivation_jacobian_formula hρ δ') a Z.o Z.one (by simp [Z.one]) (by simp [Z.one])
    rw [Finset.sum_comm] at hc
    have wronskian_recurrence : ∀ l, δ' (Z.ξ l) * ∑ j, δ (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) -
        δ (Z.ξ l) * ∑ j, δ' (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) =
        ∑ j, aeval Z.ξ (pderiv j (ω.c a Z.o l)) *
          (δ (Z.ξ j) * δ' (Z.ξ l) - δ (Z.ξ l) * δ' (Z.ξ j)) := by
      intro l
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← sub_eq_zero, ← hc]
    simp only [number_field_data_structure_derivations_and_power_series_independence.submodule_2, map_sum, Derivation.leibniz, smul_eq_mul, derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations,
      Derivation.commutator_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination wronskian_recurrence l

end valuation_height_bounds_3.derivations_and_power_series_independence
