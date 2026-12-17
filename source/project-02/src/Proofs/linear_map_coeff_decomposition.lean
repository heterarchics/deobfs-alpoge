import Proofs.principal_divisor_class
import Proofs.laurent_uniformizer_coeff

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace laurent_coefficient_valuation.coefficient_linear_map_decomposition

open laurent_coefficient_valuation.laurent_uniformizer_coefficients

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : valuation_subring_data_reduced_basis_valuation k F)

private theorem scalar_closure_of_R {c : k} {x : F} (hx : x ∈ P.R) : c • x ∈ P.R := by
  rw [Algebra.smul_def]
  exact mul_mem (P.h_algebra_map_mem_3 c) hx

private noncomputable def coeff_extraction_linear_map_coefficient_linear_map_decomposition (φ : F →ₐ[k] LaurentSeries k) (i : ℤ) : F →ₗ[k] k where
  toFun x := (φ x).coeff i
  map_add' x y := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c x := by rw [laurent_map_smul_coeff, RingHom.id_apply, smul_eq_mul]

private theorem linear_map_expand_in_basis (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (Ψ : F →ₗ[k] F) (M : ℕ) (existence_of_differentiable_determinant_function : ∀ r ∈ P.R, Ψ (z ^ M * r) = 0) {w : F} (hw : w ∈ P.R) :
    Ψ w = ∑ j ∈ Finset.range M, (φ w).coeff j • Ψ (z ^ j) := by
  obtain ⟨r, hr, he⟩ := valuation_ring_truncation_expansion P φ hz hR hw M
  conv_lhs => rw [he]
  rw [map_add, existence_of_differentiable_determinant_function r hr, add_zero, map_sum]
  simp only [map_smul]

theorem trace_formula_and_range_condition (hT : invariant_submodule_trace_decomposition) (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (Ψ : F →ₗ[k] F) (M : ℕ) (h_zero_locus_prop : ∀ v, Ψ v ∈ P.R) (existence_of_differentiable_determinant_function : ∀ r ∈ P.R, Ψ (z ^ M * r) = 0) :
    eventually_finite_rank_endomorphism Ψ ∧ stable_trace Ψ = ∑ i ∈ Finset.range M, (φ (Ψ (z ^ i))).coeff i := by
  let v : Fin M → F := fun i => Ψ (z ^ (i : ℕ))
  let W : Submodule k F := Submodule.span k (Set.range v)
  have noetherian_implies_local_constancy : ∀ w ∈ W, w ∈ P.R := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h_zero_locus_prop _
    | zero => exact P.R.zero_mem
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact scalar_closure_of_R P hx
  have h_mem_iff_4 : ∀ w ∈ P.R, Ψ w ∈ W := by
    intro w hw
    rw [linear_map_expand_in_basis P φ hz hR Ψ M existence_of_differentiable_determinant_function hw, Finset.sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hinv : ∀ w ∈ W, Ψ w ∈ W := fun w hw => h_mem_iff_4 w (noetherian_implies_local_constancy w hw)
  have hfin : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range v)
  have house_pow_le_pow_house : ∀ u, (Ψ ^ 2) u ∈ W := by
    intro u
    rw [pow_two, Module.End.mul_apply]
    exact h_mem_iff_4 _ (h_zero_locus_prop u)
  obtain ⟨hfp, pred_trace⟩ := hT k F Ψ W 2 hinv hfin house_pow_le_pow_house
  refine ⟨hfp, ?_⟩
  rw [pred_trace]
  let ρ : W →ₗ[k] (Fin M → k) := LinearMap.pi fun i => (coeff_extraction_linear_map_coefficient_linear_map_decomposition φ (i : ℕ)).comp W.subtype
  let τ : (Fin M → k) →ₗ[k] W :=
    Fintype.linearCombination k (fun i : Fin M => (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : W))
  have hfac : Ψ.restrict hinv = τ ∘ₗ ρ := by
    ext w
    simp only [LinearMap.coe_restrict_apply, LinearMap.comp_apply, τ, ρ,
      Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, LinearMap.pi_apply,
      Submodule.coe_subtype]
    rw [linear_map_expand_in_basis P φ hz hR Ψ M existence_of_differentiable_determinant_function (noetherian_implies_local_constancy w w.2), Finset.sum_range]
    rfl
  rw [hfac, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin M)),
    Matrix.trace, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, τ, ρ, Fintype.linearCombination_apply_single,
    LinearMap.pi_apply, Submodule.coe_subtype, one_smul]
  rfl

theorem commutator_coefficient_symmetry (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (X Y : F →ₗ[k] F) (c M : ℕ) (hcM : c ≤ M)
    (hX : ∀ j : ℕ, X (z ^ j) ∈ P.R) (hY : ∀ j : ℕ, Y (z ^ j) ∈ P.R)
    (log_height_nonneg_4 : ∀ r ∈ P.R, Y (z ^ c * r) = 0)
    (h_log_height_nonneg_4 : ∀ r ∈ P.R, ∀ i : ℕ, i < c → (φ (X (z ^ M * r))).coeff i = 0) :
    ∑ i ∈ Finset.range M, (φ (X (Y (z ^ i)))).coeff i =
      ∑ i ∈ Finset.range M, (φ (Y (X (z ^ i)))).coeff i := by
  have h_phi_pow : ∀ m : ℕ, z ^ m ∈ P.R := fun m =>
    (hR _).2 fun i hi => by rw [laurent_uniformizer_pow_coeff_nat φ hz, ite_eq_right_iff.2 fun h => by omega]
  have hright : ∀ i : ℕ, (φ (Y (X (z ^ i)))).coeff i =
      ∑ j ∈ Finset.range c, (φ (X (z ^ i))).coeff j * (φ (Y (z ^ j))).coeff i := by
    intro i
    obtain ⟨r, hr, he⟩ := valuation_ring_truncation_expansion P φ hz hR (hX i) c
    conv_lhs => rw [he]
    rw [map_add, log_height_nonneg_4 r hr, add_zero, map_sum, map_sum, HahnSeries.coeff_sum]
    simp only [map_smul, laurent_map_smul_coeff]
  have hleft : ∀ i : ℕ, i < c → (φ (X (Y (z ^ i)))).coeff i =
      ∑ j ∈ Finset.range M, (φ (Y (z ^ i))).coeff j * (φ (X (z ^ j))).coeff i := by
    intro i hi
    obtain ⟨r, hr, he⟩ := valuation_ring_truncation_expansion P φ hz hR (hY i) M
    conv_lhs => rw [he]
    rw [map_add, map_add, HahnSeries.coeff_add, h_log_height_nonneg_4 r hr i hi, add_zero, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp only [map_smul, laurent_map_smul_coeff]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∈ Finset.Ico c M, (φ (X (Y (z ^ i)))).coeff i = 0 := by
    intro i hi
    have hci : c ≤ i := (Finset.mem_Ico.1 hi).1
    have : z ^ i = z ^ c * z ^ (i - c) := by rw [← pow_add, Nat.add_sub_cancel' hci]
    rw [this, log_height_nonneg_4 _ (h_phi_pow _), map_zero, map_zero, HahnSeries.coeff_zero]
  rw [← Finset.sum_range_add_sum_Ico _ hcM, Finset.sum_eq_zero house_zero_eq_zero_house_function_and_theta_polynomials, add_zero,
    Finset.sum_congr rfl fun i hi => hleft i (Finset.mem_range.1 hi),
    Finset.sum_congr rfl fun i _ => hright i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end laurent_coefficient_valuation.coefficient_linear_map_decomposition

end bounded_height_framework.reduced_basis_valuation
