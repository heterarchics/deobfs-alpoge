import Proofs.different_kahler_approximation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module
open scoped nonZeroDivisors

section Dual
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
  (ω : Basis ι ℤ (𝓞 F))

private def localization_basis : Basis ι ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω

private def trace_form_dual_basis : Basis ι ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (localization_basis ω)

private theorem localization_basis_coeq (j : ι) : localization_basis ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j

private theorem trace_dual_basis_orthogonality_algebraic_number_theory_minkowski_3 (k j : ι) :
    Algebra.trace ℚ F (trace_form_dual_basis ω k * localization_basis ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

private theorem trace_dual_basis_repr_algebraic_number_theory_minkowski_3 (k : ι) (z : F) :
    Algebra.trace ℚ F (trace_form_dual_basis ω k * z) = (localization_basis ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (trace_form_dual_basis ω k) = (localization_basis ω).coord k := by
    refine (localization_basis ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, trace_dual_basis_orthogonality_algebraic_number_theory_minkowski_3, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'

private theorem trace_dual_basis_integral_repr (k : ι) (a : 𝓞 F) :
    Algebra.trace ℚ F (trace_form_dual_basis ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [trace_dual_basis_repr_algebraic_number_theory_minkowski_3]
  simp [localization_basis]

private theorem trace_dual_basis_expansion_algebraic_number_theory_minkowski (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * localization_basis ω j) • trace_form_dual_basis ω j := by
  conv_lhs => rw [← (trace_form_dual_basis ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_form_dual_basis, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

private theorem sum_basis_dual_eq_one : ∑ j, ((ω j : 𝓞 F) : F) * trace_form_dual_basis ω j = 1 := by
  rw [(trace_form_dual_basis ω).ext_elem_iff]
  intro i
  rw [trace_form_dual_basis, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (localization_basis ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← trace_dual_basis_repr_algebraic_number_theory_minkowski_3]
  simp only [localization_basis_coeq, trace_form_dual_basis]
  congr 1
  ring

private theorem mul_dual_basis_expansion (x : 𝓞 F) (k : ι) :
    (x : F) * trace_form_dual_basis ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * trace_form_dual_basis ω j := by
  conv_lhs => rw [trace_dual_basis_expansion_algebraic_number_theory_minkowski ω ((x : F) * trace_form_dual_basis ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * trace_form_dual_basis ω k * localization_basis ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← trace_dual_basis_integral_repr, localization_basis_coeq]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]

private theorem dual_basis_in_fractional_ideal_dual_algebraic_number_theory_minkowski_3 (k : ι) :
    trace_form_dual_basis ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := trace_dual_basis_integral_repr ω k a
  simpa using h.symm

private theorem different_integral_dual_basis_product (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) (k : ι) :
    ∃ z : 𝓞 F, (z : F) = (δ : F) * trace_form_dual_basis ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (dual_basis_in_fractional_ideal_dual_algebraic_number_theory_minkowski_3 ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2

private theorem different_ideal_decomposition (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) :
    ∃ z : ι → 𝓞 F, ∑ k, ω k * z k = δ ∧
      ∀ x : 𝓞 F, ∀ k, x * z k = ∑ j, ω.repr (x * ω j) k • z j := by
  choose z hz using different_integral_dual_basis_product ω δ hδ
  have hz' : ∀ k, algebraMap (𝓞 F) F (z k) = algebraMap (𝓞 F) F δ * trace_form_dual_basis ω k := hz
  refine ⟨z, ?_, fun x k => ?_⟩
  · apply RingOfIntegers.coe_injective
    have h : ∑ j, algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F (ω j) * trace_form_dual_basis ω j) =
        algebraMap (𝓞 F) F δ := by
      rw [← Finset.mul_sum]
      exact (congrArg (fun y : F => (δ : F) * y) (sum_basis_dual_eq_one ω)).trans (mul_one _)
    rw [map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hz']
    ring
  · apply RingOfIntegers.coe_injective
    have h : algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F x * trace_form_dual_basis ω k) =
        ∑ j, algebraMap (𝓞 F) F δ * (((ω.repr (x * ω j) k : ℤ) : F) * trace_form_dual_basis ω j) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun y : F => (δ : F) * y) (mul_dual_basis_expansion ω x k)
    rw [map_sum, map_mul, hz', mul_left_comm, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hz', zsmul_eq_mul]
    ring

end Dual

theorem different_ideal_kahler_vanishing : different_kahler_vanishing := by
  intro F _ _ δ x hδ
  classical
  set ω := RingOfIntegers.basis F
  obtain ⟨z, hsum, hmul⟩ := different_ideal_decomposition ω δ hδ
  have hA : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) =
      x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) + δ • KaehlerDifferential.D ℤ (𝓞 F) x := by
    rw [Finset.smul_sum, ← hsum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_add, smul_smul]
    rw [mul_comm (ω k) x]
  have hB : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) =
      x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) := by
    simp only [hmul, map_sum, map_zsmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ k, ω k • (ω.repr (x * ω j) k • KaehlerDifferential.D ℤ (𝓞 F) (z j)) =
        (ω.repr (x * ω j) k • ω k) • KaehlerDifferential.D ℤ (𝓞 F) (z j) := fun k => by
      rw [smul_assoc, smul_comm]
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_smul, ω.sum_repr, smul_smul]
  have h := hA.symm.trans hB
  simpa using h

end bounded_height_framework.algebraic_number_theory_minkowski
