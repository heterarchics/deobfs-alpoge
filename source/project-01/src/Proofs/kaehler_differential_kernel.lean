module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Cotangent

@[expose] public section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

section Euler

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

theorem algebra_map_minus_eval_in_kernel (ψ : A →ₐ[k] k) (t : A) :
    t - algebraMap k A (ψ t) ∈ RingHom.ker ψ := by
  simp [RingHom.mem_ker]

noncomputable def cotangent_derivation_from_point (ψ : A →ₐ[k] k) :
    Derivation k A (RingHom.ker ψ).Cotangent where
  toFun t := (RingHom.ker ψ).toCotangent ⟨_, algebra_map_minus_eval_in_kernel ψ t⟩
  map_add' s t := by
    rw [← map_add]
    congr 1
    ext
    simp only [map_add, Submodule.coe_add]
    ring
  map_smul' c t := by
    rw [RingHom.id_apply]
    refine Eq.trans ?_ (algebraMap_smul A c _)
    rw [← LinearMap.map_smul]
    congr 1
    ext
    simp only [Submodule.coe_smul, smul_eq_mul, Algebra.smul_def, map_mul, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring
  map_one_eq_zero' := by
    show (RingHom.ker ψ).toCotangent _ = 0
    rw [Ideal.toCotangent_eq_zero]
    simp
  leibniz' a b := by
    show (RingHom.ker ψ).toCotangent _ = a • (RingHom.ker ψ).toCotangent _ +
      b • (RingHom.ker ψ).toCotangent _
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add, Ideal.toCotangent_eq]
    have h : a * b - algebraMap k A (ψ (a * b)) - ((a • (⟨_, algebra_map_minus_eval_in_kernel ψ b⟩ :
        RingHom.ker ψ) + b • ⟨_, algebra_map_minus_eval_in_kernel ψ a⟩ : RingHom.ker ψ) : A) =
        -((a - algebraMap k A (ψ a)) * (b - algebraMap k A (ψ b))) := by
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul, map_mul]
      ring
    rw [h, pow_two]
    exact neg_mem (Ideal.mul_mem_mul (algebra_map_minus_eval_in_kernel ψ a) (algebra_map_minus_eval_in_kernel ψ b))

end Euler

theorem kaehler_differential_section_existence {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Module.Projective A Ω[A⁄k]] (ψ : A →ₐ[k] k) :
    ∃ φ : Ω[A⁄k] →ₗ[A] A, (∀ ω, φ ω ∈ RingHom.ker ψ) ∧
      ∀ t ∈ RingHom.ker ψ, φ (KaehlerDifferential.D k A t) - t ∈ RingHom.ker ψ ^ 2 := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (RingHom.ker ψ).toCotangent
    (cotangent_derivation_from_point ψ).liftKaehlerDifferential (RingHom.ker ψ).toCotangent_surjective
  refine ⟨(RingHom.ker ψ).subtype ∘ₗ h, fun ω => (h ω).2, fun t ht => ?_⟩
  have key := congr($hh (KaehlerDifferential.D k A t))
  rw [LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D] at key
  have ht' : cotangent_derivation_from_point ψ t = (RingHom.ker ψ).toCotangent ⟨t, ht⟩ := by
    show (RingHom.ker ψ).toCotangent _ = _
    congr 1
    ext
    simp [RingHom.mem_ker.mp ht]
  rw [ht', Ideal.toCotangent_eq] at key
  simpa using key

theorem kaehler_differential_power_iteration {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (ψ : A →ₐ[k] k) (φ : Ω[A⁄k] →ₗ[A] A) (hφ : ∀ ω, φ ω ∈ RingHom.ker ψ)
    (hφ' : ∀ t ∈ RingHom.ker ψ, φ (KaehlerDifferential.D k A t) - t ∈ RingHom.ker ψ ^ 2) (n : ℕ) :
    ∀ t ∈ RingHom.ker ψ ^ n, φ (KaehlerDifferential.D k A t) - n * t ∈ RingHom.ker ψ ^ (n + 1) := by
  induction n with
  | zero => intro t _; simpa using hφ _
  | succ n ih =>
    intro t ht
    rw [pow_succ'] at ht
    refine Submodule.mul_induction_on ht (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · have e : φ (KaehlerDifferential.D k A (a * b)) - ((n + 1 : ℕ) : A) * (a * b) =
          a * (φ (KaehlerDifferential.D k A b) - n * b) +
            b * (φ (KaehlerDifferential.D k A a) - a) := by
        rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      rw [e]
      refine add_mem ?_ ?_
      · rw [pow_succ' _ (n + 1)]
        exact Ideal.mul_mem_mul ha (ih b hb)
      · rw [show n + 1 + 1 = n + 2 by rfl, pow_add]
        exact Ideal.mul_mem_mul hb (hφ' a ha)
    · convert add_mem hx hy using 1
      rw [map_add, map_add]
      ring

theorem closed_form_in_high_kernel_power {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Module.Projective A Ω[A⁄k]] (ψ : A →ₐ[k] k) {f : A} (hf : KaehlerDifferential.D k A f = 0) (ν : ℕ) :
    f - algebraMap k A (ψ f) ∈ RingHom.ker ψ ^ ν := by
  obtain ⟨φ, hφ, hφ'⟩ := kaehler_differential_section_existence ψ
  set t := f - algebraMap k A (ψ f) with ht
  have hE : φ (KaehlerDifferential.D k A t) = 0 := by
    rw [ht, map_sub, hf, Derivation.map_algebraMap, sub_zero, map_zero]
  induction ν with
  | zero => simp
  | succ ν ih =>
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · rw [zero_add, pow_one]
      exact algebra_map_minus_eval_in_kernel ψ f
    have h1 := kaehler_differential_power_iteration ψ φ hφ hφ' ν t ih
    rw [hE, zero_sub, neg_mem_iff] at h1
    have hν' : (ν : k) ≠ 0 := Nat.cast_ne_zero.mpr hν.ne'
    have e : t = algebraMap k A (ν : k)⁻¹ * ((ν : A) * t) := by
      rw [← mul_assoc, ← map_natCast (algebraMap k A), ← map_mul, inv_mul_cancel₀ hν', map_one,
        one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ h1

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
