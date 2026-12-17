module
public import Proofs.dual_lift_valuations
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.Lift
open Module Polynomial IntermediateField

namespace galois_automorphism_order

variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem nontrivial_galois_auto_order_and_fixed_field {l : ℕ} (σ : F ≃ₐ[E] F) (hl : l.Prime) (hd : finrank E F = l) (hσ : σ ≠ 1) :
    orderOf σ = l ∧ ∀ y : F, σ y = y → y ∈ Set.range (algebraMap E F) := by
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  set K := fixedField (Subgroup.zpowers σ) with hK
  have exp_upper_bound : finrank K F = orderOf σ := by
    rw [hK, finrank_fixedField_eq_card, Nat.card_zpowers]
  have h_aux_3 := Module.finrank_mul_finrank E K F
  rw [exp_upper_bound, hd] at h_aux_3
  have hdvd : orderOf σ ∣ l := ⟨finrank E K, by rw [← h_aux_3, mul_comm]⟩
  have kernel_nonzero : orderOf σ ≠ 1 := fun h => hσ (orderOf_eq_one_iff.mp h)
  have add_order_eq_n_2 : orderOf σ = l := (hl.eq_one_or_self_of_dvd _ hdvd).resolve_left kernel_nonzero
  refine ⟨add_order_eq_n_2, fun y hy => ?_⟩
  have energy_eq : finrank E K = 1 := by
    rw [add_order_eq_n_2] at h_aux_3
    exact Nat.eq_of_mul_eq_mul_right hl.pos (by rw [one_mul]; exact h_aux_3)
  have hbot : K = ⊥ := finrank_eq_one_iff.mp energy_eq
  have y_hyp : y ∈ K := by
    rw [hK, mem_fixedField_iff]
    intro τ hτ
    have house_pow_le_pow_house : ∀ n : ℕ, (σ ^ n) y = y := by
      intro n
      induction n with
      | zero => simp
      | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hy, ih]
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hτ
    exact house_pow_le_pow_house n
  rw [hbot] at y_hyp
  exact mem_bot.mp y_hyp

end galois_automorphism_order

public theorem galois_auto_order_proof : galois_automorphism_order := by
  intro E F _ _ _ _ _ _ l σ hl hd hσ
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  obtain ⟨add_order_eq_n_2, hfix⟩ := galois_automorphism_order.nontrivial_galois_auto_order_and_fixed_field σ hl hd hσ
  haveI : NeZero (l : dual_algebraic_closure_Q) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  obtain ⟨ζ, h_root_lifting_2⟩ := IsAlgClosed.exists_root (cyclotomic l dual_algebraic_closure_Q) (degree_cyclotomic_pos l dual_algebraic_closure_Q hl.pos).ne'
  have hζ : IsPrimitiveRoot ζ l := isRoot_cyclotomic_iff.mp h_root_lifting_2
  have h_prim_root : IsPrimitiveRoot (algebraMap dual_algebraic_closure_Q E ζ) l := hζ.map_of_injective (algebraMap dual_algebraic_closure_Q E).injective
  have bounded_integral_power_and_root : IsRoot (minpoly E σ.toLinearMap) (algebraMap dual_algebraic_closure_Q E ζ) := by
    rw [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), add_order_eq_n_2]
    simp [h_prim_root.pow_eq_one]
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_of_isRoot bounded_integral_power_and_root).exists_hasEigenvector
  have h_sigma_cond : σ z = algebraMap dual_algebraic_closure_Q F ζ * z := by
    have h := hz.apply_eq_smul
    rw [AlgEquiv.toLinearMap_apply] at h
    rw [h, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have norm_nonneg_z : z ≠ 0 := hz.2
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  refine ⟨ζ, z, hζ, norm_nonneg_z, h_sigma_cond, ?_, ?_⟩
  · apply hfix
    rw [map_pow, h_sigma_cond, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]
  · have h_aux_3 := Module.finrank_mul_finrank E E⟮z⟯ F
    rw [hd] at h_aux_3
    rcases hl.eq_one_or_self_of_dvd _ ⟨_, h_aux_3.symm⟩ with h1 | hl'
    · exfalso
      have z_not_in_lattice : z ∈ (⊥ : IntermediateField E F) := finrank_eq_one_iff.mp h1 ▸ mem_adjoin_simple_self E z
      obtain ⟨e, rfl⟩ := mem_bot.mp z_not_in_lattice
      rw [AlgEquiv.commutes] at h_sigma_cond
      have h0 : (algebraMap dual_algebraic_closure_Q F ζ - 1) * algebraMap E F e = 0 := by
        rw [sub_mul, ← h_sigma_cond, one_mul, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · apply hζ1
        rw [sub_eq_zero, ← map_one (algebraMap dual_algebraic_closure_Q F)] at h
        exact (algebraMap dual_algebraic_closure_Q F).injective h
      · exact norm_nonneg_z h
    · rw [hl'] at h_aux_3
      exact finrank_eq_one_iff_eq_top.mp (Nat.eq_of_mul_eq_mul_left hl.pos (by rw [mul_one]; exact h_aux_3))

end bounded_height_framework_2.gaussian_theta_transformations.Dual.Lift
