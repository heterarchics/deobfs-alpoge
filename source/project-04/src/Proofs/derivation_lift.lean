module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace derivation_lift_etale_smooth

open MvPolynomial

section section_scope_3

variable {k P σ : Type*} [CommRing k] [CommRing P] [Algebra k P]

private noncomputable def coeffwise_derivation_lift (D : Derivation k P P) (f : MvPolynomial σ P) :
    MvPolynomial σ P :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero f.coeff)

private theorem map_coeff_coeff (D : Derivation k P P) (f : MvPolynomial σ P) (m : σ →₀ ℕ) :
    (coeffwise_derivation_lift D f).coeff m = D (f.coeff m) := rfl

private noncomputable def lift_derivation_to_mvpolynomial_derivation_lift_etale_smooth (D : Derivation k P P) :
    Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
  Derivation.mk'
    { toFun := coeffwise_derivation_lift D
      map_add' := fun f g => by ext m; simp [map_coeff_coeff]
      map_smul' := fun c f => by ext m; simp [map_coeff_coeff] }
    (fun f g => by
      classical
      ext m
      change (coeffwise_derivation_lift D (f * g)).coeff m = (f * coeffwise_derivation_lift D g + g * coeffwise_derivation_lift D f).coeff m
      rw [mul_comm g, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_coeff_coeff, coeff_mul, coeff_mul, coeff_mul, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [map_coeff_coeff, smul_eq_mul, mul_comm])

private theorem lift_derivation_coeff_formula (D : Derivation k P P) (f : MvPolynomial σ P)
    (m : σ →₀ ℕ) : (lift_derivation_to_mvpolynomial_derivation_lift_etale_smooth D f).coeff m = D (f.coeff m) := rfl

private theorem lift_derivation_on_constant (D : Derivation k P P) (p : P) :
    lift_derivation_to_mvpolynomial_derivation_lift_etale_smooth (σ := σ) D (C p) = C (D p) := by
  classical
  ext m
  rw [lift_derivation_coeff_formula, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem lift_derivation_on_variable (D : Derivation k P P) (i : σ) :
    lift_derivation_to_mvpolynomial_derivation_lift_etale_smooth D (X i : MvPolynomial σ P) = 0 := by
  classical
  ext m
  rw [lift_derivation_coeff_formula, coeff_X]
  split_ifs <;> simp

end section_scope_3

theorem derivation_lift_compatibility_derivation_lift_etale_smooth {k P C σ : Type*} [CommRing k] [CommRing P]
    [CommRing C] [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    (φ : MvPolynomial σ P →ₐ[P] C) (hφ : Function.Surjective φ)
    (D : Derivation k P P) (E : Derivation k C C)
    (hE : ∀ p, E (algebraMap P C p) = algebraMap P C (D p)) :
    ∃ E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P),
      (∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p)) ∧ ∀ s, φ (E' s) = E (φ s) := by
  let y : σ → MvPolynomial σ P := fun j => Function.surjInv hφ (E (φ (X j)))
  have hy : ∀ j, φ (y j) = E (φ (X j)) := fun j => Function.surjInv_eq hφ _
  let E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
    lift_derivation_to_mvpolynomial_derivation_lift_etale_smooth D + (mkDerivation P y).restrictScalars k
  have h_maps_constants : ∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p) := fun p => by
    simp [E', Derivation.restrictScalars_apply, lift_derivation_on_constant, derivation_C]
  have h_eval_eq_3 : ∀ j, E' (X j) = y j := fun j => by
    simp [E', Derivation.restrictScalars_apply, lift_derivation_on_variable, mkDerivation_X]
  have phi_eq_f : ∀ p, φ (MvPolynomial.C p) = algebraMap P C p := fun p => by
    rw [← algebraMap_eq, AlgHom.commutes]
  refine ⟨E', h_maps_constants, fun s => ?_⟩
  induction s using MvPolynomial.induction_on with
  | C p => rw [h_maps_constants, phi_eq_f, phi_eq_f, hE]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h_eval_eq_3, hy, hf,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

end derivation_lift_etale_smooth
