module
public import Proofs.cross_ratio_height_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

def lift_homogeneous : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x

def lift_nonvanishing : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0

def nondegenerate_scalar_invariance : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.degenerate_orbit_condition (a • x) ↔ f.degenerate_orbit_condition x)

def nondegenerate_lift_preservation : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (x : Fin 2 → F), f.degenerate_orbit_condition x → f.degenerate_orbit_condition (f.lift x)

def bounded_nondegenerate_root_count_height_conjectures_and_cross_ratio_2 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (S : Set F) (B : ℕ),
    {t : F | f.degenerate_orbit_condition ![t, 1]} ⊆ S → S.encard ≤ B → f.degenerate_orbit_count_bound (B + 1)

end bounded_height_framework.height_conjectures_and_cross_ratio
