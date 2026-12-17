module
public import Proofs.kahler_differential_scheme_2
public import Proofs.distinguished_localization
public import Proofs.two_var_rational_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry V_structure

attribute [-instance] V_structure.charZero_instance_V_K

private lemma Multi_scalar_mul_first {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) (c : R) (u : M) :
    c • exteriorPower.ιMulti R n (fun _ : Fin n => u) =
      exteriorPower.ιMulti R n (fun _ : Fin n => c • u) := by
  subst hn
  apply (exteriorPower.oneEquiv R M).injective
  simp [exteriorPower.oneEquiv_ιMulti]

private lemma Multi_nonzero_first {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) {u : M} (hu : u ≠ 0) :
    exteriorPower.ιMulti R n (fun _ : Fin n => u) ≠ 0 := by
  subst hn
  intro h
  apply hu
  simpa [exteriorPower.oneEquiv_ιMulti] using congrArg (exteriorPower.oneEquiv R M) h

theorem coordinate_membership_from_residue_kahler_differential_scheme_theory_3 : coordinate_membership_from_residue_kahler_differential_scheme_theory_2 := by
  intro F _ _ P s x hs hx
  have height_of_finite_family_nonneg : (second_coordinate_kahler_differential_scheme_theory : instance_kahler_differential_scheme_theory_2.K) ≠ 0 := distinguished_element_nonzero_main_result
  have hD : KaehlerDifferential.D ℚ instance_kahler_differential_scheme_theory_2.K second_coordinate_kahler_differential_scheme_theory ≠ 0 :=
    kaehler_differential_nonzero_instance
  have height_eq_one_when_in_ring : (second_coordinate_kahler_differential_scheme_theory : instance_kahler_differential_scheme_theory_2.K) - 1 ≠ 0 := by
    intro h
    apply hD
    rw [sub_eq_zero.mp h]
    exact Derivation.map_one_eq_zero _
  have complex_sign_to_zmod2 : ∀ i, (![1, x] : Fin 2 → F) i =
      P.iso ((instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom
        ((![1, s] : Fin 2 → instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt) i)) := by
    intro i
    fin_cases i
    · simp
    · simp [hx]
  have hunit : ∃ i, IsUnit ((![1, s] : Fin 2 → instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt) i) :=
    ⟨0, by simp⟩
  constructor
  · have hc : ∀ i : Fin 2, coordinate_pair i =
        algebraMap (instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt) instance_kahler_differential_scheme_theory_2.K
          ((![1, s] : Fin 2 → instance_kahler_differential_scheme_theory_2.X.presheaf.stalk P.pt) i) •
            (1 : instance_kahler_differential_scheme_theory_2.K) := by
      intro i
      fin_cases i
      · simp only [coordinate_pair, Fin.zero_eta, Matrix.cons_val_zero, map_one, one_smul]
        rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          mul_one]
        rw [hs]
        rfl
    exact ⟨1, ![1, s], one_ne_zero, hc, hunit, complex_sign_to_zmod2⟩
  · have hw : kaehler_differential_section 0 ≠ 0 := by
      simp only [kaehler_differential_section, Matrix.cons_val_zero]
      exact Multi_nonzero_first rfl (smul_ne_zero (inv_ne_zero (mul_ne_zero height_of_finite_family_nonneg height_eq_one_when_in_ring)) hD)
    refine ⟨kaehler_differential_section 0, ![1, s], hw, ?_, hunit, complex_sign_to_zmod2⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hs]
      simp only [kaehler_differential_section, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [Multi_scalar_mul_first (n := instance_kahler_differential_scheme_theory_2.dim) rfl, smul_smul]
      congr 3
      field_simp

end bounded_height_framework.V.extended_scheme_height_properties
