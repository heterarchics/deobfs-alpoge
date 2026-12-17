import Mathlib

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

class alg_closed_char_zero_with_transcendental_ext (k F : Type) [Field k] [Field F] [Algebra k F] : Prop where
  h_alg_closed : IsAlgClosed k
  char_zero_k : CharZero k
  finite_type_integral_finitely_generated : ∃ x : F, Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

structure valuation_subring_data_reduced_basis_valuation (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : ValuationSubring F
  h_algebra_map_mem_3 : ∀ c : k, algebraMap k F c ∈ R
  ne_top : R ≠ ⊤

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace valuation_subring_data_reduced_basis_valuation

variable (P : valuation_subring_data_reduced_basis_valuation k F)

noncomputable def maximal_ideal_power_membership_valuation_arithmetic_laurent_series (a : F) : ℕ :=
  sSup {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}

noncomputable def to_fin_conversion (a : F) : ℤ :=
  if a ∈ P.R then (P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series a : ℤ) else -(P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series a⁻¹ : ℤ)

def upper_tail_sup (n : ℤ) (a : F) : Prop := a = 0 ∨ n ≤ P.to_fin_conversion a

noncomputable def val (a : F) : k :=
  if h : ∃ c : k, P.upper_tail_sup 1 (a - algebraMap k F c) then Classical.choose h else 0

noncomputable def frame_K_of_other_place : F :=
  if h : ∃ z : F, P.to_fin_conversion z = 1 then Classical.choose h else 0

noncomputable def reduced_power (z f : F) : ℕ → F
  | 0 => f * z ^ (-(P.to_fin_conversion f))
  | n + 1 => (reduced_power z f n - algebraMap k F (P.val (reduced_power z f n))) / z

noncomputable def basis_enum (z : F) (i : ℤ) (f : F) : k :=
  if i < P.to_fin_conversion f then 0 else P.val (P.reduced_power z f (i - P.to_fin_conversion f).toNat)

noncomputable def transition_sum_vanishes (z f : F) : LaurentSeries k :=
  if h : (Function.support fun i => P.basis_enum z i f).IsPWO then ⟨fun i => P.basis_enum z i f, h⟩ else 0

end valuation_subring_data_reduced_basis_valuation

abbrev divisor_data (k F : Type) [Field k] [Field F] [Algebra k F] := valuation_subring_data_reduced_basis_valuation k F →₀ ℤ

namespace divisor_data

def degree_2 (D : divisor_data k F) : ℤ := D.sum fun _ n => n

noncomputable def witt_vector_curry (φ : valuation_subring_data_reduced_basis_valuation k F → ℤ) : divisor_data k F :=
  if h : (Function.support φ).Finite then Finsupp.ofSupportFinite φ h else 0

end divisor_data

noncomputable def property_closed_under_division (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (f : F) :
    divisor_data k F :=
  divisor_data.witt_vector_curry fun P : valuation_subring_data_reduced_basis_valuation k F => P.to_fin_conversion f

noncomputable def bounded_element_submodule (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : divisor_data k F) :
    Submodule k F :=
  Submodule.span k {f : F | ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(E P)) f}

noncomputable def kaehler_submodule (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Ω[F⁄k]) :=
  Submodule.span k {ω | ∀ P : valuation_subring_data_reduced_basis_valuation k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

noncomputable def genus_2 (k F : Type) [Field k] [Field F] [Algebra k F] : ℕ :=
  Module.finrank k (kaehler_submodule k F)

structure Frame (k F : Type) [Field k] [Field F] [Algebra k F] where
  x : F
  D : Derivation k F F
  hD : D x = 1

namespace Frame

variable (Φ : Frame k F)

noncomputable def K : divisor_data k F :=
  divisor_data.witt_vector_curry fun P : valuation_subring_data_reduced_basis_valuation k F => -(P.to_fin_conversion (Φ.D P.frame_K_of_other_place))

noncomputable def R (n : ℤ) (E : divisor_data k F) : Submodule k F :=
  bounded_element_submodule k (n • Φ.K + E)

noncomputable def residue_map_abbrev (P : valuation_subring_data_reduced_basis_valuation k F) (f : F) : k :=
  P.basis_enum P.frame_K_of_other_place (-1) (f / Φ.D P.frame_K_of_other_place)

end Frame

section Ext

variable {E : Type} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

omit [Algebra k F] [IsScalarTower k F E] in
theorem R_comap_ne_top [FiniteDimensional F E] (Q : valuation_subring_data_reduced_basis_valuation k E) :
    Q.R.comap (algebraMap F E) ≠ ⊤ := by
  intro h
  apply Q.ne_top
  have hF : ∀ a : F, algebraMap F E a ∈ Q.R := fun a => by
    have : a ∈ Q.R.comap (algebraMap F E) := by rw [h]; exact ValuationSubring.mem_top a
    exact ValuationSubring.mem_comap.mp this
  let _ : Algebra F Q.R := ((algebraMap F E).codRestrict Q.R hF).toAlgebra
  have : IsScalarTower F Q.R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [eq_top_iff]
  intro e _
  have hi : IsIntegral F e := Algebra.IsIntegral.isIntegral e
  have hi' : IsIntegral Q.R e := hi.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  rw [← hy]
  exact y.2

def valuation_subring_data_reduced_basis_valuation.restrict_2 (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : valuation_subring_data_reduced_basis_valuation k E) : valuation_subring_data_reduced_basis_valuation k F where
  R := Q.R.comap (algebraMap F E)
  h_algebra_map_mem_3 c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact Q.h_algebra_map_mem_3 c
  ne_top := R_comap_ne_top Q

noncomputable def valuation_subring_data_reduced_basis_valuation.restricted_degree (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : valuation_subring_data_reduced_basis_valuation k E) : ℕ :=
  (Q.to_fin_conversion (algebraMap F E (Q.restrict_2 F).frame_K_of_other_place)).toNat

end Ext

structure FieldIsomorphism (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] where
  σ : F ≃+* F'
  τ : k ≃+* k
  comm : ∀ c : k, σ (algebraMap k F c) = algebraMap k F' (τ c)

def valuation_subring_data_reduced_basis_valuation.map_3 {F' : Type} [Field F'] [Algebra k F'] (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) :
    valuation_subring_data_reduced_basis_valuation k F' where
  R := P.R.comap φ.σ.symm.toRingHom
  h_algebra_map_mem_3 c := by
    rw [ValuationSubring.mem_comap]
    have hc : φ.σ.symm (algebraMap k F' c) = algebraMap k F (φ.τ.symm c) := by
      apply φ.σ.injective
      rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]
    simpa [hc] using P.h_algebra_map_mem_3 (φ.τ.symm c)
  ne_top h := P.ne_top <| by
    rw [eq_top_iff]
    intro a _
    have ha : φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at ha
    simpa using ha

end bounded_height_framework.reduced_basis_valuation
