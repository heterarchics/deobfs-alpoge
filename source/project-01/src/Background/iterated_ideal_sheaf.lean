import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.prime_ideal_intersection
import Background.ideal_sheaf_pullback
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

noncomputable def scheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution {X : Scheme.{u}} (d : scheme_tower X)
    (I : X.IdealSheafData) (m : ℕ) : ∀ i : ℕ, (d.obj i).IdealSheafData
  | 0 => I.comap d.isoZero.hom
  | (i + 1) =>
      scale_lattice_mod_M ((d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (d.map i))
        (ideal_sheaf_data_comap (d.map i) (d.center i)) m

@[simp]
theorem scheme_tower.iterated_ideal_base_case {X : Scheme.{u}} (d : scheme_tower X)
    (I : X.IdealSheafData) (m : ℕ) :
    d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m 0 = I.comap d.isoZero.hom := rfl

@[simp]
theorem scheme_tower.iterated_ideal_succ_case {X : Scheme.{u}} (d : scheme_tower X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ) :
    d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (i + 1) =
      scale_lattice_mod_M ((d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (d.map i))
        (ideal_sheaf_data_comap (d.map i) (d.center i)) m := rfl

theorem scheme_tower.iterated_ideal_divisibility {X : Scheme.{u}} (d : scheme_tower X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ)
    (h : ∃ B : (d.obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * B =
        (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (d.map i)) :
    ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (i + 1) =
      (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (d.map i) := by
  rw [d.iterated_ideal_succ_case I m i]
  exact ideal_quotient_by_power_spec _ _ m h

noncomputable def scheme_tower.iterated_boundary_list {X : Scheme.{u}} (d : scheme_tower X)
    (E : List X.IdealSheafData) : ∀ i : ℕ, List (d.obj i).IdealSheafData
  | 0 => E.map (fun D => D.comap d.isoZero.hom)
  | (i + 1) =>
      (d.iterated_boundary_list E i).map (ideal_sheaf_data_ker_of_morphism (d.map i) (d.center i)) ++
        [ideal_sheaf_data_comap (d.map i) (d.center i)]

@[simp]
theorem scheme_tower.iterated_boundary_list_zero {X : Scheme.{u}} (d : scheme_tower X)
    (E : List X.IdealSheafData) :
    d.iterated_boundary_list E 0 = E.map (fun D => D.comap d.isoZero.hom) := rfl

@[simp]
theorem scheme_tower.iterated_boundary_list_succ {X : Scheme.{u}} (d : scheme_tower X)
    (E : List X.IdealSheafData) (i : ℕ) :
    d.iterated_boundary_list E (i + 1) =
      (d.iterated_boundary_list E i).map (ideal_sheaf_data_ker_of_morphism (d.map i) (d.center i)) ++
        [ideal_sheaf_data_comap (d.map i) (d.center i)] := rfl

theorem scheme_tower.iterated_boundary_list_length {X : Scheme.{u}} (d : scheme_tower X)
    (E : List X.IdealSheafData) (i : ℕ) :
    (d.iterated_boundary_list E i).length = E.length + i := by
  induction i with
  | zero =>
      rw [d.iterated_boundary_list_zero E, List.length_map]
      omega
  | succ j ih =>
      rw [d.iterated_boundary_list_succ E j, List.length_append, List.length_map, ih,
        List.length_cons, List.length_nil]
      omega

structure scheme_tower.tower_conditions {k : Type u} [Field k] {X : Scheme.{u}} (d : scheme_tower X)
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : Prop where
  exists_mth_root_in_idele_group : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
    ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * B =
      (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (d.map i)
  h_tower_cond : ∀ i < d.length,
    ((d.center i).support : Set ↥(d.obj i)) ⊆ ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m
  boundary_chart_smooth_morphism : ∀ i < d.length,
    AlgebraicGeometry.Smooth ((d.center i).subschemeι ≫ d.proj i ≫ p)
  boundary_chart_satisfies_condition : ∀ i < d.length,
    locally_generated_by_chart (d.proj i ≫ p) (d.center i) (d.iterated_boundary_list E i)

noncomputable def scheme_tower.build_tower_object {k : Type u} [Field k] {X : Scheme.{u}}
    (d : scheme_tower X) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (h : d.tower_conditions p I m E) : deformation_data_ideal_sheaf_smooth_resolution p I m E where
  toscheme_tower := d
  proj := d.proj
  proj_zero := d.proj_zero_2
  proj_succ := d.proj_succ
  ideal := d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m
  boundary := d.iterated_boundary_list E
  derivation_closed_ideal_is_zero := rfl
  boundary_zero := rfl
  h_tower_cond := h.h_tower_cond
  boundary_chart_smooth_morphism := h.boundary_chart_smooth_morphism
  boundary_chart_satisfies_condition := h.boundary_chart_satisfies_condition
  tower_index_bound := fun i hi => d.iterated_ideal_divisibility I m i (h.exists_mth_root_in_idele_group i hi)
  h_tower := fun i _ => d.iterated_boundary_list_succ E i

section section_name_18

variable {k : Type u} [Field k] {X : Scheme.{u}} (d : scheme_tower X)
  (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
  (E : List X.IdealSheafData) (h : d.tower_conditions p I m E)

@[simp]
theorem scheme_tower.tower_object_underlying_eq :
    (d.build_tower_object p I m E h).toscheme_tower = d := rfl

@[simp]
theorem scheme_tower.tower_object_length_eq :
    (d.build_tower_object p I m E h).length = d.length := rfl

theorem scheme_tower.tower_object_obj_eq (i : ℕ) :
    (d.build_tower_object p I m E h).obj i = d.obj i := rfl

@[simp]
theorem scheme_tower.tower_object_center_eq (i : ℕ) :
    (d.build_tower_object p I m E h).center i = d.center i := rfl

@[simp]
theorem scheme_tower.tower_object_map_eq (i : ℕ) :
    (d.build_tower_object p I m E h).map i = d.map i := rfl

@[simp]
theorem scheme_tower.tower_object_proj_eq (i : ℕ) :
    (d.build_tower_object p I m E h).proj i = d.proj i := rfl

@[simp]
theorem scheme_tower.tower_object_ideal_eq (i : ℕ) :
    (d.build_tower_object p I m E h).ideal i = d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i := rfl

@[simp]
theorem scheme_tower.boundary_eq_computed_boundary (i : ℕ) :
    (d.build_tower_object p I m E h).boundary i = d.iterated_boundary_list E i := rfl

@[simp]
theorem scheme_tower.tow_eq_target :
    (d.build_tower_object p I m E h).to_ideal_sheaf_data.toblowup_sequence = d.to_sphereLike :=
  deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain _

end section_name_18

private theorem ideal_mul_cancel_le {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I ≤ J := by
  intro a ha
  have h1 : f * a ∈ Ideal.span ({f} : Set R) * J := by
    rw [← h]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) ha
  obtain ⟨z, hz, hfz⟩ := Ideal.mem_span_singleton_mul.mp h1
  have hza : a = z := ((mul_cancel_left_mem_nonZeroDivisors hf).mp hfz).symm
  rw [hza]
  exact hz

private theorem ideal_mul_cancel_eq {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I = J :=
  le_antisymm (ideal_mul_cancel_le hf h) (ideal_mul_cancel_le hf h.symm)

private theorem ideal_sheaf_mul_cancel_stalk {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (h : F * A = F * B) (x : ↥Y) :
    stalk_ideal A x = stalk_ideal B x := by
  obtain ⟨U, f, hxU, hf, h_main_20⟩ := hF x
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens))) ↑(Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have : IsLocalization
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) :=
    IsAffineOpen.isLocalization_stalk U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have hnzd : (CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f ∈
      nonZeroDivisors ↑(Y.presheaf.stalk x) :=
    IsLocalization.map_nonZeroDivisors_le
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) ⟨f, hf, rfl⟩
  have h_nonzero_9 : stalk_ideal F x =
      Ideal.span ({(CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f} :
        Set ↑(Y.presheaf.stalk x)) := by
    rw [stalk_ideal_eq_germ_image F x U hxU, h_main_20, Ideal.map_span, Set.image_singleton]
  have hmul : stalk_ideal F x * stalk_ideal A x = stalk_ideal F x * stalk_ideal B x := by
    rw [← stalk_map_mul, ← stalk_map_mul, h]
  rw [h_nonzero_9] at hmul
  exact ideal_mul_cancel_eq hnzd hmul

private theorem ideal_sheaf_ext_stalk {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ x : ↥Y, stalk_ideal A x = stalk_ideal B x) : A = B := by
  apply Scheme.IdealSheafData.ext
  funext V
  apply Ideal.eq_of_localization_maximal
  intro P hP
  have : P.IsPrime := hP.isPrime
  have hx : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈ (V : Y.Opens) := by
    have hr : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈
        Set.range (IsAffineOpen.fromSpec V.2) := Set.mem_range_self _
    rw [IsAffineOpen.range_fromSpec V.2] at hr
    exact hr
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf
      (⟨IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _), hx⟩ : ↥(V : Y.Opens))
  have : IsLocalization P.primeCompl
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    IsAffineOpen.isLocalization_stalk' V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) hx
  have key := h (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))
  rw [stalk_ideal_eq_germ_image A _ V hx, stalk_ideal_eq_germ_image B _ V hx] at key
  exact IsLocalization.ideal_map_localization_independent P.primeCompl key

theorem invertible_pullback {X' X : Scheme.{u}} {f : X' ⟶ X}
    {Z : X.IdealSheafData} (h : normalized_blowup f Z) :
    locally_principal_ideal (ideal_sheaf_data_comap f Z) := by
  rw [ideal_sheaf_data_comap_eq]
  exact normalized_blowup.implies_comap h

theorem invertible_pow {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (m : ℕ) : locally_principal_ideal (F ^ m) := by
  intro x
  obtain ⟨U, f, hxU, hf, h_main_20⟩ := hF x
  refine ⟨U, f ^ m, hxU, pow_mem hf m, ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  show F.ideal U ^ m = _
  rw [h_main_20, Ideal.span_singleton_pow]

theorem ideal_sheaf_mul_cancel {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (h : F * A = F * B) : A = B :=
  ideal_sheaf_ext_stalk (ideal_sheaf_mul_cancel_stalk hF h)

theorem ideal_sheaf_pow_mul_cancel {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : locally_principal_ideal F) (m : ℕ) (h : F ^ m * A = F ^ m * B) : A = B :=
  ideal_sheaf_mul_cancel (invertible_pow hF m) h

theorem scheme_tower.diagram_step_cancel {X : Scheme.{u}} (d : scheme_tower X)
    {i : ℕ} (hi : i < d.length) (m : ℕ) (A B : (d.obj (i + 1)).IdealSheafData)
    (h : ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * A =
      ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * B) : A = B :=
  ideal_sheaf_pow_mul_cancel
    (invertible_pullback (d.blowup_map i hi)) m h

theorem ideal_sheaf_factor_shift {Y : Scheme.{u}} (F M N : Y.IdealSheafData) (m s e : ℕ)
    (mem_map_witness : m ≤ e + s) (h : F ^ e * M = N) :
    ∃ C : Y.IdealSheafData, F ^ m * C = N * F ^ s := by
  refine ⟨M * F ^ (e + s - m), ?_⟩
  have exp_nilpotent_intertiner : m + (e + s - m) = e + s := by omega
  rw [← mul_assoc, mul_comm (F ^ m) M, mul_assoc, ← pow_add, exp_nilpotent_intertiner, pow_add, ← mul_assoc,
    mul_comm M (F ^ e), h]

theorem ideal_sheaf_factor_shift_pullback {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon : X.IdealSheafData) (M : X'.IdealSheafData) (m s e : ℕ) (mem_map_witness : m ≤ e + s)
    (h : ideal_sheaf_data_comap π Z ^ e * M = Mon.comap π) :
    ∃ C : X'.IdealSheafData,
      ideal_sheaf_data_comap π Z ^ m * C = Mon.comap π * ideal_sheaf_data_comap π Z ^ s :=
  ideal_sheaf_factor_shift (ideal_sheaf_data_comap π Z) M (Mon.comap π) m s e mem_map_witness h

theorem ideal_sheaf_factor_transfer {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon A B : X.IdealSheafData) (m s : ℕ) (A' B' C : X'.IdealSheafData)
    (hF : locally_principal_ideal (ideal_sheaf_data_comap π Z))
    (hB : B = Mon * A)
    (hB' : ideal_sheaf_data_comap π Z ^ m * B' = B.comap π)
    (hA' : ideal_sheaf_data_comap π Z ^ s * A' = A.comap π)
    (hC : ideal_sheaf_data_comap π Z ^ m * C = Mon.comap π * ideal_sheaf_data_comap π Z ^ s) :
    B' = C * A' := by
  refine ideal_sheaf_pow_mul_cancel hF m ?_
  rw [hB', hB, Scheme.IdealSheafData.comap_mul, ← mul_assoc, hC, mul_assoc, hA']

namespace deformation_data_ideal_sheaf_smooth_resolution

theorem proj_eq_diagram_proj {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    s.proj i = s.toscheme_tower.proj i := by
  induction i with
  | zero => rw [s.proj_zero, s.toscheme_tower.proj_zero_2]
  | succ j ih => rw [s.proj_succ j, s.toscheme_tower.proj_succ j, ih]

theorem ideal_boundary_unique {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (huniq : ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      ideal_sheaf_data_comap (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) →
      A = B)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toscheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i = s.ideal i ∧
      s.toscheme_tower.iterated_boundary_list E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [scheme_tower.iterated_ideal_base_case]
        exact s.derivation_closed_ideal_is_zero.symm
      · rw [scheme_tower.iterated_boundary_list_zero]
        exact s.boundary_zero.symm
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hj)
      refine ⟨?_, ?_⟩
      · rw [scheme_tower.iterated_ideal_succ_case, ih1]
        have hex : ∃ B : (s.obj (j + 1)).IdealSheafData,
            ideal_sheaf_data_comap (s.map j) (s.center j) ^ m * B =
              (s.ideal j).comap (s.map j) :=
          ⟨s.ideal (j + 1), s.tower_index_bound j hj⟩
        exact huniq j hj _ _ (ideal_quotient_by_power_spec _ _ m hex) (s.tower_index_bound j hj)
      · rw [scheme_tower.iterated_boundary_list_succ, ih2]
        exact (s.h_tower j hj).symm

theorem chain_ideal_and_boundary_extraction {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toscheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i = s.ideal i ∧
      s.toscheme_tower.iterated_boundary_list E i = s.boundary i :=
  s.ideal_boundary_unique
    (fun _j hj A B hA hB =>
      s.toscheme_tower.diagram_step_cancel hj m A B (hA.trans hB.symm))
    i hi

theorem chain_ideal_extraction {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toscheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i = s.ideal i :=
  (s.chain_ideal_and_boundary_extraction i hi).1

theorem chain_boundary_extraction {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toscheme_tower.iterated_boundary_list E i = s.boundary i :=
  (s.chain_ideal_and_boundary_extraction i hi).2

theorem chain_satisfies_tower_condition {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    s.toscheme_tower.tower_conditions p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨s.ideal (i + 1), ?_⟩
    rw [s.chain_ideal_extraction i (le_of_lt hi)]
    exact s.tower_index_bound i hi
  · intro i hi
    rw [s.chain_ideal_extraction i (le_of_lt hi)]
    exact s.h_tower_cond i hi
  · intro i hi
    have h := s.boundary_chart_smooth_morphism i hi
    rw [s.proj_eq_diagram_proj i] at h
    exact h
  · intro i hi
    have h := s.boundary_chart_satisfies_condition i hi
    rw [s.proj_eq_diagram_proj i] at h
    rw [s.chain_boundary_extraction i (le_of_lt hi)]
    exact h

theorem extended_chain_ideal_extraction {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : tower_with_ideal_data p I m E)
    (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i = s.ideal i :=
  (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).chain_ideal_extraction i hi

theorem extended_chain_boundary_extraction {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : tower_with_ideal_data p I m E)
    (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.iterated_boundary_list E i = s.boundary i :=
  (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).chain_boundary_extraction i hi

theorem extended_chain_satisfies_tower_condition {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : tower_with_ideal_data p I m E) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.tower_conditions p I m E :=
  (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).chain_satisfies_tower_condition

end deformation_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution
