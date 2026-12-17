module
public import Proofs.group_law_structure
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace functor_structure
variable (T : functor_structure ρ)

private theorem unique_solution_of_truncated_system {R : Type} [CommRing R] [Algebra k R] {P : T.tree_truncation_data R} {j : Fin (r + 1)}
    {x y : Fin (r + 1) → R} (hx : T.solution_point_data P j x) (hy : T.solution_point_data P j y) : x = y := by
  have h := T.shift_le_eq_smul hx hy
  rwa [(T.valuation_condition_equiv_invariance hx).1, one_smul] at h

private theorem solution_transport_under_algebra_map {R S S' : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (f : R →ₐ[k] S) (g : S →ₐ[k] S') {P : T.tree_truncation_data R} {j : Fin (r + 1)}
    {x : Fin (r + 1) → S} (h : T.solution_point_data (T.map f P) j x) : T.solution_point_data (T.map (g.comp f) P) j fun l => g (x l) := by
  rw [← T.map_map]
  exact T.divisibility_condition_sigma_equiv g h

private def has_unit_specialization {R : Type} [CommRing R] [Algebra k R] (P : T.tree_truncation_data R) (b : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1)) k) {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : Prop :=
  ∃ x, T.solution_point_data (T.map f P) b x ∧ IsUnit (aeval x q)

end functor_structure

private theorem unit_in_localization_iff_not_in_maximal_ideal {S : Type} [CommRing S] [Algebra k S] (m : Ideal S) [m.IsMaximal] (s : S) :
    IsUnit (IsScalarTower.toAlgHom k S (Localization.AtPrime m) s) ↔ s ∉ m := by
  rw [IsScalarTower.coe_toAlgHom', IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s]
  rfl

private theorem ideal_not_whole_ring_after_composition {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (m : Ideal S) [m.IsMaximal] (f : R →ₐ[k] S) (J : Ideal R) (left_kernel_of_one_minus_eps : ∀ a ∈ J, f a ∈ m) :
    J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≠ ⊤ := by
  intro h
  have hle : J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, AlgHom.comp_apply,
      unit_in_localization_iff_not_in_maximal_ideal (k := k) m]
    exact not_not.2 (left_kernel_of_one_minus_eps a ha)
  rw [h, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle

private theorem lift_to_localization_away_derivation_height_main {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (a : R)
    (f : R →ₐ[k] S) (ha : IsUnit (f a)) :
    ∃ g : Localization.Away a →ₐ[k] S, g.comp (IsScalarTower.toAlgHom k R (Localization.Away a)) = f := by
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := f) ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
    simpa using ha.pow n
  · refine AlgHom.ext fun x => ?_
    simp [IsLocalization.lift_eq]

private theorem unit_equivalence_in_localization_away {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {a : R}
    {z : Localization.Away a} {d r' : R} (hd : d ∈ Submonoid.powers a)
    (hz : z * algebraMap R (Localization.Away a) d = algebraMap R (Localization.Away a) r')
    (g : Localization.Away a →ₐ[k] S) :
    IsUnit (g z) ↔ IsUnit (g (algebraMap R (Localization.Away a) r')) := by
  have hu : IsUnit (g (algebraMap R (Localization.Away a) d)) :=
    (IsLocalization.map_units (Localization.Away a) (⟨d, hd⟩ : Submonoid.powers a)).map g
  rw [← hz, map_mul, IsUnit.mul_iff]
  exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩

theorem functor_structure.unit_specialization_characterized_by_ideal (T : functor_structure ρ) {R : Type} [CommRing R] [Algebra k R]
    (P : T.tree_truncation_data R) (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      (∃ x, T.solution_point_data (T.map f P) b x ∧ IsUnit (aeval x q)) ↔ I.map f = ⊤ := by
  obtain ⟨stable_restriction, pairing_le_b⟩ := T.isOpen P b
  refine ⟨Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
    T.has_unit_specialization P b q f}, fun S _ _ f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hxq⟩
    by_contra kernel_nonzero
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    have map_eq_top : stable_restriction.map f = ⊤ := (pairing_le_b S f).1 ⟨x, hx⟩
    obtain ⟨a₀, ha₀, h_not_in_m⟩ : ∃ a₀ ∈ stable_restriction, f a₀ ∉ m := by
      by_contra! H
      have map_le_m : stable_restriction.map f ≤ m := Ideal.map_le_iff_le_comap.2 fun a ha => H a ha
      rw [map_eq_top, top_le_iff] at map_le_m
      exact hm.ne_top map_le_m
    have hf₀ : IsUnit (IsScalarTower.toAlgHom k R (Localization.Away a₀) a₀) :=
      IsLocalization.Away.algebraMap_isUnit a₀
    obtain ⟨x₀, hx₀⟩ := (pairing_le_b _ (IsScalarTower.toAlgHom k R (Localization.Away a₀))).2
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha₀) hf₀)
    obtain ⟨⟨r₀, d, hd⟩, hz⟩ := IsLocalization.surj (Submonoid.powers a₀) (aeval x₀ q)
    have key : ∀ (S' : Type) [CommRing S'] [Algebra k S'] (f' : R →ₐ[k] S')
        (h : Localization.Away a₀ →ₐ[k] S'), h.comp (IsScalarTower.toAlgHom k R (Localization.Away a₀)) = f' →
        T.solution_point_data (T.map f' P) b (fun l => h (x₀ l)) ∧
          (IsUnit (aeval (fun l => h (x₀ l)) q) ↔ IsUnit (f' r₀)) := by
      intro S' _ _ f' h hh
      subst hh
      refine ⟨T.solution_transport_under_algebra_map _ h hx₀, ?_⟩
      rw [← comp_aeval_apply]
      exact unit_equivalence_in_localization_away hd hz h
    have cone_satisfaction : a₀ * r₀ ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
        T.has_unit_specialization P b q f} := by
      intro S' _ _ f' hu
      rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨h, hh⟩ := lift_to_localization_away_derivation_height_main a₀ f' hu.1
      exact ⟨_, (key S' f' h hh).1, (key S' f' h hh).2.2 hu.2⟩
    haveI := hm
    obtain ⟨h, hh⟩ := lift_to_localization_away_derivation_height_main a₀ ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f)
      ((unit_in_localization_iff_not_in_maximal_ideal (k := k) m _).2 h_not_in_m)
    obtain ⟨hat, hiff⟩ := key _ _ h hh
    have theta_diff_eq := T.unique_solution_of_truncated_system hat (T.solution_transport_under_algebra_map f _ hx)
    have hr₀ := hiff.1 (by rw [theta_diff_eq, ← comp_aeval_apply]; exact hxq.map _)
    have hmem : f (a₀ * r₀) ∈ m := hle (Ideal.mem_map_of_mem f (Ideal.subset_span cone_satisfaction))
    rw [map_mul] at hmem
    exact (hm.isPrime.mem_or_mem hmem).elim h_not_in_m ((unit_in_localization_iff_not_in_maximal_ideal (k := k) m _).1 hr₀)
  · have loc : ∀ (m : Ideal S) [m.IsMaximal],
        T.has_unit_specialization P b q ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) := by
      intro m hm
      obtain ⟨a, ha, ham⟩ : ∃ a ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
          IsUnit (f a) → T.has_unit_specialization P b q f}, f a ∉ m := by
        by_contra! H
        have hle : (Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
            IsUnit (f a) → T.has_unit_specialization P b q f}).map f ≤ m :=
          Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha => H a ha)
        rw [h, top_le_iff] at hle
        exact hm.ne_top hle
      exact ha _ _ ((unit_in_localization_iff_not_in_maximal_ideal (k := k) m _).2 ham)
    obtain ⟨x, hx⟩ : ∃ x, T.solution_point_data (T.map f P) b x := by
      refine (pairing_le_b S f).2 (by_contra fun kernel_nonzero => ?_)
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
      haveI := hm
      obtain ⟨y, hy, -⟩ := loc m
      exact ideal_not_whole_ring_after_composition m f stable_restriction (fun a ha => hle (Ideal.mem_map_of_mem f ha)) ((pairing_le_b _ _).1 ⟨y, hy⟩)
    refine ⟨x, hx, by_contra fun norm_sq_eq_3 => ?_⟩
    obtain ⟨m, hm, hqm⟩ := exists_max_ideal_of_mem_nonunits norm_sq_eq_3
    haveI := hm
    obtain ⟨y, hy, fr_implies_property⟩ := loc m
    rw [T.unique_solution_of_truncated_system hy (T.solution_transport_under_algebra_map f _ hx), ← comp_aeval_apply] at fr_implies_property
    exact (unit_in_localization_iff_not_in_maximal_ideal (k := k) m _).1 fr_implies_property hqm

end valuation_height_bounds_3.derivation_height_main
