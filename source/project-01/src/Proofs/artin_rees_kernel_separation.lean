module
public import Mathlib.RingTheory.Filtration
public import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Ring.Hom.InjSurj

@[expose] public section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

theorem artin_rees_injective_module {B G J : Type*} [CommRing B] [IsNoetherianRing B] [AddCommGroup G]
    [Module B G] [AddCommGroup J] [Module B J] [Module.Finite B J] (φ : G →ₗ[B] J)
    (hφ : Function.Injective φ) (I : Ideal B) :
    ∃ n : ℕ, ∀ b : G, φ b ∈ I ^ n • (⊤ : Submodule B J) → b ∈ I • (⊤ : Submodule B G) := by
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range φ)
  refine ⟨k + 1, fun b hb => ?_⟩
  have h1 : φ b ∈ I ^ (k + 1) • (⊤ : Submodule B J) ⊓ LinearMap.range φ := ⟨hb, b, rfl⟩
  rw [hk (k + 1) (Nat.le_succ k), Nat.add_sub_cancel_left, pow_one] at h1
  have h2 : φ b ∈ (I • (⊤ : Submodule B G)).map φ := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact Submodule.smul_mono le_rfl inf_le_right h1
  obtain ⟨c, hc, hcb⟩ := h2
  exact hφ hcb ▸ hc

theorem kernel_power_ideal_separation {B A : Type*} [CommRing B] [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra B A] [Nontrivial B] (P : A →ₐ[B] B) (G : Submodule B A) (hG : G.FG) :
    ∃ (ν : ℕ) (Q : Ideal A), RingHom.ker P ^ ν ≤ Q ∧ Q ≤ RingHom.ker P ∧ ∀ s ∈ G, s ∈ Q → s = 0 := by
  have hinj : Function.Injective (algebraMap B A) := fun x y h => by
    simpa using congrArg P h
  have : IsDomain B := Function.Injective.isDomain (algebraMap B A) hinj
  have hM : Algebra.algebraMapSubmonoid A (nonZeroDivisors B) ≤ nonZeroDivisors A := by
    rintro _ ⟨b, hb, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [ne_eq, map_eq_zero_iff _ hinj]
    exact nonZeroDivisors.ne_zero hb
  have hprime : (RingHom.ker P).IsPrime := RingHom.ker_isPrime P
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid A (nonZeroDivisors B) : Set A) (RingHom.ker P) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨b, hb, rfl⟩ hk
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hk
    exact nonZeroDivisors.ne_zero hb hk
  have under_eq_p'' := IsLocalization.under_map_of_isPrime_disjoint
    (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))
    (Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))) hprime hdisj
  have : IsNoetherianRing (Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid A (nonZeroDivisors B)) _ inferInstance
  have : IsDomain (Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))) :=
    IsLocalization.isDomain_localization hM
  set I : Ideal (Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))) :=
    (RingHom.ker P).map (algebraMap A _) with eq_i_def
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ RingHom.ker P := by
      rw [← under_eq_p'']
      show algebraMap A _ 1 ∈ I
      rw [htop]
      exact Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have iinf_pow_eq_bot : ⨅ i : ℕ, I ^ i = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain I hI
  obtain ⟨T, hT⟩ := hG
  set V : Submodule (FractionRing B) (Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))) :=
    Submodule.span (FractionRing B) (algebraMap A _ '' (T : Set A))
  have : Module.Finite (FractionRing B) V := Module.Finite.span_of_finite _ (T.finite_toSet.image _)
  have : IsArtinian (FractionRing B) V := inferInstance
  let W : ℕ → Submodule (FractionRing B) V := fun i => ((I ^ i).restrictScalars (FractionRing B)).comap V.subtype
  have h_pow_anti_mono : ∀ i j, i ≤ j → W j ≤ W i := fun i j hij x hx => Ideal.pow_le_pow_right hij hx
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (wellFounded_lt (α := Submodule (FractionRing B) V)).has_min
    (Set.range W) ⟨W 0, 0, rfl⟩
  have h_int_structure : W m = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have cubic_diophantine_bound_for_helper_fn : ∀ n, W m ≤ W n := by
      intro n
      have hle : W (max n m) ≤ W m := h_pow_anti_mono _ _ (le_max_right n m)
      have heq : W (max n m) = W m := by
        by_contra kernel_nonzero
        exact hm _ ⟨_, rfl⟩ (lt_of_le_of_ne hle kernel_nonzero)
      exact heq ▸ h_pow_anti_mono _ _ (le_max_left n m)
    have hx0 : (x : Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))) ∈ ⨅ i : ℕ, I ^ i :=
      Submodule.mem_iInf _ |>.mpr fun n => cubic_diophantine_bound_for_helper_fn n hx
    rw [iinf_pow_eq_bot, Submodule.mem_bot] at hx0
    exact (Submodule.mem_bot _).mpr (Subtype.ext hx0)
  have g_not_in_ideal : ∀ s ∈ G, algebraMap A _ s ∈ V := by
    rw [← hT]
    intro s hs
    have h_deformation : Submodule.span B (T : Set A) ≤
        (V.restrictScalars B).comap (IsScalarTower.toAlgHom B A
          (Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B)))).toLinearMap := by
      rw [Submodule.span_le]
      intro t ht
      exact Submodule.subset_span ⟨t, ht, rfl⟩
    exact h_deformation hs
  refine ⟨m + 1, I ^ (m + 1) |>.comap (algebraMap A _), ?_, ?_, ?_⟩
  · intro a ha
    rw [Ideal.mem_comap, eq_i_def, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  · intro a ha
    rw [← under_eq_p'']
    exact (Ideal.pow_le_self (Nat.succ_ne_zero m) : I ^ (m + 1) ≤ I) (Ideal.mem_comap.mp ha)
  · intro s hs h_s_q_le_eta
    have hmem : (⟨_, g_not_in_ideal s hs⟩ : V) ∈ W m := h_pow_anti_mono _ _ (Nat.le_succ m) h_s_q_le_eta
    rw [h_int_structure, Submodule.mem_bot] at hmem
    exact IsLocalization.injective (Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))) hM
      ((congrArg Subtype.val hmem).trans (map_zero _).symm)

theorem quotient_finite_type_ring_localization_derivation {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.FiniteType B A] (P : A →ₐ[B] B) {ν : ℕ} {Q : Ideal A} (hQ : RingHom.ker P ^ ν ≤ Q) :
    Module.Finite B (A ⧸ Q) := by
  have : Algebra.IsIntegral B (A ⧸ Q) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x - algebraMap B A (P x) ∈ RingHom.ker P := by
      simp [RingHom.mem_ker]
    have hnil : Ideal.Quotient.mk Q (x - algebraMap B A (P x)) ^ ν = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hQ (Ideal.pow_mem_pow hx ν)
    have hint : IsIntegral B (Ideal.Quotient.mk Q (x - algebraMap B A (P x))) :=
      ⟨Polynomial.X ^ ν, Polynomial.monic_X_pow ν, by
        rw [Polynomial.eval₂_X_pow, hnil]⟩
    have hsum : Ideal.Quotient.mk Q x =
        Ideal.Quotient.mk Q (x - algebraMap B A (P x)) + algebraMap B (A ⧸ Q) (P x) := by
      rw [map_sub, Ideal.Quotient.mk_algebraMap, sub_add_cancel]
    rw [hsum]
    exact hint.add isIntegral_algebraMap
  exact Algebra.IsIntegral.finite

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
