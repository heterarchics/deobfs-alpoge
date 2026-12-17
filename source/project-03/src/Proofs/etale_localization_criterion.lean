module
public import Proofs.spinning_action_symplectic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

private theorem etale_localization_away_gaussian_theta_transformations (bounded_integral_power_and_root : etale_single_generator_criterion_gaussian_theta_transformations_2) {A B : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] {ι : Type} (w : ι → B)
    (u : ι → A) (k : ℕ) (hinj : Function.Injective (algebraMap A B)) (hk : IsUnit (k : A))
    (hu : ∀ i, algebraMap A B (u i) = w i ^ k)
    (h_ratio_in_oval : ∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i)
    (hgen : Algebra.adjoin A (Set.range w) = ⊤) (i : ι) (hi : u i ≠ 0)
    (r_2 ring_b : Type) [CommRing r_2] [CommRing ring_b] [Algebra A r_2] [Algebra B ring_b]
    [IsLocalization.Away (u i) r_2] [IsLocalization.Away (algebraMap A B (u i)) ring_b]
    [Algebra r_2 ring_b]
    (hcomp : ∀ a, algebraMap r_2 ring_b (algebraMap A r_2 a) = algebraMap B ring_b (algebraMap A B a)) :
    Algebra.Etale r_2 ring_b := by
  have hi' : algebraMap A B (u i) ≠ 0 := fun h ↦ hi (hinj (by rw [h, map_zero]))
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hi
  have hle' := powers_le_nonZeroDivisors_of_noZeroDivisors hi'
  have : IsDomain r_2 :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (u i)) r_2 hle
  have : IsDomain ring_b :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers (algebraMap A B (u i))) ring_b hle'
  have : IsIntegrallyClosed r_2 := isIntegrallyClosed_of_isLocalization r_2 _ hle
  have hinv : ∀ m : ℕ, ∃ c : r_2,
      algebraMap r_2 ring_b c * algebraMap B ring_b (algebraMap A B (u i)) ^ m = 1 := by
    intro m
    obtain ⟨v, boolean_component_weight⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := r_2) (u i) m
    refine ⟨↑v⁻¹, ?_⟩
    rw [← hcomp, ← map_pow, ← boolean_component_weight, ← map_mul, Units.inv_mul, map_one]
  refine bounded_integral_power_and_root r_2 ring_b (algebraMap B ring_b (w i)) (algebraMap A r_2 (u i)) k ?_ ?_
    (IsLocalization.Away.algebraMap_isUnit (u i)) (by rw [hcomp, hu, map_pow]) ?_
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (u i) x
    have h1 : algebraMap B ring_b (algebraMap A B a) = 0 := by
      rw [← hcomp, ← ha, map_mul, hx, zero_mul]
    have h2 : a = 0 := (map_eq_zero_iff _ hinj).mp
      ((map_eq_zero_iff _ (IsLocalization.injective (M := Submonoid.powers _) ring_b hle')).mp h1)
    rw [h2, map_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_right
      (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit (S := r_2) (u i)).ne_zero)
  · simpa using hk.map (algebraMap A r_2)
  · have hB : ∀ b : B, algebraMap B ring_b b ∈ Algebra.adjoin r_2 {algebraMap B ring_b (w i)} := by
      intro b
      have hb : b ∈ Algebra.adjoin A (Set.range w) := hgen ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        obtain ⟨a, n, han⟩ := h_ratio_in_oval i j
        obtain ⟨c, hc⟩ := hinv n
        have han' := congrArg (algebraMap B ring_b) han
        simp only [map_mul, map_pow] at han'
        have : algebraMap B ring_b (w j) =
            algebraMap r_2 ring_b (c * algebraMap A r_2 a) * algebraMap B ring_b (w i) := by
          rw [map_mul, hcomp]
          linear_combination algebraMap r_2 ring_b c * han' - algebraMap B ring_b (w j) * hc
        rw [this]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Algebra.subset_adjoin (Set.mem_singleton _))
      | algebraMap a =>
        rw [← hcomp]
        exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    rw [eq_top_iff]
    rintro x -
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (algebraMap A B (u i)) x
    obtain ⟨c, hc⟩ := hinv n
    have : x = algebraMap r_2 ring_b c * algebraMap B ring_b b := by
      linear_combination algebraMap r_2 ring_b c * hb - x * hc
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hB b)

theorem single_generator_implies_multi_generator_etale : single_implies_multi_etale := by
  intro bounded_integral_power_and_root A B _ _ _ _ _ _ ι _ w u k hinj hk hu h_deformation h_ratio_in_oval hgen
  rw [← RingHom.etale_algebraMap]
  have hs : Ideal.span (Set.range u \ {0}) = ⊤ := by
    rw [eq_top_iff, ← h_deformation, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : u j = 0
    · rw [hj]
      exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨⟨j, rfl⟩, hj⟩
  refine RingHom.Etale.ofLocalizationSpan.ofIsLocalization' RingHom.Etale.respectsIso _ _ hs ?_
  rintro ⟨r, ⟨j, rfl⟩, hj⟩
  refine ⟨Localization.Away (u j), Localization.Away (algebraMap A B (u j)), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  show RingHom.Etale (IsLocalization.Away.map _ _ (algebraMap A B) (u j))
  let := (IsLocalization.Away.map (Localization.Away (u j))
    (Localization.Away (algebraMap A B (u j))) (algebraMap A B) (u j)).toAlgebra
  exact etale_localization_away_gaussian_theta_transformations bounded_integral_power_and_root w u k hinj hk hu h_ratio_in_oval hgen j hj _ _
    (fun a ↦ by simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq])

end bounded_height_framework.gaussian_theta_transformations
