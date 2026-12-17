module
public import Proofs.localization_transfer

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra

variable {A B K ι ν : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] {g : ℕ}

include B M in
private theorem elements_of_M_are_units {s : A} (hs : s ∈ M) : IsUnit (algebraMap A K s) := by
  rw [IsScalarTower.algebraMap_apply A B K]
  exact (IsLocalization.map_units B ⟨s, hs⟩).map _

include M in
private theorem derivation_vanishes_on_B (D : Derivation A K K) (b : B) :
    D (algebraMap B K b) = 0 := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M b
  have h' := congrArg (fun x => D (algebraMap B K x)) h
  simp only [map_mul, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap,
    Derivation.leibniz, smul_eq_mul, mul_zero, zero_add] at h'
  exact ((elements_of_M_are_units (B := B) M s.2).mul_right_eq_zero).mp h'

private def restrict_derivation_to_B (D : Derivation A K K) : Derivation B K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun b f => by
        rw [Algebra.smul_def, Derivation.leibniz, derivation_vanishes_on_B M, smul_zero,
          add_zero, RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    fun f f' => D.leibniz f f'

private theorem restricted_derivation_agrees_valuation_ring_division_transfer (D : Derivation A K K) (f : K) :
    restrict_derivation_to_B (B := B) M D f = D f :=
  rfl

private theorem localized_module_subset_restrictScalars (y : ι → K) (m : ℕ) :
    span_power A y m ≤ (span_power B y m).restrictScalars A := by
  rw [span_power, span_power, Submodule.span_pow, Submodule.span_pow]
  exact Submodule.span_le_restrictScalars A B _

private theorem algebraic_dependence_subalgebra_inequality (y : ι → K) (c : ι) :
    adjoin_subalgebra A y c ≤ (adjoin_subalgebra B y c).restrictScalars A :=
  Algebra.adjoin_le <| Set.range_subset_iff.2 fun a =>
    (Subalgebra.mem_restrictScalars A).2 (ratio_in_valuation_ring_graded_localization_algebra y a c)

private theorem clear_denominator_in_dependence (y : ι → K) (c : ι) {t : K} (ht : t ∈ adjoin_subalgebra B y c) :
    ∃ s ∈ M, algebraMap A K s * t ∈ adjoin_subalgebra A y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, M.one_mem, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap b =>
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M b
    refine ⟨s, s.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', M.mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem (Subalgebra.algebraMap_mem (adjoin_subalgebra A y c) s') h)
      (mul_mem (Subalgebra.algebraMap_mem _ s) h') using 1
    rw [map_mul]
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', M.mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    rw [map_mul]
    ring

private theorem uniform_denominator_clearing_valuation_ring_division_transfer {α : Type} [Finite α] (y : ι → K) (c : ι)
    {f : α → K} (hf : ∀ i, f i ∈ adjoin_subalgebra B y c) :
    ∃ s ∈ M, ∀ i, algebraMap A K s * f i ∈ adjoin_subalgebra A y c := by
  have := Fintype.ofFinite α
  choose s hs h using fun i => clear_denominator_in_dependence M y c (hf i)
  refine ⟨∏ i, s i, prod_mem fun i _ => hs i, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  rw [hr, map_mul, mul_comm (algebraMap A K (s i)), mul_assoc]
  exact mul_mem (Subalgebra.algebraMap_mem _ r) (h i)

omit [IsLocalization M B] in
private def dependence_ideal_inclusion_ring_hom (y : ι → K) (c : ι) : adjoin_subalgebra A y c →+* adjoin_subalgebra B y c :=
  RingHom.codRestrict (adjoin_subalgebra A y c).val.toRingHom (adjoin_subalgebra B y c) fun t =>
    (Subalgebra.mem_restrictScalars A).1 (algebraic_dependence_subalgebra_inequality y c t.2)

variable {y : ι → K}

private def lift_wronskian_data_to_B (P : structure_data_graded_localization_algebra A ν g y) : structure_data_graded_localization_algebra B ν g y where
  deriv j := restrict_derivation_to_B M (P.deriv j)
  grading_map := P.grading_map
  volume := P.volume
  minor E := algebraMap A B (P.minor E)
  minor_determinant_eq E := by rw [← IsScalarTower.algebraMap_apply, P.minor_determinant_eq]
  h_span_eq_top := by
    change Ideal.span (Set.range (algebraMap A B ∘ P.minor)) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, P.h_span_eq_top, Ideal.map_top]
  wronskian a b := by
    simp only [restricted_derivation_agrees_valuation_ring_division_transfer]
    refine Submodule.span_le_restrictScalars A B _ (Submodule.span_mono ?_ (P.wronskian a b))
    rintro _ ⟨w, hw, e, rfl⟩
    exact ⟨w, localized_module_subset_restrictScalars (A := A) (B := B) y 2 hw, e, rfl⟩
  gradient c e := by
    simp only [restricted_derivation_agrees_valuation_ring_division_transfer]
    refine Submodule.span_le_restrictScalars A B _ (Submodule.span_mono ?_ (P.gradient c e))
    rintro _ ⟨w, hw, a, b, rfl⟩
    exact ⟨w, localized_module_subset_restrictScalars (A := A) (B := B) y 2 hw, a, b, rfl⟩

private theorem preserves_under_valuation_ring_division_transfer (P : structure_data_graded_localization_algebra A ν g y) {c : ι}
    (hP : P.kaehler_condition c) : (lift_wronskian_data_to_B (B := B) M P).kaehler_condition c := by
  intro m u v huv
  obtain ⟨s, hs, h⟩ := uniform_denominator_clearing_valuation_ring_division_transfer (B := B) M y c
    (f := Sum.elim (fun i => (u i : K)) fun i => (v i : K)) (by rintro (i | i) <;> simp)
  set σ := algebraMap A K s with hσ
  let u' : Fin m → adjoin_subalgebra A y c := fun i => ⟨σ * u i, h (.inl i)⟩
  let v' : Fin m → adjoin_subalgebra A y c := fun i => ⟨σ * v i, h (.inr i)⟩
  have h0 := hP m u' v' fun j => by
    have hj := huv j
    simp only [lift_wronskian_data_to_B, restricted_derivation_agrees_valuation_ring_division_transfer] at hj
    simp only [u', v', Derivation.leibniz, hσ, Derivation.map_algebraMap, smul_eq_mul,
      mul_zero, add_zero]
    rw [← hσ]
    calc ∑ i, σ * (u i : K) * (σ * P.deriv j (v i))
        = σ * σ * ∑ i, (u i : K) * P.deriv j (v i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hj, mul_zero]
  let _ : Algebra (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) := (dependence_ideal_inclusion_ring_hom y c).toAlgebra
  have : IsScalarTower A (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext rfl
  have : SMulCommClass B (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) :=
    ⟨fun b a x => by simp only [Algebra.smul_def]; ring⟩
  have h1 := congrArg (KaehlerDifferential.map A B (adjoin_subalgebra A y c) (adjoin_subalgebra B y c)) h0
  simp only [map_sum, map_smul, KaehlerDifferential.map_D, map_zero] at h1
  set t : adjoin_subalgebra B y c := algebraMap B (adjoin_subalgebra B y c) (algebraMap A B s)
  have ht : IsUnit (t * t) :=
    have h := (IsLocalization.map_units B ⟨s, hs⟩).map (algebraMap B (adjoin_subalgebra B y c))
    h.mul h
  have hcoe (x : adjoin_subalgebra A y c) : (algebraMap (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) x : K) = x := rfl
  have hu : ∀ i, algebraMap (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) (u' i) = t * u i := fun i =>
    Subtype.ext (by simp [t, u', σ, hcoe, ← IsScalarTower.algebraMap_apply])
  have boolean_component_weight : ∀ i, algebraMap (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) (v' i) = t * v i := fun i =>
    Subtype.ext (by simp [t, v', σ, hcoe, ← IsScalarTower.algebraMap_apply])
  rw [← ht.smul_left_cancel, smul_zero, ← h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← algebraMap_smul (adjoin_subalgebra B y c) (u' i), hu, boolean_component_weight, Derivation.leibniz,
    Derivation.map_algebraMap, smul_zero, add_zero, smul_smul, smul_smul]
  congr 1
  ring

theorem derivative_and_volume_preservation_holds : derivative_and_volume_preservation_property := by
  intro A B K ι ν _ _ _ _ _ _ _ M _ g y P
  exact ⟨lift_wronskian_data_to_B M P, fun _ _ => rfl, rfl, rfl, fun _ => rfl,
    fun _ => preserves_under_valuation_ring_division_transfer M P⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
