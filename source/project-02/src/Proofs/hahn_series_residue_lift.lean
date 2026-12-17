import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.hahn_series_map_lifting_residue

open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

def power_series_map_add_monoid_hom {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ρ.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

theorem hahn_series_map_eq_map {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) :
    power_series_map_add_monoid_hom ρ y = y.map ρ := rfl

theorem hahn_series_map_single_zero {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) :
    power_series_map_add_monoid_hom ρ (HahnSeries.single 0 c) = HahnSeries.single 0 (ρ c) := by
  ext n
  simp [hahn_series_map_eq_map, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem hahn_series_order_top_lower_bound {R : Type} [CommRing R] {y : R⸨X⸩} {m : ℤ} (h : ∀ n < m, y.coeff n = 0) :
    (m : WithTop ℤ) ≤ y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy, WithTop.coe_le_coe]
  by_contra hlt
  exact (mt HahnSeries.coeff_order_eq_zero.mp hy) (h _ (lt_of_not_ge hlt))

theorem weierstrass_mul {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) :
    leading_term_at_k (a + b) (y * z) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy; exact zero_ne_one hy.1
  have norm_nonneg_z : z ≠ 0 := fun h => by simp [h] at hz; exact zero_ne_one hz.1
  have hyo : y.order = -(a : ℤ) := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero))
    (by by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.mp hy0) (hy.2 _ (lt_of_not_ge h)))
  have h_cross_block : z.order = -(b : ℤ) := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [hz.1]; exact one_ne_zero))
    (by by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.mp norm_nonneg_z) (hz.2 _ (lt_of_not_ge h)))
  constructor
  · have := HahnSeries.coeff_mul_order_add_order y z
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hyo, h_cross_block, hy.1, hz.1, one_mul] at this
    rw [← this]
    congr 1
    push_cast
    ring
  · intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    calc (n : WithTop ℤ) < ((-(a : ℤ) + -(b : ℤ) : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_lt_coe]; push_cast at hn; omega
      _ = ((-(a : ℤ) : ℤ) : WithTop ℤ) + ((-(b : ℤ) : ℤ) : WithTop ℤ) := by push_cast; rfl
      _ ≤ y.orderTop + z.orderTop := add_le_add (hahn_series_order_top_lower_bound hy.2) (hahn_series_order_top_lower_bound hz.2)
      _ ≤ (y * z).orderTop := HahnSeries.orderTop_add_le_mul

theorem coefficient_lifting {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (hρ : Function.Injective ρ)
    {y : S⸨X⸩} (hy : bounded_support_step ρ.range y) : ∃ y₀ : R⸨X⸩, y₀.map ρ = y := by
  choose c hc using hy
  have hsupp : Function.support c ⊆ y.support := by
    intro n hn h
    apply hn
    apply hρ
    rw [hc n, map_zero]
    exact h
  refine ⟨⟨c, y.isPWO_support.mono hsupp⟩, ?_⟩
  ext n
  exact hc n

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]

def zmod_to_witt_cast_hom (A : Subalgebra K K⸨X⸩) : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  carrier := {z | ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ A ∧ y.map (residue O) = z}
  mul_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    refine ⟨y * y', ?_, ?_⟩
    · rw [← hahn_series_map_eq_map, map_mul]
      exact A.mul_mem hy hy'
    · rw [← hahn_series_map_eq_map, map_mul]
      rfl
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    refine ⟨y + y', ?_, ?_⟩
    · rw [← hahn_series_map_eq_map, map_add]
      exact A.add_mem hy hy'
    · rw [← hahn_series_map_eq_map, map_add]
      rfl
  algebraMap_mem' := by
    intro c
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨HahnSeries.single 0 c, ?_, ?_⟩
    · rw [← hahn_series_map_eq_map, hahn_series_map_single_zero, ← hahn_algebra_map_single_zero]
      exact A.algebraMap_mem _
    · rw [← hahn_series_map_eq_map, hahn_series_map_single_zero, hahn_algebra_map_single_zero]

theorem residue_hahn_series_subalgebra_mem_iff {A : Subalgebra K K⸨X⸩} {z : (ResidueField O)⸨X⸩} :
    z ∈ zmod_to_witt_cast_hom (O := O) A ↔ ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ A ∧ y.map (residue O) = z := Iff.rfl

variable [IsFractionRing O K]

theorem exists_element_with_property_j {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, leading_term_at_k j y ∧ bounded_support_step (algebraMap O K).range y)
    (m : ℕ) (hm : 2 * g ≤ m) : ∃ u : O⸨X⸩, u.map (algebraMap O K) ∈ C.ring ∧ leading_term_at_k m u := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases exp_inv_level_two : m ≤ 4 * g
  · obtain ⟨y, hyA, integrality_result, h_key_input⟩ := hy m ⟨hm, exp_inv_level_two⟩
    obtain ⟨u, rfl⟩ := coefficient_lifting (algebraMap O K) (IsFractionRing.injective O K) h_key_input
    refine ⟨u, hyA, ?_, ?_⟩
    · apply IsFractionRing.injective O K
      simpa using integrality_result.1
    · intro n hn
      apply IsFractionRing.injective O K
      simpa using integrality_result.2 n hn
  · obtain ⟨u, hu, hum⟩ := ih (m - 2 * g) (by omega) (by omega)
    obtain ⟨v, frame_derivative_formula, hvm⟩ := ih (2 * g) (by omega) le_rfl
    refine ⟨u * v, ?_, ?_⟩
    · rw [← hahn_series_map_eq_map, map_mul]
      exact C.ring.mul_mem hu frame_derivative_formula
    · have := weierstrass_mul hum hvm
      rwa [Nat.sub_add_cancel (by omega)] at this

theorem hahn_series_lifting_with_vanishing {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, leading_term_at_k j y ∧ bounded_support_step (algebraMap O K).range y)
    {z : (ResidueField O)⸨X⸩} (hz : z ∈ zmod_to_witt_cast_hom (O := O) C.ring) (N : ℕ) (hN : 2 * g ≤ N + 1)
    (h_kappa_in_set : ∀ n < -(N : ℤ), z.coeff n = 0) :
    ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = z ∧ ∀ n < -(N : ℤ), y.coeff n = 0 := by
  obtain ⟨y₀, h_y_zero, rfl⟩ := hz
  suffices H : ∀ (d : ℕ) (y : O⸨X⸩), y.map (algebraMap O K) ∈ C.ring →
      y.map (residue O) = y₀.map (residue O) → (∀ n < -((N + d : ℕ) : ℤ), y.coeff n = 0) →
      ∃ y' : O⸨X⸩, y'.map (algebraMap O K) ∈ C.ring ∧ y'.map (residue O) = y₀.map (residue O) ∧
        ∀ n < -(N : ℤ), y'.coeff n = 0 by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ n < -((N + d : ℕ) : ℤ), y₀.coeff n = 0 := by
      refine ⟨(-y₀.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
      push_cast at hn
      omega
    exact H d y₀ h_y_zero rfl hd
  intro d
  induction d with
  | zero =>
    intro y hyA hyr h_directed
    exact ⟨y, hyA, hyr, by simpa using h_directed⟩
  | succ d ih =>
    intro y hyA hyr h_directed
    obtain ⟨u, h_u_leq_abs_a, hum⟩ := exists_element_with_property_j C hg hy (N + (d + 1)) (by omega)
    have hc : residue O (y.coeff (-((N + (d + 1) : ℕ) : ℤ))) = 0 := by
      have := congrArg (fun w => w.coeff (-((N + (d + 1) : ℕ) : ℤ))) hyr
      simp only [HahnSeries.map_coeff] at this
      rw [this]
      exact h_kappa_in_set _ (by push_cast; omega)
    refine ih (y - HahnSeries.single 0 (y.coeff (-((N + (d + 1) : ℕ) : ℤ))) * u) ?_ ?_ ?_
    · rw [← hahn_series_map_eq_map, map_sub, map_mul, hahn_series_map_single_zero, ← hahn_algebra_map_single_zero]
      exact C.ring.sub_mem hyA (C.ring.mul_mem (C.ring.algebraMap_mem _) h_u_leq_abs_a)
    · rw [← hahn_series_map_eq_map, map_sub, map_mul, hahn_series_map_single_zero, hc, HahnSeries.single_eq_zero,
        zero_mul, sub_zero]
      exact hyr
    · intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_zero_mul]
      rcases lt_or_eq_of_le (show n ≤ -((N + (d + 1) : ℕ) : ℤ) by push_cast at hn ⊢; omega) with h | h
      · rw [h_directed n h, hum.2 n h, mul_zero, sub_zero]
      · rw [h, hum.1, mul_one, sub_self]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.hahn_series_map_lifting_residue
