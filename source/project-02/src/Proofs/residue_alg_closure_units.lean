module

public import Proofs.resultant_separation_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem

open IsLocalRing

private theorem alg_closed_nth_root_exists {K : Type*} [Field K] [IsAlgClosed K] (a : Kˣ) {n : ℤ}
    (hn : n ≠ 0) : ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Int.natAbs_pos.mpr hn)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hc, zero_pow (Int.natAbs_pos.mpr hn).ne'])
  have hu : Units.mk0 c hc0 ^ n.natAbs = a := Units.ext (by simp [hc])
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 c hc0, by rw [h, zpow_natCast, hu]⟩
  · exact ⟨(Units.mk0 c hc0)⁻¹, by rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hu]⟩

@[instance_reducible]
private noncomputable def units_divisible_by_int (K : Type*) [Field K] [IsAlgClosed K] :
    DivisibleBy (Additive Kˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn a => by
    obtain ⟨b, hb⟩ := alg_closed_nth_root_exists (Additive.toMul a) hn
    exact ⟨Additive.ofMul b, by simp only; rw [← ofMul_zpow, hb, ofMul_toMul]⟩

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

private abbrev alg_closure_residue_field : Type := AlgebraicClosure (ResidueField O)

private def residue_to_alg_closure : O →+* alg_closure_residue_field O :=
  (algebraMap (ResidueField O) (alg_closure_residue_field O)).comp (residue O)

private def units_map_to_omega_units : Oˣ →* Ωˣ := Units.map O.subtype.toMonoidHom

private theorem units_lift_to_alg_closure_units :
    ∃ s : Ωˣ →* (alg_closure_residue_field O)ˣ, ∀ x : Oˣ,
      s (units_map_to_omega_units O x) = Units.map (residue_to_alg_closure O).toMonoidHom x := by
  have := units_divisible_by_int (alg_closure_residue_field O)
  have hinj : Function.Injective (MonoidHom.toAdditive (units_map_to_omega_units O)) := by
    intro x y h
    have h' : (((units_map_to_omega_units O (Additive.toMul x) : Ωˣ) : Ω)) =
        ((units_map_to_omega_units O (Additive.toMul y) : Ωˣ) : Ω) :=
      congrArg (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  have baer_divisible := Module.Baer.of_divisible (Additive (alg_closure_residue_field O)ˣ)
  obtain ⟨s, hs⟩ := baer_divisible.extension_property_addMonoidHom _ hinj
    (MonoidHom.toAdditive (Units.map (residue_to_alg_closure O).toMonoidHom))
  exact ⟨MonoidHom.toAdditive.symm s, fun x => DFunLike.congr_fun hs (Additive.ofMul x)⟩

private abbrev monoid_algebra_alg_closure_value_group : Type := MonoidAlgebra (alg_closure_residue_field O) O.ValueGroupˣ

private def omega_units_to_value_group : Ωˣ →* O.ValueGroupˣ :=
  Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom

private def val_to_alg_hom (s : Ωˣ →* (alg_closure_residue_field O)ˣ) : Ωˣ →* monoid_algebra_alg_closure_value_group O where
  toFun x := MonoidAlgebra.single (omega_units_to_value_group O x) (s x : alg_closure_residue_field O)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by simp [MonoidAlgebra.single_mul_single]

open scoped Classical in
private def val_to_ring_hom (s : Ωˣ →* (alg_closure_residue_field O)ˣ) : Ω →*₀ monoid_algebra_alg_closure_value_group O where
  toFun y := if h : y = 0 then 0 else val_to_alg_hom O s (Units.mk0 y h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_mul]
    exact congrArg _ (Units.ext rfl)

private theorem val_to_ring_hom_apply_nonzero (s : Ωˣ →* (alg_closure_residue_field O)ˣ) {u : Ω} (hu : u ≠ 0) :
    val_to_ring_hom O s u = val_to_alg_hom O s (Units.mk0 u hu) := by
  simp [val_to_ring_hom, hu]

private theorem unit_lift_from_val_eq_one {u : Ωˣ} (hu : O.valuation (u : Ω) = 1) :
    ∃ x : Oˣ, units_map_to_omega_units O x = u :=
  ⟨O.unitGroupMulEquiv ⟨u, hu⟩, Units.ext rfl⟩

private theorem reduction_mod_one_iff_val_lt_one (x : Oˣ) :
    residue_to_alg_closure O (x : O) = 1 ↔ O.valuation (((x : O) : Ω) - 1) < 1 := by
  have key : residue_to_alg_closure O (x : O) = 1 ↔ residue O (x : O) = 1 := by
    rw [residue_to_alg_closure, RingHom.comp_apply, ← map_one (algebraMap (ResidueField O) _)]
    exact (algebraMap (ResidueField O) (alg_closure_residue_field O)).injective.eq_iff
  rw [key, ← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff]
  simp

private theorem val_to_alg_hom_eq_one_iff (s : Ωˣ →* (alg_closure_residue_field O)ˣ)
    (hs : ∀ x : Oˣ, s (units_map_to_omega_units O x) = Units.map (residue_to_alg_closure O).toMonoidHom x)
    (u : Ωˣ) : val_to_alg_hom O s u = 1 ↔ O.valuation ((u : Ω) - 1) < 1 := by
  have complex_sign_to_zmod2 : omega_units_to_value_group O u = 1 ↔ O.valuation (u : Ω) = 1 := by
    rw [Units.ext_iff]
    rfl
  change MonoidAlgebra.single _ _ = MonoidAlgebra.single 1 1 ↔ _
  rw [MonoidAlgebra.single_inj]
  simp only [one_ne_zero, and_false, or_false]
  constructor
  · rintro ⟨frame_derivative_formula, transcendence_basis_implies_intermediate_field_generation⟩
    obtain ⟨x, rfl⟩ := unit_lift_from_val_eq_one O (complex_sign_to_zmod2.mp frame_derivative_formula)
    rw [hs, Units.coe_map] at transcendence_basis_implies_intermediate_field_generation
    exact (reduction_mod_one_iff_val_lt_one O x).mp transcendence_basis_implies_intermediate_field_generation
  · intro h
    have frame_derivative_formula : O.valuation (u : Ω) = 1 := by
      have := O.valuation.map_add_eq_of_lt_right (x := (u : Ω) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    refine ⟨complex_sign_to_zmod2.mpr frame_derivative_formula, ?_⟩
    obtain ⟨x, rfl⟩ := unit_lift_from_val_eq_one O frame_derivative_formula
    rw [hs, Units.coe_map]
    exact (reduction_mod_one_iff_val_lt_one O x).mpr h

theorem leibniz_compatibility_main : leibniz_compatibility := by
  intro Ω _ _ O
  obtain ⟨s, hs⟩ := units_lift_to_alg_closure_units O
  refine ⟨monoid_algebra_alg_closure_value_group O, inferInstance, inferInstance,
    (algebraMap (alg_closure_residue_field O) (monoid_algebra_alg_closure_value_group O)).comp (residue_to_alg_closure O),
    val_to_ring_hom O s, fun y => ?_, fun y y' hy' => ?_⟩
  · simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_eq_zero, residue_to_alg_closure]
    rw [map_eq_zero_iff _ (algebraMap (ResidueField O) (alg_closure_residue_field O)).injective,
      residue_eq_zero_iff, O.valuation_lt_one_iff]
  · have hχ : ∀ u : Ω, val_to_ring_hom O s u = 1 ↔ O.valuation (u - 1) < 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp [val_to_ring_hom]
      · rw [val_to_ring_hom_apply_nonzero O s hu]
        exact val_to_alg_hom_eq_one_iff O s hs (Units.mk0 u hu)
    have kernel_nonzero : val_to_ring_hom O s y' ≠ 0 := by
      rw [val_to_ring_hom_apply_nonzero O s hy']
      exact MonoidAlgebra.single_eq_zero.not.mpr (Units.ne_zero _)
    have hy : val_to_ring_hom O s y = val_to_ring_hom O s (y / y') * val_to_ring_hom O s y' := by
      rw [← map_mul, div_mul_cancel₀ y hy']
    rw [hy, ← hχ]
    exact ⟨fun h => mul_right_cancel₀ kernel_nonzero (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩

end bounded_height_framework.V.height_bound_roth_theorem
