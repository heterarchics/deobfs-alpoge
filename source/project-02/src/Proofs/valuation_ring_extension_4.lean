import Proofs.valuation_ring_axioms_2

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem mem_gen_of_mem_set {R : Subring K} {s : Set L} {x : L} (h : x ∈ s) : x ∈ gen R s := Subring.subset_closure (.inr h)

theorem algebra_map_mem_gen {R : Subring K} {s : Set L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ gen R s :=
  Subring.subset_closure (.inl ⟨a, h, rfl⟩)

theorem gen_le_iff {R : Subring K} {s : Set L} {C : Subring L} : gen R s ≤ C ↔ (∀ a ∈ R, algebraMap K L a ∈ C) ∧ s ⊆ C := by
  simp [gen, Subring.closure_le, Set.subset_def, or_imp, forall_and]

theorem gen_mono_x {R R' : Subring K} {s s' : Set L} (h : R ≤ R') (h' : s ⊆ s') : gen R s ≤ gen R' s' :=
  gen_le_iff.2 ⟨fun _ a => algebra_map_mem_gen (h a), fun _ a => mem_gen_of_mem_set (h' a)⟩

theorem mem_adjoin_iff_isIntegral_valuation_ring_axioms {R : Subring K} {φ x : L} : x ∈ integral_closure_gen_valuation_ring_axioms R φ ↔ IsIntegral (gen R {φ}) x := Iff.rfl

theorem algebra_map_R_to_gen_coe {R : Subring K} {s : Set L} (a : R) :
    ((algebraMap R (gen R s) a : gen R s) : L) = algebraMap K L a := rfl

namespace lifted_valuation
variable {W : ValuationSubring K} (V : lifted_valuation L W) {x y : L}

theorem extend_valuation_mem (h : x ∈ V.V) : V.subgroup_map x = residue V.V ⟨x, h⟩ := dite_eq_left h

theorem extend_valuation_not_mem (h : x ∉ V.V) : V.subgroup_map x = 0 := dite_eq_right h

theorem extend_valuation_coe (a : V.V) : V.subgroup_map a = residue V.V a := V.extend_valuation_mem a.2

theorem extend_valuation_zero : V.subgroup_map 0 = 0 := (V.extend_valuation_coe 0).trans (map_zero _)

theorem red_one_eq_one : V.subgroup_map 1 = 1 := (V.extend_valuation_coe 1).trans (map_one _)

theorem cast_zmod_add (h : x ∈ V.V) (h' : y ∈ V.V) : V.subgroup_map (x + y) = V.subgroup_map x + V.subgroup_map y := by
  rw [V.extend_valuation_mem h, V.extend_valuation_mem h', ← map_add]; exact V.extend_valuation_coe (⟨x, h⟩ + ⟨y, h'⟩)

theorem red_sub (h : x ∈ V.V) (h' : y ∈ V.V) : V.subgroup_map (x - y) = V.subgroup_map x - V.subgroup_map y := by
  rw [V.extend_valuation_mem h, V.extend_valuation_mem h', ← map_sub]; exact V.extend_valuation_coe (⟨x, h⟩ - ⟨y, h'⟩)

theorem cast_zmod_mul (h : x ∈ V.V) (h' : y ∈ V.V) : V.subgroup_map (x * y) = V.subgroup_map x * V.subgroup_map y := by
  rw [V.extend_valuation_mem h, V.extend_valuation_mem h', ← map_mul]; exact V.extend_valuation_coe (⟨x, h⟩ * ⟨y, h'⟩)

theorem red_pow_nat (h : x ∈ V.V) (n : ℕ) : V.subgroup_map (x ^ n) = V.subgroup_map x ^ n := by
  rw [V.extend_valuation_mem h, ← map_pow]; exact V.extend_valuation_coe (⟨x, h⟩ ^ n)

theorem extend_valuation_algebra_map (a : W) : V.subgroup_map (algebraMap K L a) = algebraMap (ResidueField W) V.residue_field_of_lift (residue W a) :=
  V.extend_valuation_coe (V.hahn_series_algebra_map_eventual_arithmetic_properties a)

theorem residue_hahn_series_zero_iff (h : x ∈ V.V) : V.subgroup_map x = 0 ↔ V.V.valuation x < 1 := by
  rw [V.extend_valuation_mem h, residue_eq_zero_iff, V.V.valuation_lt_one_iff]

theorem valuation_eq_one_iff_unit_map_nonzero : V.subgroup_map x ≠ 0 ↔ V.V.valuation x = 1 := by
  by_cases h : x ∈ V.V
  · rw [Ne, V.residue_hahn_series_zero_iff h, not_lt, ((V.V.valuation_le_one_iff x).2 h).ge_iff_eq]
  · exact iff_of_false (fun e => e (V.extend_valuation_not_mem h)) fun e => h ((V.V.valuation_le_one_iff x).1 e.le)

theorem residue_map_fin_fun_surjective (z : V.residue_field_of_lift) : ∃ x ∈ V.V, V.subgroup_map x = z := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  exact ⟨a, a.2, V.extend_valuation_coe a⟩

theorem red_inv_val_eq_one (h : V.V.valuation x = 1) : V.subgroup_map x⁻¹ = (V.subgroup_map x)⁻¹ := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← V.cast_zmod_mul ((V.V.valuation_le_one_iff _).1 (by simp [h])) ((V.V.valuation_le_one_iff _).1 h.le),
    inv_mul_cancel₀ x0, red_one_eq_one]

theorem red_div (h : x ∈ V.V) (h' : V.V.valuation y = 1) : V.subgroup_map (x / y) = V.subgroup_map x / V.subgroup_map y := by
  rw [div_eq_mul_inv, V.cast_zmod_mul h ((V.V.valuation_le_one_iff _).1 (by simp [h'])), V.red_inv_val_eq_one h', div_eq_mul_inv]

end lifted_valuation
end bounded_height_framework.filter_structure_shift_lift_convexity
