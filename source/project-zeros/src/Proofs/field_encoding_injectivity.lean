module
public import Proofs.basis_repr_zmod_quotient
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field

section Ring
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)

theorem basis_repr_rounding {q : ℕ} (x : vec_mod_q D q) (j : D) : b.repr (lift_vec_to_O b x) j = ((x j).val : ℤ) := by
  have h : lift_vec_to_O b x = b.equivFun.symm (fun c => ((x c).val : ℤ)) := by
    simp [lift_vec_to_O, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem coeff_reduction_divisor {q : ℕ} [NeZero q] (x : vec_mod_q D q) : basis_repr_to_zmod b q (lift_vec_to_O b x) = x := by
  funext j
  simp [basis_repr_to_zmod, basis_repr_rounding]

theorem encode_additive (q : ℕ) (s t : O) : basis_repr_to_zmod b q (s + t) = basis_repr_to_zmod b q s + basis_repr_to_zmod b q t := by
  funext j
  simp [basis_repr_to_zmod]

theorem encode_zero_field_valuation_galois (q : ℕ) : basis_repr_to_zmod b q 0 = 0 := by
  funext j
  simp [basis_repr_to_zmod]

def encode_add_monoid_hom (q : ℕ) : O →+ vec_mod_q D q where
  toFun := basis_repr_to_zmod b q
  map_zero' := encode_zero_field_valuation_galois b q
  map_add' := encode_additive b q

theorem encode_hom_coe_apply (q : ℕ) (t : O) : encode_add_monoid_hom b q t = basis_repr_to_zmod b q t := rfl

theorem coeff_eq_zero_iff_dvd (q : ℕ) (t : O) : basis_repr_to_zmod b q t = 0 ↔ t ∈ Ideal.span {(q : O)} := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h j)
    choose f hf using hd
    refine Ideal.mem_span_singleton'.2 ⟨b.equivFun.symm f, ?_⟩
    have e : b.equivFun.symm f * (q : O) = (q : ℤ) • b.equivFun.symm f := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    rw [e]
    apply b.equivFun.injective
    funext j
    rw [map_zsmul, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply]
    simp [hf j]
  · intro h
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 h
    have e : y * (q : O) = (q : ℤ) • y := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    funext j
    show (((b.repr (y * (q : O))) j : ℤ) : ZMod q) = 0
    rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
    simp

theorem repr_map_injective {q : ℕ} [NeZero q] : Function.Injective (lift_vec_to_O b : vec_mod_q D q → O) := by
  intro x y h
  have := congrArg (basis_repr_to_zmod b q) h
  rwa [coeff_reduction_divisor, coeff_reduction_divisor] at this

theorem field_repr_coeff_lt_q {q : ℕ} [NeZero q] (x : vec_mod_q D q) : basis_repr_max_nat_abs b (lift_vec_to_O b x) < q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold basis_repr_max_nat_abs
  rw [Finset.sup_lt_iff (by simpa using hq)]
  intro j _
  show (b.repr (lift_vec_to_O b x) j).natAbs < q
  rw [basis_repr_rounding, Int.natAbs_natCast]
  exact ZMod.val_lt (x j)

theorem field_repr_coeff_abs_bound (t : O) (j : D) : (|(b.repr t j : ℝ)|) ≤ basis_repr_max_nat_abs b t := by
  have h : (b.repr t j).natAbs ≤ basis_repr_max_nat_abs b t :=
    Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)
  have h' : ((b.repr t j).natAbs : ℝ) ≤ basis_repr_max_nat_abs b t := by exact_mod_cast h
  rwa [Nat.cast_natAbs, Int.cast_abs] at h'

theorem field_height_le_uniform_bound {r : ℝ} (hr : 0 ≤ r) {t : O} (h : ∀ j, (|(b.repr t j : ℝ)|) ≤ r) :
    (basis_repr_max_nat_abs b t : ℝ) ≤ r := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [basis_repr_max_nat_abs, Finset.univ_eq_empty, hr]
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => (b.repr t j).natAbs)
    rw [basis_repr_max_nat_abs, hj, Nat.cast_natAbs, Int.cast_abs]
    exact h j

end Ring

section NumberField
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem field_absnorm_le_house_pow (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) ≤ NumberField.house (π : L) ^ Fintype.card D := by
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨σ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (π : L) σ
  have h2 : ‖σ (π : L)‖ ≤ NumberField.house (π : L) := NumberField.norm_embedding_le_house _ σ
  have h3 : (Ideal.absNorm (Ideal.span {π}) : ℝ) = ‖Algebra.norm ℚ (π : L)‖ := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int, ← Rat.norm_cast_real,
      Rat.cast_intCast, Real.norm_eq_abs, Int.cast_abs]
  rw [h3, hd]
  calc ‖Algebra.norm ℚ (π : L)‖ ≤ ‖σ (π : L)‖ * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (π : L) * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (NumberField.house_nonneg _) _)
    _ = NumberField.house (π : L) ^ Module.finrank ℚ L := by
        rw [← pow_succ']; congr 1; omega

structure field_good_constant (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  card_le : (Fintype.card D : ℝ) ≤ c
  cover : ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
    ∀ j, (|b.repr y j| : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D)
  coordinate_norm_upper_bound : ∀ (a : 𝓞 L) j, (|b.repr a j| : ℝ) ≤ c * NumberField.house (a : L)
  house_bound_by_infinite_places_place_valuation_product_bounds : ∀ a : 𝓞 L, NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ)

namespace field_good_constant
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : field_good_constant b c)
include hb

theorem field_house_le_c2_height (a : 𝓞 L) : NumberField.house (a : L) ≤ c ^ 2 * basis_repr_max_nat_abs b a := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hs : ∑ j, (|b.repr a j| : ℝ) ≤ Fintype.card D * (basis_repr_max_nat_abs b a : ℝ) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun j => (|b.repr a j| : ℝ)) (basis_repr_max_nat_abs b a)
      (fun j _ => by simpa using field_repr_coeff_abs_bound b a j)
    simpa [nsmul_eq_mul] using this
  calc NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ) := hb.house_bound_by_infinite_places_place_valuation_product_bounds a
    _ ≤ c * (Fintype.card D * (basis_repr_max_nat_abs b a : ℝ)) := by gcongr
    _ ≤ c * (c * (basis_repr_max_nat_abs b a : ℝ)) := by gcongr; exact hb.card_le
    _ = c ^ 2 * basis_repr_max_nat_abs b a := by ring

theorem field_height_le_c_house (a : 𝓞 L) : (basis_repr_max_nat_abs b a : ℝ) ≤ c * NumberField.house (a : L) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  exact field_height_le_uniform_bound b (mul_nonneg hc (NumberField.house_nonneg _)) (fun j => by
    simpa using hb.coordinate_norm_upper_bound a j)

theorem field_height_mul_le_c3_house_height (a t : 𝓞 L) :
    (basis_repr_max_nat_abs b (a * t) : ℝ) ≤ c ^ 3 * NumberField.house (a : L) * basis_repr_max_nat_abs b t := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  calc (basis_repr_max_nat_abs b (a * t) : ℝ) ≤ c * NumberField.house ((a * t : 𝓞 L) : L) := hb.field_height_le_c_house _
    _ ≤ c * (NumberField.house (a : L) * NumberField.house (t : L)) := by
        gcongr; push_cast; exact NumberField.house_mul_le _ _
    _ ≤ c * (NumberField.house (a : L) * (c ^ 2 * basis_repr_max_nat_abs b t)) := by
        gcongr
        · exact NumberField.house_nonneg _
        · exact hb.field_house_le_c2_height t
    _ = c ^ 3 * NumberField.house (a : L) * basis_repr_max_nat_abs b t := by ring

theorem field_height_div_bound {π t z : 𝓞 L} {s : ℝ} (hπ : π ≠ 0)
    (hs : NumberField.house ((π : L)⁻¹) ≤ s) (h : π * t = z) :
    (basis_repr_max_nat_abs b t : ℝ) ≤ c ^ 3 * s * basis_repr_max_nat_abs b z := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hπ' : (π : L) ≠ 0 := by exact_mod_cast hπ
  have ht : (t : L) = (π : L)⁻¹ * (z : L) := by
    rw [← h]; push_cast; field_simp
  have hs0 : 0 ≤ s := le_trans (NumberField.house_nonneg _) hs
  calc (basis_repr_max_nat_abs b t : ℝ) ≤ c * NumberField.house (t : L) := hb.field_height_le_c_house t
    _ ≤ c * (s * (c ^ 2 * basis_repr_max_nat_abs b z)) := by
        gcongr
        rw [ht]
        calc NumberField.house ((π : L)⁻¹ * (z : L)) ≤ NumberField.house ((π : L)⁻¹) * NumberField.house (z : L) :=
              NumberField.house_mul_le _ _
          _ ≤ s * (c ^ 2 * basis_repr_max_nat_abs b z) :=
              mul_le_mul hs (hb.field_house_le_c2_height z) (NumberField.house_nonneg _) hs0
    _ = c ^ 3 * s * basis_repr_max_nat_abs b z := by ring

theorem tov_nonempty {𝔞 : Ideal (𝓞 L)} (depth_dist_bound : 𝔞 ≠ ⊥) :
    ∃ rep : 𝓞 L ⧸ 𝔞 → 𝓞 L, (∀ r, Ideal.Quotient.mk 𝔞 (rep r) = r) ∧
      ∀ r, (basis_repr_max_nat_abs b (rep r) : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hr : ∀ r : 𝓞 L ⧸ 𝔞, ∃ y : 𝓞 L, Ideal.Quotient.mk 𝔞 y = r ∧
      (basis_repr_max_nat_abs b y : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hxy, hy⟩ := hb.cover 𝔞 depth_dist_bound x
    refine ⟨y, (Ideal.Quotient.eq.2 hxy).symm, ?_⟩
    exact field_height_le_uniform_bound b (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun j => by simpa using hy j)
  choose rep h1 h2 using hr
  exact ⟨rep, h1, h2⟩

end field_good_constant
end NumberField

end additive_combinatorics_sieve.Field
