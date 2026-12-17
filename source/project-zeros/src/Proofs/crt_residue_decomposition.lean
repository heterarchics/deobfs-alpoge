module
public import Proofs.bijective_modular_split
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' bounding_function_computation_height_and_lattice_definitions q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero q]

private theorem nat_div_lt_product_bound (a : ℕ) (ha : a < m0 * M * v₁ * v') : a / (m0 * M) < v₁ * v' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos m0) (NeZero.pos M))]
  calc a < m0 * M * v₁ * v' := ha
    _ = v₁ * v' * (m0 * M) := by ring

private theorem crt_decomposition_equiv (a b : ℕ) (ha : a < m0 * M * v₁ * v') (hb : b < m0 * M * v₁ * v') :
    (a % (m0 * M * v₁) / (m0 * M) = b % (m0 * M * v₁) / (m0 * M) ∧
      ((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')) ↔
      ((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v')) := by
  have h1 : 0 < v₁ := NeZero.pos v₁
  have hA := nat_div_lt_product_bound a ha
  have hB := nat_div_lt_product_bound b hb
  have hA' : a / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc a / (m0 * M) < v₁ * v' := hA
      _ = v' * v₁ := mul_comm _ _
  have hB' : b / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc b / (m0 * M) < v₁ * v' := hB
      _ = v' * v₁ := mul_comm _ _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul a (m0 * M) v₁,
    ← Nat.div_div_eq_div_mul b (m0 * M) v₁, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hA', Nat.mod_eq_of_lt hB', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  constructor
  · rintro ⟨hm, hd⟩
    rw [← Nat.mod_add_div (a / (m0 * M)) v₁, ← Nat.mod_add_div (b / (m0 * M)) v₁, hm, hd]
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

private theorem crt_pair_equiv_finmap (x y : vec_mod_q D (m0 * M * v₁ * v')) :
    (quotient_by_omega (m0 * M) (reduce_mod_n (m0 * M * v₁) x) = quotient_by_omega (m0 * M) (reduce_mod_n (m0 * M * v₁) y) ∧
      quotient_mod_v (m0 * M * v₁) v' x = quotient_mod_v (m0 * M * v₁) v' y) ↔
      (split_high_low m0 M (v₁ * v') x).1 = (split_high_low m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [quotient_by_omega, reduce_mod_n, quotient_mod_v, split_high_low, ZMod.val_natCast]
  exact crt_decomposition_equiv (x j).val (y j).val (ZMod.val_lt _) (ZMod.val_lt _)

private theorem crt_single_component_equiv (x y : vec_mod_q D (m0 * M * v₁ * v')) :
    quotient_by_omega (m0 * M) x = quotient_by_omega (m0 * M) y ↔ (split_high_low m0 M (v₁ * v') x).1 = (split_high_low m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, quotient_by_omega, split_high_low]
  refine forall_congr' fun j => ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (nat_div_lt_product_bound _ (ZMod.val_lt (x j))),
    Nat.mod_eq_of_lt (nat_div_lt_product_bound _ (ZMod.val_lt (y j)))]

private theorem residue_preservation_mod_m0 (x : vec_mod_q D (m0 * M * v₁ * v')) (j : D) :
    (((reduce_mod_n (m0 * M * v₁) x j).val : ℕ) : ZMod m0) = (((x j).val : ℕ) : ZMod m0) := by
  simp only [reduce_mod_n, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ ⟨M * v₁, by ring⟩]

private theorem basis_coord_congr_mod_m0 (c : Module.Basis D ℤ O) {q : ℕ} (z w : vec_mod_q D q)
    (h : lift_vec_to_O c z - lift_vec_to_O c w ∈ Ideal.span {(m0 : O)}) (j : D) :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  rw [← coeff_eq_zero_iff_dvd c m0] at h
  have hj := congrFun h j
  simp only [basis_repr_to_zmod, map_sub, Finsupp.coe_sub, Pi.sub_apply, basis_repr_rounding, Int.cast_sub, Int.cast_natCast,
    Pi.zero_apply, sub_eq_zero] at hj
  exact hj

private theorem ideal_mul_span_cancel {I : Ideal O} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, coeff_complex_height_bound⟩
    have hzt : z = t := mul_right_cancel₀ hc (by rw [coeff_complex_height_bound, mul_comm])
    exact hzt ▸ hz
  · intro ht
    exact ⟨t, ht, mul_comm _ _⟩

private theorem coordinate_map_sub (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) :
    basis_repr_to_zmod b q (s - t) = basis_repr_to_zmod b q s - basis_repr_to_zmod b q t := by
  simpa only [encode_hom_coe_apply] using map_sub (encode_add_monoid_hom b q) s t

private theorem coordinate_map_ring_equiv (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {q : ℕ}
    (x : vec_mod_q D q) : lift_vec_to_O b' x = σ (lift_vec_to_O b x) := by
  simp only [lift_vec_to_O, map_sum, map_zsmul, hb']

private theorem ideal_span_mul_cancel_charzero [CharZero O] {N₀ : ℕ} (t : O) :
    (m0 : O) * t ∈ Ideal.span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

private theorem ideal_span_mul_le {N₀ : ℕ} :
    Ideal.span {((m0 * N₀ : ℕ) : O)} ≤ Ideal.span {(m0 : O)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨N₀, by push_cast; ring⟩

private theorem ideal_span_invariant_under_equiv (σ : O ≃+* O) (N₀ : ℕ) (t : O) :
    σ t ∈ Ideal.span {(N₀ : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨σ.symm c, σ.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, by rw [map_mul, map_natCast]⟩

def field_triple_map (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M bounding_function_computation_height_and_lattice_definitions v' : ℕ) {q : ℕ} (x : vec_mod_q D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (lift_vec_to_O b (reduce_mod_n bounding_function_computation_height_and_lattice_definitions x)), quotient_by_omega (m0 * M) (reduce_mod_n bounding_function_computation_height_and_lattice_definitions x), quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' x)

def field_pair_map (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : vec_mod_q D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (lift_vec_to_O b' x), quotient_by_omega (m0 * M) x)

section Map
variable {K : Type} [Field K]

theorem triple_map_ker_eq_ring_hom_ker (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (b : Module.Basis D ℤ O) (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫 : Ideal O}
    (eval_le : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (field_triple_map b 𝔫 m0 M bounding_function_computation_height_and_lattice_definitions v') =
      Setoid.ker (fun x : vec_mod_q D q => (ι (lift_vec_to_O b (middle_component_mod_M m0 M x)), split_high_low m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst eval_le
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have key : ∀ x y : vec_mod_q D (m0 * M * v₁ * v'), split_high_low m0 M (v₁ * v') x = split_high_low m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lift_vec_to_O b (reduce_mod_n (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lift_vec_to_O b (reduce_mod_n (m0 * M * v₁) y)) ↔
        ι (lift_vec_to_O b (middle_component_mod_M m0 M x)) = ι (lift_vec_to_O b (middle_component_mod_M m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, coordinate_of_scaled_element_formula (bounding_function_computation_height_and_lattice_definitions := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, coordinate_of_scaled_element_formula (bounding_function_computation_height_and_lattice_definitions := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, ideal_mul_span_cancel hm, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [field_triple_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : split_high_low m0 M (v₁ * v') x = split_high_low m0 M (v₁ * v') y := by
      refine Prod.ext ((crt_pair_equiv_finmap x y).1 hct) (funext fun j => ?_)
      have hj := basis_coord_congr_mod_m0 b _ _ (hle (Ideal.Quotient.eq.1 hc)) j
      rw [residue_preservation_mod_m0, residue_preservation_mod_m0] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (crt_pair_equiv_finmap x y).2 (congrArg Prod.fst hr)⟩

theorem pair_map_ker_eq_ring_hom_ker (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫 : Ideal O}
    (eval_le : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (field_pair_map b' 𝔫 m0 M) =
      Setoid.ker (fun x : vec_mod_q D q => (ι (lift_vec_to_O b (middle_component_mod_M m0 M x)), split_high_low m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst eval_le
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hσ 0
    simp at h0
  have key : ∀ x y : vec_mod_q D (m0 * M * v₁ * v'), split_high_low m0 M (v₁ * v') x = split_high_low m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lift_vec_to_O b' x) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lift_vec_to_O b' y) ↔
        ι (lift_vec_to_O b (middle_component_mod_M m0 M x)) = ι (lift_vec_to_O b (middle_component_mod_M m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, coordinate_map_ring_equiv b b' σ hb' x, coordinate_map_ring_equiv b b' σ hb' y, ← map_sub, coordinate_decomposition_formula_field_valuation_galois (bounding_function_computation_height_and_lattice_definitions := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      coordinate_decomposition_formula_field_valuation_galois (bounding_function_computation_height_and_lattice_definitions := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast,
      ideal_mul_span_cancel hm, RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [field_pair_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : split_high_low m0 M (v₁ * v') x = split_high_low m0 M (v₁ * v') y :=
      Prod.ext ((crt_single_component_equiv x y).1 hcell)
        (funext fun j => basis_coord_congr_mod_m0 b' x y (hle (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (crt_single_component_equiv x y).2 (congrArg Prod.fst hr)⟩

end Map

section Principal
variable [CharZero O]

theorem triple_map_ker_eq_divisor_map (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (b : Module.Basis D ℤ O) {N₀ : ℕ} (hN : N₀ ∣ M) {𝔫 : Ideal O}
    (eval_le : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (field_triple_map b 𝔫 m0 M bounding_function_computation_height_and_lattice_definitions v') =
      Setoid.ker (fun x : vec_mod_q D q => (basis_repr_to_zmod b N₀ (lift_vec_to_O b (middle_component_mod_M m0 M x)), split_high_low m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst eval_le
  have key : ∀ x y : vec_mod_q D (m0 * M * v₁ * v'), split_high_low m0 M (v₁ * v') x = split_high_low m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lift_vec_to_O b (reduce_mod_n (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lift_vec_to_O b (reduce_mod_n (m0 * M * v₁) y)) ↔
        basis_repr_to_zmod b N₀ (lift_vec_to_O b (middle_component_mod_M m0 M x)) = basis_repr_to_zmod b N₀ (lift_vec_to_O b (middle_component_mod_M m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, coordinate_of_scaled_element_formula (bounding_function_computation_height_and_lattice_definitions := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, coordinate_of_scaled_element_formula (bounding_function_computation_height_and_lattice_definitions := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, ideal_span_mul_cancel_charzero, ← coeff_eq_zero_iff_dvd b N₀, coordinate_map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [field_triple_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : split_high_low m0 M (v₁ * v') x = split_high_low m0 M (v₁ * v') y := by
      refine Prod.ext ((crt_pair_equiv_finmap x y).1 hct) (funext fun j => ?_)
      have hj := basis_coord_congr_mod_m0 b _ _ (ideal_span_mul_le (Ideal.Quotient.eq.1 hc)) j
      rw [residue_preservation_mod_m0, residue_preservation_mod_m0] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (crt_pair_equiv_finmap x y).2 (congrArg Prod.fst hr)⟩

theorem pair_map_ker_eq_divisor_map (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀ : ℕ}
    (hN : N₀ ∣ M) {𝔫 : Ideal O} (eval_le : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (field_pair_map b' 𝔫 m0 M) =
      Setoid.ker (fun x : vec_mod_q D q => (basis_repr_to_zmod b N₀ (lift_vec_to_O b (middle_component_mod_M m0 M x)), split_high_low m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst eval_le
  have key : ∀ x y : vec_mod_q D (m0 * M * v₁ * v'), split_high_low m0 M (v₁ * v') x = split_high_low m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lift_vec_to_O b' x) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lift_vec_to_O b' y) ↔
        basis_repr_to_zmod b N₀ (lift_vec_to_O b (middle_component_mod_M m0 M x)) = basis_repr_to_zmod b N₀ (lift_vec_to_O b (middle_component_mod_M m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, coordinate_map_ring_equiv b b' σ hb' x, coordinate_map_ring_equiv b b' σ hb' y, ← map_sub, coordinate_decomposition_formula_field_valuation_galois (bounding_function_computation_height_and_lattice_definitions := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      coordinate_decomposition_formula_field_valuation_galois (bounding_function_computation_height_and_lattice_definitions := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast, ideal_span_mul_cancel_charzero,
      ideal_span_invariant_under_equiv, ← coeff_eq_zero_iff_dvd b N₀, coordinate_map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [field_pair_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : split_high_low m0 M (v₁ * v') x = split_high_low m0 M (v₁ * v') y :=
      Prod.ext ((crt_single_component_equiv x y).1 hcell)
        (funext fun j => basis_coord_congr_mod_m0 b' x y (ideal_span_mul_le (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (crt_single_component_equiv x y).2 (congrArg Prod.fst hr)⟩

end Principal

end additive_combinatorics_sieve.Field
