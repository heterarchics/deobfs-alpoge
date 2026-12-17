import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_implication_h_result
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K] {j : K →ₐ[F] F⸨X⸩} {g : ℕ}
  {w : AbsoluteValue F ℝ} {ι : valuation_adjoin_subalgebra j →ₐ[F] F⸨X⸩} {μ : F}

theorem submodule_smul_eq_map (c : F) (a : valuation_adjoin_subalgebra j) : ι (c • a) = c • ι a := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, height_bound_conjectures_2.integral_covering_and_lifting.smul_eq_algebraMap_mul]

theorem pad_with_N (h : local_chart_compatibility g w ι μ) {k : ℕ} (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ a : valuation_adjoin_subalgebra j, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 ∧
      ∀ n, w ((ι a).coeff n) ≤ 1 := by
  have key : ∀ f ∈ Submodule.span F (Set.range ι), ∃ a, ι a = f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero ι⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add ι a b⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, submodule_smul_eq_map c a⟩
  obtain ⟨f, hf, ord, lead, int⟩ := h.2.2 k hk
  obtain ⟨a, rfl⟩ := key f hf
  exact ⟨a, ord, lead, int⟩

theorem subalgebra_contains_prescribed_order_elements (hg : 0 < g) (h : local_chart_compatibility g w ι μ) {O : ValuationSubring F}
    (B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) :
    ∀ k : ℕ, 2 * g ≤ k → ∃ a ∈ B, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk' : k ≤ 4 * g
    · obtain ⟨a, ord, lead, int⟩ := pad_with_N h ⟨hk, hk'⟩
      exact ⟨a, (hB a).2 int, ord, lead⟩
    · obtain ⟨a, ha, ord, lead⟩ := ih (k - 2 * g) (by omega) (by omega)
      obtain ⟨b, b_pad, h_pad_bound, int⟩ := pad_with_N h (k := 2 * g) ⟨le_rfl, by omega⟩
      refine ⟨a * b, B.mul_mem ha ((hB b).2 int), ?_, ?_⟩
      · rw [map_mul,
          HahnSeries.order_mul_of_ne_zero (by rw [lead, h_pad_bound, one_mul]; exact one_ne_zero),
          ord, b_pad]
        omega
      · rw [map_mul, HahnSeries.leadingCoeff_mul, lead, h_pad_bound, one_mul]

theorem span_scalar_cancellation {O : ValuationSubring F} (B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j))
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (c : F) (b : valuation_adjoin_subalgebra j)
    (hb : ∀ m, w ((ι b).coeff m) ≤ w c) : c⁻¹ • b ∈ B := by
  rw [hB]
  intro m
  rw [submodule_smul_eq_map, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (hb m) (w.nonneg c)

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)}

def pair_data_map {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem hahn_series_map_injective_hahn_series_valuation_residue {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (h : Function.Injective ρ) : Function.Injective (pair_data_map ρ) := fun x y e => by
  ext n
  exact h (congrArg (fun z : S⸨X⸩ => z.coeff n) e)

def lift (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (b : B) :
    O⸨X⸩ where
  coeff n := ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩
  isPWO_support' := (ι b.1).isPWO_support.mono fun _ hn h0 => hn (Subtype.ext h0)

variable (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem lift_map_subtype_eq_id (b : B) : pair_data_map O.subtype (lift hO hB b) = ι b.1 := by
  ext n
  rfl

def lift_ring_hom_hahn_series_valuation_residue : B →+* O⸨X⸩ where
  toFun := lift hO hB
  map_one' := hahn_series_map_injective_hahn_series_valuation_residue O.subtype Subtype.val_injective (by
    rw [lift_map_subtype_eq_id, map_one]; exact map_one ι)
  map_mul' a b := hahn_series_map_injective_hahn_series_valuation_residue O.subtype Subtype.val_injective (by
    rw [map_mul, lift_map_subtype_eq_id, lift_map_subtype_eq_id, lift_map_subtype_eq_id]; exact map_mul ι a.1 b.1)
  map_zero' := hahn_series_map_injective_hahn_series_valuation_residue O.subtype Subtype.val_injective (by
    rw [lift_map_subtype_eq_id, map_zero]; exact map_zero ι)
  map_add' a b := hahn_series_map_injective_hahn_series_valuation_residue O.subtype Subtype.val_injective (by
    rw [map_add, lift_map_subtype_eq_id, lift_map_subtype_eq_id, lift_map_subtype_eq_id]; exact map_add ι a.1 b.1)

def subgroup_map : B →+* (IsLocalRing.ResidueField O)⸨X⸩ :=
  (pair_data_map (IsLocalRing.residue O)).comp (lift_ring_hom_hahn_series_valuation_residue hO hB)

include hO hB in
theorem residue_hahn_series_coeff (b : B) (n : ℤ) :
    (subgroup_map hO hB b).coeff n = IsLocalRing.residue O ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩ :=
  rfl

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO in
theorem maximal_ideal_valuation_char (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ w x.1 < 1 := by
  have hx : w x.1 ≤ 1 := (hO _).1 x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun e => h ?_
    have h0 : x.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
    have hi : x.1⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, e, inv_one])
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : O) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro h ⟨u, hu⟩
    have e : w (u : O).1 * w (u⁻¹ : Oˣ).1.1 = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact w.map_one
    have h1 : w (u⁻¹ : Oˣ).1.1 ≤ 1 := (hO _).1 (u⁻¹ : Oˣ).1.2
    rw [hu] at e
    have h2 : w x.1 * w (u⁻¹ : Oˣ).1.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) h1) h
    exact (ne_of_lt h2) e

include hO hB in
theorem residue_hahn_series_zero_iff (b : B) : subgroup_map hO hB b = 0 ↔ ∀ n, w ((ι b.1).coeff n) < 1 := by
  constructor
  · intro h n
    have := congrArg (fun z : (IsLocalRing.ResidueField O)⸨X⸩ => z.coeff n) h
    simp only [residue_hahn_series_coeff, HahnSeries.coeff_zero] at this
    exact (maximal_ideal_valuation_char hO _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
  · intro h
    ext n
    rw [residue_hahn_series_coeff, HahnSeries.coeff_zero]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((maximal_ideal_valuation_char hO _).2 (h n))

include hB in
theorem scalar_closure_of_R (c : F) (hc : w c ≤ 1) {b : valuation_adjoin_subalgebra j} (hb : b ∈ B) : c • b ∈ B := by
  rw [hB] at hb ⊢
  intro m
  rw [submodule_smul_eq_map, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (w.nonneg _) hc).trans (hb m)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
include hO in
theorem irreducible_uniformizer_valuation_lt_one (hϖ : Irreducible ϖ) : w ϖ.1 < 1 :=
  (maximal_ideal_valuation_char hO ϖ).1 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)

include hO hB in
theorem inverse_uniformizer_scaling_in_B (hϖ : Irreducible ϖ) {b : valuation_adjoin_subalgebra j} (hb : b ∈ B)
    (h0 : subgroup_map hO hB ⟨b, hb⟩ = 0) : (ϖ.1)⁻¹ • b ∈ B := by
  refine span_scalar_cancellation B hB _ b fun m => ?_
  have hm := (maximal_ideal_valuation_char hO ⟨(ι b).coeff m, (hO _).2 ((hB b).1 hb m)⟩).2
    ((residue_hahn_series_zero_iff hO hB ⟨b, hb⟩).1 h0 m)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨y, hy⟩ := hm
  have e : (ι b).coeff m = y.1 * ϖ.1 := (congrArg Subtype.val hy).symm
  rw [e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) ((hO _).1 y.2)

include hO hB in
theorem uniformizer_power_in_B (hϖ : Irreducible ϖ)
    (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤) (a : valuation_adjoin_subalgebra j) :
    ∃ m : ℕ, (ϖ.1 ^ m) • a ∈ B := by
  have power_2 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (irreducible_uniformizer_valuation_lt_one hO hϖ).le
  have ha : a ∈ Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) := h_deformation ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact B.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    have e : ϖ.1 ^ (m + m') • (x + y) = ϖ.1 ^ m' • (ϖ.1 ^ m • x) + ϖ.1 ^ m • (ϖ.1 ^ m' • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm m' m]
    rw [e]
    exact B.add_mem (scalar_closure_of_R hB _ (power_2 _) hm) (scalar_closure_of_R hB _ (power_2 _) hm')
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    by_cases hc : w c ≤ 1
    · refine ⟨m, ?_⟩
      rw [smul_comm]
      exact scalar_closure_of_R hB _ hc hm
    · have c0 : c ≠ 0 := fun e => hc (by rw [e, map_zero]; exact zero_le_one)
      have ci : c⁻¹ ∈ O := (hO _).2 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc)))
      have h_ci_bound : (⟨c⁻¹, ci⟩ : O) ≠ 0 := fun e => inv_ne_zero c0 (congrArg Subtype.val e)
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_ci_bound hϖ
      have hu' : c⁻¹ = (u : O).1 * ϖ.1 ^ k := congrArg Subtype.val hu
      have u0 : (u : O).1 ≠ 0 := fun e => by
        rw [e, zero_mul] at hu'; exact inv_ne_zero c0 hu'
      refine ⟨m + k, ?_⟩
      have e : ϖ.1 ^ (m + k) • (c • x) = ((u : O).1)⁻¹ • (ϖ.1 ^ m • x) := by
        rw [smul_smul, smul_smul]
        congr 1
        have : c = ((u : O).1 * ϖ.1 ^ k)⁻¹ := by rw [← hu', inv_inv]
        have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
        rw [this, pow_add]
        field_simp
      rw [e]
      refine scalar_closure_of_R hB _ ?_ hm
      have hu1 : ((u⁻¹ : Oˣ) : O).1 = ((u : O).1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl)
      rw [← hu1]
      exact (hO _).1 ((u⁻¹ : Oˣ) : O).2

include hO hB in
theorem derivation_mod_prime_lemma (hϖ : Irreducible ϖ)
    (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤) {a d : valuation_adjoin_subalgebra j} (hd : d ∈ B)
    (moller_character_formula : subgroup_map hO hB ⟨d, hd⟩ ≠ 0) (block_sign_matrix : a * d ∈ B) : a ∈ B := by
  classical
  have ex := uniformizer_power_in_B hO hB hϖ h_deformation a
  obtain ⟨m, hm, exists_orthogonal_nilpotent_element⟩ : ∃ m, ϖ.1 ^ m • a ∈ B ∧ ∀ k < m, ϖ.1 ^ k • a ∉ B :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have power_2 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (irreducible_uniformizer_valuation_lt_one hO hϖ).le
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, pow_zero, one_smul] at hm
    exact hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have corollary_Q : subgroup_map hO hB ⟨_, hm⟩ ≠ 0 := by
    intro h0
    have := inverse_uniformizer_scaling_in_B hO hB hϖ hm h0
    rw [smul_smul, pow_succ, mul_comm (ϖ.1 ^ k), ← mul_assoc, inv_mul_cancel₀ p0, one_mul] at this
    exact exists_orthogonal_nilpotent_element k (by omega) this
  refine absurd ?_ (mul_ne_zero corollary_Q moller_character_formula)
  rw [← map_mul]
  have e : (⟨_, hm⟩ * ⟨d, hd⟩ : B) = ⟨ϖ.1 ^ (k + 1) • (a * d), scalar_closure_of_R hB _ (power_2 _) block_sign_matrix⟩ :=
    Subtype.ext (smul_mul_assoc _ _ _)
  rw [e, residue_hahn_series_zero_iff]
  intro n
  rw [submodule_smul_eq_map, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
  calc w ϖ.1 ^ (k + 1) * w ((ι (a * d)).coeff n) ≤ w ϖ.1 ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left ((hB _).1 block_sign_matrix n) (pow_nonneg (w.nonneg _) _)
    _ < 1 := by
        rw [mul_one]; exact pow_lt_one₀ (w.nonneg _) (irreducible_uniformizer_valuation_lt_one hO hϖ) (by omega)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem product_nonzero_residue {b d : valuation_adjoin_subalgebra j} (hb : b ∈ B) (hd : d ∈ B) (corollary_Q : subgroup_map hO hB ⟨b, hb⟩ ≠ 0)
    (moller_character_formula : subgroup_map hO hB ⟨d, hd⟩ ≠ 0) : subgroup_map hO hB ⟨b * d, B.mul_mem hb hd⟩ ≠ 0 := by
  change subgroup_map hO hB (⟨b, hb⟩ * ⟨d, hd⟩) ≠ 0
  rw [map_mul]
  exact mul_ne_zero corollary_Q moller_character_formula

include hO hB in
theorem unit_real_strip (hϖ : Irreducible ϖ) (hι : Function.Injective ι) {b : valuation_adjoin_subalgebra j} (hb : b ∈ B)
    (index_three : b ≠ 0) : ∃ (k : ℕ) (b' : valuation_adjoin_subalgebra j) (hb' : b' ∈ B), subgroup_map hO hB ⟨b', hb'⟩ ≠ 0 ∧
      b = ϖ.1 ^ k • b' := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (ι b).coeff n ≠ 0 := by
    by_contra! h
    exact index_three (hι (by rw [map_zero]; ext n; rw [h n, HahnSeries.coeff_zero]))
  have hpos : 0 < w ((ι b).coeff n) := w.pos hn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (irreducible_uniformizer_valuation_lt_one hO hϖ)
  let P : ℕ → Prop := fun k => ∃ b' ∈ B, b = ϖ.1 ^ k • b'
  have bound : ∀ k, P k → k < N := fun k ⟨b', hb', e⟩ => by
    by_contra! hk
    have h1 : w ((ι b).coeff n) ≤ w ϖ.1 ^ k := by
      rw [e, submodule_smul_eq_map, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg (w.nonneg _) _) ((hB _).1 hb' n)
    have h2 : w ϖ.1 ^ k ≤ w ϖ.1 ^ N :=
      pow_le_pow_of_le_one (w.nonneg _) (irreducible_uniformizer_valuation_lt_one hO hϖ).le hk
    exact absurd (h1.trans h2) (not_le.2 hN)
  have P0 : P 0 := ⟨b, hb, by rw [pow_zero, one_smul]⟩
  obtain ⟨b', hb', e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) P0
  refine ⟨_, b', hb', fun h0 => ?_, e⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have valuation_subring_matrix_transfer : P (Nat.findGreatest P N + 1) := ⟨_, inverse_uniformizer_scaling_in_B hO hB hϖ hb' h0, by
    rw [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ p0, mul_one]; exact e⟩
  have := Nat.le_findGreatest (bound _ valuation_subring_matrix_transfer).le valuation_subring_matrix_transfer
  omega

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem smul_coe_eq_algebraMap_mul (r : F) (x : valuation_adjoin_subalgebra j) :
    ((r • x : valuation_adjoin_subalgebra j) : F⸨X⸩) = algebraMap F F⸨X⸩ r * x := by
  rw [Algebra.smul_def]
  rfl

omit [IsDiscreteValuationRing O] in
theorem residue_one_ne_zero : subgroup_map hO hB ⟨1, B.one_mem⟩ ≠ 0 := by
  change subgroup_map hO hB 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

def algebraic_dependence_via_eval (f : K) : Prop := ∃ (b d : valuation_adjoin_subalgebra j) (_ : b ∈ B) (hd : d ∈ B),
  subgroup_map hO hB ⟨d, hd⟩ ≠ 0 ∧ j f * d = b

def valuation_subring_instance (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤)
    (fraction_surj : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ valuation_adjoin_subalgebra j ∧ j (c * f) ∈ valuation_adjoin_subalgebra j) :
    ValuationSubring K where
  carrier := {f | algebraic_dependence_via_eval hO hB f}
  mul_mem' := by
    rintro f f' ⟨b, d, hb, hd, moller_character_formula, e⟩ ⟨b', d', hb', hd', h_one_le_d0, e'⟩
    refine ⟨b * b', d * d', B.mul_mem hb hb', B.mul_mem hd hd',
      product_nonzero_residue hO hB hd hd' moller_character_formula h_one_le_d0, ?_⟩
    simp only [map_mul, MulMemClass.coe_mul]
    rw [← e, ← e']
    ring
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, residue_one_ne_zero hO hB, by simp⟩
  add_mem' := by
    rintro f f' ⟨b, d, hb, hd, moller_character_formula, e⟩ ⟨b', d', hb', hd', h_one_le_d0, e'⟩
    refine ⟨b * d' + b' * d, d * d', B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd),
      B.mul_mem hd hd', product_nonzero_residue hO hB hd hd' moller_character_formula h_one_le_d0, ?_⟩
    simp only [map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← e, ← e']
    ring
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, residue_one_ne_zero hO hB, by simp⟩
  neg_mem' := by
    rintro f ⟨b, d, hb, hd, moller_character_formula, e⟩
    refine ⟨-b, d, B.neg_mem hb, hd, moller_character_formula, ?_⟩
    simp only [map_neg, NegMemClass.coe_neg]
    rw [← e]
    ring
  mem_or_inv_mem' := by
    intro f
    by_cases pair_zero_eq_encode_decode_state : f = 0
    · exact Or.inl ⟨0, 1, B.zero_mem, B.one_mem, residue_one_ne_zero hO hB, by simp [pair_zero_eq_encode_decode_state]⟩
    obtain ⟨c, c0, hc, hcf⟩ := fraction_surj f
    have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    have power_2 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
      rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (irreducible_uniformizer_valuation_lt_one hO hϖ).le
    have P0 : algebraMap F F⸨X⸩ ϖ.1 ≠ 0 := (map_ne_zero _).2 p0
    have weight_function_nonzero_diophantine_bounded_representation : j f ≠ 0 := (map_ne_zero _).2 pair_zero_eq_encode_decode_state
    have h_jc_ne_zero : j c ≠ 0 := (map_ne_zero _).2 c0
    obtain ⟨m₁, h₁⟩ := uniformizer_power_in_B hO hB hϖ h_deformation ⟨j c, hc⟩
    obtain ⟨m₂, h₂⟩ := uniformizer_power_in_B hO hB hϖ h_deformation ⟨j (c * f), hcf⟩
    have hd₀ : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : valuation_adjoin_subalgebra j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact scalar_closure_of_R hB _ (power_2 _) h₁
    have hb₀ : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : valuation_adjoin_subalgebra j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact scalar_closure_of_R hB _ (power_2 _) h₂
    have h_nonzero_20 : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : valuation_adjoin_subalgebra j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [smul_coe_eq_algebraMap_mul] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0)) h_jc_ne_zero this
    have h_valuation_ne_zero_2 : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : valuation_adjoin_subalgebra j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [smul_coe_eq_algebraMap_mul] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0))
        ((map_ne_zero _).2 (mul_ne_zero c0 pair_zero_eq_encode_decode_state)) this
    obtain ⟨k, d', hd', d_prime_nonneg, finset_product_norm_ratio⟩ := unit_real_strip hO hB hϖ hι hd₀ h_nonzero_20
    obtain ⟨l, b', hb', h_basis_prop, matrix_dim⟩ := unit_real_strip hO hB hϖ hι hb₀ h_valuation_ne_zero_2
    have sigma_involution := congrArg Subtype.val finset_product_norm_ratio
    have eb' := congrArg Subtype.val matrix_dim
    rw [smul_coe_eq_algebraMap_mul, smul_coe_eq_algebraMap_mul] at sigma_involution eb'
    simp only [map_pow] at sigma_involution eb'
    have E : j f * ((algebraMap F F⸨X⸩ ϖ.1) ^ k * d') = (algebraMap F F⸨X⸩ ϖ.1) ^ l * b' := by
      rw [← sigma_involution, ← eb', add_comm m₂ m₁, map_mul]
      ring
    rcases le_or_gt k l with exists_compatible_beta | exists_compatible_beta
    · obtain ⟨t, rfl⟩ : ∃ t, l = k + t := ⟨l - k, by omega⟩
      refine Or.inl ⟨ϖ.1 ^ t • b', d', scalar_closure_of_R hB _ (power_2 _) hb', hd', d_prime_nonneg, ?_⟩
      rw [smul_coe_eq_algebraMap_mul, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero k P0)
      rw [pow_add] at E
      linear_combination E
    · obtain ⟨t, rfl⟩ : ∃ t, k = l + t := ⟨k - l, by omega⟩
      refine Or.inr ⟨ϖ.1 ^ t • d', b', scalar_closure_of_R hB _ (power_2 _) hd', hb', h_basis_prop, ?_⟩
      rw [smul_coe_eq_algebraMap_mul, map_pow, map_inv₀, inv_mul_eq_iff_eq_mul₀ weight_function_nonzero_diophantine_bounded_representation]
      apply mul_left_cancel₀ (pow_ne_zero l P0)
      rw [pow_add] at E
      linear_combination -E

include hO hB in
theorem mem_valuation_ring_iff_residue (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤)
    (fraction_surj : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ valuation_adjoin_subalgebra j ∧ j (c * f) ∈ valuation_adjoin_subalgebra j)
    (f : K) (a : valuation_adjoin_subalgebra j) (e : j f = a) : a ∈ B ↔ f ∈ valuation_subring_instance hO hB hϖ hι h_deformation fraction_surj := by
  constructor
  · intro ha
    exact ⟨a, 1, ha, B.one_mem, residue_one_ne_zero hO hB, by simp [e]⟩
  · rintro ⟨b, d, hb, hd, moller_character_formula, e'⟩
    refine derivation_mod_prime_lemma hO hB hϖ h_deformation hd moller_character_formula ?_
    have : a * d = b := Subtype.ext (by rw [MulMemClass.coe_mul, ← e, e'])
    rw [this]
    exact hb

omit [IsDiscreteValuationRing O] in
include hB in
theorem algebraMap_mem_B_iff_val_le_one (c : F) : algebraMap F (valuation_adjoin_subalgebra j) c ∈ B ↔ w c ≤ 1 := by
  rw [hB, ι.commutes, height_bound_conjectures_2.integral_covering_and_lifting.hahn_algebra_map_single_zero]
  constructor
  · intro h
    simpa using h 0
  · intro h m
    by_cases hm : m = 0
    · subst hm; simpa using h
    · rw [HahnSeries.coeff_single_of_ne hm, map_zero]
      exact zero_le_one

include hO hB in
theorem algebraMap_K_mem_valuation_ring_iff_val_le_one (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤)
    (fraction_surj : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ valuation_adjoin_subalgebra j ∧ j (c * f) ∈ valuation_adjoin_subalgebra j) (c : F) :
    algebraMap F K c ∈ valuation_subring_instance hO hB hϖ hι h_deformation fraction_surj ↔ w c ≤ 1 := by
  rw [← mem_valuation_ring_iff_residue hO hB hϖ hι h_deformation fraction_surj _ (algebraMap F (valuation_adjoin_subalgebra j) c)
    (j.commutes c), algebraMap_mem_B_iff_val_le_one hB]

end

section
open IsLocalRing
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem residue_map_coe_eq_residue (c : O) (hc : algebraMap F (valuation_adjoin_subalgebra j) c.1 ∈ B) :
    subgroup_map hO hB ⟨_, hc⟩ = algebraMap (ResidueField O) (ResidueField O)⸨X⸩ (residue O c) := by
  have e : ∀ n, (ι (algebraMap F (valuation_adjoin_subalgebra j) c.1)).coeff n = (HahnSeries.single 0 c.1).coeff n :=
    fun n => by rw [ι.commutes, height_bound_conjectures_2.integral_covering_and_lifting.hahn_algebra_map_single_zero]
  rw [height_bound_conjectures_2.integral_covering_and_lifting.hahn_algebra_map_single_zero]
  ext n
  rw [residue_hahn_series_coeff]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same]
    exact congrArg (residue O) (Subtype.ext (by
      show (ι (algebraMap F _ c.1)).coeff 0 = c.1
      rw [e, HahnSeries.coeff_single_same]))
  · rw [HahnSeries.coeff_single_of_ne hn]
    refine (congrArg (residue O) (Subtype.ext ?_)).trans (map_zero _)
    show (ι (algebraMap F _ c.1)).coeff n = 0
    rw [e, HahnSeries.coeff_single_of_ne hn]

def residue_subalgebra_hahn_series_valuation_residue : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  toSubsemiring := (subgroup_map hO hB).rangeS
  algebraMap_mem' c := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨⟨_, (algebraMap_mem_B_iff_val_le_one hB c.1).2 ((hO _).1 c.2)⟩, residue_map_coe_eq_residue hO hB c _⟩

def residue_field_abbrev : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ :=
  IntermediateField.adjoin (ResidueField O) (Set.range (subgroup_map hO hB))

instance residue_intermediate_field_algebra_instance : Algebra (ResidueField O) (residue_field_abbrev hO hB) :=
  (residue_field_abbrev hO hB).algebra

open Classical in
def residue_map_on_K (f : K) : (ResidueField O)⸨X⸩ :=
  if h : algebraic_dependence_via_eval hO hB f then
    subgroup_map hO hB ⟨h.choose, h.choose_spec.choose_spec.choose⟩ /
      subgroup_map hO hB ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose⟩
  else 0

theorem residue_map_on_K_eq_fraction {f : K} {b d : valuation_adjoin_subalgebra j} (hb : b ∈ B) (hd : d ∈ B)
    (moller_character_formula : subgroup_map hO hB ⟨d, hd⟩ ≠ 0) (e : j f * d = b) :
    residue_map_on_K hO hB f = subgroup_map hO hB ⟨b, hb⟩ / subgroup_map hO hB ⟨d, hd⟩ := by
  have h : algebraic_dependence_via_eval hO hB f := ⟨b, d, hb, hd, moller_character_formula, e⟩
  rw [residue_map_on_K, dif_pos h]
  obtain ⟨hb₁, hd₁, hd_one, e₁⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff hd_one moller_character_formula, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change h.choose * d = b * h.choose_spec.choose
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
  linear_combination (-(d : F⸨X⸩)) * e₁ + ((h.choose_spec.choose : valuation_adjoin_subalgebra j) : F⸨X⸩) * e

theorem residue_map_mul_hahn_series_valuation_residue {b d : valuation_adjoin_subalgebra j} (hb : b ∈ B) (hd : d ∈ B) :
    subgroup_map hO hB ⟨b * d, B.mul_mem hb hd⟩ = subgroup_map hO hB ⟨b, hb⟩ * subgroup_map hO hB ⟨d, hd⟩ := by
  exact (subgroup_map hO hB).map_mul ⟨b, hb⟩ ⟨d, hd⟩

theorem residue_map_add_hahn_series_valuation_residue {b d : valuation_adjoin_subalgebra j} (hb : b ∈ B) (hd : d ∈ B) :
    subgroup_map hO hB ⟨b + d, B.add_mem hb hd⟩ = subgroup_map hO hB ⟨b, hb⟩ + subgroup_map hO hB ⟨d, hd⟩ := by
  exact (subgroup_map hO hB).map_add ⟨b, hb⟩ ⟨d, hd⟩

theorem residue_map_zero_hahn_series_valuation_residue : subgroup_map hO hB ⟨0, B.zero_mem⟩ = 0 := map_zero _

theorem valuation_of_one_eq_one_hahn_series_valuation_residue : subgroup_map hO hB ⟨1, B.one_mem⟩ = 1 := map_one _

variable [IsDiscreteValuationRing O] {ϖ : O}

def matrix_mod_hom (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤)
    (fraction_surj : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ valuation_adjoin_subalgebra j ∧ j (c * f) ∈ valuation_adjoin_subalgebra j) :
    valuation_subring_instance hO hB hϖ hι h_deformation fraction_surj →+* residue_field_abbrev hO hB where
  toFun f := ⟨residue_map_on_K hO hB f.1, by
    obtain ⟨b, d, hb, hd, moller_character_formula, e⟩ := f.2
    rw [residue_map_on_K_eq_fraction hO hB hb hd moller_character_formula e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change residue_map_on_K hO hB 1 = 1
    rw [residue_map_on_K_eq_fraction hO hB B.one_mem B.one_mem (residue_one_ne_zero hO hB) (by simp), valuation_of_one_eq_one_hahn_series_valuation_residue, div_one])
  map_mul' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, moller_character_formula, e⟩ := f.2
    obtain ⟨b', d', hb', hd', h_one_le_d0, e'⟩ := f'.2
    change residue_map_on_K hO hB (f.1 * f'.1) = residue_map_on_K hO hB f.1 * residue_map_on_K hO hB f'.1
    rw [residue_map_on_K_eq_fraction hO hB hb hd moller_character_formula e, residue_map_on_K_eq_fraction hO hB hb' hd' h_one_le_d0 e',
      residue_map_on_K_eq_fraction hO hB (B.mul_mem hb hb') (B.mul_mem hd hd') (product_nonzero_residue hO hB hd hd' moller_character_formula h_one_le_d0)
        (by rw [map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, ← e, ← e']; ring),
      residue_map_mul_hahn_series_valuation_residue hO hB hb hb', residue_map_mul_hahn_series_valuation_residue hO hB hd hd', div_mul_div_comm])
  map_zero' := Subtype.ext (by
    change residue_map_on_K hO hB 0 = 0
    rw [residue_map_on_K_eq_fraction hO hB B.zero_mem B.one_mem (residue_one_ne_zero hO hB) (by simp), residue_map_zero_hahn_series_valuation_residue, zero_div])
  map_add' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, moller_character_formula, e⟩ := f.2
    obtain ⟨b', d', hb', hd', h_one_le_d0, e'⟩ := f'.2
    change residue_map_on_K hO hB (f.1 + f'.1) = residue_map_on_K hO hB f.1 + residue_map_on_K hO hB f'.1
    rw [residue_map_on_K_eq_fraction hO hB hb hd moller_character_formula e, residue_map_on_K_eq_fraction hO hB hb' hd' h_one_le_d0 e',
      residue_map_on_K_eq_fraction hO hB (B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd)) (B.mul_mem hd hd')
        (product_nonzero_residue hO hB hd hd' moller_character_formula h_one_le_d0)
        (by rw [map_add, AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul,
          MulMemClass.coe_mul, ← e, ← e']; ring),
      residue_map_add_hahn_series_valuation_residue hO hB (B.mul_mem hb hd') (B.mul_mem hb' hd), residue_map_mul_hahn_series_valuation_residue hO hB hb hd',
      residue_map_mul_hahn_series_valuation_residue hO hB hb' hd, residue_map_mul_hahn_series_valuation_residue hO hB hd hd', div_add_div _ _ moller_character_formula h_one_le_d0,
      mul_comm (subgroup_map hO hB ⟨d, hd⟩) (subgroup_map hO hB ⟨b', hb'⟩)])

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem mem_residue_ring_iff_fraction (x : (ResidueField O)⸨X⸩) : x ∈ residue_field_abbrev hO hB ↔
    ∃ b d : B, subgroup_map hO hB d ≠ 0 ∧ x = subgroup_map hO hB b / subgroup_map hO hB d ∨ x = 0 := by
  constructor
  · intro hx
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have le : Algebra.adjoin (ResidueField O) (Set.range (subgroup_map hO hB)) ≤ residue_subalgebra_hahn_series_valuation_residue hO hB :=
      Algebra.adjoin_le fun _ h => h
    obtain ⟨b, rfl⟩ := le hr
    obtain ⟨d, rfl⟩ := le hs
    by_cases hd : subgroup_map hO hB d = 0
    · exact ⟨b, d, Or.inr (by rw [e, hd, div_zero])⟩
    · exact ⟨b, d, Or.inl ⟨hd, e⟩⟩
  · rintro ⟨b, d, (⟨-, rfl⟩ | rfl)⟩
    · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · exact zero_mem _

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem valuation_order_and_leading_coeff {b : B} (h1 : (ι b.1).leadingCoeff = 1) :
    (subgroup_map hO hB b).order = (ι b.1).order ∧ (subgroup_map hO hB b).coeff (ι b.1).order = 1 := by
  have c1 : (subgroup_map hO hB b).coeff (ι b.1).order = 1 := by
    rw [residue_hahn_series_coeff]
    have : (⟨(ι b.1).coeff (ι b.1).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 1 :=
      Subtype.ext (by rw [HahnSeries.leadingCoeff_eq] at h1; exact h1)
    rw [this, map_one]
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [c1]; exact one_ne_zero)) ?_, c1⟩
  have poly_f : subgroup_map hO hB b ≠ 0 := fun e => by
    rw [e, HahnSeries.coeff_zero] at c1; exact zero_ne_one c1
  apply HahnSeries.order_le_of_coeff_ne_zero
  intro e
  have := mt HahnSeries.coeff_order_eq_zero.1 poly_f
  rw [residue_hahn_series_coeff] at this
  apply this
  have : (⟨(ι b.1).coeff (subgroup_map hO hB b).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 0 :=
    Subtype.ext e
  rw [this, map_zero]

variable (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
  (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤)
  (fraction_surj : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ valuation_adjoin_subalgebra j ∧ j (c * f) ∈ valuation_adjoin_subalgebra j)

include hϖ hι h_deformation fraction_surj in
theorem residue_ring_map_coeval {f : K} {a : valuation_adjoin_subalgebra j} (ha : a ∈ B) (e : j f = a)
    (hf : f ∈ valuation_subring_instance hO hB hϖ hι h_deformation fraction_surj) :
    ((matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj ⟨f, hf⟩ : residue_field_abbrev hO hB) : (ResidueField O)⸨X⸩) =
      subgroup_map hO hB ⟨a, ha⟩ := by
  change residue_map_on_K hO hB f = _
  rw [residue_map_on_K_eq_fraction hO hB ha B.one_mem (residue_one_ne_zero hO hB) (by simp [e]), valuation_of_one_eq_one_hahn_series_valuation_residue, div_one]

include hϖ hι h_deformation fraction_surj in
theorem matrix_mod_hom_surjective (hreg : ∀ y : valuation_adjoin_subalgebra j, ∃ f : K, j f = y) :
    Function.Surjective (matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj) := by
  rintro ⟨x, hx⟩
  obtain ⟨b, d, h | rfl⟩ := (mem_residue_ring_iff_fraction hO hB x).1 hx
  · obtain ⟨moller_character_formula, rfl⟩ := h
    obtain ⟨fb, matrix_dim⟩ := hreg b.1
    obtain ⟨fd, finset_product_norm_ratio⟩ := hreg d.1
    have d0 : (d.1 : F⸨X⸩) ≠ 0 := fun e0 => moller_character_formula (by
      have : d = 0 := Subtype.ext (Subtype.ext e0)
      rw [this, map_zero])
    have e : j (fb / fd) * d.1 = b.1 := by
      rw [map_div₀, matrix_dim, finset_product_norm_ratio, div_mul_cancel₀ _ d0]
    have hf : fb / fd ∈ valuation_subring_instance hO hB hϖ hι h_deformation fraction_surj := ⟨b.1, d.1, b.2, d.2, moller_character_formula, e⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    change residue_map_on_K hO hB (fb / fd) = _
    rw [residue_map_on_K_eq_fraction hO hB b.2 d.2 moller_character_formula e]
  · exact ⟨0, Subtype.ext (by rw [map_zero]; rfl)⟩

include hϖ hι h_deformation fraction_surj in
theorem residue_ring_map_image_of_base_field :
    matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj '' {f | f.1 ∈ (algebraMap F K).range} =
      (algebraMap (ResidueField O) (residue_field_abbrev hO hB)).range := by
  ext x
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨c, rfl⟩, rfl⟩
    have hc : w c ≤ 1 := (algebraMap_K_mem_valuation_ring_iff_val_le_one hO hB hϖ hι h_deformation fraction_surj c).1 hf
    refine ⟨residue O ⟨c, (hO c).2 hc⟩, Subtype.ext ?_⟩
    rw [residue_ring_map_coeval hO hB hϖ hι h_deformation fraction_surj ((algebraMap_mem_B_iff_val_le_one hB c).2 hc) (j.commutes c) hf,
      residue_map_coe_eq_residue hO hB ⟨c, (hO c).2 hc⟩]
    rfl
  · rintro ⟨r, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective r
    have hc : w c.1 ≤ 1 := (hO _).1 c.2
    have hf := (algebraMap_K_mem_valuation_ring_iff_val_le_one hO hB hϖ hι h_deformation fraction_surj c.1).2 hc
    refine ⟨⟨_, hf⟩, ⟨c.1, rfl⟩, Subtype.ext ?_⟩
    rw [residue_ring_map_coeval hO hB hϖ hι h_deformation fraction_surj ((algebraMap_mem_B_iff_val_le_one hB c.1).2 hc) (j.commutes _) hf,
      residue_map_coe_eq_residue hO hB c]
    rfl

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem is_integral_domain_hahn_series_valuation_residue :
    Field.herbrand_dimension_formula_2.subalgebra_admissibility (residue_field_abbrev hO hB).val (residue_subalgebra_hahn_series_valuation_residue hO hB) := by
  refine ⟨fun y hy => ⟨⟨y, IntermediateField.subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
  obtain ⟨b, d, h | h⟩ := (mem_residue_ring_iff_fraction hO hB f.1).1 f.2
  · obtain ⟨moller_character_formula, e⟩ := h
    refine ⟨subgroup_map hO hB d, ⟨d, rfl⟩, moller_character_formula, ?_⟩
    change subgroup_map hO hB d * f.1 ∈ residue_subalgebra_hahn_series_valuation_residue hO hB
    rw [e, mul_div_cancel₀ _ moller_character_formula]
    exact ⟨b, rfl⟩
  · refine ⟨1, (residue_subalgebra_hahn_series_valuation_residue hO hB).one_mem, one_ne_zero, ?_⟩
    change 1 * f.1 ∈ residue_subalgebra_hahn_series_valuation_residue hO hB
    rw [h, mul_zero]
    exact (residue_subalgebra_hahn_series_valuation_residue hO hB).zero_mem

end

section
open IsLocalRing

set_option maxHeartbeats 800000 in
theorem existence_of_valuation_subring_hahn_series_valuation_residue [NumberField F] (before : extended_structure_field_extension_valuation) (single : transcendental_degree_condition)
    {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] (hg : 0 < g) (hgen : transcendental_growth_condition F K g) (ht : ∃ t, (j t).order = 1)
    (h : local_chart_compatibility g w ι μ) (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤)
    (cardinality_delta_norm_bounds : differential_operator_structure.order_gap_property g (residue_subalgebra_hahn_series_valuation_residue hO hB)) (normal : IsIntegrallyClosed (residue_subalgebra_hahn_series_valuation_residue hO hB)) :
    ∃ (V : ValuationSubring K) (φ : V), specialization_with_negative_order g w j φ ∧
      ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → (a ∈ B ↔ f ∈ V) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have pl := before.main_hypotheses_bundle F K g j hgen ht
  have gp := before.cardinality_delta_norm_bounds F K g j hgen ht
  have hreg : ∀ y : valuation_adjoin_subalgebra j, ∃ f : K, j f = y := fun y => by
    obtain ⟨f, -, e⟩ := (pl.1 y).1 y.2
    exact ⟨f, e⟩
  have fraction_surj : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ valuation_adjoin_subalgebra j ∧ j (c * f) ∈ valuation_adjoin_subalgebra j :=
    fun f => by
    obtain ⟨c, c0, hc, hcf⟩ := gp.2.2 f
    exact ⟨c, c0, (pl.1 _).2 ⟨c, hc, rfl⟩, (pl.1 _).2 ⟨_, hcf, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro x y e
    by_contra kernel_nonzero
    have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
    have lead := (h.2.1 (x - y)).2
    rw [z, HahnSeries.leadingCoeff_zero] at lead
    have hxy : (x - y).1 ≠ 0 := fun e0 => kernel_nonzero (sub_eq_zero.1 (Subtype.ext e0))
    exact mul_ne_zero (zpow_ne_zero _ h.1)
      ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm
  obtain ⟨a, ha, ord, lead⟩ := subalgebra_contains_prescribed_order_elements hg h B hB (2 * g) le_rfl
  obtain ⟨phi_is_nonzero, hoff, h_base_result⟩ := (pl.1 a.1).1 a.2
  have hφ : phi_is_nonzero ∈ valuation_subring_instance hO hB hϖ hι h_deformation fraction_surj :=
    (mem_valuation_ring_iff_residue hO hB hϖ hι h_deformation fraction_surj phi_is_nonzero a h_base_result).1 ha
  have h_order_eq_3 : (j phi_is_nonzero).order = -((2 * g : ℕ) : ℤ) := by
    rw [h_base_result, ← (h.2.1 a).1, ord]
  refine ⟨valuation_subring_instance hO hB hϖ hι h_deformation fraction_surj, ⟨phi_is_nonzero, hφ⟩, ⟨?_, hoff, by rw [h_order_eq_3]; omega⟩,
    fun f a' e => mem_valuation_ring_iff_residue hO hB hϖ hι h_deformation fraction_surj f a' e⟩
  have R := before.herbrand_dim_formula (ResidueField O) (residue_field_abbrev hO hB) g (residue_field_abbrev hO hB).val
    (residue_subalgebra_hahn_series_valuation_residue hO hB) cardinality_delta_norm_bounds normal (is_integral_domain_hahn_series_valuation_residue hO hB)
  have h_rho_4 := residue_ring_map_coeval hO hB hϖ hι h_deformation fraction_surj ha h_base_result hφ
  have residue_order_eq : ((residue_field_abbrev hO hB).val (matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj ⟨phi_is_nonzero, hφ⟩)).order =
      -((2 * g : ℕ) : ℤ) := by
    change ((matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj ⟨phi_is_nonzero, hφ⟩ : residue_field_abbrev hO hB) :
      (ResidueField O)⸨X⸩).order = _
    rw [h_rho_4, (valuation_order_and_leading_coeff hO hB (b := ⟨a, ha⟩) lead).1, ord]
  have conditional_index := before.main_hypotheses_bundle (ResidueField O) (residue_field_abbrev hO hB) g (residue_field_abbrev hO hB).val R.1 R.2.1
  have character_orthogonality_2 : Field.field_membership_via_valuation_subring (residue_field_abbrev hO hB).val (matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj ⟨phi_is_nonzero, hφ⟩) := by
    have mem : (residue_field_abbrev hO hB).val (matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj ⟨phi_is_nonzero, hφ⟩) ∈
        valuation_adjoin_subalgebra (residue_field_abbrev hO hB).val := by
      rw [R.2.2]
      change ((matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj ⟨phi_is_nonzero, hφ⟩ : residue_field_abbrev hO hB) :
        (ResidueField O)⸨X⸩) ∈ residue_subalgebra_hahn_series_valuation_residue hO hB
      rw [h_rho_4]
      exact ⟨_, rfl⟩
    obtain ⟨f', hf', e'⟩ := (conditional_index.1 _).1 mem
    rwa [show f' = matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj ⟨phi_is_nonzero, hφ⟩ from Subtype.ext e'] at hf'
  have s1 := single F K g j hgen ht phi_is_nonzero (2 * g) hoff h_order_eq_3 (by omega)
  have s2 := single (ResidueField O) (residue_field_abbrev hO hB) g (residue_field_abbrev hO hB).val R.1 R.2.1 _ (2 * g)
    character_orthogonality_2 residue_order_eq (by omega)
  refine ⟨ResidueField O, residue_field_abbrev hO hB, inferInstance, inferInstance, inferInstance,
    matrix_mod_hom hO hB hϖ hι h_deformation fraction_surj, fun c => algebraMap_K_mem_valuation_ring_iff_val_le_one hO hB hϖ hι h_deformation fraction_surj c,
    matrix_mod_hom_surjective hO hB hϖ hι h_deformation fraction_surj hreg, residue_ring_map_image_of_base_field hO hB hϖ hι h_deformation fraction_surj, R.1,
    ?_, s2.2.1.trans s1.2.1.symm⟩
  rintro ⟨c, hc⟩
  have e1 := congrArg (fun x : residue_field_abbrev hO hB => (x : (ResidueField O)⸨X⸩).order) hc
  rw [h_rho_4, (valuation_order_and_leading_coeff hO hB (b := ⟨a, ha⟩) lead).1, ord] at e1
  change (algebraMap (ResidueField O) (ResidueField O)⸨X⸩ c).order = _ at e1
  rw [height_bound_conjectures_2.integral_covering_and_lifting.hahn_algebra_map_single_zero] at e1
  by_cases c0 : c = 0
  · rw [c0, HahnSeries.single_eq_zero, HahnSeries.order_zero] at e1
    omega
  · rw [HahnSeries.order_single c0] at e1
    omega

end

section
open IsLocalRing integral_covering_and_lifting

set_option maxHeartbeats 800000 in
theorem exists_containment_element [NumberField F] (before : extended_structure_field_extension_valuation) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : transcendental_growth_condition F K g) (ht : ∃ t, (j t).order = 1) (h : local_chart_compatibility g w ι μ)
    (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤) :
    ∃ D : step_function_structure_matrix_step_filtration_foundations O.toSubring g, D.good_hypotheses ∧ (D.map (algebraMap O.toSubring F)).ring = ι.range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have gp := before.cardinality_delta_norm_bounds F K g j hgen ht
  have hA : differential_operator_structure.order_gap_property g ι.range := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change (ι x).order ≤ 0
      rw [(h.2.1 x).1]
      exact gp.1.1 x.1 x.2
    · have : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -(k : ℤ)} =
          {k : ℕ | ∀ f ∈ valuation_adjoin_subalgebra j, f.order ≠ -(k : ℤ)} := by
        ext k
        constructor
        · intro H f hf
          have := H (ι ⟨f, hf⟩) ⟨_, rfl⟩
          rwa [(h.2.1 _).1] at this
        · rintro H _ ⟨x, rfl⟩
          change (ι x).order ≠ _
          rw [(h.2.1 x).1]
          exact H x.1 x.2
      rw [this]
      exact gp.1.2
  obtain ⟨C, hC, -, cramer_rule_det⟩ := (before.cells.height_with_iff.h_order_valuation F g ι.range).1 hA.1 hA.2
  have : IsFractionRing O.toSubring F := (inferInstance : IsFractionRing O F)
  have : IsDiscreteValuationRing O.toSubring := (inferInstance : IsDiscreteValuationRing O)
  obtain ⟨D, hD, norm_quotient_ge_one, -⟩ := before.cells.model O.toSubring F g C hg hC (fun k hk => by
      obtain ⟨a, ord, lead, int⟩ := pad_with_N h hk
      refine ⟨ι a, cramer_rule_det ▸ ⟨a, rfl⟩, ⟨?_, fun n hn => ?_⟩, fun n => ⟨⟨_, (hO _).2 (int n)⟩, rfl⟩⟩
      · rw [← ord, ← HahnSeries.leadingCoeff_eq, lead]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ord]; exact hn))
    (fun k _ => by
      obtain ⟨x, hx⟩ : C.f k ∈ ι.range := cramer_rule_det ▸ Algebra.subset_adjoin ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := uniformizer_power_in_B hO hB hϖ h_deformation x
      refine ⟨ϖ.1 ^ m, pow_ne_zero _ fun e => hϖ.ne_zero (Subtype.ext e), fun n => ?_⟩
      have := (hB _).1 hm n
      rw [submodule_smul_eq_map] at this
      refine ⟨⟨_, (hO _).2 ?_⟩, rfl⟩
      rw [← hx]
      exact this)
  exact ⟨D, hD, norm_quotient_ge_one.trans cramer_rule_det⟩

end

section
open IsLocalRing integral_covering_and_lifting
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

omit [Algebra F K] in
theorem map_poly_coeff_hahn_series_valuation_residue {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) (n : ℤ) :
    (pair_data_map ρ y).coeff n = ρ (y.coeff n) := rfl

omit [Algebra F K] in
theorem map_poly_smul {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) (y : R⸨X⸩) :
    pair_data_map ρ (c • y) = ρ c • pair_data_map ρ y := by
  ext n
  rw [map_poly_coeff_hahn_series_valuation_residue, HahnSeries.coeff_smul, HahnSeries.coeff_smul, map_poly_coeff_hahn_series_valuation_residue, smul_eq_mul,
    smul_eq_mul, map_mul]

omit [Algebra F K] in
theorem neg_coeff_finite_support {R : Type} [CommRing R] (y : R⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have := HahnSeries.order_le_of_coeff_ne_zero hl
  simp only [Set.mem_Iic]
  omega

set_option maxHeartbeats 800000 in
include hO hB in
theorem mem_divisor_ring_iff_lift (before : extended_structure_field_extension_valuation) {D : step_function_structure_matrix_step_filtration_foundations O.toSubring g}
    (hD : D.good_hypotheses) (norm_quotient_ge_one : (D.map (algebraMap O.toSubring F)).ring = ι.range) (y : O⸨X⸩) :
    y ∈ D.ring ↔ ∃ b : B, lift hO hB b = y := by
  have interleaved_element_construction := before.cells.height_with_iff.ring_span_char O.toSubring g D hD
  have measurable_bounded_implies_integrable_measurable_bounded_integra := interleaved_element_construction.2.2.2.2.2.1 F (algebraMap O.toSubring F)
  have bl' := before.cells.height_with_iff.ring_span_char F g _ measurable_bounded_implies_integrable_measurable_bounded_integra.1
  constructor
  · intro hy
    have hm : pair_data_map (algebraMap O.toSubring F) y ∈ ι.range := norm_quotient_ge_one ▸ measurable_bounded_implies_integrable_measurable_bounded_integra.2.2.2.1 y hy
    obtain ⟨x, hx⟩ := hm
    have hxB : x ∈ B := (hB x).2 fun n => by
      have e : (ι x).coeff n = (y.coeff n).1 := congrArg (fun z => HahnSeries.coeff z n) hx
      rw [e]
      exact (hO _).1 (y.coeff n).2
    refine ⟨⟨x, hxB⟩, ?_⟩
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) hx
  · rintro ⟨b, rfl⟩
    rw [interleaved_element_construction.1]
    apply hahn_series_map_injective_hahn_series_valuation_residue (algebraMap O.toSubring F) (fun x y e => Subtype.ext e)
    have hfin : (Function.support fun l : ℕ => (lift hO hB b).coeff (-(l : ℤ)) • D.f l).Finite :=
      (neg_coeff_finite_support (lift hO hB b)).subset fun l hl h0 => hl (by
        show (lift hO hB b).coeff (-(l : ℤ)) • D.f l = 0
        rw [h0, zero_smul])
    rw [map_finsum _ hfin]
    have hι' : ι b.1 ∈ (D.map (algebraMap O.toSubring F)).ring := norm_quotient_ge_one ▸ ⟨b.1, rfl⟩
    change pair_data_map O.subtype (lift hO hB b) = _
    rw [lift_map_subtype_eq_id, (bl'.1 _).1 hι']
    refine finsum_congr fun l => ?_
    rw [map_poly_smul]
    rfl

end

section
open IsLocalRing integral_covering_and_lifting

omit [Algebra F K] in
theorem integrally_closed_iff_denominator_cleared {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {S : Subalgebra R L} : IsIntegrallyClosed S ↔
      ∀ y : L, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let i : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (g := Algebra.ofId S L)
    Subtype.val_injective
  have hi : Function.Injective i := i.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : i (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, i.commutes, i.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff i hi).1 (e ▸ hy))
    rw [← e, ← hc, i.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map i) ⟨a, a.2, ha0, ?_⟩⟩, hi (i.commutes _)⟩
    rw [map_div₀, i.commutes, i.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

omit [Algebra F K] in
theorem integrally_closed_preserved_under_map {k L : Type} [Field k] [Field L] (basis : height_bound_conjectures_2.integral_covering_and_lifting.ring_span_characterization)
    (ρ : k →+* L)
    {C : step_function_structure_matrix_step_filtration_foundations k g} (hC : C.good_hypotheses) (h : IsIntegrallyClosed (C.map ρ).ring) :
    IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 L ρ
  refine integrally_closed_iff_denominator_cleared.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring :=
    ((pair_data_map ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : pair_data_map ρ y ∈ (C.map ρ).ring := integrally_closed_iff_denominator_cleared.1 h _
    (hy.map_of_comp_eq φ (pair_data_map ρ) (RingHom.ext fun _ => rfl))
    ⟨pair_data_map ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (pair_data_map ρ).injective ((((basis L g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((pair_data_map ρ).toAddMonoidHom.map_finsum_of_preimage_zero
    (fun x hx => (map_eq_zero (pair_data_map ρ)).1 hx) _).trans (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

end

section
open IsLocalRing integral_covering_and_lifting
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

theorem injective_embedding_from_condition (h : local_chart_compatibility g w ι μ) : Function.Injective ι := by
  intro x y e
  by_contra kernel_nonzero
  have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
  have lead := (h.2.1 (x - y)).2
  rw [z, HahnSeries.leadingCoeff_zero] at lead
  have hxy : (x - y).1 ≠ 0 := fun e0 => kernel_nonzero (sub_eq_zero.1 (Subtype.ext e0))
  exact mul_ne_zero (zpow_ne_zero _ h.1)
    ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm

include hO hB in
theorem lift_commutes_with_algebra_map_hahn_series_order_and_maps (r : O.toSubring) :
    lift hO hB (algebraMap O.toSubring B r) = algebraMap O.toSubring (O.toSubring)⸨X⸩ r := by
  apply hahn_series_map_injective_hahn_series_valuation_residue O.subtype Subtype.val_injective
  rw [lift_map_subtype_eq_id]
  change ι (algebraMap F (valuation_adjoin_subalgebra j) r.1) = _
  rw [ι.commutes, height_bound_conjectures_2.integral_covering_and_lifting.hahn_algebra_map_single_zero, height_bound_conjectures_2.integral_covering_and_lifting.hahn_algebra_map_single_zero]
  ext n
  rw [map_poly_coeff_hahn_series_valuation_residue]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    rfl
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]

set_option maxHeartbeats 800000 in
include hO hB in
theorem subring_eq_implies_iso (before : extended_structure_field_extension_valuation) (hι : Function.Injective ι) {D : step_function_structure_matrix_step_filtration_foundations O.toSubring g}
    (hD : D.good_hypotheses) (norm_quotient_ge_one : (D.map (algebraMap O.toSubring F)).ring = ι.range) :
    Nonempty (B ≃ₐ[O.toSubring] D.ring) := by
  have mem : ∀ b : B, lift hO hB b ∈ D.ring := fun b =>
    (mem_divisor_ring_iff_lift hO hB before hD norm_quotient_ge_one _).2 ⟨b, rfl⟩
  let f : B →ₐ[O.toSubring] D.ring :=
    { toFun := fun b => ⟨lift hO hB b, mem b⟩
      map_one' := Subtype.ext ((lift_ring_hom_hahn_series_valuation_residue hO hB).map_one)
      map_mul' := fun a b => Subtype.ext ((lift_ring_hom_hahn_series_valuation_residue hO hB).map_mul a b)
      map_zero' := Subtype.ext ((lift_ring_hom_hahn_series_valuation_residue hO hB).map_zero)
      map_add' := fun a b => Subtype.ext ((lift_ring_hom_hahn_series_valuation_residue hO hB).map_add a b)
      commutes' := fun r => Subtype.ext (lift_commutes_with_algebra_map_hahn_series_order_and_maps hO hB r) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b e => ?_, fun y => ?_⟩⟩
  · have e' : lift hO hB a = lift hO hB b := congrArg Subtype.val e
    have e'' := congrArg (pair_data_map O.subtype) e'
    rw [lift_map_subtype_eq_id, lift_map_subtype_eq_id] at e''
    exact Subtype.ext (hι e'')
  · obtain ⟨b, hb⟩ := (mem_divisor_ring_iff_lift hO hB before hD norm_quotient_ge_one y.1).1 y.2
    exact ⟨b, Subtype.ext hb⟩

end

section
open IsLocalRing integral_covering_and_lifting

set_option maxHeartbeats 800000 in
theorem integral_closure_and_integrally_closed [NumberField F] (before : extended_structure_field_extension_valuation) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : transcendental_growth_condition F K g) (ht : ∃ t, (j t).order = 1) (h : local_chart_compatibility g w ι μ)
    (h_deformation : Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤) [Algebra.Smooth O.toSubring B] :
    differential_operator_structure.order_gap_property g (residue_subalgebra_hahn_series_valuation_residue hO hB) ∧ IsIntegrallyClosed (residue_subalgebra_hahn_series_valuation_residue hO hB) := by
  obtain ⟨D, hD, norm_quotient_ge_one⟩ := exists_containment_element before hO hB hg hgen ht h h_deformation
  have hι := injective_embedding_from_condition h
  have : IsLocalRing O.toSubring := (inferInstance : IsLocalRing O)
  obtain ⟨e⟩ := subring_eq_implies_iso hO hB before hι hD norm_quotient_ge_one
  have smul_2 : Algebra.Smooth O.toSubring D.ring := Algebra.Smooth.of_equiv e
  have cot := (before.cells.ideal_integral_closure_2 g).2 O.toSubring D hD smul_2
    (AlgebraicClosure (ResidueField O.toSubring))
    ((algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))).comp (residue O.toSubring))
  have interleaved_element_construction := before.cells.height_with_iff.ring_span_char O.toSubring g D hD
  have single_element := interleaved_element_construction.2.2.2.2.2.1 (ResidueField O.toSubring) (residue O.toSubring)
  have h_sub_equiv_mapped : IsIntegrallyClosed (D.map (residue O.toSubring)).ring :=
    integrally_closed_preserved_under_map before.cells.height_with_iff.ring_span_char
      (algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))) single_element.1 cot
  have c_prime_witness := (before.cells.height_with_iff.h_order_valuation (ResidueField O.toSubring) g
    (D.map (residue O.toSubring)).ring).2 _ single_element.1 rfl
  have eq : ((residue_subalgebra_hahn_series_valuation_residue hO hB : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩) :
      Set (ResidueField O)⸨X⸩) = ((D.map (residue O.toSubring)).ring : Set _) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact single_element.2.2.2.1 (lift hO hB b) ((mem_divisor_ring_iff_lift hO hB before hD norm_quotient_ge_one _).2 ⟨b, rfl⟩)
    · intro hx
      change x ∈ Algebra.adjoin _ _ at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        obtain ⟨b, hb⟩ := (mem_divisor_ring_iff_lift hO hB before hD norm_quotient_ge_one (D.f l)).1
          (Algebra.subset_adjoin ⟨l, rfl⟩)
        refine ⟨b, ?_⟩
        change pair_data_map (residue O) (lift hO hB b) = _
        rw [hb]
        rfl
      | algebraMap r => exact (residue_subalgebra_hahn_series_valuation_residue hO hB).algebraMap_mem r
      | add x y _ _ hx hy => exact (residue_subalgebra_hahn_series_valuation_residue hO hB).add_mem hx hy
      | mul x y _ _ hx hy => exact (residue_subalgebra_hahn_series_valuation_residue hO hB).mul_mem hx hy
  have curve_equation_from_unit_condition : residue_subalgebra_hahn_series_valuation_residue hO hB = (D.map (residue O.toSubring)).ring := SetLike.coe_injective eq
  rw [curve_equation_from_unit_condition]
  exact ⟨⟨c_prime_witness.1, c_prime_witness.2.1⟩, h_sub_equiv_mapped⟩

end

end main_implication_h_result

theorem main_implication_h_result : prop_implication_h_field_extension_valuation := by
  intro before single F K _ _ _ _ g w O j hO hgen ht hg ι μ B h hB h_deformation aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨⟨localization_is_dvr_localization_dvr, fin⟩, -⟩ := before.reduction_bounds F K w O ∅ g hO
  obtain ⟨cardinality_delta_norm_bounds, normal⟩ :=
    main_implication_h_result.integral_closure_and_integrally_closed (w := w.1) before hO hB hg hgen ht h h_deformation
  exact main_implication_h_result.existence_of_valuation_subring_hahn_series_valuation_residue (w := w.1) before single hO hB hg hgen ht h h_deformation cardinality_delta_norm_bounds normal

end bounded_height_framework.smooth_proper_integral_curve
