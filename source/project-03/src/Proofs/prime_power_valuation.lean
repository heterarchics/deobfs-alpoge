module
public import Proofs.valuation_residue_subring
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.GroupTheory.Archimedean

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.dual_valuation_prime_power_structure
open Polynomial IsLocalRing
open scoped NNReal

variable (s : ultrametric_data)

theorem valuation_of_nat_le_one_dual_lift_valuations (n : ℕ) : s.v (n : dual_algebraic_closure_Q) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact Valuation.map_add_le _ ih (by simp)

theorem valuation_of_coprime_eq_one {m : ℕ} (h : Nat.Coprime m s.p) : s.v (m : dual_algebraic_closure_Q) = 1 := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  refine le_antisymm (valuation_of_nat_le_one_dual_lift_valuations s m) (not_lt.1 fun hlt => ?_)
  have h1 : (a : dual_algebraic_closure_Q) * m + (b : dual_algebraic_closure_Q) * s.p = 1 := by exact_mod_cast hab
  have hint : ∀ z : ℤ, s.v (z : dual_algebraic_closure_Q) ≤ 1 := fun z => by
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩ <;> simp [valuation_of_nat_le_one_dual_lift_valuations]
  have h2 : s.v ((a : dual_algebraic_closure_Q) * m + (b : dual_algebraic_closure_Q) * s.p) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hint a) (by simp) hlt
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hint b) (by simp) s.lt
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem valuation_of_prime_nonzero : s.v (s.p : dual_algebraic_closure_Q) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (by exact_mod_cast s.prime.ne_zero)

theorem valuation_of_nat_is_prime_power {n : ℕ} (hn : n ≠ 0) : ∃ e : ℕ, s.v (n : dual_algebraic_closure_Q) = s.v s.p ^ e := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn s.p s.prime.one_lt.ne'
  refine ⟨e, ?_⟩
  rw [Nat.cast_mul, map_mul, Nat.cast_pow, map_pow,
    valuation_of_coprime_eq_one s ((s.prime.coprime_iff_not_dvd).2 hm).symm, mul_one]

theorem valuation_of_rat_is_prime_power {q : ℚ} (hq : q ≠ 0) : ∃ e : ℤ, s.v (q : dual_algebraic_closure_Q) = s.v s.p ^ e := by
  have boolean_component_weight : ∀ n : ℤ, s.v (n : dual_algebraic_closure_Q) = s.v (n.natAbs : dual_algebraic_closure_Q) := fun n => by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  obtain ⟨e₁, h₁⟩ := valuation_of_nat_is_prime_power s (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq))
  obtain ⟨e₂, h₂⟩ := valuation_of_nat_is_prime_power s q.den_nz
  refine ⟨e₁ - e₂, ?_⟩
  rw [Rat.cast_def, map_div₀, boolean_component_weight, h₁, h₂, zpow_sub₀ (valuation_of_prime_nonzero s), zpow_natCast, zpow_natCast]

theorem geodesic_point_bound {n : ℕ} (a : ℕ → dual_algebraic_closure_Q) (hsum : ∑ i ∈ Finset.range n, a i = 0) (i₀ : ℕ)
    (hi₀ : i₀ ∈ Finset.range n) (hmax : ∀ i ∈ Finset.range n, s.v (a i) ≤ s.v (a i₀)) (h0 : a i₀ ≠ 0) :
    ∃ j ∈ Finset.range n, j ≠ i₀ ∧ s.v (a j) = s.v (a i₀) := by
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  have hlt : s.v (∑ i ∈ (Finset.range n).erase i₀, a i) < s.v (a i₀) :=
    Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h0) fun i hi =>
      lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) (kernel_nonzero i (Finset.mem_of_mem_erase hi)
        (Finset.ne_of_mem_erase hi))
  rw [← Finset.add_sum_erase _ _ hi₀] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem valuation_power_ratio_is_prime_power {x : dual_algebraic_closure_Q} (hx : x ≠ 0) {i j : ℕ} (hij : i < j) {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0)
    (h : s.v (q : dual_algebraic_closure_Q) * s.v x ^ i = s.v (r : dual_algebraic_closure_Q) * s.v x ^ j) :
    ∃ m : ℤ, s.v x ^ (j - i) = s.v s.p ^ m := by
  obtain ⟨eq, hq'⟩ := valuation_of_rat_is_prime_power s hq
  obtain ⟨scaled_lambda, hr'⟩ := valuation_of_rat_is_prime_power s hr
  have hxv : s.v x ^ i ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx)
  have hrv : s.v (r : dual_algebraic_closure_Q) ≠ 0 := (Valuation.ne_zero_iff _).2 (by exact_mod_cast hr)
  have h2 : s.v (q : dual_algebraic_closure_Q) * s.v x ^ i = (s.v (r : dual_algebraic_closure_Q) * s.v x ^ (j - i)) * s.v x ^ i := by
    rw [h, mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
  have h3 := mul_right_cancel₀ hxv h2
  refine ⟨eq - scaled_lambda, ?_⟩
  rw [zpow_sub₀ (valuation_of_prime_nonzero s), ← hq', ← hr', eq_div_iff hrv, h3, mul_comm]

theorem bounded_exponent_for_minimal_polynomial (x : dual_algebraic_closure_Q) (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (minpoly ℚ x).natDegree ∧ ∃ m : ℤ, s.v x ^ k = s.v s.p ^ m := by
  classical
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let d := (minpoly ℚ x).natDegree
  let a : ℕ → dual_algebraic_closure_Q := fun i => algebraMap ℚ dual_algebraic_closure_Q ((minpoly ℚ x).coeff i) * x ^ i
  have hsum : ∑ i ∈ Finset.range (d + 1), a i = 0 := by
    rw [← minpoly.aeval ℚ x, aeval_eq_sum_range]
    simp [a, d, Algebra.smul_def]
  obtain ⟨i₀, hi₀, hmax⟩ :=
    (Finset.range (d + 1)).exists_max_image (fun i => s.v (a i)) ⟨d, Finset.self_mem_range_succ d⟩
  have hd : a d ≠ 0 := by
    simp only [a, d, (minpoly.monic hint).coeff_natDegree, map_one, one_mul]
    exact pow_ne_zero _ hx
  have h0 : a i₀ ≠ 0 := fun h => by
    have := hmax d (Finset.self_mem_range_succ d)
    rw [h, map_zero] at this
    exact hd ((Valuation.zero_iff s.v).1 (nonpos_iff_eq_zero.1 this))
  obtain ⟨j, hj, hji, boolean_component_weight⟩ := geodesic_point_bound s a hsum i₀ hi₀ hmax h0
  have hcoeff : ∀ i, a i ≠ 0 → (minpoly ℚ x).coeff i ≠ 0 := fun i hi h => hi (by simp [a, h])
  have hj0 : a j ≠ 0 := fun h => h0 ((Valuation.zero_iff s.v).1 (by rw [← boolean_component_weight, h, map_zero]))
  have complex_sign_to_zmod2 : ∀ i, s.v (a i) = s.v (((minpoly ℚ x).coeff i : ℚ) : dual_algebraic_closure_Q) * s.v x ^ i := fun i => by
    simp [a, map_mul, map_pow]
  have i0_le_d : i₀ ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀)
  have h_j_def : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hji with h | h
  · obtain ⟨m, hm⟩ := valuation_power_ratio_is_prime_power s hx h (hcoeff j hj0) (hcoeff i₀ h0) (by rw [← complex_sign_to_zmod2, ← complex_sign_to_zmod2, boolean_component_weight])
    exact ⟨i₀ - j, by omega, by omega, m, hm⟩
  · obtain ⟨m, hm⟩ := valuation_power_ratio_is_prime_power s hx h (hcoeff i₀ h0) (hcoeff j hj0) (by rw [← complex_sign_to_zmod2, ← complex_sign_to_zmod2, boolean_component_weight])
    exact ⟨j - i₀, by omega, by omega, m, hm⟩

theorem lattice_discrete_topology (S : Finset dual_algebraic_closure_Q) : ∃ (K : Subfield dual_algebraic_closure_Q) (π : dual_algebraic_closure_Q), (S : Set dual_algebraic_closure_Q) ⊆ K ∧ π ∈ K ∧
    π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, s.v x = s.v π ^ n := by
  classical
  let L := IntermediateField.adjoin ℚ (S : Set dual_algebraic_closure_Q)
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let N := (Module.finrank ℚ L).factorial
  have hN : 0 < N := Nat.factorial_pos _
  have house_pow_le_pow_house : ∀ x ∈ L, x ≠ 0 → ∃ m : ℤ, s.v x ^ N = s.v s.p ^ m := by
    intro x hxL hx
    obtain ⟨k, hk, factorial_divisibility_preservation, m, hm⟩ := bounded_exponent_for_minimal_polynomial s x hx
    have algebra_map_mem : k ≤ Module.finrank ℚ L := by
      refine factorial_divisibility_preservation.trans ?_
      rw [← IntermediateField.minpoly_eq (⟨x, hxL⟩ : L)]
      exact minpoly.natDegree_le _
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hk algebra_map_mem
    refine ⟨m * t, ?_⟩
    rw [show N = k * t from ht, pow_mul, hm, ← zpow_natCast, ← zpow_mul]
  let Λ : AddSubgroup ℤ :=
    { carrier := {m | ∃ x ∈ L, x ≠ 0 ∧ s.v x ^ N = s.v s.p ^ m}
      add_mem' := by
        rintro a b ⟨x, hxL, hx, hxa⟩ ⟨y, hyL, hy, hyb⟩
        exact ⟨x * y, mul_mem hxL hyL, mul_ne_zero hx hy,
          by rw [map_mul, mul_pow, hxa, hyb, zpow_add₀ (valuation_of_prime_nonzero s)]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro a ⟨x, hxL, hx, hxa⟩
        exact ⟨x⁻¹, inv_mem hxL, inv_ne_zero hx, by rw [map_inv₀, inv_pow, hxa, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic Λ
  have nat_in_lambda : (N : ℤ) ∈ Λ := ⟨s.p, natCast_mem L s.p, by exact_mod_cast s.prime.ne_zero, by simp⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [ha, AddSubgroup.mem_closure_singleton] at nat_in_lambda
    obtain ⟨n, hn⟩ := nat_in_lambda
    simp at hn
    omega
  have hm₀ : (a.natAbs : ℤ) ∈ Λ := by
    rw [ha]
    rcases Int.natAbs_eq a with h | h
    · rw [← h]
      exact AddSubgroup.subset_closure rfl
    · rw [show (a.natAbs : ℤ) = -a by omega]
      exact neg_mem (AddSubgroup.subset_closure rfl)
  obtain ⟨π, proj_complement_in_span, pi_ne_zero_2, hπ⟩ := hm₀
  have key : ∀ (x : dual_algebraic_closure_Q) (n : ℤ), s.v x ^ N = s.v s.p ^ (n * a.natAbs) → s.v x = s.v π ^ n :=
    fun x n h => by
      have e : (s.v π ^ n) ^ N = s.v s.p ^ (n * a.natAbs) := by
        rw [← zpow_natCast (s.v π ^ n), ← zpow_mul, mul_comm n (N : ℤ), zpow_mul (s.v π) (N : ℤ) n,
          zpow_natCast (s.v π) N, hπ, ← zpow_mul (s.v s.p) (a.natAbs : ℤ) n]
        congr 1
        ring
      exact (pow_left_inj₀ (by simp) (by simp) hN.ne').1 (h.trans e.symm)
  refine ⟨L.toSubfield, π, fun x hx => IntermediateField.subset_adjoin ℚ _ hx, proj_complement_in_span, pi_ne_zero_2, ?_, ?_⟩
  · have h1 : s.v s.p ^ a.natAbs < 1 := pow_lt_one₀ (by simp) s.lt (Int.natAbs_ne_zero.2 ha0)
    refine lt_of_not_ge fun independent_on_Z => ?_
    have := one_le_pow₀ (n := N) independent_on_Z
    rw [hπ, zpow_natCast] at this
    exact absurd h1 (not_lt.2 this)
  · intro x hxL hx
    obtain ⟨m, hm⟩ := house_pow_le_pow_house x hxL hx
    have h_comp_decomp : m ∈ Λ := ⟨x, hxL, hx, hm⟩
    rw [ha, AddSubgroup.mem_closure_singleton] at h_comp_decomp
    obtain ⟨n, rfl⟩ := h_comp_decomp
    rcases Int.natAbs_eq a with h | h
    · exact ⟨n, key x n (by rw [hm, smul_eq_mul, ← h])⟩
    · exact ⟨-n, key x (-n) (by rw [hm, smul_eq_mul, neg_mul, ← mul_neg, ← h])⟩

theorem valuation_satisfies_axiom : dual_place_compatibility s s.v := ⟨fun c => by simp, fun S => by
  obtain ⟨K, π, hS, hπ, h0, h1, h⟩ := lattice_discrete_topology s S
  exact ⟨K, π, hS, by simpa using hπ, h0, h1, h⟩⟩

theorem frobenius_approximation_dual_valuation_prime_power_structure (c : dual_algebraic_closure_Q) (hc : s.v c ≤ 1) : ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1 := by
  classical
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (ResidueField s.v.valuationSubring) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    rw [← map_natCast (residue s.v.valuationSubring), valuation_residue_field.coeff_eq_zero_iff_val_lt_one]
    have : ((s.p : s.v.valuationSubring) : dual_algebraic_closure_Q) = s.p := by simp
    rw [this]
    exact s.lt
  letI : Algebra (ZMod s.p) (ResidueField s.v.valuationSubring) := ZMod.algebra _ _
  obtain ⟨P, hP0, hPc⟩ : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff (A := ℤ) (K := ℚ) (C := dual_algebraic_closure_Q)).2 (Algebra.IsAlgebraic.isAlgebraic c)
  have hprim : P.primPart.IsPrimitive := P.isPrimitive_primPart
  have h_coeff_inv : aeval c P.primPart = 0 := by
    have hcont : (P.content : dual_algebraic_closure_Q) ≠ 0 := by exact_mod_cast (Polynomial.content_eq_zero_iff.not.2 hP0)
    have := hPc
    rw [P.eq_C_content_mul_primPart, map_mul, aeval_C] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using hcont)
  let prim_part_mod : (ZMod s.p)[X] := P.primPart.map (Int.castRingHom (ZMod s.p))
  have denominator_ne_zero_x : prim_part_mod ≠ 0 := by
    intro h0
    have hdvd : ∀ i, (s.p : ℤ) ∣ P.primPart.coeff i := fun i => by
      have := congrArg (fun q : (ZMod s.p)[X] => q.coeff i) h0
      simp only [prim_part_mod, coeff_map, coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have := hprim (s.p : ℤ) ((C_dvd_iff_dvd_coeff _ _).2 hdvd)
    rw [Int.isUnit_iff] at this
    have := s.prime.two_le
    omega
  have h1 : s.v.valuationSubring.subtype
      (P.primPart.eval₂ (Int.castRingHom s.v.valuationSubring) ⟨c, hc⟩) = aeval c P.primPart := by
    rw [hom_eval₂, aeval_def]
    exact congrArg₂ (fun f x => eval₂ f x P.primPart) (RingHom.ext_int _ _) rfl
  have h2 : P.primPart.eval₂ (Int.castRingHom s.v.valuationSubring) ⟨c, hc⟩ = 0 :=
    Subtype.ext (h1.trans h_coeff_inv)
  have hy : aeval (residue s.v.valuationSubring ⟨c, hc⟩) prim_part_mod = 0 := by
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap (ZMod s.p) (ResidueField s.v.valuationSubring)).comp
      (Int.castRingHom (ZMod s.p))) ((residue s.v.valuationSubring).comp (Int.castRingHom _)), ← hom_eval₂, h2,
      map_zero]
  have hint : IsIntegral (ZMod s.p) (residue s.v.valuationSubring ⟨c, hc⟩) :=
    IsAlgebraic.isIntegral (show IsAlgebraic (ZMod s.p) (residue s.v.valuationSubring ⟨c, hc⟩) from
      ⟨prim_part_mod, denominator_ne_zero_x, hy⟩)
  haveI : FiniteDimensional (ZMod s.p)
      (IntermediateField.adjoin (ZMod s.p) {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) := Module.finite_of_finite (ZMod s.p)
  letI := Fintype.ofFinite (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)})
  haveI : CharP (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) s.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod s.p) _).injective s.p
  obtain ⟨n, -, hcard⟩ := FiniteField.card (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) s.p
  refine ⟨n, n.pos, ?_⟩
  have hfix := FiniteField.pow_card (IntermediateField.AdjoinSimple.gen (ZMod s.p)
    (residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)))
  rw [hcard] at hfix
  have numerator_block_neg : residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring) ^ s.p ^ (n : ℕ) =
      residue s.v.valuationSubring ⟨c, hc⟩ := by
    simpa using congrArg Subtype.val hfix
  have h3 : residue s.v.valuationSubring ((⟨c, hc⟩ : s.v.valuationSubring) ^ s.p ^ (n : ℕ) - ⟨c, hc⟩) = 0 := by
    rw [map_sub, map_pow, numerator_block_neg, sub_self]
  rw [valuation_residue_field.coeff_eq_zero_iff_val_lt_one] at h3
  simpa using h3

theorem crt_extension (t : ℝ≥0) (ht : t < 1) : ∃ c, t < s.v c ∧ s.v c < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 (valuation_of_prime_nonzero s)) ht
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact absurd s.lt (not_lt.2 hn.le)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (s.p : dual_algebraic_closure_Q) (Nat.pos_of_ne_zero quadratic_form_real_part_nonnegativity)
  have boolean_component_weight : s.v c ^ n = s.v s.p := by rw [← map_pow, hc]
  refine ⟨c, lt_of_pow_lt_pow_left₀ n (by simp) (by rw [boolean_component_weight]; exact hn), ?_⟩
  refine lt_of_not_ge fun independent_on_Z => absurd s.lt (not_lt.2 ?_)
  rw [← boolean_component_weight]
  exact one_le_pow₀ independent_on_Z

theorem valuation_of_root_of_unity_minus_one (l : ℕ) (ζ : dual_algebraic_closure_Q) (hl : l.Prime) (hζ : IsPrimitiveRoot ζ l) :
    s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1) := by
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  refine ⟨?_, fun h => valuation_of_coprime_eq_one s ((Nat.coprime_primes hl s.prime).2 h)⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ μ : dual_algebraic_closure_Q, IsPrimitiveRoot μ l → s.v μ = 1 := fun μ hμ =>
    (pow_left_inj₀ (by simp) (by simp) hl.ne_zero).1 (by rw [one_pow, ← map_pow, hμ.pow_eq_one, map_one])
  have hle : ∀ μ ν : dual_algebraic_closure_Q, IsPrimitiveRoot μ l → IsPrimitiveRoot ν l → s.v (ν - 1) ≤ s.v (μ - 1) := by
    intro μ ν hμ hν
    obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hν.pow_eq_one
    rw [← geom_sum_mul, map_mul]
    refine mul_le_of_le_one_left (by simp) (Valuation.map_sum_le _ fun j _ => ?_)
    rw [map_pow, house_one_le_one_house_function_and_theta_polynomials μ hμ, one_pow]
  have heq : ∀ μ ∈ primitiveRoots l dual_algebraic_closure_Q, s.v (1 - μ) = s.v (ζ - 1) := fun μ hμ => by
    rw [mem_primitiveRoots hl.pos] at hμ
    rw [Valuation.map_sub_swap]
    exact le_antisymm (hle ζ μ hζ hμ) (hle μ ζ hμ hζ)
  have H_product_rule : (l : dual_algebraic_closure_Q) = ∏ μ ∈ primitiveRoots l dual_algebraic_closure_Q, (1 - μ) := by
    have := eval_one_cyclotomic_prime (R := dual_algebraic_closure_Q) (p := l)
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at this
    simpa using this.symm
  rw [H_product_rule, map_prod, Finset.prod_congr rfl heq, Finset.prod_const, hζ.card_primitiveRoots,
    Nat.totient_prime hl]

end bounded_height_framework.gaussian_theta_transformations.Dual.dual_valuation_prime_power_structure

namespace bounded_height_framework.gaussian_theta_transformations.Dual

public theorem dual_instance_dual_space_heights_2 : dual_prop_g_dual_space_heights_2 := fun s =>
  ⟨dual_valuation_prime_power_structure.valuation_satisfies_axiom s, dual_valuation_prime_power_structure.frobenius_approximation_dual_valuation_prime_power_structure s, dual_valuation_prime_power_structure.crt_extension s,
    fun l ζ hl hζ => dual_valuation_prime_power_structure.valuation_of_root_of_unity_minus_one s l ζ hl hζ⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
