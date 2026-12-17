module
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.collision_probability_and_fiber_cardinality
open entropy_decomposition_determinant probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace coefficient_map_algebraic_properties

theorem basis_repr_rounding (b : Module.Basis D ℤ O) {q : ℕ} (y : vec_mod_q D q) (j : D) :
    b.repr (lift_vec_to_O b y) j = ((y j).val : ℤ) := by
  unfold lift_vec_to_O
  rw [b.repr_sum_self]

theorem repr_nat_mul (b : Module.Basis D ℤ O) (q : ℕ) (t : O) (j : D) :
    b.repr ((q : O) * t) j = (q : ℤ) * b.repr t j := by
  have h : (q : O) * t = (q : ℤ) • t := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem encode_additive (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    basis_repr_to_zmod b q (t + t') = basis_repr_to_zmod b q t + basis_repr_to_zmod b q t' := by
  funext j; simp [basis_repr_to_zmod]

theorem coordinate_map_sub (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    basis_repr_to_zmod b q (t - t') = basis_repr_to_zmod b q t - basis_repr_to_zmod b q t' := by
  funext j; simp [basis_repr_to_zmod]

theorem coeff_mul_q_zero (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : basis_repr_to_zmod b q ((q : O) * t) = 0 := by
  funext j; simp [basis_repr_to_zmod, repr_nat_mul]

theorem coeff_eq_zero_iff_dvd (b : Module.Basis D ℤ O) (q : ℕ) (t : O) :
    basis_repr_to_zmod b q t = 0 ↔ ∃ e : O, t = (q : O) * e := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [basis_repr_to_zmod] using congrFun h j)
    refine ⟨∑ j, (b.repr t j / q) • b j, ?_⟩
    apply b.repr.injective
    ext j
    rw [repr_nat_mul, b.repr_sum_self, Int.mul_ediv_cancel' (hd j)]
  · rintro ⟨e, rfl⟩
    exact coeff_mul_q_zero b q e

theorem coeff_eq_iff_congruent (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    basis_repr_to_zmod b q t = basis_repr_to_zmod b q t' ↔ ∃ e : O, t - t' = (q : O) * e := by
  rw [← coeff_eq_zero_iff_dvd b q (t - t'), coordinate_map_sub, sub_eq_zero]

theorem coeff_mul_compat (b : Module.Basis D ℤ O) {q : ℕ} (π : O) {t t' : O}
    (h : basis_repr_to_zmod b q t = basis_repr_to_zmod b q t') : basis_repr_to_zmod b q (π * t) = basis_repr_to_zmod b q (π * t') := by
  obtain ⟨e, he⟩ := (coeff_eq_iff_congruent b q t t').1 h
  rw [coeff_eq_iff_congruent]
  exact ⟨π * e, by rw [← mul_sub, he]; ring⟩

theorem coeff_reduction_divisor (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (y : vec_mod_q D q) :
    basis_repr_to_zmod b s (lift_vec_to_O b y) = fun j => ZMod.castHom h (ZMod s) (y j) := by
  funext j
  show ((b.repr (lift_vec_to_O b y) j : ℤ) : ZMod s) = _
  rw [basis_repr_rounding, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem coeff_reduction_add_offset (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (x : vec_mod_q D q) (t : O) :
    basis_repr_to_zmod b s (lift_vec_to_O b (add_basis_repr_to_zmod b x t)) = basis_repr_to_zmod b s (lift_vec_to_O b x + t) := by
  rw [coeff_reduction_divisor b h, encode_additive, coeff_reduction_divisor b h]
  funext j
  simp only [add_basis_repr_to_zmod, basis_repr_to_zmod, Pi.add_apply, map_add, map_intCast]

theorem coeff_reduction_sub_offset (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (r : vec_mod_q D q) (a : O) :
    basis_repr_to_zmod b s (lift_vec_to_O b (r - basis_repr_to_zmod b q a)) = basis_repr_to_zmod b s (lift_vec_to_O b r - a) := by
  rw [coeff_reduction_divisor b h, coordinate_map_sub, coeff_reduction_divisor b h]
  funext j
  simp only [basis_repr_to_zmod, Pi.sub_apply, map_sub, map_intCast]

theorem fiber_card_unique_lift (b : Module.Basis D ℤ O) {s M N : ℕ} [NeZero N] [NeZero M]
    (hNM : N = s * M) (u : O) (c : vec_mod_q D N) :
    (Finset.univ.filter fun z : vec_mod_q D M => basis_repr_to_zmod b N (u + (s : O) * lift_vec_to_O b z) = c).card =
      if basis_repr_to_zmod b s u = basis_repr_to_zmod b s (lift_vec_to_O b c) then 1 else 0 := by
  have hs : (s : ℤ) ≠ 0 := by
    intro h0
    apply NeZero.ne N
    rw [hNM, show s = 0 by exact_mod_cast h0, zero_mul]
  have theta_nonvanishing : (N : ℤ) = s * M := by rw [hNM]; push_cast; ring
  have key : ∀ z : vec_mod_q D M, basis_repr_to_zmod b N (u + (s : O) * lift_vec_to_O b z) = c ↔
      ∀ j, (N : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := by
    intro z
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [basis_repr_to_zmod, repr_nat_mul, basis_repr_rounding, map_add]
  have basis_repr_zmod_iff : basis_repr_to_zmod b s u = basis_repr_to_zmod b s (lift_vec_to_O b c) ↔ ∀ j, (s : ℤ) ∣ ((c j).val : ℤ) - b.repr u j := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    simp only [basis_repr_to_zmod, basis_repr_rounding]
    exact ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _
  have inj : ∀ z z' : vec_mod_q D M, basis_repr_to_zmod b N (u + (s : O) * lift_vec_to_O b z) = c →
      basis_repr_to_zmod b N (u + (s : O) * lift_vec_to_O b z') = c → z = z' := by
    intro z z' hz hz'
    rw [key] at hz hz'
    funext j
    have h1 := dvd_sub (hz' j) (hz j)
    have e : (s : ℤ) * (((z j).val : ℤ) - (z' j).val) =
        (((c j).val : ℤ) - (b.repr u j + s * (z' j).val)) -
          (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) := by ring
    have h2 : (s : ℤ) * M ∣ s * (((z j).val : ℤ) - (z' j).val) := by rw [← theta_nonvanishing, e]; exact h1
    have h3 := Int.dvd_of_mul_dvd_mul_left hs h2
    have h4 : (((z' j).val : ℤ) : ZMod M) = (((z j).val : ℤ) : ZMod M) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h3
    simpa using h4.symm
  split_ifs with hc
  · have hd := basis_repr_zmod_iff.1 hc
    obtain ⟨k, hk⟩ : ∃ k : D → ℤ, ∀ j, (s : ℤ) * k j = ((c j).val : ℤ) - b.repr u j :=
      ⟨fun j => (((c j).val : ℤ) - b.repr u j) / s, fun j => Int.mul_ediv_cancel' (hd j)⟩
    have h0 : basis_repr_to_zmod b N (u + (s : O) * lift_vec_to_O b (fun j => (k j : ZMod M))) = c := by
      rw [key]
      intro j
      have hm : (M : ℤ) ∣ k j - (((k j : ZMod M)).val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp
      have e : ((c j).val : ℤ) - (b.repr u j + s * ((k j : ZMod M).val : ℤ)) =
          s * (k j - ((k j : ZMod M).val : ℤ)) := by rw [mul_sub, hk]; ring
      rw [theta_nonvanishing, e]
      exact mul_dvd_mul_left _ hm
    rw [Finset.card_eq_one]
    refine ⟨fun j => (k j : ZMod M), ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hz => inj _ _ hz h0, fun hz => hz ▸ h0⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    apply hc
    rw [basis_repr_zmod_iff]
    intro j
    have h1 := (key z).1 hz j
    have h2 : (s : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := dvd_trans ⟨M, theta_nonvanishing⟩ h1
    have e : ((c j).val : ℤ) - b.repr u j =
        (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) + s * (z j).val := by ring
    rw [e]
    exact dvd_add h2 (dvd_mul_right _ _)

open Classical in
theorem fiber_card_kernel_split {K : Type} [CommRing K] (b : Module.Basis D ℤ O) (ι : O →+* K) {π : O}
    {s ρ : ℕ} [NeZero ρ] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (h_lt_rho : s ∣ ρ) (w : O) :
    (Finset.univ.filter fun r : vec_mod_q D ρ => basis_repr_to_zmod b s (π * lift_vec_to_O b r) = basis_repr_to_zmod b s w).card =
      if ι w = 0 then (Finset.univ.filter fun r : vec_mod_q D ρ => basis_repr_to_zmod b s (π * lift_vec_to_O b r) = 0).card
      else 0 := by
  split_ifs with hw
  · have hmem : w ∈ Ideal.span {π, (s : O)} := by rw [hπ]; exact hw
    obtain ⟨a, e, hae⟩ := Ideal.mem_span_pair.1 hmem
    have hwa : basis_repr_to_zmod b s w = basis_repr_to_zmod b s (π * a) := by
      rw [← hae, encode_additive, mul_comm e, coeff_mul_q_zero,     add_zero, mul_comm a π]
    refine Finset.card_equiv (Equiv.subRight (basis_repr_to_zmod b ρ a)) fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    rw [coeff_mul_compat b π (coeff_reduction_sub_offset b h_lt_rho r a),       mul_sub, coordinate_map_sub, sub_eq_zero, hwa]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    apply hw
    obtain ⟨f, hf⟩ := (coeff_eq_iff_congruent b s _ _).1 hr.symm
    have hmem : w ∈ Ideal.span {π, (s : O)} :=
      Ideal.mem_span_pair.2 ⟨lift_vec_to_O b r, f, by linear_combination -hf⟩
    rw [hπ] at hmem
    exact (RingHom.mem_ker).1 hmem

end coefficient_map_algebraic_properties

open coefficient_map_algebraic_properties

open Classical in
theorem fiber_card_constant_existence {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_s_dvd_n1 : s ∣ N₁) (h_lt_rho : s ∣ ρ) :
    ∃ K₀ : ℕ, ∀ (x : vec_mod_q D N₁) (c : vec_mod_q D N),
      (Finset.univ.filter fun derivation_int_unique : vec_mod_q D ρ × vec_mod_q D M =>
        basis_repr_to_zmod b N (lift_vec_to_O b (add_basis_repr_to_zmod b x (π * lift_vec_to_O b derivation_int_unique.1)) + (s : O) * lift_vec_to_O b derivation_int_unique.2) = c).card =
        if ι (lift_vec_to_O b c) = ι (lift_vec_to_O b x) then K₀ else 0 := by
  refine ⟨(Finset.univ.filter fun r : vec_mod_q D ρ => basis_repr_to_zmod b s (π * lift_vec_to_O b r) = 0).card, fun x c => ?_⟩
  have e1 : ∀ r : vec_mod_q D ρ,
      (∑ z : vec_mod_q D M, if basis_repr_to_zmod b N (lift_vec_to_O b (add_basis_repr_to_zmod b x (π * lift_vec_to_O b r)) + (s : O) * lift_vec_to_O b z) = c then 1 else 0) =
        if basis_repr_to_zmod b s (π * lift_vec_to_O b r) = basis_repr_to_zmod b s (lift_vec_to_O b c - lift_vec_to_O b x) then 1 else 0 := by
    intro r
    have h_nilpotent_3 : basis_repr_to_zmod b s (lift_vec_to_O b (add_basis_repr_to_zmod b x (π * lift_vec_to_O b r))) = basis_repr_to_zmod b s (lift_vec_to_O b c) ↔
        basis_repr_to_zmod b s (π * lift_vec_to_O b r) = basis_repr_to_zmod b s (lift_vec_to_O b c - lift_vec_to_O b x) := by
      rw [coeff_reduction_add_offset b h_s_dvd_n1, encode_additive, coordinate_map_sub, eq_sub_iff_add_eq, add_comm]
    rw [← Finset.card_filter, fiber_card_unique_lift b hNM]
    exact if_congr h_nilpotent_3 rfl rfl
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun r _ => e1 r,
    ← Finset.card_filter, fiber_card_kernel_split b ι hπ h_lt_rho, map_sub, sub_eq_zero]

end additive_combinatorics_sieve.Field.collision_probability_and_fiber_cardinality
