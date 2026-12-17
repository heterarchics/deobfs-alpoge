import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace exterior_power_kahler_decomposition

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem tsum_sigma_equiv_reindex (p : ℕ) (O : ValuationSubring K) {ι : Type} [Fintype ι] (c : ι → K)
    (z : ι → Fin p → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a i, z a i ∈ O) :
    ∃ (t : ℕ) (c' : Fin t → K) (z' : Fin t → Fin p → K), (∀ a, c' a ∈ O) ∧ (∀ a i, z' a i ∈ O) ∧
      ∑ a, c a • kaehler_differential_wedge L p (z a) = ∑ a, c' a • kaehler_differential_wedge L p (z' a) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, c ∘ e.symm, z ∘ e.symm, fun a => hc _, fun a i => hz _ _, ?_⟩
  exact Fintype.sum_equiv e _ _ fun x => by simp

theorem tensor_product_membership_from_linear_combination (p m : ℕ) (O : ValuationSubring K) {ι : Type} [Fintype ι] (c : ι → K)
    (z : ι → Fin m → Fin p → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e i, z a e i ∈ O) :
    is_expressible_over_set L p m (O : Set K)
      (∑ a, c a • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge L p (z a e) : tensor_exterior_power L K p m)) := by
  let eq := Fintype.equivFin ι
  refine ⟨Fintype.card ι, c ∘ eq.symm, z ∘ eq.symm, fun a => hc _, fun a e i => hz _ _ _, ?_⟩
  exact Fintype.sum_equiv eq _ _ fun x => by simp

theorem scalar_times_tensor_product_membership (p m : ℕ) (O : ValuationSubring K) (t : ℕ) (c : Fin t → K) (z : Fin t → Fin p → K)
    (hc : ∀ a, c a ∈ O) (hz : ∀ a i, z a i ∈ O) (d : K) (hd : d ∈ O) :
    is_expressible_over_set L p m (O : Set K)
      (d • (PiTensorProduct.tprod K fun _ : Fin m => ∑ a, c a • kaehler_differential_wedge L p (z a) :
        tensor_exterior_power L K p m)) := by
  classical
  have h := (PiTensorProduct.tprod (s := fun _ : Fin m => ⋀[K]^p (Ω[K⁄L])) K).map_sum
    (fun _ a => c a • kaehler_differential_wedge L p (z a))
  rw [h, Finset.smul_sum]
  have h2 : ∀ r : Fin m → Fin t,
      d • (PiTensorProduct.tprod K fun e => c (r e) • kaehler_differential_wedge L p (z (r e)) : tensor_exterior_power L K p m) =
        (d * ∏ e, c (r e)) •
        (PiTensorProduct.tprod K fun e => kaehler_differential_wedge L p (z (r e)) : tensor_exterior_power L K p m) := by
    intro r
    rw [MultilinearMap.map_smul_univ, smul_smul]
  simp_rw [h2]
  exact tensor_product_membership_from_linear_combination (L := L) p m O (fun r : Fin m → Fin t => d * ∏ e, c (r e)) (fun r e => z (r e))
    (fun r => mul_mem hd (prod_mem fun e _ => hc (r e))) fun r e i => hz _ _

theorem log_derivatives (u ε : K) (hu : u ≠ 0) (hε : ε ≠ 0) (k : ℤ) :
    (u ^ k * ε)⁻¹ • KaehlerDifferential.D L K (u ^ k * ε) =
      (k : K) • (u⁻¹ • KaehlerDifferential.D L K u) + ε⁻¹ • KaehlerDifferential.D L K ε := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, ← Int.cast_smul_eq_zsmul K]
  simp only [smul_add, smul_smul]
  rw [add_comm]
  congr 2
  · rw [zpow_sub_one₀ hu]; field_simp
  · field_simp

theorem exterior_power_kahler_decomposition_2 (p : ℕ) (O : ValuationSubring K) (u : K) (h_u_good : u ∈ O) (hu : u ≠ 0)
    (k : Fin p → ℤ) (ε : Fin p → K) (hε : ∀ i, ε i ∈ O) (hε' : ∀ i, (ε i)⁻¹ ∈ O) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a i, z a i ∈ O) ∧
      u • exteriorPower.ιMulti K p (fun i => (k i : K) • (u⁻¹ • KaehlerDifferential.D L K u) +
        (ε i)⁻¹ • KaehlerDifferential.D L K (ε i)) = ∑ a, c a • kaehler_differential_wedge L p (z a) := by
  classical
  set D := KaehlerDifferential.D L K
  let s : (Fin p → Bool) → Fin p → K := fun r i => if r i then (k i : K) else (ε i)⁻¹
  let n : (Fin p → Bool) → ℕ := fun r => (Finset.univ.filter fun i => r i = true).card
  let off_diagonal_block : (Fin p → Bool) → Fin p → K := fun r i => if r i then u else ε i
  let C : (Fin p → Bool) → K := fun r => if n r ≤ 1 then (∏ i, s r i) * (u * u⁻¹ ^ n r) else 0
  have hg : ∀ r : Fin p → Bool, (exteriorPower.ιMulti K p fun i =>
      (if r i then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i))) =
        ((∏ i, s r i) * u⁻¹ ^ n r) • kaehler_differential_wedge L p (off_diagonal_block r) := by
    intro r
    have : (fun i => if r i then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i)) =
        fun i => (s r i * if r i then u⁻¹ else 1) • D (off_diagonal_block r i) := by
      funext i
      by_cases h : r i <;> simp [s, off_diagonal_block, h, smul_smul]
    have H_product_rule : (∏ x, if r x = true then u⁻¹ else (1 : K)) = u⁻¹ ^ n r := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [this, AlternatingMap.map_smul_univ, Finset.prod_mul_distrib, H_product_rule]
    rfl
  have hsum : u • exteriorPower.ιMulti K p (fun i => (k i : K) • (u⁻¹ • D u) + (ε i)⁻¹ • D (ε i)) =
      ∑ r, C r • kaehler_differential_wedge L p (off_diagonal_block r) := by
    have frame_derivative_formula : (fun i => (k i : K) • (u⁻¹ • D u) + (ε i)⁻¹ • D (ε i)) = fun i => ∑ b : Bool,
        (if b then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i)) := by
      funext i; simp
    have hm := (exteriorPower.ιMulti K p (M := Ω[K⁄L])).toMultilinearMap.map_sum
      (fun i (b : Bool) => if b then (k i : K) • (u⁻¹ • D u) else (ε i)⁻¹ • D (ε i))
    rw [frame_derivative_formula]
    erw [hm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    erw [hg r]
    rw [smul_smul]
    simp only [C]
    split_ifs with h1
    · congr 1; ring
    · rw [zero_smul]
      have : 1 < (Finset.univ.filter fun i => r i = true).card := by simp only [n] at h1; omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h0 : kaehler_differential_wedge L p (off_diagonal_block r) = 0 :=
        (exteriorPower.ιMulti K p).map_eq_zero_of_eq (fun i => D (off_diagonal_block r i))
          (by simp [off_diagonal_block, hi, hj]) hij
      rw [h0, smul_zero]
  refine tsum_sigma_equiv_reindex (L := L) p O C off_diagonal_block (fun r => ?_) (fun r i => ?_) |>.imp fun t h => ?_
  · simp only [C]
    split_ifs with h1
    · refine mul_mem (prod_mem fun i _ => ?_) ?_
      · simp only [s]; split_ifs
        exacts [intCast_mem _ _, hε' i]
      · interval_cases (n r)
        · simpa using h_u_good
        · simp [hu]
    · exact zero_mem _
  · simp only [off_diagonal_block]; split_ifs
    exacts [h_u_good, hε i]
  · obtain ⟨c, z, h1, h2, h3⟩ := h
    exact ⟨c, z, h1, h2, hsum.trans h3⟩

end exterior_power_kahler_decomposition

theorem exterior_power_kahler_decomposition : valuation_subring_existence_statement := by
  intro L K _ _ _ p m O u c w hd hw hc
  classical
  have hu : u ≠ 0 := hd.1.1
  have hvu : O.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  choose k hk using fun i => hd.2 (w i) (hw i)
  set ε : Fin p → K := fun i => w i / u ^ k i
  have h_val_lt_one_7 : ∀ i, O.valuation (ε i) = 1 := fun i => by
    simp only [ε]; rw [map_div₀, map_zpow₀, hk i, div_self (zpow_ne_zero _ hvu)]
  have h_eps_in_o : ∀ i, ε i ∈ O := fun i => (O.valuation_le_one_iff _).1 (h_val_lt_one_7 i).le
  have h_inv_eps_in_o : ∀ i, (ε i)⁻¹ ∈ O := fun i =>
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_val_lt_one_7 i, inv_one])
  have hε0 : ∀ i, ε i ≠ 0 := fun i => div_ne_zero (hw i) (zpow_ne_zero _ hu)
  have eps_le_scaled : ∀ i, w i = u ^ k i * ε i := fun i => by
    simp only [ε]; rw [mul_div_cancel₀ _ (zpow_ne_zero _ hu)]
  have h_u_good : u ∈ O := (O.valuation_le_one_iff _).1 hd.1.uniformizer_valuation_lt_one.le
  obtain ⟨t, c', z, hc', hz, hsum⟩ := exterior_power_kahler_decomposition.exterior_power_kahler_decomposition_2 (L := L) p O u h_u_good hu k ε h_eps_in_o h_inv_eps_in_o
  have h_derivation_vanishes_2 : c / u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))]
    exact hc
  have key := exterior_power_kahler_decomposition.scalar_times_tensor_product_membership (L := L) p m O t c' z hc' hz _ h_derivation_vanishes_2
  rw [← hsum] at key
  convert key using 1
  set v : Fin p → Ω[K⁄L] := fun i => (k i : K) • (u⁻¹ • KaehlerDifferential.D L K u) +
    (ε i)⁻¹ • KaehlerDifferential.D L K (ε i)
  have hwv : kaehler_differential_wedge L p w = (∏ i, w i) • exteriorPower.ιMulti K p v := by
    rw [← AlternatingMap.map_smul_univ]
    unfold kaehler_differential_wedge
    congr 1
    funext i
    simp only [v]
    rw [← exterior_power_kahler_decomposition.log_derivatives u (ε i) hu (hε0 i) (k i), ← eps_le_scaled i, smul_smul, mul_inv_cancel₀ (hw i),
      one_smul]
  have house_pow_le_pow_house : ∀ (a : K) (x : ⋀[K]^p (Ω[K⁄L])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • x : tensor_exterior_power L K p m) =
        a ^ m • (PiTensorProduct.tprod K fun _ : Fin m => x : tensor_exterior_power L K p m) := by
    intro a x
    rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold omega_tprod
  rw [hwv, house_pow_le_pow_house, house_pow_le_pow_house, smul_smul, smul_smul]
  congr 1
  have h1 : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw i
  field_simp

end bounded_height_framework.height_valuation_transfer
