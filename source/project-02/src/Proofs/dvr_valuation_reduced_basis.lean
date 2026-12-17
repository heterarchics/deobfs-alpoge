import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open Polynomial

section step_function_structure_matrix_step_filtration_foundations

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem valuation_of_maximal_ideal_element_nonneg (hM : valuation_multiplicative_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) (hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R) :
    1 ≤ P.to_fin_conversion a := by
  by_contra h
  have h0 : 0 ≤ P.to_fin_conversion a := by
    unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
    simp only [ha, ↓reduceIte]
    exact Int.natCast_nonneg _
  have hinv : P.to_fin_conversion a⁻¹ = 0 := by rw [P.valuation_inv_negates hM ha0]; omega
  have hmem : a⁻¹ ∈ P.R := (hR k F P _).2 (Or.inr (by rw [hinv]))
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
  exact hm (IsUnit.of_mul_eq_one (⟨a⁻¹, hmem⟩ : P.R) (Subtype.ext (by simp [ha0])))

private theorem element_in_maximal_ideal_power (hM : valuation_multiplicative_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) :
    (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series a := by
  have kernel_nonzero : {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n}.Nonempty :=
    ⟨0, ha, by simp⟩
  have hbdd : BddAbove {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n} := by
    by_contra hb
    have hb' := hb
    rw [not_bddAbove_iff] at hb'
    obtain ⟨n, ⟨h', hn⟩, hn1⟩ := hb' 0
    have hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R :=
      Ideal.pow_le_self (by omega) hn
    have h1 := valuation_of_maximal_ideal_element_nonneg hM hR P ha ha0 hm
    have h2 : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series a = 0 := Nat.sSup_of_not_bddAbove hb
    unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion at h1
    simp only [ha, ↓reduceIte, h2] at h1
    omega
  obtain ⟨_, h⟩ := Nat.sSup_mem kernel_nonzero hbdd
  exact h

private theorem valuation_subring_data_reduced_basis_valuation.valuation_ring_has_unit_valuation_one (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) :
    ∃ π : F, P.to_fin_conversion π = 1 := by
  have hex : ∃ d : ℕ, ∃ a : F, a ≠ 0 ∧ P.to_fin_conversion a = d ∧ 1 ≤ d := by
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ P.R.zero_mem)
    have hi : x⁻¹ ∈ P.R := (P.R.mem_or_inv_mem x).resolve_left hx
    have hm : (⟨x⁻¹, hi⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : x⁻¹ * (b : F) = 1 := congrArg Subtype.val hb
      rw [inv_mul_eq_one₀ hx0] at hb'
      exact hx (hb' ▸ b.2)
    have h1 := valuation_of_maximal_ideal_element_nonneg hM hR P hi (inv_ne_zero hx0) hm
    exact ⟨(P.to_fin_conversion x⁻¹).toNat, x⁻¹, inv_ne_zero hx0, by omega, by omega⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, ha0, block_sign_matrix, moller_column_decomposition⟩ := Nat.find_spec hex
  have modular_difference_expression_derivative : 2 ≤ Nat.find hex := by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact absurd (by rw [block_sign_matrix]; omega) (hno a)
    · exact h
  have exists_orthogonal_nilpotent_element : ∀ x : P.R, x ∈ IsLocalRing.maximalIdeal P.R → P.upper_tail_sup (Nat.find hex) (x : F) := by
    intro x hx
    by_cases hx0 : (x : F) = 0
    · exact Or.inl hx0
    have h1 := valuation_of_maximal_ideal_element_nonneg hM hR P x.2 hx0 hx
    have := Nat.find_min' hex ⟨(x : F), hx0, (Int.toNat_of_nonneg (by omega)).symm,
      by omega⟩
    exact Or.inr (by omega)
  have h_ceil_bound_2 : a ∈ P.R := (hR k F P a).2 (Or.inr (by omega))
  have main_implication_one_holds_number_theoretic_transfer : (⟨a, h_ceil_bound_2⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ 2 := by
    have h := element_in_maximal_ideal_power hM hR P h_ceil_bound_2 ha0
    have hn : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series a = Nat.find hex := by
      have : P.to_fin_conversion a = P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series a := by unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion; simp only [h_ceil_bound_2, ↓reduceIte]
      omega
    rw [hn] at h
    exact Ideal.pow_le_pow_right modular_difference_expression_derivative h
  rw [pow_two] at main_implication_one_holds_number_theoretic_transfer
  have key : ∀ y : P.R, y ∈ IsLocalRing.maximalIdeal P.R * IsLocalRing.maximalIdeal P.R →
      P.upper_tail_sup (2 * Nat.find hex) (y : F) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x hx y hy
      have := P.field_valuation_mul hM (exists_orthogonal_nilpotent_element x hx) (exists_orthogonal_nilpotent_element y hy)
      rw [two_mul]
      exact this
    · intro x y hx hy
      exact hA k F P _ _ _ hx hy
  rcases key _ main_implication_one_holds_number_theoretic_transfer with h | h
  · exact ha0 h
  · simp only at h
    omega

private theorem valuation_sum_strict_gt (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {r : ℤ} {a b : F}
    (ha0 : a ≠ 0) (ha : P.to_fin_conversion a = r) (hb : P.upper_tail_sup (r + 1) b) : ¬P.upper_tail_sup (r + 1) (a + b) := by
  intro h
  have h' : P.upper_tail_sup (r + 1) (a + b - b) := P.val_sub_valuation_algebraic_properties_3 hM hA h hb
  rw [add_sub_cancel_right] at h'
  rcases h' with h' | h'
  · exact ha0 h'
  · omega

end step_function_structure_matrix_step_filtration_foundations

private theorem charpoly_of_triangular_matrix {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (key : ι → ℕ ×ₗ ℕ) (v_le_bound_expr : Function.Injective key)
    (h : ∀ i j, key j < key i → M i j = 0) : M.charpoly = ∏ i, (X - C (M i i)) := by
  let _ : LinearOrder ι := LinearOrder.lift' key v_le_bound_expr
  convert Matrix.charpoly_of_isUpperTriangular M (fun i j hij => h i j hij)

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E]

variable (F) in
private abbrev valuation_index_bounds (S : Finset (valuation_subring_data_reduced_basis_valuation k E)) : Type := Σ Q : S, Fin (Q.1.restricted_degree F)

private theorem valuation_lifts_to_extension (h_o_exists : valuation_compatibility_with_extension) {P : valuation_subring_data_reduced_basis_valuation k F} {Q : valuation_subring_data_reduced_basis_valuation k E} (hQ : Q.restrict_2 F = P)
    {n : ℤ} {d : F} (hd : P.upper_tail_sup n d) : Q.upper_tail_sup (Q.restricted_degree F * n) (algebraMap F E d) := by
  rcases hd with hd | hd
  · exact Or.inl (by simp [hd])
  by_cases moller_character_formula : d = 0
  · exact Or.inl (by simp [moller_character_formula])
  right
  rw [h_o_exists k F E Q d moller_character_formula, hQ]
  exact mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem exists_elements_with_prescribed_valuations (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (hW : weak_approximation_existence)
    (S : Finset (valuation_subring_data_reduced_basis_valuation k E)) :
    ∃ w : valuation_index_bounds F S → E, ∀ i, w i ≠ 0 ∧ i.1.1.to_fin_conversion (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.upper_tail_sup (Q.restricted_degree F) (w i) := by
  have h : ∀ i : valuation_index_bounds F S, ∃ g : E, g ≠ 0 ∧ i.1.1.to_fin_conversion g = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.upper_tail_sup (Q.restricted_degree F) g := by
    rintro ⟨⟨Q, h_q_lt_two_pow⟩, j⟩
    obtain ⟨π, hπ⟩ := Q.valuation_ring_has_unit_valuation_one hM hA hR
    have pi_ne_zero_2 : π ≠ 0 := by
      intro h
      rw [h, Q.valuation_alt_zero_maps_to_zero] at hπ
      omega
    obtain ⟨g, hg⟩ := hW k E S (fun Q' => if Q' = Q then π ^ (j : ℕ) else 0)
      (fun Q' => if Q' = Q then (j : ℤ) + 1 else (Q'.restricted_degree F : ℤ))
    have h_last_hyp := hg Q h_q_lt_two_pow
    simp only [↓reduceIte] at h_last_hyp
    have add_order_eq_n : Q.to_fin_conversion (π ^ (j : ℕ)) = (j : ℤ) := by rw [Q.valuation_nat_pow_scales hM pi_ne_zero_2, hπ, mul_one]
    have hsplit : g = π ^ (j : ℕ) + (g - π ^ (j : ℕ)) := by ring
    have hnot := valuation_sum_strict_gt hM hA Q (pow_ne_zero _ pi_ne_zero_2) add_order_eq_n h_last_hyp
    rw [← hsplit] at hnot
    have independent_on_Z : Q.upper_tail_sup (j : ℤ) g := by
      rw [hsplit]
      exact hA k E Q _ _ _ (Or.inr add_order_eq_n.ge) (Q.val_mono_valuation_algebraic_properties_3 (by omega) h_last_hyp)
    have hg0 : g ≠ 0 := fun h0 => hnot (Or.inl h0)
    refine ⟨g, hg0, ?_, ?_⟩
    · rcases independent_on_Z with h0 | h0
      · exact absurd h0 hg0
      · have : ¬((j : ℤ) + 1 ≤ Q.to_fin_conversion g) := fun h1 => hnot (Or.inr h1)
        simp only
        omega
    · intro Q' hQ' kernel_nonzero
      have := hg Q' hQ'
      simp only [kernel_nonzero, ↓reduceIte, sub_zero] at this
      exact this
  choose w hw using h
  exact ⟨w, hw⟩

variable {P : valuation_subring_data_reduced_basis_valuation k F} {S : Finset (valuation_subring_data_reduced_basis_valuation k E)} {w : valuation_index_bounds F S → E}

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem valuation_zero_at_other_places (hw : ∀ i, w i ≠ 0 ∧ i.1.1.to_fin_conversion (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.upper_tail_sup (Q.restricted_degree F) (w i)) (i : valuation_index_bounds F S) (Q : valuation_subring_data_reduced_basis_valuation k E)
    (hQ : Q ∈ S) : Q.upper_tail_sup 0 (w i) := by
  by_cases h : Q = i.1.1
  · subst h
    exact Or.inr (by rw [(hw i).2.1]; exact Int.natCast_nonneg _)
  · exact Q.val_mono_valuation_algebraic_properties_3 (Int.natCast_nonneg _) ((hw i).2.2 Q hQ h)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem coefficients_vanish_mod_high_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.to_fin_conversion (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.upper_tail_sup (Q.restricted_degree F) (w i))
    (c : valuation_index_bounds F S → k) (Q : S) (m : ℕ) (hm : m ≤ Q.1.restricted_degree F)
    (h : Q.1.upper_tail_sup m (∑ i, algebraMap k E (c i) * w i)) (j : Fin (Q.1.restricted_degree F)) (hj : (j : ℕ) < m) :
    c ⟨Q, j⟩ = 0 := by
  by_contra hc
  have hex : ∃ n : ℕ, ∃ hn : n < Q.1.restricted_degree F, c ⟨Q, ⟨n, hn⟩⟩ ≠ 0 ∧ n < m := ⟨j, j.2, hc, hj⟩
  obtain ⟨hnlt, derivation_valuation_transfer_from_hypotheses, hnm⟩ := Nat.find_spec hex
  set n := Nat.find hex with n_def
  set i0 : valuation_index_bounds F S := ⟨Q, ⟨n, hnlt⟩⟩ with kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have h_prod_bound : Q.1.upper_tail_sup ((n : ℤ) + 1)
      (∑ i ∈ Finset.univ.erase i0, algebraMap k E (c i) * w i) := by
    apply Q.1.valuation_sum_of_each_ge hA
    intro i hi
    have hii : i ≠ i0 := Finset.ne_of_mem_erase hi
    obtain ⟨Q', j'⟩ := i
    by_cases hQ : Q' = Q
    · subst hQ
      by_cases hc' : c ⟨Q', j'⟩ = 0
      · rw [hc', map_zero, zero_mul]
        exact Or.inl rfl
      · have hj' : n < (j' : ℕ) := by
          have kernel_nonzero : (j' : ℕ) ≠ n := fun h => hii (by rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi, show j' = ⟨n, hnlt⟩ from Fin.ext h])
          by_contra hlt
          have := Nat.find_min' hex ⟨j'.2, hc', by omega⟩
          omega
        right
        rw [Q'.1.valuation_algebra_map_smul hM hC hc', (hw ⟨Q', j'⟩).2.1]
        simp only
        omega
    · have independent_on_Z := (hw ⟨Q', j'⟩).2.2 Q.1 Q.2 (fun h => hQ (Subtype.ext h.symm))
      have := Q.1.field_valuation_mul hM (Q.1.zero_algebraMap hC (c ⟨Q', j'⟩)) independent_on_Z
      rw [zero_add] at this
      exact Q.1.val_mono_valuation_algebraic_properties_3 (by omega) this
  have hlead : Q.1.to_fin_conversion (algebraMap k E (c i0) * w i0) = (n : ℤ) := by
    rw [Q.1.valuation_algebra_map_smul hM hC derivation_valuation_transfer_from_hypotheses, (hw i0).2.1]
  have h_sum_bound_11 : Q.1.upper_tail_sup ((n : ℤ) + 1) (∑ i, algebraMap k E (c i) * w i) :=
    Q.1.val_mono_valuation_algebraic_properties_3 (by omega) h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at h_sum_bound_11
  exact valuation_sum_strict_gt hM hA Q.1
    (mul_ne_zero ((_root_.map_ne_zero _).2 derivation_valuation_transfer_from_hypotheses) (hw i0).1) hlead h_prod_bound h_sum_bound_11

private theorem coefficients_vanish_in_base_field (h_o_exists : valuation_compatibility_with_extension) (hV : valuation_residue_approximation) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (hS : ∀ Q, Q.restrict_2 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.to_fin_conversion (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.upper_tail_sup (Q.restricted_degree F) (w i))
    (b : valuation_index_bounds F S → F) (hb : ∀ i, P.upper_tail_sup 0 (b i)) (Q : S) (m : ℕ) (hm : m ≤ Q.1.restricted_degree F)
    (h : Q.1.upper_tail_sup m (∑ i, algebraMap F E (b i) * w i)) (j : Fin (Q.1.restricted_degree F)) (hj : (j : ℕ) < m) :
    P.val (b ⟨Q, j⟩) = 0 := by
  refine coefficients_vanish_mod_high_valuation hM hA hC hw (fun i => P.val (b i)) Q m hm ?_ j hj
  have hsplit : ∑ i, algebraMap k E (P.val (b i)) * w i = ∑ i, algebraMap F E (b i) * w i -
      ∑ i, algebraMap F E (b i - algebraMap k F (P.val (b i))) * w i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    ring
  rw [hsplit]
  refine Q.1.val_sub_valuation_algebraic_properties_3 hM hA h (Q.1.val_mono_valuation_algebraic_properties_3 (by omega : (m : ℤ) ≤ Q.1.restricted_degree F)
    (Q.1.valuation_sum_of_each_ge hA _ _ _ fun i _ => ?_))
  have h1 := valuation_lifts_to_extension h_o_exists ((hS Q.1).2 Q.2) (P.val_residue_exists hV (hb i))
  have h2 := valuation_zero_at_other_places hw i Q.1 Q.2
  have := Q.1.field_valuation_mul hM h1 h2
  rwa [mul_one, add_zero] at this

private theorem valuation_zero_of_sum_vanishes (h_o_exists : valuation_compatibility_with_extension) (hV : valuation_residue_approximation) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (hS : ∀ Q, Q.restrict_2 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.to_fin_conversion (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.upper_tail_sup (Q.restricted_degree F) (w i))
    {z : F} (hz : P.to_fin_conversion z = 1) (a : valuation_index_bounds F S → F)
    (ha : ∀ Q ∈ S, Q.upper_tail_sup 0 (∑ i, algebraMap F E (a i) * w i)) (i : valuation_index_bounds F S) :
    P.upper_tail_sup 0 (a i) := by
  by_contra hneg
  let g : valuation_index_bounds F S → ℤ := fun i => if a i = 0 then 0 else P.to_fin_conversion (a i)
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_min_image Finset.univ g ⟨i, Finset.mem_univ i⟩
  have hai : a i ≠ 0 := fun h => hneg (Or.inl h)
  have hgi : g i < 0 := by
    simp only [g, hai, ↓reduceIte]
    exact lt_of_not_ge fun h => hneg (Or.inr h)
  have hr : g i0 < 0 := lt_of_le_of_lt (kernel_preservation_bounded_height_polynomials_and_eigenform_exi i (Finset.mem_univ _)) hgi
  have ha0 : a i0 ≠ 0 := by
    intro h
    simp [g, h] at hr
  have h_inv_norm_sq_nonneg : g i0 = P.to_fin_conversion (a i0) := by simp only [g, ha0, ↓reduceIte]
  have norm_nonneg_z : z ≠ 0 := by
    intro h
    rw [h, P.valuation_alt_zero_maps_to_zero] at hz
    omega
  set N := (-(g i0)).toNat with h_n_def
  have hN : (N : ℤ) = -(g i0) := Int.toNat_of_nonneg (by omega)
  let b : valuation_index_bounds F S → F := fun i => z ^ N * a i
  have hb : ∀ i, P.upper_tail_sup 0 (b i) := by
    intro i'
    by_cases h : a i' = 0
    · exact Or.inl (by simp [b, h])
    · right
      simp only [b]
      rw [hM k F P _ _ (pow_ne_zero _ norm_nonneg_z) h, P.valuation_nat_pow_scales hM norm_nonneg_z, hz]
      have := kernel_preservation_bounded_height_polynomials_and_eigenform_exi i' (Finset.mem_univ _)
      simp only [g, h, ↓reduceIte] at this
      omega
  have hsum : ∀ Q ∈ S, Q.upper_tail_sup (Q.restricted_degree F) (∑ i, algebraMap F E (b i) * w i) := by
    intro Q hQ
    have heq : ∑ i, algebraMap F E (b i) * w i =
        algebraMap F E (z ^ N) * ∑ i, algebraMap F E (a i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, map_mul]
      ring
    rw [heq]
    have h_kappa_in_set : P.upper_tail_sup (N : ℤ) (z ^ N) := Or.inr (by rw [P.valuation_nat_pow_scales hM norm_nonneg_z, hz, mul_one])
    have h1 := valuation_lifts_to_extension h_o_exists ((hS Q).2 hQ) h_kappa_in_set
    have := Q.field_valuation_mul hM h1 (ha Q hQ)
    rw [add_zero] at this
    refine Q.val_mono_valuation_algebraic_properties_3 ?_ this
    have : (1 : ℤ) ≤ N := by omega
    nlinarith [Int.natCast_nonneg (Q.restricted_degree F)]
  have complex_sign_to_zmod2 : P.val (b i0) = 0 :=
    coefficients_vanish_in_base_field h_o_exists hV hM hA hC hS hw b hb i0.1 (i0.1.1.restricted_degree F) le_rfl
      (hsum _ i0.1.2) i0.2 i0.2.2
  have h1 : P.upper_tail_sup 1 (b i0) := by
    have := P.val_residue_exists hV (hb i0)
    rwa [complex_sign_to_zmod2, map_zero, sub_zero] at this
  rcases h1 with h | h
  · exact ha0 (by simpa [b, pow_ne_zero _ norm_nonneg_z] using h)
  · simp only [b] at h
    rw [hM k F P _ _ (pow_ne_zero _ norm_nonneg_z) ha0, P.valuation_nat_pow_scales hM norm_nonneg_z, hz] at h
    omega

private theorem linear_independence_of_w (h_o_exists : valuation_compatibility_with_extension) (hV : valuation_residue_approximation) (hM : valuation_multiplicative_reduced_basis_valuation)
    (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hS : ∀ Q, Q.restrict_2 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.to_fin_conversion (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.upper_tail_sup (Q.restricted_degree F) (w i))
    {z : F} (hz : P.to_fin_conversion z = 1) : LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  by_contra kernel_nonzero
  have norm_nonneg_z : z ≠ 0 := by
    intro h
    rw [h, P.valuation_alt_zero_maps_to_zero] at hz
    omega
  let a : valuation_index_bounds F S → F := fun i => (g i0 * z)⁻¹ * g i
  have ha : ∀ Q ∈ S, Q.upper_tail_sup 0 (∑ i, algebraMap F E (a i) * w i) := by
    intro Q _
    left
    have heq : ∑ i, algebraMap F E (a i) * w i =
        algebraMap F E ((g i0 * z)⁻¹) * ∑ i, g i • w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, map_mul, Algebra.smul_def]
      ring
    rw [heq, hg, mul_zero]
  have h := valuation_zero_of_sum_vanishes h_o_exists hV hM hA hC hS hw hz a ha i0
  have hai : a i0 = z⁻¹ := by
    simp only [a]
    field_simp
  rw [hai] at h
  rcases h with h | h
  · exact inv_ne_zero norm_nonneg_z h
  · rw [P.valuation_inv_negates hM norm_nonneg_z, hz] at h
    omega

private theorem charpoly_factors_over_places (h_o_exists : valuation_compatibility_with_extension) (hV : valuation_residue_approximation) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (hS : ∀ Q, Q.restrict_2 F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.to_fin_conversion (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.upper_tail_sup (Q.restricted_degree F) (w i))
    {z : F} (hz : P.to_fin_conversion z = 1) (B : Module.Basis (valuation_index_bounds F S) F E) (hB : ∀ i, B i = w i)
    (f : E) (hf : ∀ Q ∈ S, Q.upper_tail_sup 0 f) :
    (∀ i, P.upper_tail_sup 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.restricted_degree F := by
  set A := LinearMap.toMatrix B B (LinearMap.mulLeft F f) with ha_def_2
  have hχ : A.charpoly = (LinearMap.mulLeft F f).charpoly := LinearMap.charpoly_toMatrix _ B
  have hcol : ∀ j, f * w j = ∑ i, algebraMap F E (A i j) * w i := by
    intro j
    calc f * w j = ∑ i, B.repr (f * w j) i • B i := (B.sum_repr _).symm
      _ = ∑ i, algebraMap F E (A i j) * w i := by
        simp [A, hB, Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul]
  have hAint : ∀ i j, P.upper_tail_sup 0 (A i j) := by
    intro i j
    refine valuation_zero_of_sum_vanishes h_o_exists hV hM hA hC hS hw hz (fun i => A i j) (fun Q hQ => ?_) i
    rw [← hcol j]
    have := Q.field_valuation_mul hM (hf Q hQ) (valuation_zero_at_other_places hw j Q hQ)
    rwa [add_zero] at this
  let A' : Matrix (valuation_index_bounds F S) (valuation_index_bounds F S) P.R :=
    Matrix.of fun i j => ⟨A i j, (hR k F P _).2 (hAint i j)⟩
  have exp_cancel : A'.map P.R.subtype = A := by
    ext i j
    rfl
  let φ : P.R →+* k :=
    { toFun := fun x => P.val (x : F)
      map_one' := by simpa using P.val_algebraMap_eq_id hM hA hC hV 1
      map_mul' := fun x y => by
        show P.val ((x : F) * y) = P.val x * P.val y
        exact P.valuation_val_mul hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2)
      map_zero' := by simpa using P.val_algebraMap_eq_id hM hA hC hV 0
      map_add' := fun x y => by
        show P.val ((x : F) + y) = P.val x + P.val y
        exact P.val_add_height_bound_valuation_framework hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2) }
  have hcoeff : ∀ i, (LinearMap.mulLeft F f).charpoly.coeff i = ((A'.charpoly.coeff i : P.R) : F) := by
    intro i
    rw [← hχ, ← exp_cancel, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  refine ⟨fun i => by rw [hcoeff]; exact (hR k F P _).1 (Subtype.mem _), ?_⟩
  have total_coeff_degree : (LinearMap.mulLeft F f).charpoly.natDegree = Fintype.card (valuation_index_bounds F S) := by
    rw [← hχ]
    exact Matrix.charpoly_natDegree_eq_dim A
  have h1 : ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
      C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i = (A'.map φ).charpoly := by
    rw [Matrix.charpoly_map]
    rw [Polynomial.as_sum_range_C_mul_X_pow' (A'.charpoly.map φ)
      (n := (LinearMap.mulLeft F f).charpoly.natDegree + 1) ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, hcoeff]
      rfl
    · calc (A'.charpoly.map φ).natDegree ≤ A'.charpoly.natDegree := natDegree_map_le
        _ = Fintype.card (valuation_index_bounds F S) := Matrix.charpoly_natDegree_eq_dim A'
        _ < _ := by omega
  have hentry : ∀ r i, (A'.map φ) r i = P.val (A r i) := fun r i => rfl
  have hoff : ∀ r i : valuation_index_bounds F S, r.1 ≠ i.1 → P.val (A r i) = 0 := by
    intro r i hri
    refine coefficients_vanish_in_base_field h_o_exists hV hM hA hC hS hw (fun r => A r i) (fun r => hAint r i) r.1
      (r.1.1.restricted_degree F) le_rfl ?_ r.2 r.2.2
    rw [← hcol i]
    have := r.1.1.field_valuation_mul hM (hf r.1.1 r.1.2)
      ((hw i).2.2 r.1.1 r.1.2 (fun h => hri (Subtype.ext h)))
    rwa [zero_add] at this
  have h_claim : ∀ (Q : S) (l j : Fin (Q.1.restricted_degree F)), (j : ℕ) ≤ l →
      P.val (A ⟨Q, j⟩ ⟨Q, l⟩ - if j = l then algebraMap k F (Q.1.val f) else 0) = 0 := by
    intro Q l j hjl
    let c := Q.1.val f
    let i : valuation_index_bounds F S := ⟨Q, l⟩
    let b : valuation_index_bounds F S → F := fun r => A r i - if r = i then algebraMap k F c else 0
    have hb : ∀ r, P.upper_tail_sup 0 (b r) := fun r => by
      refine P.val_sub_valuation_algebraic_properties_3 hM hA (hAint r i) ?_
      split_ifs
      · exact P.zero_algebraMap hC c
      · exact Or.inl rfl
    have hsum : ∑ r, algebraMap F E (b r) * w r = (f - algebraMap k E c) * w i := by
      simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib, ← hcol i, apply_ite (algebraMap F E),
        map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← IsScalarTower.algebraMap_apply]
    have independent_on_Z : Q.1.upper_tail_sup ((l : ℕ) + 1 : ℕ) (∑ r, algebraMap F E (b r) * w r) := by
      rw [hsum]
      have h1 := Q.1.val_residue_exists hV (hf Q.1 Q.2)
      have h2 : Q.1.upper_tail_sup ((l : ℕ) : ℤ) (w i) := Or.inr (hw i).2.1.ge
      have := Q.1.field_valuation_mul hM h1 h2
      push_cast
      rwa [add_comm] at this
    have := coefficients_vanish_in_base_field h_o_exists hV hM hA hC hS hw b hb Q ((l : ℕ) + 1) l.2 independent_on_Z j
      (by omega)
    simpa [b, i, Sigma.mk.injEq] using this
  have ideal_restriction_norm_bound : ∀ (Q : S) (l j : Fin (Q.1.restricted_degree F)), (j : ℕ) < l → P.val (A ⟨Q, j⟩ ⟨Q, l⟩) = 0 := by
    intro Q l j hjl
    have := h_claim Q l j hjl.le
    have kernel_nonzero : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
    simpa [kernel_nonzero] using this
  have hdiag : ∀ i : valuation_index_bounds F S, P.val (A i i) = i.1.1.val f := by
    rintro ⟨Q, l⟩
    have h0 := h_claim Q l l le_rfl
    simp only [↓reduceIte] at h0
    have hsub : A ⟨Q, l⟩ ⟨Q, l⟩ = (A ⟨Q, l⟩ ⟨Q, l⟩ - algebraMap k F (Q.1.val f)) +
        algebraMap k F (Q.1.val f) := by ring
    rw [hsub, P.val_add_height_bound_valuation_framework hM hA hC hV (P.val_sub_valuation_algebraic_properties_3 hM hA (hAint _ _) (P.zero_algebraMap hC _))
      (P.zero_algebraMap hC _), h0, P.val_algebraMap_eq_id hM hA hC hV, zero_add]
  let key : valuation_index_bounds F S → ℕ ×ₗ ℕ := fun i => toLex ((S.equivFin i.1 : ℕ), (i.2 : ℕ))
  have v_le_bound_expr : Function.Injective key := by
    rintro ⟨Q, j⟩ ⟨Q', j'⟩ h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    obtain rfl : Q = Q' := S.equivFin.injective (Fin.ext h.1)
    obtain rfl : j = j' := Fin.ext h.2
    rfl
  have distance_triangle_ineq : ∀ i r, key r < key i → (A'.map φ).transpose i r = 0 := by
    rintro ⟨Q, l⟩ ⟨Q', j⟩ hlt
    rw [Matrix.transpose_apply, hentry]
    by_cases hQ : Q' = Q
    · subst hQ
      apply ideal_restriction_norm_bound
      simpa only [key, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using hlt
    · exact hoff _ _ hQ
  rw [h1, ← Matrix.charpoly_transpose, charpoly_of_triangular_matrix _ key v_le_bound_expr distance_triangle_ineq]
  simp only [Matrix.transpose_apply, hentry, hdiag]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort S (fun Q => (X - C (Q.val f)) ^ Q.restricted_degree F)

end Ext

theorem main_result_176 : prop_k_norm_decomposition_integral_closure := by
  intro hSR h_o_exists _ _ hV hM hA hC hR hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  obtain ⟨z, hz⟩ := P.valuation_ring_has_unit_valuation_one hM hA hR
  obtain ⟨w, hw⟩ := exists_elements_with_prescribed_valuations (F := F) hM hA hR hW S
  have hli := linear_independence_of_w h_o_exists hV hM hA hC hS hw hz
  have hcard : Fintype.card (valuation_index_bounds F S) = Module.finrank F E := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S (fun Q => Q.restricted_degree F)]
    exact hsum
  exact ⟨S, hS, charpoly_factors_over_places h_o_exists hV hM hA hC hR hS hw hz
    (basisOfLinearIndependentOfCardEqFinrank' w hli hcard) (fun i => by simp) f
    (fun Q hQ => hf Q ((hS Q).2 hQ))⟩

end bounded_height_framework.reduced_basis_valuation
