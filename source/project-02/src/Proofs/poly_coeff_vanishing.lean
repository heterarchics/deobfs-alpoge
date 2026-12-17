import Proofs.valuation_deriv_axioms

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open IntermediateField Polynomial
open scoped NNReal Classical

namespace derivation_coefficient_vanishing

section step_function_structure_matrix_step_filtration_foundations
variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem valuation_zero_at_zero_valuation_residue_field_approximation (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) : P.val 0 = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.val
  split_ifs with h
  · have hs := Classical.choose_spec h
    by_contra kernel_nonzero
    rcases hs with hs | hs
    · rw [zero_sub, neg_eq_zero] at hs
      exact kernel_nonzero ((algebraMap k F).injective (hs.trans (map_zero _).symm))
    · rw [zero_sub, ← map_neg] at hs
      have h2 := group_action_orbit_separation.trivial_on_base k F P _ (neg_ne_zero.mpr kernel_nonzero)
      omega
  · rfl

theorem z_adic_remainder_of_zero (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (z : F) : ∀ n, P.reduced_power z 0 n = 0
  | 0 => by simp [valuation_subring_data_reduced_basis_valuation.reduced_power]
  | n + 1 => by simp [valuation_subring_data_reduced_basis_valuation.reduced_power, z_adic_remainder_of_zero group_action_orbit_separation P z n, valuation_zero_at_zero_valuation_residue_field_approximation group_action_orbit_separation P]

theorem zero_index_eq_zero (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (z : F) (i : ℤ) : P.basis_enum z i 0 = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum
  split_ifs
  · rfl
  · rw [z_adic_remainder_of_zero group_action_orbit_separation P z, valuation_zero_at_zero_valuation_residue_field_approximation group_action_orbit_separation P]

theorem coeff_eq_zero_of_degree_lt_derivation_coefficient_vanishing_3 (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) {f : F} {n : ℤ}
    (hf : P.upper_tail_sup n f) {i : ℤ} (hi : i < n) : P.basis_enum z i f = 0 := by
  by_cases h0 : f = 0
  · subst h0; exact zero_index_eq_zero group_action_orbit_separation P z i
  · rcases hf with h | h
    · exact absurd h h0
    · exact (group_action_orbit_separation.coeff_nonvanishing k F P z f hz h0).1 i (by omega)

theorem of_vanishing_below (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) {f : F} {n : ℤ}
    (h : ∀ i < n, P.basis_enum z i f = 0) : P.upper_tail_sup n f := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right
    by_contra hlt
    push_neg at hlt
    exact (group_action_orbit_separation.coeff_nonvanishing k F P z f hz h0).2 (h _ hlt)

theorem coeff_of_trunc_eq_coeff_map (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (f : F) (i : ℤ) :
    (P.transition_sum_vanishes z f).coeff i = P.basis_enum z i f := by
  have support_is_pwo : (Function.support fun i => P.basis_enum z i f).IsPWO := by
    by_cases h0 : f = 0
    · subst h0; simp [zero_index_eq_zero group_action_orbit_separation P z]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.to_fin_conversion f, fun i hi => ?_⟩)
      by_contra h
      exact hi ((group_action_orbit_separation.coeff_nonvanishing k F P z f hz h0).1 i (not_le.mp h))
  unfold valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes
  rw [dif_pos support_is_pwo]

theorem coeff_function_sub_mul (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (f g : F) (c : k)
    (i : ℤ) : P.basis_enum z i (f - algebraMap k F c * g) = P.basis_enum z i f - c * P.basis_enum z i g := by
  obtain ⟨φ, hφ, -⟩ := group_action_orbit_separation.uniformizer_embedding_laurent_2 k F P z hz
  have hs : ∀ x : LaurentSeries k, (algebraMap k (LaurentSeries k) c * x).coeff i = c * x.coeff i := fun x => by
    simp [HahnSeries.algebraMap_apply']
  rw [← coeff_of_trunc_eq_coeff_map group_action_orbit_separation P hz, ← hφ, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, hs, hφ, hφ,
    coeff_of_trunc_eq_coeff_map group_action_orbit_separation P hz, coeff_of_trunc_eq_coeff_map group_action_orbit_separation P hz]

end step_function_structure_matrix_step_filtration_foundations

theorem derivation_inv {Ω : Type} [Field Ω] (d : Derivation ℤ Ω Ω) (x : Ω) : d x⁻¹ = -(x⁻¹ ^ 2 * d x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]

def finsupp_comap_index {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω) (d : Derivation ℤ Ω Ω)
    (h : ∀ x ∈ N, d x ∈ N) : Derivation ℤ N N :=
  Derivation.mk'
    { toFun := fun x => ⟨d x, h x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun n x => Subtype.ext (by simp) }
    fun x y => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul])

theorem derivation_restrict_coe {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω)
    (d : Derivation ℤ Ω Ω) (h : ∀ x ∈ N, d x ∈ N) (x : N) : (finsupp_comap_index N d h x : Ω) = d x := rfl

noncomputable def derivation_pullback {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') : Derivation ℤ L L :=
  Derivation.mk'
    { toFun := fun c => Classical.choose (h c)
      map_add' := fun x y => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have e2 := (Classical.choose_spec (h y)).symm
        have eval_one_neg_three_sum_twelve := (Classical.choose_spec (h (x + y))).symm
        rw [eval_one_neg_three_sum_twelve]; simp only [e1, e2, map_add])
      map_smul' := fun n x => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have eval_one_neg_three_sum_twelve := (Classical.choose_spec (h (n • x))).symm
        rw [eval_one_neg_three_sum_twelve]; simp only [RingHom.id_apply, e1, map_zsmul]) }
    fun x y => (algebraMap L Ω).injective (by
      have e1 := (Classical.choose_spec (h x)).symm
      have e2 := (Classical.choose_spec (h y)).symm
      have eval_one_neg_three_sum_twelve := (Classical.choose_spec (h (x * y))).symm
      show algebraMap L Ω (Classical.choose (h (x * y))) =
        algebraMap L Ω (x • Classical.choose (h y) + y • Classical.choose (h x))
      rw [eval_one_neg_three_sum_twelve]; simp only [e1, e2, map_add, map_mul, smul_eq_mul, Derivation.leibniz])

theorem derivation_pullback_coe {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') (c : L) :
    algebraMap L Ω (derivation_pullback d h c) = d (algebraMap L Ω c) := (Classical.choose_spec (h c)).symm

theorem upper_range_set_is_closed {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : transcendental_extension_setup L t)
    (d : Derivation ℤ Ω Ω) (tower_degree_lower_bound : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c')
    (N : IntermediateField L⟮t⟯ Ω) (ht : d t ∈ N) : ∀ x ∈ N, d x ∈ N := by
  haveI := hB.char
  have hsub : ∀ y : Ω, y ∈ L⟮t⟯ → y ∈ N := fun y hy => N.algebraMap_mem ⟨y, hy⟩
  let T : Subfield Ω :=
    { carrier := {x | x ∈ N ∧ d x ∈ N}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
      one_mem' := ⟨one_mem N, by rw [Derivation.map_one_eq_zero]; exact zero_mem N⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      zero_mem' := ⟨zero_mem N, by rw [map_zero]; exact zero_mem N⟩
      neg_mem' := fun {x} hx => ⟨neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2⟩
      inv_mem' := fun x hx => ⟨inv_mem hx.1, by
        rw [derivation_inv d x]
        exact neg_mem (mul_mem (pow_mem (inv_mem hx.1) 2) hx.2)⟩ }
  have h_le_smul_symm : ∀ c : L, algebraMap L Ω c ∈ T := fun c => by
    obtain ⟨c', hc'⟩ := tower_degree_lower_bound c
    exact ⟨hsub _ (IntermediateField.algebraMap_mem _ c), by
      rw [hc']; exact hsub _ (IntermediateField.algebraMap_mem _ c')⟩
  have hle : L⟮t⟯ ≤ T.toIntermediateField h_le_smul_symm :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨hsub _ (IntermediateField.mem_adjoin_simple_self L t), ht⟩
  have h1 : ∀ y ∈ L⟮t⟯, d y ∈ N := fun y hy => (hle hy).2
  intro x hx
  have key : ∀ p : (L⟮t⟯)[X], d (aeval x p) - aeval x (derivative p) * d x ∈ N := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : d (aeval x (p + q)) - aeval x (derivative (p + q)) * d x =
          (d (aeval x p) - aeval x (derivative p) * d x) + (d (aeval x q) - aeval x (derivative q) * d x) := by
        simp only [map_add, Polynomial.derivative_add]; ring
      rw [e]; exact add_mem hp hq
    | monomial n a =>
      have e : d (aeval x (monomial n a)) - aeval x (derivative (monomial n a)) * d x =
          x ^ n * d (algebraMap L⟮t⟯ Ω a) := by
        rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
          Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
        ring
      rw [e]; exact mul_mem (pow_mem hx n) (h1 _ a.2)
  have halg : IsIntegral L⟮t⟯ x := (hB.alg.isAlgebraic x).isIntegral
  haveI : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have hsep : (minpoly L⟮t⟯ x).Separable := (minpoly.irreducible halg).separable
  have h0 := key (minpoly L⟮t⟯ x)
  rw [minpoly.aeval, map_zero, zero_sub] at h0
  have kernel_nonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval L⟮t⟯ x)
  have hmem : aeval x (derivative (minpoly L⟮t⟯ x)) ∈ N := by
    have := Polynomial.aeval_algebraMap_apply Ω (⟨x, hx⟩ : N) (derivative (minpoly L⟮t⟯ x))
    rw [show algebraMap N Ω ⟨x, hx⟩ = x from rfl] at this
    rw [this]; exact SetLike.coe_mem _
  have := mul_mem (inv_mem hmem) (neg_mem h0)
  rwa [neg_neg, ← mul_assoc, inv_mul_cancel₀ kernel_nonzero, one_mul] at this

end derivation_coefficient_vanishing

set_option maxHeartbeats 2000000 in
open derivation_coefficient_vanishing in
theorem main_prop_chain_result_lattice_reduction_core : prop_hypothesis_chain_three_short := by
  intro group_action_orbit_separation dominates_level L Ω _ _ _ t hB b d u tower_degree_lower_bound hu0 hu1 hdu
  have diophantine_approximation_property_matrix_quadratic_form_bounds := dominates_level.mean L Ω t hB
  haveI := hB.char
  have core : ∀ c : Ω, b.1 (d c) ≤ b.1 c ∧ ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → c ≠ 0 →
      ∃ ρ : ℚ, neg_log (b.1 c) = ρ * neg_log (b.1 u) ∧ b.1 (d c / c - ρ) < 1) := by
    intro c
    obtain ⟨N, -, hs, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.level ⟨⊥, inferInstance⟩ {d t, u, c}
    have hdt : d t ∈ N.1 := hs _ (by simp)
    have hu : u ∈ N.1 := hs _ (by simp)
    have hc : c ∈ N.1 := hs _ (by simp)
    have hst := upper_range_set_is_closed hB d tower_degree_lower_bound N.1 hdt
    obtain ⟨h_separation_3, π, -, -, hlg, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
    obtain ⟨hunit, -, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies N b
    letI := h_separation_3
    set P := π b with hP
    obtain ⟨z, hz⟩ := group_action_orbit_separation.h_val_surjective L N.1 P
    set a := finsupp_comap_index N.1 d hst with ha
    set bL := derivation_pullback d tower_degree_lower_bound with hbL
    have hcomp : ∀ c : L, a (algebraMap L N.1 c) = algebraMap L N.1 (bL c) := fun c =>
      Subtype.ext ((derivation_pullback_coe d tower_degree_lower_bound c).symm)
    obtain ⟨-, group_convolution_form⟩ := group_action_orbit_separation.h_derivation_coeff_formula L N.1 P z a bL hz hcomp
    have h_exp_representation : ∀ y : N.1, y ≠ 0 → (b.1 (y : Ω) : ℝ) = Real.exp (-(P.to_fin_conversion y * b.stdBasis_x N)) := by
      intro y hy
      have hpos : (0 : ℝ) < b.1 (y : Ω) := by
        have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
        exact_mod_cast pos_iff_ne_zero.mpr this
      have h := hlg b y
      unfold neg_log at h
      rw [← Real.exp_log hpos]
      congr 1
      linarith
    have pair_disc_le_equals_opaque_height_property : ∀ y y' : N.1, y' ≠ 0 → P.upper_tail_sup (P.to_fin_conversion y') y → b.1 (y : Ω) ≤ b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]; simp
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_le_coe, h_exp_representation y hy, h_exp_representation y' hy', Real.exp_le_exp]
          have : (P.to_fin_conversion y' : ℝ) ≤ P.to_fin_conversion y := by exact_mod_cast h
          nlinarith
    have tail_sup_bound : ∀ y y' : N.1, y' ≠ 0 → P.upper_tail_sup (P.to_fin_conversion y' + 1) y → b.1 (y : Ω) < b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]
        have : b.1 (y' : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy' (Subtype.ext h))
        simpa using pos_iff_ne_zero.mpr this
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_lt_coe, h_exp_representation y hy, h_exp_representation y' hy', Real.exp_lt_exp]
          have : (P.to_fin_conversion y' : ℝ) + 1 ≤ P.to_fin_conversion y := by exact_mod_cast h
          nlinarith
    have upper_tail_sup_cond : ∀ y y' : N.1, y' ≠ 0 → b.1 (y : Ω) ≤ b.1 (y' : Ω) → P.upper_tail_sup (P.to_fin_conversion y') y := by
      intro y y' hy' h
      by_cases hy : y = 0
      · exact Or.inl hy
      · right
        rw [← NNReal.coe_le_coe, h_exp_representation y hy, h_exp_representation y' hy', Real.exp_le_exp] at h
        have : (P.to_fin_conversion y' : ℝ) ≤ P.to_fin_conversion y := by nlinarith
        exact_mod_cast this
    set h_indep_pair_7 : N.1 := ⟨u, hu⟩ with h_is_unit_7
    have h_ne_zero_5 : h_indep_pair_7 ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
    set e := P.to_fin_conversion h_indep_pair_7 with he
    have he1 : 1 ≤ e := by
      have h := NNReal.coe_lt_coe.mpr hu1
      rw [show (u : Ω) = (h_indep_pair_7 : Ω) from rfl, h_exp_representation h_indep_pair_7 h_ne_zero_5, NNReal.coe_one, ← Real.exp_zero, Real.exp_lt_exp] at h
      by_contra hh
      have : (e : ℝ) ≤ 0 := by exact_mod_cast (by omega : e ≤ 0)
      nlinarith
    have hau : P.upper_tail_sup e (a h_indep_pair_7) := upper_tail_sup_cond (a h_indep_pair_7) h_indep_pair_7 h_ne_zero_5 hdu
    have upper_tail_sup_2 : P.upper_tail_sup e h_indep_pair_7 := Or.inr le_rfl
    have hce : P.basis_enum z e h_indep_pair_7 ≠ 0 := (group_action_orbit_separation.coeff_nonvanishing L N.1 P z h_indep_pair_7 hz h_ne_zero_5).2
    have h_cast_ne_zero : (e : L) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have coordinate_satisfies_H : P.upper_tail_sup 1 (a z) := by
      by_contra hcon
      have h_a_ne_zero_2 : a z ≠ 0 := fun h => hcon (Or.inl h)
      have hm : P.to_fin_conversion (a z) ≤ 0 := by
        by_contra h'; exact hcon (Or.inr (by omega))
      set m := P.to_fin_conversion (a z) with hm'
      have h := group_convolution_form h_indep_pair_7 (e + m - 1)
      rw [show e + m - 1 + 1 - P.to_fin_conversion h_indep_pair_7 = m by omega, Finset.Icc_self, Finset.sum_singleton,
        show e + m - 1 - m + 1 = e by ring, coeff_eq_zero_of_degree_lt_derivation_coefficient_vanishing_3 group_action_orbit_separation P hz hau (by omega : e + m - 1 < e),
        coeff_eq_zero_of_degree_lt_derivation_coefficient_vanishing_3 group_action_orbit_separation P hz upper_tail_sup_2 (by omega : e + m - 1 < e), map_zero, zero_add] at h
      have preservation : P.basis_enum z m (a z) ≠ 0 := (group_action_orbit_separation.coeff_nonvanishing L N.1 P z (a z) hz h_a_ne_zero_2).2
      exact mul_ne_zero (mul_ne_zero preservation h_cast_ne_zero) hce h.symm
    have upper_tail_sup_bound : ∀ y : N.1, y ≠ 0 → P.upper_tail_sup (P.to_fin_conversion y) (a y) := by
      intro y hy
      by_contra hcon
      have h_ay_ne_zero : a y ≠ 0 := fun h => hcon (Or.inl h)
      have hlt : P.to_fin_conversion (a y) < P.to_fin_conversion y := by
        by_contra h'; exact hcon (Or.inr (by omega))
      have h := (group_action_orbit_separation.coeff_nonvanishing L N.1 P z (a y) hz h_ay_ne_zero).2
      apply h
      rw [group_convolution_form y, coeff_eq_zero_of_degree_lt_derivation_coefficient_vanishing_3 group_action_orbit_separation P hz (Or.inr le_rfl : P.upper_tail_sup (P.to_fin_conversion y) y) hlt, map_zero, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases h_z_prop : a z = 0
      · rw [h_z_prop, zero_index_eq_zero group_action_orbit_separation P z, zero_mul, zero_mul]
      · rcases coordinate_satisfies_H with h1 | h1
        · exact absurd h1 h_z_prop
        · rw [Finset.mem_Icc] at hj; omega
    refine ⟨?_, fun h0 h1 hc0 => ?_⟩
    · by_cases hc0 : c = 0
      · simp [hc0]
      · have hy : (⟨c, hc⟩ : N.1) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
        exact pair_disc_le_equals_opaque_height_property (a ⟨c, hc⟩) ⟨c, hc⟩ hy (upper_tail_sup_bound _ hy)
    · have h_bl_zero : ∀ x, bL x = 0 := fun x => (algebraMap L Ω).injective (by
        rw [map_zero, hbL, derivation_pullback_coe, h0])
      have haU : a h_indep_pair_7 = h_indep_pair_7 := Subtype.ext h1
      have h_a_ne_zero_2 : a z ≠ 0 := by
        intro norm_nonneg_z
        have h := group_convolution_form h_indep_pair_7 e
        rw [haU, h_bl_zero, zero_add, Finset.sum_eq_zero (fun j _ => by rw [norm_nonneg_z, zero_index_eq_zero group_action_orbit_separation P z, zero_mul, zero_mul])]
          at h
        exact hce h
      have hm1 : P.to_fin_conversion (a z) = 1 := by
        rcases coordinate_satisfies_H with h | h
        · exact absurd h h_a_ne_zero_2
        · by_contra kernel_nonzero
          have h2 := group_convolution_form h_indep_pair_7 e
          rw [haU, h_bl_zero, zero_add, Finset.Icc_eq_empty (by omega), Finset.sum_empty] at h2
          exact hce h2
      have hγ : P.basis_enum z 1 (a z) * (e : L) = 1 := by
        have h2 := group_convolution_form h_indep_pair_7 e
        rw [haU, h_bl_zero, zero_add, hm1, show e + 1 - P.to_fin_conversion h_indep_pair_7 = 1 by omega, Finset.Icc_self, Finset.sum_singleton,
          show e - 1 + 1 = e by ring] at h2
        have : P.basis_enum z e h_indep_pair_7 * (P.basis_enum z 1 (a z) * (e : L)) = P.basis_enum z e h_indep_pair_7 * 1 := by
          rw [mul_one]; nth_rewrite 2 [h2]; ring
        exact mul_left_cancel₀ hce this
      set y : N.1 := ⟨c, hc⟩ with hy'
      have hy : y ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
      set r := P.to_fin_conversion y with hr
      refine ⟨(r : ℚ) / e, ?_, ?_⟩
      · rw [show (c : Ω) = (y : Ω) from rfl, show (u : Ω) = (h_indep_pair_7 : Ω) from rfl, hlg b y, hlg b h_indep_pair_7]
        have : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
        field_simp
        try ring
      · set ρ : ℚ := (r : ℚ) / e with hρ
        set g : N.1 := a y - algebraMap L N.1 (ρ : L) * y with hg
        have h_rho_2 : (ρ : L) = (r : L) / (e : L) := by rw [hρ]; push_cast; ring
        have hcg : ∀ i < r + 1, P.basis_enum z i g = 0 := by
          intro i hi
          rw [hg, coeff_function_sub_mul group_action_orbit_separation P hz]
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hi) with hi | hi
          · rw [coeff_eq_zero_of_degree_lt_derivation_coefficient_vanishing_3 group_action_orbit_separation P hz (upper_tail_sup_bound y hy) hi, coeff_eq_zero_of_degree_lt_derivation_coefficient_vanishing_3 group_action_orbit_separation P hz (Or.inr le_rfl : P.upper_tail_sup r y) hi, mul_zero,
              sub_zero]
          · subst hi
            rw [group_convolution_form y, h_bl_zero, zero_add, hm1, show P.to_fin_conversion y + 1 - P.to_fin_conversion y = 1 by ring, Finset.Icc_self,
              Finset.sum_singleton, show P.to_fin_conversion y - 1 + 1 = P.to_fin_conversion y by ring, h_rho_2,
              eq_inv_of_mul_eq_one_left hγ]
            field_simp
            ring
        have hgb : b.1 (g : Ω) < b.1 (y : Ω) := tail_sup_bound g y hy (of_vanishing_below group_action_orbit_separation P hz hcg)
        have alg_elem_in_bot_over_alg_closed : (g : Ω) = d c - (ρ : Ω) * c := by
          rw [hg, ← map_ratCast (algebraMap L Ω)]
          rfl
        have : d c / c - (ρ : Ω) = (d c - (ρ : Ω) * c) / c := by field_simp
        rw [this, map_div₀, ← alg_elem_in_bot_over_alg_closed]
        have hpos : 0 < b.1 (y : Ω) := by
          have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
          exact pos_iff_ne_zero.mpr this
        exact (div_lt_one hpos).mpr hgb
  exact ⟨fun c => (core c).1, fun h0 h1 c hc => (core c).2 h0 h1 hc⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
