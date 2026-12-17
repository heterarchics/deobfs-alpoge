import Proofs.valuation_integral_lift

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_ring_lifting_residue
open IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem rational_polynomial_clear_denominators_transcendental_element_existence {t : L} (ht : Transcendental K t) {ι : Type} (s : Finset ι) (a : ι → K⟮t⟯) :
    ∃ D : K[X], D ≠ 0 ∧ ∀ i ∈ s, ∃ q : K[X], aeval t q = algebraMap K⟮t⟯ L (a i) * aeval t D := by
  classical
  obtain ⟨_, _, _, _, e⟩ := valuation_derivation_degree.V.transcendental_fraction_ring_extension (k := K) (F := L) ht
  obtain ⟨⟨D, hD⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K[X]) (s.image a)
  refine ⟨D, nonZeroDivisors.ne_zero hD, fun i hi => ?_⟩
  obtain ⟨q, hq⟩ := h (a i) (Finset.mem_image_of_mem a hi)
  refine ⟨q, ?_⟩
  have := congrArg (algebraMap K⟮t⟯ L) hq
  rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, e, e] at this
  rw [this, mul_comm]

theorem red_sum_integral (V : lifted_valuation L W) {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ V.V) :
    (∑ i ∈ s, f i) ∈ V.V ∧ V.subgroup_map (∑ i ∈ s, f i) = ∑ i ∈ s, V.subgroup_map (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, V.extend_valuation_zero⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h0 h1, by rw [V.cast_zmod_add h0 h1, h2]⟩

theorem value_group_pow_injective {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u w : Γ} {n : ℕ} (hn : n ≠ 0)
    (h : u ^ n = w ^ n) : u = w := by
  rcases lt_trichotomy u w with h' | h' | h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne
  · exact h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne'

theorem valuation_ratio_implies_algebraic_value [IsAlgClosed K] (V : lifted_valuation L W) {x : L} (x0 : x ≠ 0) {ci multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : K} (hci : ci ≠ 0) {i j : ℕ}
    (hij : j < i) (h : V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ i =
      V.V.valuation (algebraMap K L multilinear_expansion_multilinear_expansion_and_weighted_bounds_2) * V.V.valuation x ^ j) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = j + (m + 1) := ⟨i - j - 1, by omega⟩
  have hx : V.V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 x0
  have ci_bound : V.V.valuation (algebraMap K L ci) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hci)
  rw [pow_add] at h
  have h' : (V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ (m + 1)) * V.V.valuation x ^ j =
      V.V.valuation (algebraMap K L multilinear_expansion_multilinear_expansion_and_weighted_bounds_2) * V.V.valuation x ^ j := by
    rw [← h, mul_assoc, mul_comm (V.V.valuation x ^ (m + 1))]
  have h2 := mul_right_cancel₀ (pow_ne_zero j hx) h'
  have h3 : V.V.valuation x ^ (m + 1) = V.V.valuation (algebraMap K L multilinear_expansion_multilinear_expansion_and_weighted_bounds_2) / V.V.valuation (algebraMap K L ci) :=
    eq_div_of_mul_eq ci_bound (by rw [mul_comm]; exact h2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 / ci) (Nat.succ_pos m)
  refine ⟨b, value_group_pow_injective (Nat.succ_ne_zero m) ?_⟩
  rw [h3, ← map_pow, ← map_pow, hb, map_div₀, map_div₀]

theorem gen_element_of_index_schanuel_main_existence [IsAlgClosed K] [valuation_derivation_degree.V.transcendence_cone_data K L] [IsAlgClosed (ResidueField W)] (V : lifted_valuation L W) (x : L) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := V.sigma_tendsto_at_top
  have pred_trace := integral_implies_transcendental_over_K V ht
  have := valuation_derivation_degree.V.transcendental_finite_dimensional_valuation_derivation_degree pred_trace
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) x
  obtain ⟨D, hD, hq⟩ := rational_polynomial_clear_denominators_transcendental_element_existence pred_trace (Finset.range (p.natDegree + 1)) (fun i => p.coeff i)
  choose! q hq using hq
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), aeval t (q i) * x ^ i = 0 := by
    calc _ = ∑ i ∈ Finset.range (p.natDegree + 1), aeval t D * (p.coeff i • x ^ i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, ← aeval_eq_sum_range, hpx, mul_zero]
  have kernel_nonzero : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i ≠ 0 → aeval t (q i) * x ^ i ≠ 0 :=
    fun i hi hc => by
      rw [hq i hi]
      exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hc) fun e => pred_trace ⟨D, hD, e⟩) (pow_ne_zero _ x0)
  have complex_sign_to_zmod2 : ∀ i, aeval t (q i) * x ^ i ≠ 0 → ∃ c : K, c ≠ 0 ∧
      V.V.valuation (aeval t (q i) * x ^ i) = V.V.valuation (algebraMap K L c) * V.V.valuation x ^ i :=
    fun i h => by
      have zero_character_bounded_denominator : q i ≠ 0 := by rintro e; rw [e, map_zero, zero_mul] at h; exact h rfl
      obtain ⟨c, c0, hc, -⟩ := integral_poly_valuation_bound V ht (q i) zero_character_bounded_denominator
      exact ⟨c, c0, by rw [map_mul, map_pow, hc]⟩
  have hlm := Finset.self_mem_range_succ p.natDegree
  obtain ⟨choice_I2_lower_bound, hi1, hmax⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => V.V.valuation (aeval t (q i) * x ^ i)) ⟨_, hlm⟩
  have hlead := kernel_nonzero _ hlm (by rwa [coeff_natDegree, Ne, leadingCoeff_eq_zero])
  have h1 : aeval t (q choice_I2_lower_bound) * x ^ choice_I2_lower_bound ≠ 0 := fun e =>
    hlead ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hlm).trans (by rw [e, map_zero])) zero_le))
  obtain ⟨j, -, hji, index_bound⟩ : ∃ j ∈ Finset.range (p.natDegree + 1), j ≠ choice_I2_lower_bound ∧
      V.V.valuation (aeval t (q j) * x ^ j) = V.V.valuation (aeval t (q choice_I2_lower_bound) * x ^ choice_I2_lower_bound) := by
    by_contra! H
    have hlt : ∀ j ∈ (Finset.range (p.natDegree + 1)).erase choice_I2_lower_bound,
        V.V.valuation (aeval t (q j) * x ^ j) < V.V.valuation (aeval t (q choice_I2_lower_bound) * x ^ choice_I2_lower_bound) := fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (H j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hl := Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h1) hlt
    have e2 := congrArg V.V.valuation hsum
    rw [← Finset.add_sum_erase _ _ hi1, Valuation.map_add_eq_of_lt_left _ hl, map_zero] at e2
    exact (Valuation.ne_zero_iff _).2 h1 e2
  have hj0 : aeval t (q j) * x ^ j ≠ 0 := fun e => by
    rw [e, map_zero, eq_comm, Valuation.zero_iff] at index_bound; exact h1 index_bound
  obtain ⟨ci, h_ci_bound, hci⟩ := complex_sign_to_zmod2 choice_I2_lower_bound h1
  obtain ⟨multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, h_weighted_bounds, hcj⟩ := complex_sign_to_zmod2 j hj0
  rw [hci, hcj] at index_bound
  rcases lt_or_gt_of_ne hji with h | h
  · exact valuation_ratio_implies_algebraic_value V x0 h_ci_bound h index_bound.symm
  · exact valuation_ratio_implies_algebraic_value V x0 h_weighted_bounds h index_bound

theorem alg_indep_lift_from_residue [IsAlgClosed K] [valuation_derivation_degree.V.transcendence_cone_data K L] [IsAlgClosed (ResidueField W)] (V : lifted_valuation L W) {t : L}
    (ht : row_op_closed_property K V.V t) (s : Finset V.residue_field_of_lift)
    (hs : LinearIndependent (ResidueField W)⟮V.subgroup_map t⟯ fun i : s => (i : V.residue_field_of_lift))
    (l : V.residue_field_of_lift → L) (hl : ∀ y, l y ∈ V.V ∧ V.subgroup_map (l y) = y) : LinearIndependent K⟮t⟯ fun i : s => l i := by
  classical
  have pred_trace := integral_implies_transcendental_over_K V ht
  have hτ := (integral_iff_transcendental_residue V t).1 ht
  rw [linearIndependent_iff'] at hs ⊢
  intro s' g hg i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  by_contra hg0
  obtain ⟨D, hD, hq⟩ := rational_polynomial_clear_denominators_transcendental_element_existence pred_trace s' g
  choose! q hq using hq
  have hrel : ∑ i ∈ s', aeval t (q i) * l i = 0 := by
    calc _ = ∑ i ∈ s', aeval t D * (g i • l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, hg, mul_zero]
  have zero_character_bounded_denominator : q i0 ≠ 0 := fun e => by
    have := hq i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    rw [e, map_zero, eq_comm] at this
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hg0) (fun e => pred_trace ⟨D, hD, e⟩) this
  obtain ⟨c, -, p, hp, choice_I2_lower_bound, hi1, n, hn⟩ := polynomial_content_factorization_quadratic_adjoin_valuation (W := W) s' q ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, zero_character_bounded_denominator⟩
  have hmem : ∀ i ∈ s', aeval t ((p i).map W.subtype) * l i ∈ V.V := fun i _ =>
    mul_mem (red_commutes_with_aeval V ht.1 (p i)).1 (hl i).1
  have h_alg_extension_eq : ∑ i ∈ s', aeval t ((p i).map W.subtype) * l i = 0 := by
    calc _ = ∑ i ∈ s', algebraMap K L c⁻¹ * (aeval t (q i) * l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hp i hi, map_mul, aeval_C, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hrel, mul_zero]
  have h_main_bound_4 := (red_sum_integral V s' _ hmem).2
  rw [h_alg_extension_eq, V.extend_valuation_zero] at h_main_bound_4
  have h0 : ∑ i ∈ s', aeval (AdjoinSimple.gen (ResidueField W) (V.subgroup_map t)) ((p i).map (residue W)) •
      (i : V.residue_field_of_lift) = 0 := by
    rw [h_main_bound_4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [V.cast_zmod_mul (red_commutes_with_aeval V ht.1 (p i)).1 (hl i).1, (red_commutes_with_aeval V ht.1 (p i)).2, (hl i).2,
      Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have key := congrArg (algebraMap _ V.residue_field_of_lift) (hs s' _ h0 choice_I2_lower_bound hi1)
  rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at key
  refine hτ ⟨(p choice_I2_lower_bound).map (residue W), fun e => ?_, key⟩
  have := congrArg (fun r => r.coeff n) e
  simp [coeff_map, hn] at this

theorem snd_via_image [IsAlgClosed K] [valuation_derivation_degree.V.transcendence_cone_data K L] [IsAlgClosed (ResidueField W)] (V : lifted_valuation L W) :
    valuation_derivation_degree.V.transcendence_cone_data (ResidueField W) V.residue_field_of_lift := by
  obtain ⟨t, ht⟩ := V.sigma_tendsto_at_top
  have := valuation_derivation_degree.V.transcendental_finite_dimensional_valuation_derivation_degree (integral_implies_transcendental_over_K V ht)
  choose l l_ne_one linear_le_tower using V.residue_map_fin_fun_surjective
  refine ⟨⟨V.subgroup_map t, (integral_iff_transcendental_residue V t).1 ht, ?_⟩⟩
  refine Module.rank_lt_aleph0_iff.1 ((_root_.rank_le (n := finrank K⟮t⟯ L) fun s hs => ?_).trans_lt
    (Cardinal.natCast_lt_aleph0))
  have := (alg_indep_lift_from_residue V ht s hs l fun y => ⟨l_ne_one y, linear_le_tower y⟩).fintype_card_le_finrank
  simpa using this

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_ring_lifting_residue
