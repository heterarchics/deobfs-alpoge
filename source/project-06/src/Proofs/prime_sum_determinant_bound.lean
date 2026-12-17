module
public import Proofs.elliptic_special_points_valuation

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace modular_forms_core.I
open H A
noncomputable section

theorem prime_count_in_range {p : ℕ} (hp : 37 ≤ p) {q : ℝ} (q_bracket_bound : 1 ≤ q) (qp : q ^ 2 ≤ p) (E : Finset ℕ) :
    q ^ 2 ≤ 2 * ∑ l ∈ ((Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) \ E, log l + (2 * E.card + 10 * q) * log p := by
  have x1 : 1 ≤ q ^ 2 := one_le_pow₀ q_bracket_bound
  have h_prime_lower_bound : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have t := Chebyshev.theta_ge' x1
  have l1 : 1 ≤ log p := by rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
  have a : log (q ^ 2) ≤ log p := log_le_log (by positivity) qp
  have b : log (q ^ 2 + 2) ≤ 2 * log p := by
    rw [show 2 * log p = log (p ^ 2) by simp]; exact log_le_log (by positivity) (by nlinarith)
  rw [sqrt_sq (by positivity), Chebyshev.theta, ← sum_inter_add_sum_sdiff _ E] at t
  have c := sum_le_card_nsmul (((Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) ∩ E) (fun l => log l) (log p) fun l hl => by
    have := mem_Ioc.1 (mem_filter.1 (mem_inter.1 hl).1).1
    exact log_le_log (Nat.cast_pos.2 this.1) (((Nat.le_floor_iff (by positivity)).1 this.2).trans qp)
  have d := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (card_le_card
    (inter_subset_right (s₁ := (Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) (s₂ := E)))) (zero_le_one.trans l1)
  rw [nsmul_eq_mul] at c
  nlinarith [log_two_gt_d9, mul_le_mul_of_nonneg_left a (zero_le_one.trans q_bracket_bound), mul_le_mul q_bracket_bound l1 zero_le_one (by positivity),
    mul_le_mul_of_nonneg_right q_bracket_bound (zero_le_one.trans l1)]

theorem determinant_weight_bound_under_modular_conditions (hW : ultrafilter_approximation) (hE : Ext) (hC : frobenius_data_unitary_approximation_setup) (hI : pair_compatibility_modular_forms_core) (Φ : local_height) (hR : height_bound_nontrivial_galois) (hG : witt_vector_bound) : weighted_family := by
  intro p _ K _ _ ι τ φ j hp hj S ce
  obtain ⟨T, _, Q, U, c_k_in_T, hU, block_to_move_alt, hm⟩ := scaled_j hE hC hI hp hj S ce
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := norm_phi_properties φ
  have qp : determinant_weight φ ^ 2 ≤ p := by rw [ev_negation_identity]; exact pow_le_pow_right₀ q_bracket_bound (by split_ifs <;> simp)
  have p0 := (Fact.out : p.Prime).pos
  choose cl σ hσ using hU
  have int : ∀ (κ : K →+* ℂ) x, IsIntegral ℚ (κ x) := fun κ x => (Algebra.IsIntegral.isIntegral x).map κ.toRatAlgHom
  have nat_log_eval : IsIntegral ℚ (modular_j_invariant_ratio τ) := hj ▸ int ι j
  let bs := finBasis ℚ K
  obtain ⟨L, _, _, hL⟩ := field (Z := (⋃ κ : K →+* ℂ, Set.range (κ ∘ bs)) ∪ {std_add_char_zmod p} ∪ elliptic_special_points_set p τ ∪ (⋃ t, elliptic_special_points_set p (Q t).τ) ∪
      ⋃ l ∈ {l ≤ p | l.Prime}, ⋃ B, elliptic_special_points_set p (farey_transform l B τ))
    (((((Set.finite_iUnion fun _ => Set.finite_range _).union (Set.finite_singleton _)).union (elliptic_special_points_finite _)).union
      (Set.finite_iUnion fun _ => elliptic_special_points_finite _)).union (((Set.finite_le_nat p).subset fun _ h => h.1).biUnion
        fun _ _ => Set.finite_iUnion fun _ => elliptic_special_points_finite _)) (by
    simp only [Set.mem_union, Set.mem_iUnion]
    rintro z ((((⟨κ, i, rfl⟩ | rfl) | h) | ⟨t, h⟩) | ⟨l, hl, B, h⟩)
    · exact int _ _
    · exact integral_criterion_via_valuation_rings fun O _ => teichmuller_ring_element_in_O (N := p) (Subring.subset_closure rfl)
    · exact special_points_integral_over_Q nat_log_eval z h
    · exact special_points_integral_over_Q (hσ t ▸ hj ▸ int ((σ t).toRingHom.comp ι) j) z h
    · exact special_points_integral_over_Q (integral_criterion_via_valuation_rings fun O o => j_invariant_ideal_membership Φ hl.2 (o _ nat_log_eval) B) z h)
  have : NumberField L := {}
  let alg_map_to_complex := algebraMap L ℂ
  have hL := hL.trans (show (L : Set ℂ) ⊆ alg_map_to_complex.fieldRange from fun z hz => ⟨⟨z, hz⟩, rfl⟩)
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.singleton_subset_iff] at hL
  obtain ⟨⟨⟨⟨indexed_elem, poly_f⟩, r1⟩, r2⟩, real_inequality_convexity⟩ := hL
  have em : ∀ κ : K →+* ℂ, ∃ f : K →+* L, ∀ x, alg_map_to_complex (f x) = κ x := fun κ => ⟨κ.codRestrict L fun x => by
    rw [← bs.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨y, e⟩ := indexed_elem κ ⟨i, rfl⟩
    rw [map_rat_smul]
    exact L.smul_mem ((show (y : ℂ) = κ (bs i) from e) ▸ y.2), fun _ => rfl⟩
  clear_value alg_map_to_complex
  obtain ⟨f, hf⟩ := em ι
  choose g hg using fun t => em ((σ t).toRingHom.comp ι)
  have hj' : ∀ t, alg_map_to_complex (g t j) = modular_j_invariant_ratio (Q t).τ := fun t => by rw [hg, ← hσ, ← hj]; rfl
  have hh : ∀ (f : K →+* L) x, ht (f x) = ht x := fun f x => let _ := f.toAlgebra; height_preserved_under_extension x
  obtain ⟨e1, volume_bound_measure, pl, -⟩ := hW L
  have e0 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ residue_char_at_height_one w := fun w => Int.cast_nonneg (by linarith [(e1 w).1])
  let _ := f.toAlgebra
  obtain ⟨proper_subgroup_existence, valuation_subalgebra_aeval⟩ := hR L K
  obtain ⟨E, pi_form_sum, h_k_exists⟩ : ∃ E : Finset ℕ, E.card ≤ 5 * finrank ℚ K ∧ ∀ l ∉ E, l.Prime → ¬l ∣ 6 * p ∧
      ∀ t X, perm_preserves_agreement_sets X τ (Q t).τ → X.det ≠ l := by
    have : ∀ t, ∃ n : ℕ, ∀ (l : ℕ) X, l.Prime → perm_preserves_agreement_sets X τ (Q t).τ → X.det = l → l = n := fun t => by
      by_cases h : ∃ (l : ℕ) (X : int_matrix_2x2), l.Prime ∧ perm_preserves_agreement_sets X τ (Q t).τ ∧ X.det = l
      · obtain ⟨n, Y, a, b, c⟩ := h
        refine ⟨n, fun l X x y z => (Nat.prime_dvd_prime_iff_eq x a).1 (Int.natCast_dvd_natCast.1 ?_)⟩
        exact z ▸ c ▸ D.det_divisibility_under_equivalence S.cm (D.squarefree_det_implies (z ▸ (Nat.prime_iff_prime_int.1 x).squarefree)) y b
      · exact ⟨0, fun l X x y z => absurd ⟨l, X, x, y, z⟩ h⟩
    choose n hn using this
    refine ⟨{2, 3, p} ∪ univ.image n, (card_union_le _ _).trans ((add_le_add card_le_three
      (card_image_le.trans c_k_in_T)).trans (by have := finrank_pos (R := ℚ) (M := K); omega)), fun l h hl => ?_⟩
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, not_or, not_exists] at h
    refine ⟨?_, fun t X a b => h.2 t (hn t l X hl a b).symm⟩
    rw [show 6 = 2 * 3 from rfl, hl.dvd_mul, hl.dvd_mul, Nat.prime_dvd_prime_iff_eq hl Fact.out,
      Nat.prime_dvd_prime_iff_eq hl Fact.out, Nat.prime_dvd_prime_iff_eq hl Fact.out]
    tauto
  have pr := prime_count_in_range hp q_bracket_bound qp E
  set Ps := ((Ioc 0 ⌊determinant_weight φ ^ 2⌋₊).filter Nat.Prime) \ E with hPs
  set y := p ^ (4 - if φ.det = 0 then 3 else 2) with hy
  have action_end : ∀ l ∈ Ps, l.Prime ∧ l ∉ E ∧ l ≤ p ∧ l ^ 2 ≤ y := fun l h => by
    obtain ⟨a, b⟩ := mem_sdiff.1 h
    have c := (Nat.le_floor_iff (by positivity)).1 (mem_Ioc.1 (mem_filter.1 a).1).2
    exact ⟨(mem_filter.1 a).2, b, Nat.cast_le.1 (c.trans qp), by
      exact_mod_cast (le_sqrt (by positivity) (by positivity)).1 (pm_identity ▸ c)⟩
  have polynomial_expression_quadratic_form_packing_bounds : {w : HeightOneSpectrum (𝓞 L) | F.frobenius_power_apply w ∈ Ps}.Finite := (Ps.finite_toSet.biUnion fun l _ =>
    finite_nonzero_loci_in_height_one_spectrum (l : L)).subset fun w h => Set.mem_biUnion h (show residue_char_at_height_one w ≠ 0 by linarith [(e1 w).1])
  have key : ∀ w : HeightOneSpectrum (𝓞 L), ∃ (s : T → Finset dual_pair_separation) (k : dual_pair_separation → ℕ),
      (∀ t, valid_encoding_structure_conditional_midpoint_protocol p alg_map_to_complex (f j) (g t j) (Q t) w (s t) k ∧ (F.frobenius_power_apply w ∉ Ps → s t = ∅)) ∧ (F.frobenius_power_apply w ∈ Ps ∧
      (∀ ρ, valuation_approximately_fixed w ρ → ρ (f j) = f j) ∧ w.valuation L (f j) = 1 ∧ w.valuation L (f j - 1728) = 1 →
      (residue_char_at_height_one w : ℝ) ≤ ∑ t, ∑ R ∈ s t, (lo y (U t) τ R.τ * k R : ℝ)) := fun w => by
    refine (em' _).elim (fun h => ⟨fun _ => ∅, 0, fun t => by simp [valid_encoding_structure_conditional_midpoint_protocol], fun z => absurd z h⟩) fun ⟨a, b, c, d⟩ => ?_
    obtain ⟨m1, double_poly_map, implication_chain_3, galois_division_valuation⟩ := action_end _ a
    obtain ⟨t, s, k, ok, le⟩ := eval_sparse_power_series hW hE hC Φ hp alg_map_to_complex S.cm ((hf j).trans hj) hj' block_to_move_alt w galois_division_valuation (h_k_exists _ double_poly_map m1).1 poly_f r1 r2
      (real_inequality_convexity _ ⟨implication_chain_3, m1⟩) (h_k_exists _ double_poly_map m1).2 b c d
    refine ⟨Function.update (fun _ => ∅) t s, k, fun t' => ⟨?_, fun z => absurd a z⟩, fun _ => le.trans
      (le_of_eq_of_le ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ t)))⟩
    · rcases eq_or_ne t' t with rfl | n
      · rwa [Function.update_self]
      · simp [n, valid_encoding_structure_conditional_midpoint_protocol]
    · rw [Function.update_self]
  choose s k ok le using key
  have G := fun t => hG p _ y (U t) hp (Nat.one_le_pow _ _ p0) le_rfl (cl t) L alg_map_to_complex τ (Q t) _ _ ((hf j).trans hj) (hj' t) S.cm
    (D.transport_under_sigma hC S.cm (hσ t)) (fun w => s w t) k fun w => (ok w t).1
  have constraint_function : ∀ t, (fun w => ∑ R ∈ s w t, (lo y (U t) τ R.τ * k w R : ℝ)).support.Finite := fun t =>
    polynomial_expression_quadratic_form_packing_bounds.subset fun w h => by_contra fun z => h (by simp [(ok w t).2 z])
  let b : Fin 5 → HeightOneSpectrum (𝓞 L) → ℝ := ![∑ t, fun w => ∑ R ∈ s w t, (lo y (U t) τ R.τ * k w R : ℝ),
    fun w => if ∃ σ, valuation_approximately_fixed w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x then residue_char_at_height_one w else 0,
    fun w => if valuation_log_at w (f j) < 0 ∧ valuation_log_at w (6 * p : L) = 0 then residue_char_at_height_one w else 0,
    fun w => max 0 (valuation_log_at w (f j) : ℝ), fun w => max 0 (valuation_log_at w (f (j - 1728)) : ℝ)]
  have fb : ∀ i ∈ univ, (b i).support.Finite := fun i _ => by
    fin_cases i
    · exact polynomial_expression_quadratic_form_packing_bounds.subset fun w h => by_contra fun z => h (by simp [b, fun t => (ok w t).2 z])
    · exact proper_subgroup_existence.subset fun w h => by_contra fun z => h (ite_eq_right fun ⟨σ, a, x, c⟩ => z ⟨σ, a, fun e => c (by simp [e])⟩)
    · exact (finite_nonzero_loci_in_height_one_spectrum (f j)).subset fun w h z => h (ite_eq_right fun c => c.1.ne z)
    · exact (finite_nonzero_loci_in_height_one_spectrum (f j)).subset fun w h z => h (by simp [b, z])
    · exact (finite_nonzero_loci_in_height_one_spectrum (f (j - 1728))).subset fun w h z => h (by simp [b, z, -map_sub])
  have index_three : ∀ w i, 0 ≤ b i w := fun w i => by
    have := e0 w
    fin_cases i <;> simp only [b, Fin.reduceFinMk, Matrix.cons_val, Finset.sum_apply] <;> positivity
  have main := F.average_bounded_by_sup (a := ∑ l ∈ Ps, fun w => if valuation_log_at w (l : L) = 0 then 0 else (residue_char_at_height_one w : ℝ)) (b := ∑ i, b i)
    (fun w => by have := e0 w; rw [Finset.sum_apply]; positivity) (fun w => ?_)
    ((Set.finite_iUnion fun i => fb i (mem_univ i)).subset fun w h => by
      obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply w univ b).symm.trans_ne h)
      exact Set.mem_iUnion.2 ⟨i, h⟩)
  · rw [height_sum_over_finset _ _ fb, height_sum_over_finset Ps _ fun l _ => (finite_nonzero_loci_in_height_one_spectrum (l : L)).subset fun w h z => h (ite_eq_left z),
      sum_congr rfl fun l h => volume_bound_measure l (action_end l h).1, Fin.sum_univ_five] at main
    simp only [b, Matrix.cons_val, height_sum_over_finset _ _ fun t _ => constraint_function t] at main
    have a1 := (valuation_max_bound_by_height (f j)).trans_eq (hh f j)
    have a2 := ((valuation_max_bound_by_height (f (j - 1728))).trans_eq (hh f _)).trans (height_bound_shift_by_1728 j)
    have a3 := pl K f p j
    have a_le_t_minus_invR_times_J_with_Q := sum_le_sum fun t (_ : t ∈ univ) => G t
    simp only [hh, pl, ← sum_mul, ← mul_sum] at a_le_t_minus_invR_times_J_with_Q
    have n1 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
    have shift_two : 0 ≤ binomial_poly_def p j := div_nonneg (finsum_nonneg fun w => mul_nonneg (by
      have : (0 : ℝ) ≤ residue_char_at_height_one w := Int.cast_nonneg (by linarith [((hW K).1 w).1])
      beta_reduce; positivity) (log_natCast_nonneg _)) (Nat.cast_nonneg _)
    have degree_triple : 0 ≤ normalized_log_discriminant_modular_forms_core K := div_nonneg (by rw [log_abs]; exact log_intCast_nonneg _) (Nat.cast_nonneg _)
    have l1 : 1 ≤ log p := by
      have : (37 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.2 hp
      exact (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_d9.le.trans (le_trans (by norm_num) this))
    have H1_pi_plus_terms_le_exp_T : log p ≤ log p ^ 3 := le_self_pow₀ l1 (by simp)
    have d1 : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
    have d2 : determinant_weight φ ≤ determinant_weight φ * √(finrank ℚ K) := le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 d1)
    have d3 : (E.card : ℝ) ≤ 5 * finrank ℚ K := by exact_mod_cast pi_form_sum
    have cp_log_q_times_H1_pi_le_q_times := log_le_sub_one_of_pos (show (0 : ℝ) < 3456 by norm_num)
    rw [binomial_poly_def] at a3
    rw [mul_assoc]
    have c1 := mul_le_mul hm (show ht j + ht j + log p ^ 3 + binomial_poly_def p j + binomial_poly_def p j ≤ 2 * (ht j + log p ^ 3 + binomial_poly_def p j) by
      linarith) (by linarith) (by linarith)
    have c2 := mul_le_mul (show 2 * E.card + 10 * determinant_weight φ ≤ 10 * (finrank ℚ K + determinant_weight φ * √(finrank ℚ K)) by linarith)
      (show log p ≤ ht j + log p ^ 3 + binomial_poly_def p j by linarith) (by linarith) (by linarith)
    have matrix_divisibility_implies_subspace_preservation := le_mul_of_one_le_left (show 0 ≤ ht j + log p ^ 3 + binomial_poly_def p j by linarith)
      (show 1 ≤ finrank ℚ K + determinant_weight φ * √(finrank ℚ K) by linarith)
    rw [mul_assoc] at a_le_t_minus_invR_times_J_with_Q c2
    rw [mul_mul_mul_comm] at c1
    generalize (finrank ℚ K + determinant_weight φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + binomial_poly_def p j) = Z at *
    linarith
  rw [Finset.sum_apply, Finset.sum_apply]
  have z : ∀ l ∈ Ps, l ≠ F.frobenius_power_apply w → (if valuation_log_at w (l : L) = 0 then 0 else (residue_char_at_height_one w : ℝ)) = 0 := fun l h n => ite_eq_left (by
    simp [valuation_log_at, valuation_of_unramified_integer w fun d => n ((Nat.prime_dvd_prime_iff_eq (F.residue_char_prime w) (action_end l h).1).1 d).symm])
  by_cases a : F.frobenius_power_apply w ∈ Ps
  swap
  · exact (sum_eq_zero fun l h => z l h fun e => a (e ▸ h)).trans_le (sum_nonneg fun i _ => index_three w i)
  rw [sum_eq_single_of_mem _ a z]
  suffices h : ∃ i, residue_char_at_height_one w ≤ b i w from h.elim fun i h => le_trans (by split_ifs; exacts [e0 w, le_rfl])
    (h.trans (single_le_sum (fun i _ => index_three w i) (mem_univ i)))
  by_cases c : ∃ σ, valuation_approximately_fixed w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
  · exact ⟨1, (ite_eq_left c).ge⟩
  push Not at c
  have u : ∀ x : K, x ≠ 0 → w.valuation L (f x) < 1 → (residue_char_at_height_one w : ℝ) ≤ max 0 (valuation_log_at w (f x) : ℝ) := fun x n h => by
    have := valuation_bound_for_fixed_elements w (fun σ a => c σ a x) h
    rw [valuation_as_exponential_elliptic_curve_valuation_approximation ((map_ne_zero _).2 n), valuation_as_exponential_elliptic_curve_valuation_approximation (Nat.cast_ne_zero.2 (F.residue_char_prime w).ne_zero), WithZero.exp_le_exp,
      neg_le_neg_iff] at this
    exact le_max_of_le_right (Int.cast_le.2 this)
  have ring_int_embedding : j ≠ 0 := fun e => (j_invariant_not_zero_or_1728_elliptic_curve_valuation_approximation S.cm).1 (by rw [← hj, e, map_zero])
  have aeval_ring_hom_transcendence_composite_result : j - 1728 ≠ 0 := fun e => (j_invariant_not_zero_or_1728_elliptic_curve_valuation_approximation S.cm).2 (by rw [← hj, sub_eq_zero.1 e, map_ofNat])
  rcases lt_trichotomy (w.valuation L (f j)) 1 with h | h | h
  · exact ⟨3, u j ring_int_embedding h⟩
  · have e : f (j - 1728) = f j - 1728 := by rw [map_sub, map_ofNat]
    rcases (Valuation.map_sub_le _ h.le (show w.valuation L 1728 ≤ 1 from w.valuation_le_one 1728)).lt_or_eq with h' | h'
    · exact ⟨4, u _ aeval_ring_hom_transcendence_composite_result (e ▸ h')⟩
    · exact ⟨0, (le w ⟨a, fun σ a => c σ a j, h, h'⟩).trans_eq (by simp only [b, Matrix.cons_val, Finset.sum_apply])⟩
  · refine ⟨2, (ite_eq_left ⟨?_, by simpa [valuation_log_at] using congrArg WithZero.log (valuation_of_unramified_integer w (h_k_exists _ (action_end _ a).2.1 (action_end _ a).1).1)⟩).ge⟩
    rwa [valuation_as_exponential_elliptic_curve_valuation_approximation ((map_ne_zero _).2 ring_int_embedding), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos] at h

end
end modular_forms_core.I
