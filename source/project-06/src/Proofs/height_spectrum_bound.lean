module
public import Proofs.valuation_integral_bounds
public import Proofs.elliptic_curve_counting_bound
public import Proofs.elliptic_curve_height_bound
public import Proofs.height_extension_invariance

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Module NumberField IsDedekindDomain Real
open scoped MatrixGroups Classical

namespace modular_forms_core.H

theorem height_spectrum_nonneg_integral {L : Type} [Field L] [NumberField L] {b : HeightOneSpectrum (𝓞 L) → ℝ} (h : ∀ w, 0 ≤ b w) : 0 ≤ weighted_log_norm_sum_modular_forms_core b :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h w) (log_natCast_nonneg _)) (by positivity)

theorem option_condition (W : ultrafilter_approximation) {L : Type} [Field L] [NumberField L] {p d : ℕ} (hp : p.Prime) (h : 37 ≤ p) (hd : d ≤ p) (j : L) :
    ∃ b : HeightOneSpectrum (𝓞 L) → ℝ, b.support.Finite ∧ (∀ w, 0 ≤ b w) ∧ weighted_log_norm_sum_modular_forms_core b ≤ 10 * log p ^ 2 * (1 + binomial_poly_def p j) ∧
      ∀ w, ¬(w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L (6 * p) = 1 ∧ w.valuation L j ≤ 1) →
        residue_char_at_height_one w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d) ≤ b w := by
  obtain ⟨e, a, -⟩ := W L
  have e0 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ residue_char_at_height_one w := fun w => Int.cast_nonneg (by linarith [(e w).1])
  let u (l : ℕ) (w : HeightOneSpectrum (𝓞 L)) : ℝ := if valuation_log_at w (l : L) = 0 then 0 else residue_char_at_height_one w
  let v (w : HeightOneSpectrum (𝓞 L)) : ℝ := if valuation_log_at w j < 0 ∧ valuation_log_at w (6 * p : L) = 0 then residue_char_at_height_one w else 0
  have u0 : ∀ l w, 0 ≤ u l w := fun l w => ite_nonneg le_rfl (e0 w)
  have v0 : ∀ w, 0 ≤ v w := fun w => ite_nonneg (e0 w) le_rfl
  have triple_y_one_one_y_inv : ∀ l, (u l).support.Finite := fun l => (height_decomposition_main_result L l).1.subset fun w k z => k (if_pos z)
  have integrated_slice_measure : v.support.Finite := (height_decomposition_main_result L j).1.subset fun w k z => k (if_neg fun t => t.1.ne z)
  have f1 := ((triple_y_one_one_y_inv 2).union (triple_y_one_one_y_inv 3)).subset (Function.support_add _ _)
  have f2 := ((triple_y_one_one_y_inv p).union integrated_slice_measure).subset (Function.support_add _ _)
  have l1 : 1 ≤ log p := (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_three.le.trans (by norm_cast; omega))
  refine ⟨fun w => 3 * log p * (u 2 w + u 3 w + (u p w + v w)), (f1.union f2).subset
    ((Function.support_mul_subset_right _ _).trans (Function.support_add _ _)), fun w => mul_nonneg (by positivity)
      (by linarith [u0 2 w, u0 3 w, u0 p w, v0 w]), ?_, fun w n => ?_⟩
  · rw [height_scalar_multiplication, height_additive f1 f2, height_additive (triple_y_one_one_y_inv 2) (triple_y_one_one_y_inv 3), height_additive (triple_y_one_one_y_inv p) integrated_slice_measure, a 2 Nat.prime_two, a 3 Nat.prime_three, a p hp]
    have : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by norm_cast; omega)
    have : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by norm_cast; omega)
    have : 0 ≤ binomial_poly_def p j := height_spectrum_nonneg_integral v0
    change _ * (_ + (_ + binomial_poly_def p j)) ≤ _
    nlinarith [mul_nonneg this (by linarith : 0 ≤ log p), mul_nonneg (mul_nonneg this (by linarith : 0 ≤ log p))
      (by linarith : 0 ≤ log p - 1)]
  rw [mul_comm]
  refine mul_le_mul ?_ ?_ (e0 w) (by positivity)
  · have : (2 : ℝ) ^ Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d ≤ p := by
      exact_mod_cast (Nat.pow_le_pow_right two_pos ((Nat.log_anti_left one_lt_two (F.residue_char_prime w).two_le).trans
        (Nat.log_mono_right hd))).trans (Nat.pow_log_le_self 2 hp.ne_zero)
    have := log_le_log (by positivity) this
    rw [log_pow] at this
    nlinarith [log_two_gt_d9, (Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d).cast_nonneg (α := ℝ)]
  · by_contra! k
    have t : ∀ l : ℕ, l ≠ 0 → u l w < residue_char_at_height_one w → w.valuation L l = 1 := fun l z k => by
      rw [basic_pair_val_eq_real (Nat.cast_ne_zero.2 z), show valuation_log_at w (l : L) = 0 from by_contra fun n => k.ne (if_neg n)]; rfl
    have t2 : w.valuation L 2 = 1 := t 2 (by omega) (by linarith [u0 3 w, u0 p w, v0 w])
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : w.valuation L 3 = 1 := t 3 (by omega) (by linarith [u0 2 w, u0 p w, v0 w])
    have relation_implies_algebraicity_lie_lattice_entry_bounds : w.valuation L (6 * p) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, t p (by omega) (by linarith [u0 2 w, u0 3 w, v0 w])]
      simp
    refine n ⟨t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, relation_implies_algebraicity_lie_lattice_entry_bounds, height_nonneg_iff_valuation_le_one.1 (not_lt.1 fun z => ?_)⟩
    have : v w = residue_char_at_height_one w := if_pos ⟨z, by rw [valuation_log_at, relation_implies_algebraicity_lie_lattice_entry_bounds]; simp⟩
    linarith [u0 2 w, u0 3 w, u0 p w]

theorem main_height_bound_result_sl2z_counting_bounds (W : ultrafilter_approximation) (E : Ext) (S : separates_points_by_algebra_maps) (C : frobenius_data_unitary_approximation_setup) (I : pair_compatibility_modular_forms_core) (galois_height_and_weighted_combinations : sum_inverse_fourth_power_bound) (partial_sum_def : height_bound_galois_extension) (G : witt_vector_bound) : height_bound_statement_modular_forms_core := by
  intro p _ K _ _ ι P φ j hp hj st ce hd fx
  have pp : p.Prime := Fact.out
  choose σ hσ using (E K ι).1
  choose Q four_arg_typed_product pointwise_has_witness using fun e => (C (σ e) P).1
  choose M hM using fun e => (((C (σ e) P).2 (Q e) st.cm (four_arg_typed_product e) (pointwise_has_witness e)).2 p pp.one_lt).imp fun _ k => k.1
  choose X hX using fun e => show ∃ X, (∀ Y, ¬perm_preserves_agreement_sets Y P.τ (Q e).τ) ∨ primitive X ∧ perm_preserves_agreement_sets X P.τ (Q e).τ by
    by_cases k : ∃ Y, perm_preserves_agreement_sets Y P.τ (Q e).τ
    · obtain ⟨Y, k⟩ := k
      obtain ⟨l, Z, a, b, rfl⟩ := primitive_decomposition_exists k.1.ne'
      exact ⟨Z, .inr ⟨b, (relation_scalar_invariant a).1 k⟩⟩
    · exact ⟨0, .inl (not_exists.1 k)⟩
  have pr : ∀ e, perm_preserves_agreement_sets (X e) P.τ (Q e).τ → primitive (X e) := fun e k => ((hX e).resolve_left (· _ k)).1
  choose q q_bracket_bound pm_identity ev_negation_identity using fun e B => show ∃ q > B, q.Prime ∧ (perm_preserves_agreement_sets (X e) P.τ (Q e).τ → ¬(p : ℤ) ∣ (X e).det →
      (X e).det = 1 ∨ ¬IsSquare ((X e).det : ZMod q)) by
    by_cases k : perm_preserves_agreement_sets (X e) P.τ (Q e).τ ∧ ¬(p : ℤ) ∣ (X e).det ∧ (X e).det ≠ 1
    · have a := Int.natAbs_of_nonneg k.1.1.le
      have := (ce ![P.τ, (Q e).τ, (Q e).τ] _ 1 _ (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩, Fin.forall_fin_two.2
        ⟨⟨_, sigma_tau_consistency (hM e)⟩, _, sigma_tau_consistency (hM e)⟩⟩) (pr e k.1) (fun l Y z => .of_mul_eq_one _
          (congrFun (congrFun z 0) 0).symm) (pr e k.1) k.1 ⟨by simp, by simp⟩ k.1).1
      rw [det_valuation_eq_n pp (a := 0) (n := (X e).det.natAbs) (by rw [pow_zero, one_mul, a])
        (mt Int.natCast_dvd.2 k.2.1)] at this
      exact (non_square_mod_prime_existence this (fun z => k.2.2 (by rw [← a, z]; rfl)) B).imp fun q t => ⟨t.1, t.2.1, fun _ _ => .inr (a ▸ t.2.2)⟩
    · exact (Nat.exists_infinite_primes (B + 1)).imp fun q t => ⟨t.1, t.2, fun a b => .inl (by tauto)⟩
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, h4⟩ := (E K ι).2 _ fun s k => ((fx s).1 k).2.1
  obtain ⟨iterate_ack_four_le_ack_six, reduction_coordinate_height_dichotomy⟩ := (E K ι).2 _ fun s k => ((fx s).1 k).2.2
  have block_index_injection : ∀ (e : K →+* ℂ) x, IsIntegral ℚ (e x) := fun e x => (Algebra.IsIntegral.isIntegral x).map e.toRatAlgHom
  obtain ⟨L, _, _, _, κ, hκ⟩ := finite_integral_set_in_galois_number_field (T := (⋃ e : K →+* ℂ, Set.range fun i => e (finBasis ℚ K i)) ∪
      ⋃ N ∈ Set.Ioc 1 (p * ∑ e, q e (q e 2)), {z | z ^ N = 1} ∪ P.x N '' {a | a ≠ 0})
    ((Set.finite_iUnion fun e => Set.finite_range _).union ((Set.finite_Ioc _ _).biUnion fun N n =>
      have : NeZero N := ⟨by have := n.1; omega⟩
      ((Polynomial.nthRoots N (1 : ℂ)).finite_toSet.subset fun z k =>
        (Polynomial.mem_nthRoots (NeZero.pos N)).2 k).union ((Set.toFinite _).image _))) (by
      simp only [Set.mem_union, Set.mem_iUnion]
      rintro z (⟨e, i, rfl⟩ | ⟨N, n, k | ⟨a, k, rfl⟩⟩)
      exacts [block_index_injection _ _, .of_pow (one_pos.trans n.1) (by rw [show z ^ N = 1 from k]; exact isIntegral_one), iterated_coefficient_is_integral S (h4 ▸ block_index_injection _ _) n.1 k])
  choose f hf using fun e : K →+* ℂ => show ∃ f : K →+* L, ∀ x, κ (f x) = e x from
    ⟨κ.rangeRestrictFieldEquiv.symm.toRingHom.comp (e.codRestrict κ.fieldRange fun x => by
      rw [← (finBasis ℚ K).sum_repr x, map_sum]
      exact sum_mem fun i _ => map_rat_smul e _ _ ▸ SubfieldClass.qsmul_mem _ _
        (hκ _ (.inl (Set.mem_iUnion.2 ⟨e, i, rfl⟩)))),
      fun x => congrArg Subtype.val (κ.rangeRestrictFieldEquiv.apply_symm_apply _)⟩
  let _ := (f ι).toAlgebra
  have four_element_fin_vector : ∀ e, κ (f e a_le_t_minus_invR_times_J_with_Q) = (Q e).c₄ := fun e => by rw [hf, ← hσ, h4, four_arg_typed_product]
  have main_result_89 : ∀ e, κ (f e iterate_ack_four_le_ack_six) = (Q e).c₆ := fun e => by rw [hf, ← hσ, reduction_coordinate_height_dichotomy, pointwise_has_witness]
  have h_main_implication : j = a_le_t_minus_invR_times_J_with_Q ^ 3 := ι.injective (by rw [hj, map_pow, h4, j_invariant_cubed_formula])
  have curry_pair : ∀ e, f e a_le_t_minus_invR_times_J_with_Q ^ 3 - 1728 = f e iterate_ack_four_le_ack_six ^ 2 := fun e => κ.injective (by
    rw [map_sub, map_pow, map_pow, four_element_fin_vector, main_result_89, ← j_invariant_cubed_formula, map_ofNat, j_invariant_minus_1728_formula_sl2z_counting_bounds])
  let nonzero_c4_c6 (w : HeightOneSpectrum (𝓞 L)) := w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L (6 * p) = 1 ∧
    w.valuation L (f ι j) ≤ 1
  have bound_g_by_beta_J : ∀ w, nonzero_c4_c6 w → w.valuation L (f ι a_le_t_minus_invR_times_J_with_Q) ≤ 1 := fun w g => by
    have := g.2.2.2
    rwa [h_main_implication, map_pow, map_pow, pow_le_one_iff three_ne_zero] at this
  choose t t0 t1 using fun w => show ∃ t, (t = a_le_t_minus_invR_times_J_with_Q ∨ t = iterate_ack_four_le_ack_six) ∧ (nonzero_c4_c6 w → w.valuation L (f ι t) ≤ 1 ∧
      ∀ e (s : L ≃ₐ[ℚ] L), valuation_approximately_fixed w s → (∀ x, s (f ι x) = f e x) →
        w.valuation L (f e a_le_t_minus_invR_times_J_with_Q - f ι a_le_t_minus_invR_times_J_with_Q) ≤ w.valuation L (f e t - f ι t) ∧
          w.valuation L (f e iterate_ack_four_le_ack_six - f ι iterate_ack_four_le_ack_six) ≤ w.valuation L (f e t - f ι t)) by
    by_cases g : nonzero_c4_c6 w
    · obtain ⟨b, c, k⟩ := single_entry_row _ g.1 g.2.1 (bound_g_by_beta_J w g) (curry_pair ι)
      have k := fun e (s : L ≃ₐ[ℚ] L) (i : valuation_approximately_fixed w s) (r : ∀ x, s (f ι x) = f e x) =>
        k _ _ (curry_pair e) (r _ ▸ i _ (bound_g_by_beta_J w g)) (r _ ▸ i _ b)
      by_cases z : c <;> simp only [z, if_true, if_false] at k
      exacts [⟨_, .inl rfl, fun _ => ⟨bound_g_by_beta_J w g, k⟩⟩, ⟨_, .inr rfl, fun _ => ⟨b, k⟩⟩]
    · exact ⟨_, .inl rfl, fun k => (g k).elim⟩
  have construct_submodule_family := fun w (g : nonzero_c4_c6 w) e (s : L ≃ₐ[ℚ] L) (i : valuation_approximately_fixed w s) => show ∃ ρ : ℂ ≃+* ℂ, (∀ x, ρ (κ x) = κ (s x)) ∧
      ∀ {Q' B ρ' Y}, Q' = Q e ∧ Y = X e ∨ Y = 0 → uniform_shift_bound_section_bundle_quotient ρ' P Q' p B → ρ P.c₄ = Q'.c₄ → ρ P.c₆ = Q'.c₆ →
        main_conjunction_structure κ w ρ ρ' P Q' φ B Y from
    ((E L κ).1 (κ.comp s)).imp fun ρ r => ⟨r, fun {Q' B ρ' Y} z => by
      have z : perm_preserves_agreement_sets Y P.τ Q'.τ → Q' = Q e ∧ Y = X e := fun k => z.resolve_right fun u => k.1.ne' (by simp [u])
      obtain ⟨O, o⟩ := (W L).2.2.2 κ w
      obtain ⟨n, n1, shift_two, degree_triple⟩ : ∃ n, 2 < q e n ∧ q e n ≤ q e (q e 2) ∧ w.valuation L (q e n) = 1 := by
        by_contra! k
        have m : ∀ n, w.valuation L (q e n) ≠ 1 → F.frobenius_power_apply w = q e n := fun n k =>
          (Nat.prime_dvd_prime_iff_eq (F.residue_char_prime w) (pm_identity e n)).1 ((F.mem_ideal_iff_dvd_char w _).1 (by_contra fun z =>
            k (by simpa using F.valuation_eq_one_of_not_mem w z)))
        exact (q_bracket_bound e (q e 2)).ne ((m _ (k 2 (q_bracket_bound e 2) (q_bracket_bound e _).le)).symm.trans (m _ (k _ ((q_bracket_bound e 2).trans (q_bracket_bound e _)) le_rfl)))
      have := Fact.mk (pm_identity e n)
      have := shift_two.trans (Finset.single_le_sum (f := fun e => q e (q e 2)) (fun _ _ => zero_le) (Finset.mem_univ e))
      exact succ_construction (φ := φ) (X := Y) S C I hp ce st.cm (fun k => by obtain ⟨rfl, rfl⟩ := z k; exact pr e k) o g.2.2.1
        (h4 ▸ hf ι a_le_t_minus_invR_times_J_with_Q ▸ (o _).1.2 (bound_g_by_beta_J w g)) n1 degree_triple (fun k => by obtain ⟨rfl, rfl⟩ := z k; exact ev_negation_identity e n k) (fun N k _ =>
          have m : N ∈ Set.Ioc 1 (p * ∑ e, q e (q e 2)) := by rcases k with rfl | rfl <;> constructor <;> nlinarith
          ⟨hκ _ (.inr (Set.mem_biUnion m (.inl (is_primitive_root N).pow_eq_one))),
            fun a k => hκ _ (.inr (Set.mem_biUnion m (.inr ⟨a, k, rfl⟩)))⟩) i r⟩
  let residue_norm_map (w e) := nonzero_c4_c6 w ∧ f e (t w) - f ι (t w) ≠ 0 ∧ ∃ s, valuation_approximately_fixed w s ∧ ∀ x, s (f ι x) = f e x
  let k (e w) : ℕ := if residue_norm_map w e then (valuation_log_at w (f e (t w) - f ι (t w))).toNat else 0
  have ceiling_quotient_formula : ∀ w e, residue_norm_map w e → 1 ≤ valuation_log_at w (f e (t w) - f ι (t w)) := fun w e ⟨g, n, s, i, r⟩ =>
    valuation_of_over_prime_positive n (r _ ▸ i _ (t1 w g).1)
  have kf : ∀ e, {w | residue_norm_map w e}.Finite := fun e => ((height_decomposition_main_result L (f e a_le_t_minus_invR_times_J_with_Q - f ι a_le_t_minus_invR_times_J_with_Q)).1.union
    (height_decomposition_main_result L (f e iterate_ack_four_le_ack_six - f ι iterate_ack_four_le_ack_six)).1).subset fun w c =>
      (t0 w).imp (fun z => (one_pos.trans_le (z ▸ ceiling_quotient_formula w e c)).ne') fun z => (one_pos.trans_le (z ▸ ceiling_quotient_formula w e c)).ne'
  have kf' : ∀ e, (fun w => (k e w : ℝ)).support.Finite := fun e => (kf e).subset fun w c =>
    by_contra fun n => c (Nat.cast_eq_zero.2 (if_neg n))
  obtain ⟨b, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := option_condition W pp hp hd (f ι j)
  have pl := (W L).2.2.1 K
  have sf := (Set.Finite.biUnion (Finset.univ).finite_toSet fun e _ => kf' e).subset
    (Finset.support_sum Finset.univ fun e w => (k e w : ℝ))
  have := partial_sum_def L K (fun w => ∑ e, (k e w : ℝ) + b w) ((sf.union exponential_size_bound).subset (Function.support_add _ _)) fun w => by
    by_cases g : nonzero_c4_c6 w
    swap
    · exact .inl ((complex_expression_le_bound w g).trans (le_add_of_nonneg_left (by positivity)))
    have ex : ∀ s : L ≃ₐ[ℚ] L, ∃ e, ∀ x, s (f ι x) = f e x := fun s =>
      ⟨κ.comp ((s : L →+* L).comp (f ι)), fun x => κ.injective (by rw [hf]; rfl)⟩
    refine .inr ⟨f ι (t w), (t1 w g).1, fun s i z x => ?_, le_trans ?_ (le_add_of_nonneg_right (product_le_exponential w))⟩
    · obtain ⟨e, r⟩ := ex s
      have := (t1 w g).2 e s i r
      rw [← r (t w), z, sub_self, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero, sub_eq_zero,
        sub_eq_zero] at this
      obtain ⟨ρ, r1, r2⟩ := construct_submodule_family w g e s i
      have a : ρ P.c₄ = P.c₄ := by rw [← h4, ← hf, r1, r, this.1]
      have a' : ρ P.c₆ = P.c₆ := by rw [← reduction_coordinate_height_dichotomy, ← hf, r1, r, this.2]
      exact κ.injective ((r1 _).symm.trans ((congrArg ρ (hf ι x)).trans (((fx ρ).2 ⟨(r2 (B := 1) (ρ' := .refl _) (.inr rfl)
        ⟨rfl, rfl, by simp, by simp⟩ a a').1 rfl, a, a'⟩ x).trans (hf ι x).symm)))
    · have : {t' | ∃ s, valuation_approximately_fixed w s ∧ s (f ι (t w)) = t'} = (Finset.univ.filter fun e =>
          ∃ s, valuation_approximately_fixed w s ∧ ∀ x, s (f ι x) = f e x).image fun e => f e (t w) := Set.ext fun y => by
        simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, i, z⟩ => (ex s).imp fun e r => ⟨⟨s, i, r⟩, (r _).symm.trans z⟩,
          fun ⟨e, ⟨s, i, r⟩, z⟩ => ⟨s, i, (r _).trans z⟩⟩
      rw [this, finsum_mem_coe_finset]
      refine (Finset.sum_le_sum fun y _ => Int.cast_le.2 (Int.self_le_toNat _)).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ((Finset.sum_le_sum fun e m => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)))
      by_cases z : f e (t w) - f ι (t w) = 0
      · simp [z, valuation_log_at]
      · exact (congrArg Nat.cast (if_pos ⟨g, z, (Finset.mem_filter.1 m).2⟩)).ge
  rw [height_additive sf exponential_size_bound, height_sum_over_finset _ fun e _ => kf' e] at this
  refine this.trans (add_le_add ?_ (pl _ p j ▸ card_le_two_pow_threshold))
  have relative_measure_of_cell_submodule := log_natCast_nonneg p
  have p0 : 0 ≤ binomial_poly_def p j := height_spectrum_nonneg_integral fun w => ite_nonneg (Int.cast_nonneg (by linarith [((W K).1 w).1])) le_rfl
  have h0 : 0 ≤ ht j := height_nonneg_height_reduction_main_theorem j
  have one : ∀ e ε, 0 ≤ ε → tensor_coupling_relation P.τ (Q e).τ (good_sequence_properties φ (M e) (X e) P.τ (Q e).τ) ε → weighted_log_norm_sum_modular_forms_core (fun w => (k e w : ℝ)) ≤
      577 * (10 ^ 40 * ε * (2 * (ht j + log p ^ 3 + binomial_poly_def p j))) := fun e ε e0 ⟨i, y, n, T, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds⟩ => by
    have : Nonempty dual_pair_separation := ⟨P⟩
    choose! g R r1 r2 real_inequality_convexity zmod4_eval_ring_hom etale_lifting_2 using fun w (c : residue_norm_map w e) => show ∃ (g : SL(2, ℤ)) (R : dual_pair_separation), _ from c.2.2.elim fun s r => (construct_submodule_family w c.1 e s r.1).elim fun ρ z =>
      (z.2 (.inl ⟨rfl, rfl⟩) (hM e) (by rw [← h4, ← hf, z.1, r.2, four_element_fin_vector]) (by rw [← reduction_coordinate_height_dichotomy, ← hf, z.1, r.2, main_result_89])).2
        ((fx (ρ.trans (σ e).symm)).1 fun x => (σ e).symm_apply_eq (x := ρ (ι x)) |>.2 (by rw [hσ, ← hf, z.1, r.2, hf])).1 fun u => c.2.1 (sub_eq_zero.2
          (κ.injective (by
            rcases t0 w with v | v <;> rw [v, hf ι]
            exacts [(four_element_fin_vector e).trans ((congrArg Prod.fst u).trans h4.symm), (main_result_89 e).trans ((congrArg Prod.snd u).trans reduction_coordinate_height_dichotomy.symm)])))
    let s (U : Sub p) (w) : Finset dual_pair_separation := if residue_norm_map w e ∧ subgroup_map p (g w).1 ∈ U then {R w} else ∅
    have sf : ∀ U ∈ T, (fun w => ∑ Q ∈ s U w, (lo y U P.τ Q.τ * k e w : ℝ)).support.Finite := fun U _ =>
      (kf' e).subset fun w c z => c (by simp [show (k e w : ℝ) = 0 from z])
    refine le_of_mul_le_mul_left (a := (n : ℝ)) ?_ (Nat.cast_pos.2 n1)
    rw [← height_scalar_multiplication]
    refine (F.average_bounded_by_sup (fun _ => by positivity) (fun w => ?_) ((T.finite_toSet.biUnion sf).subset
      (Finset.support_sum T _))).trans ?_
    · by_cases c : residue_norm_map w e
      · obtain ⟨U, u, m⟩ := product_bound_cubic_analytic_iteration_bounds _ (etale_lifting_2 w c)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) u)
        rw [show s U w = {R w} from if_pos ⟨c, m⟩, Finset.sum_singleton, r1 w c]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (lower_bound_on_lo st.cm (sl2z_action_maps_tau _ _) (fun z => (etale_lifting_2 w c).1 (by simp [z])) m
          (lt_of_pow_lt_pow_left₀ 4 zero_le ((shift_two.trans degree_triple).trans_lt (Nat.pow_lt_pow_right pp.one_lt ?_)))
          (by rw [(g w).2, mul_one, ← pow_mul]; exact_mod_cast shift_two))) (by positivity)
        rcases (triple_product_cubic_bound U u).1.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      · rw [show k e w = 0 from if_neg c]; simp
    rw [height_sum_over_finset _ sf, mul_left_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ fun U u => ?_).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast square_cubic_bound) (by positivity)))
    have hh : ∀ e, ht (f e j) = ht j := fun e => letI := (f e).toAlgebra; height_invariant_under_extension j
    refine (G p i y U hp ((Nat.one_le_pow _ _ n1).trans shift_two) degree_triple (triple_product_cubic_bound U u).1 L κ P.τ (Q e) (f ι j) (f e j)
      ((hf _ _).trans hj) (by rw [hf, ← hσ, hj, sigma_tau_consistency (hM e)]) st.cm ((C _ P).2 _ st.cm (four_arg_typed_product e) (pointwise_has_witness e)).1 (s U)
      (fun w _ => k e w) fun w => ?_).trans (by
        rw [hh, hh, pl, pl, ← mul_assoc, mul_left_comm (n : ℝ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (triple_product_cubic_bound U u).2 (by positivity)) (by linarith [pow_nonneg relative_measure_of_cell_submodule 3])
          (by positivity) (by positivity))
    by_cases c : residue_norm_map w e ∧ subgroup_map p (g w).1 ∈ U
    swap
    · rw [show s U w = ∅ from if_neg c]; simp
    rw [show s U w = {R w} from if_pos c]
    obtain ⟨c, -⟩ := c
    obtain ⟨r, i, z⟩ := c.2.2
    have v := (t1 w c.1).2 e r i z
    have ke : (k e w : ℤ) = _ := (congrArg Nat.cast (if_pos c)).trans (Int.toNat_of_nonneg (zero_le_one.trans (ceiling_quotient_formula w e c)))
    rw [basic_pair_val_eq_real c.2.1, ← ke, Valuation.map_sub_swap, Valuation.map_sub_swap _ (f e iterate_ack_four_le_ack_six)] at v
    have ne : ((Q e).c₄, (Q e).c₆) ≠ ((R w).c₄, (R w).c₆) := fun u => c.2.1 (sub_eq_zero.2 (κ.injective (by
      rw [r2 w c, real_inequality_convexity w c] at u
      rcases t0 w with v | v <;> rw [v, hf ι]
      exacts [(four_element_fin_vector e).trans ((congrArg Prod.fst u).trans h4.symm), (main_result_89 e).trans ((congrArg Prod.snd u).trans reduction_coordinate_height_dichotomy.symm)])))
    refine ⟨fun m => ne (by rw [Finset.mem_singleton.1 m]), by
      rw [Finset.coe_pair]
      rintro _ (rfl | rfl) _ (rfl | rfl) u
      exacts [rfl, (ne u).elim, (ne u.symm).elim, rfl], fun _ m => Finset.mem_singleton.1 m ▸
      ⟨by rw [valuation_log_at, c.1.2.2.1]; simp, height_nonneg_iff_valuation_le_one.2 c.1.2.2.2, height_nonneg_iff_valuation_le_one.2 (by
        simpa [z] using Valuation.map_add_le _ (i _ c.1.2.2.2).le c.1.2.2.2), by exact_mod_cast ke ▸ ceiling_quotient_formula w e c,
        ⟨_, by rw [map_sub, four_element_fin_vector e, hf, h4, r2 w c], v.1⟩, ⟨_, by rw [map_sub, main_result_89 e, hf, reduction_coordinate_height_dichotomy, real_inequality_convexity w c], v.2⟩, zmod4_eval_ring_hom w c⟩⟩
  have main_result_bound : 0 < determinant_weight φ := rpow_pos_of_pos (Nat.cast_pos.2 pp.pos) _
  refine (Finset.sum_le_sum fun e _ => one e _ (by positivity)
    (shifted_pair hp st.ne st.tr st.cm (hM e).2.2.1.ne_zero (hX e))).trans ?_
  simp only [← mul_ite_zero, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  have := mul_le_mul (div_le_div_of_nonneg_left (a := 50) (by norm_num) (by have := pp.pos; positivity)
    (rpow_le_rpow_of_exponent_le (x := p) (y := 1 / 80) (z := 1 / 12) (Nat.one_le_cast.2 pp.pos) (by norm_num)))
    (counting_bound_elliptic I galois_height_and_weighted_combinations hj st ce hd fx σ Q M X hσ hM hX) (by positivity) (by positivity)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have a : 0 ≤ finrank ℚ K * (determinant_weight φ)⁻¹ := by positivity
  have a' : 0 ≤ exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) * ((p : ℝ) ^ (1 / 80 : ℝ))⁻¹ := by positivity
  simp only [div_eq_mul_inv _ (determinant_weight φ), div_eq_mul_inv _ ((p : ℝ) ^ (1 / 80 : ℝ))] at this ⊢
  linarith

end modular_forms_core.H
