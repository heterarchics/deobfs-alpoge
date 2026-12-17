module
public import Proofs.weber_addition_relation
public import Proofs.special_matrix_reduction
public import Proofs.residue_char_valuation
public import Proofs.galois_ring_integer_action

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace modular_forms_core.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ : mat2_zmod_p p}

theorem scaled_j (hE : Ext) (hC : frobenius_data_unitary_approximation_setup) (hI : pair_compatibility_modular_forms_core) (hp : 37 ≤ p) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {τ : ℍ} {j : K} (hj : ι j = modular_j_invariant_ratio τ) (S : good_ordinary_point ι τ φ) (ce : squarefree_det_condition p τ) : ∃ (T : Type) (_ : Fintype T) (Q : T → dual_pair_separation)
    (U : T → Sub p), Fintype.card T ≤ 2 * finrank ℚ K ∧
    (∀ t, local_data_structure_local_embedding_approximation_2 (if φ.det = 0 then 3 else 2) (U t) ∧ ∃ σ : ℂ ≃+* ℂ, σ (modular_j_invariant_ratio τ) = modular_j_invariant_ratio (Q t).τ) ∧
    (∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (modular_j_invariant_ratio τ) = modular_j_invariant_ratio (Q t).τ ∧ (∀ a, a ≠ 0 → ρ (weber_function p a τ) = weber_function p (N *ᵥ a) (Q t).τ) ∧
      ρ (std_add_char_zmod p) = std_add_char_zmod p ^ N.det.val) ∧
    ∑ t, (1 + wt_sum (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (U t) τ (Q t).τ) ≤
      150 * (finrank ℚ K + determinant_weight φ * √(finrank ℚ K)) := by
  obtain ⟨P, rfl⟩ := D.param_matrix τ
  obtain ⟨W, V, between_points_inequality, -, hW, -, block_to_move_alt⟩ := la hp S.ne S.tr 0
  choose rep hrep using j_invariant_six_properties_conjunction.1.1
  have ex : ∀ (σ : ℂ ≃+* ℂ) (P : dual_pair_separation) (t : ℍ), no_nontrivial_self_pairs P.τ → σ (modular_j_invariant_ratio P.τ) = modular_j_invariant_ratio t → ∃ (Q : dual_pair_separation) (M : mat2_zmod_p p), Q.τ = t ∧
      uniform_shift_bound_section_bundle_quotient σ P Q p M ∧ σ (std_add_char_zmod p) = std_add_char_zmod p ^ M.det.val := fun σ P t c e => by
    obtain ⟨Q, a, b, d⟩ := D.implies_sieve_eventually P e
    obtain ⟨M, h⟩ := ((hC σ P).2 Q c b d).2 p (by omega)
    exact ⟨Q, M, a, h⟩
  choose σ hσ using (hE K ι).1
  choose Q M ring_of_integers_equiv_primitive_recursive_computability r _ using fun κ => ex (σ κ) P (rep (κ j)) S.cm (by rw [← hj, hσ, hrep])
  have u := fun κ => (r κ).2.2.1
  have u' : ∀ {A B : mat2_zmod_p p}, IsUnit A.det → IsUnit B.det → IsUnit (A⁻¹ * B).det := fun a b => by
    rw [det_mul]; exact (isUnit_nonsing_inv_det _ a).mul b
  have tr : ∀ {A B C : mat2_zmod_p p}, IsUnit B.det → almost_commutes_with_matrix φ (A⁻¹ * B) → almost_commutes_with_matrix φ (B⁻¹ * C) → almost_commutes_with_matrix φ (A⁻¹ * C) := fun b x y => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ b] using is_special_mul x y
  let s : Setoid (K →+* ℂ) := ⟨fun a b => (Q a).τ = (Q b).τ ∧ almost_commutes_with_matrix φ ((M a)⁻¹ * M b),
    fun a => ⟨rfl, 1, by simp [nonsing_inv_mul _ (u a)]⟩, fun {a b} h => ⟨h.1.symm, by
      simpa only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (u a)] using is_special_inv S.ne (u' (u a) (u b)) h.2⟩,
    fun a b => ⟨a.1.trans b.1, tr (u _) a.2 b.2⟩⟩
  have cd : Fintype.card (Quotient s) ≤ finrank ℚ K := (Fintype.card_quotient_le s).trans_eq (Embeddings.card K ℂ)
  refine ⟨Quotient s × W, inferInstance, fun t => Q t.1.out, fun t => map_scalar_mult (M t.1.out) 1 t.2, ?_,
    fun t => ⟨change_of_basis_preserves_property (u _).ne_zero (by simp) (hW _ t.2.2).1, _, D.sigma_tau_consistency (r _)⟩, fun ρ => ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, mul_comm]; exact Nat.mul_le_mul between_points_inequality cd
  · let κ := ρ.toRingHom.comp ι
    obtain ⟨one_le_I1, three_le_two_pow_I1⟩ : s.r (Quotient.mk s κ).out κ := Quotient.mk_out κ
    have fx : ∀ x, (ρ.trans (σ κ).symm) (ι x) = ι x := fun x => (RingEquiv.symm_apply_eq _).2 (hσ κ x).symm
    obtain ⟨P₁, P₁', M₁, c, e1, e2, r1, n1⟩ := S.fix _ fx
    obtain ⟨P₃, M₃, eval_rename_sum_inr_eq_aeval_map, real_inequality_convexity, -⟩ := ex (σ κ) P₁' (Q κ).τ (e2 ▸ S.cm) (e2 ▸ D.sigma_tau_consistency (r κ))
    have z : ∀ x, ρ x = σ κ ((ρ.trans (σ κ).symm) x) := fun x => by simp
    have zmod4_eval_ring_hom : uniform_shift_bound_section_bundle_quotient ρ P₁ P₃ p (M₃ * M₁) := ⟨by rw [z, r1.1, real_inequality_convexity.1], by rw [z, r1.2.1, real_inequality_convexity.2.1],
      by rw [det_mul]; exact real_inequality_convexity.2.2.1.mul r1.2.2.1, fun a ha => by
        rw [z, r1.2.2.2 a ha, real_inequality_convexity.2.2.2 _ fun x => ha (eq_zero_of_mulVec_eq_zero r1.2.2.1.ne_zero x), mulVec_mulVec]⟩
    obtain ⟨P', N, bounded_height_and_index_main_implication, etale_lifting_2, ζ⟩ := ex ρ P P₃.τ S.cm (e1 ▸ D.sigma_tau_consistency zmod4_eval_ring_hom)
    have nm : almost_commutes_with_matrix φ ((M κ)⁻¹ * N) := by
      have n1 : almost_commutes_with_matrix φ M₁ := ⟨c, n1⟩
      rcases matrix_sign_uniqueness hC hI (e1 ▸ S.cm) zmod4_eval_ring_hom etale_lifting_2 e1.symm bounded_height_and_index_main_implication with rfl | rfl <;>
        rcases matrix_sign_uniqueness hC hI S.cm (r κ) real_inequality_convexity e2 eval_rename_sum_inr_eq_aeval_map with rfl | rfl <;>
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, nonsing_inv_mul_cancel_left _ _ (u κ), n1, is_special_neg n1]
    obtain ⟨U, hU, m⟩ := (block_to_move_alt _ (u' (u _) etale_lifting_2.2.2.1).ne_zero (tr (u κ) three_le_two_pow_I1 nm)).1
    refine ⟨(.mk s κ, ⟨U, hU⟩), N, ?_, ?_, fun a ha => ?_, ζ⟩
    · simpa only [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ (u _)] using
        (mem_image_iff_preimage_mem (h := 1) (u (Quotient.mk s κ).out).ne_zero (by simp)).2 m
    · rw [one_le_I1, ← eval_rename_sum_inr_eq_aeval_map, ← bounded_height_and_index_main_implication, D.sigma_tau_consistency etale_lifting_2]
    · rw [one_le_I1, ← eval_rename_sum_inr_eq_aeval_map, ← bounded_height_and_index_main_implication, weber_function_product_formula, weber_function_product_formula, ← etale_lifting_2.1, ← etale_lifting_2.2.1, ← etale_lifting_2.2.2.2 a ha]; simp [map_ofNat]
  · have q := (norm_phi_properties φ).1
    have d1 : 1 ≤ √(finrank ℚ K) := one_le_sqrt.2 (Nat.one_le_cast.2 finrank_pos)
    rw [Fintype.sum_prod_type_right]
    refine (sum_le_card_nsmul _ _ (75 * (finrank ℚ K + determinant_weight φ * √(finrank ℚ K))) fun U _ => ?_).trans ?_
    · choose b m h1 h2 using fun t : Quotient s => main_counting_bound_elliptic_curve_valuation_approximation (u t.out) (hW _ U.2).2.1 (hW _ U.2).2.2 (τ' := (Q t.out).τ) S.cm
      have k : ∀ c, ∑ t with b t = c, 1 / √(m t) ≤ 3 * √(finrank ℚ K) := fun c => by
        rw [← sum_filter_of_ne (p := fun t => m t ≠ 0) fun t _ h z => h (by simp [z]),
          ← sum_image (f := fun n : ℕ => 1 / √n) fun t ht t' ht' e => ?_]
        · refine (sum_inverse_sqrt_bound _).trans ?_
          have := sqrt_le_sqrt ((Nat.cast_le (α := ℝ)).2 ((card_image_le (f := m)).trans
            ((card_le_univ ((univ.filter (b · = c)).filter (m · ≠ 0))).trans cd)))
          linarith
        · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
          obtain ⟨X, a1, a2, a3⟩ := h2 t ht.2
          obtain ⟨X', exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := h2 t' ht'.2
          rw [ht'.1, ← ht.1, ← e] at card_le_two_pow_threshold
          obtain ⟨x, y⟩ := uniqueness_of_reduction S.ne S.tr S.cm ce (D.sigma_tau_consistency (r _)) (D.sigma_tau_consistency (r _)) (u _) (u _) a1 exponential_size_bound a2 product_le_exponential a3 card_le_two_pow_threshold
          rw [ring_of_integers_equiv_primitive_recursive_computability, ring_of_integers_equiv_primitive_recursive_computability, hrep, hrep] at x
          have x : (Q t.out).τ = (Q t'.out).τ := by rw [ring_of_integers_equiv_primitive_recursive_computability, ring_of_integers_equiv_primitive_recursive_computability, x]
          exact Quotient.out_equiv_out.1 ⟨x, y x⟩
      refine (sum_le_sum fun t _ => add_le_add_right (h1 t) 1).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
      rw [← sum_fiberwise univ b, Fintype.sum_bool]
      have : (Fintype.card (Quotient s) : ℝ) ≤ finrank ℚ K := Nat.cast_le.2 cd
      nlinarith [k true, k false, Nat.cast_nonneg (α := ℝ) (finrank ℚ K)]
    · rw [nsmul_eq_mul, card_univ, Fintype.card_coe, ← mul_assoc]
      have : (W.card : ℝ) ≤ 2 := by exact_mod_cast between_points_inequality
      gcongr; linarith

theorem j_invariant_injective_on_l_level {l : ℕ} (hl : l.Prime) {τ : ℍ} (c : no_nontrivial_self_pairs τ) : Function.Injective fun B => modular_j_invariant_ratio (farey_transform l B τ) := by
  intro B B' e
  obtain ⟨g, e⟩ := (j_invariant_six_properties_conjunction.1.2 _ _).1 e
  have k := matrix_relation_and_det hl.pos
  have := Fact.mk hl
  have s := D.weighted_by_measure c (D.squarefree_det_implies ((k B' τ).2 ▸ (D.negation_vector l).squarefree)) (k B' τ).1 (e ▸ relation_trans_composition (sl2z_action_maps_tau g _) (k B τ).1)
    (by rw [det_mul, g.2, one_mul, (k B τ).2, (k B' τ).2])
  have s := s.imp (congrArg (subgroup_map l)) (congrArg (subgroup_map l))
  rw [cast_zmod_mul] at s
  generalize subgroup_map l g.1 = G at s
  rcases B with _ | a <;> rcases B' with _ | b <;> simp [matrix_eq_iff_entrywise_eq, congruence_matrix_family, subgroup_map, mul_apply] at s ⊢
  · grind
  · exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by grind)) a.2 b.2)

theorem j_invariant_not_zero_or_1728_elliptic_curve_valuation_approximation {τ : ℍ} (c : no_nontrivial_self_pairs τ) : modular_j_invariant_ratio τ ≠ 0 ∧ modular_j_invariant_ratio τ ≠ 1728 := by
  have e := j_invariant_six_properties_conjunction.2.2.2.2.2 τ
  have : Nat.card {g : SL(2, ℤ) // g • τ = τ} ≤ 2 := (Set.ncard_le_ncard (s := {g : SL(2, ℤ) | g • τ = τ}) (t := {1, -1})
    fun g h => (D.weighted_by_measure c (D.squarefree_det_implies (by simp)) (D.identity_equivalence τ) (by simpa only [h.out] using sl2z_action_maps_tau g τ) (by simp)).imp
      Subtype.ext Subtype.ext).trans ((Set.ncard_insert_le _ _).trans (by simp))
  rw [e] at this
  constructor <;> intro z <;> simp [z] at this

theorem integral_criterion_via_valuation_rings {z : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, IsIntegral ℚ x → x ∈ O) → z ∈ O) : IsIntegral ℚ z := by
  by_contra c
  have : IsIntegrallyClosedIn (integralClosure ℚ ℂ).toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℚ ℂ) ℂ)
  obtain ⟨O, a, b⟩ := (integralClosure ℚ ℂ).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn c
  exact b (h O a)

theorem field {Z : Set ℂ} (f : Z.Finite) (h : ∀ z ∈ Z, IsIntegral ℚ z) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Z ⊆ L := by
  let g := ∏ z ∈ f.toFinset, minpoly ℚ z
  have := IntermediateField.adjoin_rootSet_isSplittingField (p := g) (IsAlgClosed.splits (g.map (algebraMap ℚ ℂ)))
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (g.rootSet ℂ)) g
  refine ⟨IntermediateField.adjoin ℚ (g.rootSet ℂ), Polynomial.IsSplittingField.finiteDimensional _ g, ⟨⟩, fun z hz => IntermediateField.subset_adjoin _ _
    (Polynomial.mem_rootSet.2 ⟨prod_ne_zero_iff.2 fun z hz => minpoly.ne_zero (h z (by simpa using hz)), ?_⟩)⟩
  rw [map_prod]
  exact prod_eq_zero (f.mem_toFinset.2 hz) (minpoly.aeval _ _)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

theorem valuation_bound_for_fixed_elements {z : L} (h : ∀ σ, valuation_approximately_fixed w σ → σ z = z) (v : w.valuation L z < 1) :
    w.valuation L z ≤ w.valuation L (F.frobenius_power_apply w) := by
  let K := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
  have n := (F.not_div_different_iff_inertia_fixes_K w K).2 fun σ a x => x.2 ⟨σ, (F.equiv_conj_or_inertia w σ).1 a⟩
  rw [F.different_ideal_mapped, F.divisibility_map_iff_under] at n
  obtain ⟨z, rfl⟩ : ∃ y : K, algebraMap K L y = z := ⟨⟨z, fun σ => h _ ((F.equiv_conj_or_inertia w _).2 σ.2)⟩, rfl⟩
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hl := F.residue_char_prime w
  have := Fact.mk hl
  rw [← map_natCast (algebraMap K L)]
  simp only [← HeightOneSpectrum.valuation_liesOver L (w.under (𝓞 K)) w] at v ⊢
  refine pow_le_pow_left' ?_ _
  have v := lt_of_not_ge fun c => v.not_ge (one_le_pow_of_one_le' c _)
  have k : ¬(w.under (𝓞 K)).valuation K (F.frobenius_power_apply w) ≤ WithZero.exp (-(2 : ℕ) : ℤ) := fun c => n (by
    rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_le_pow_iff_dvd] at c
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(F.frobenius_power_apply w : ℤ)}) (w.asIdeal.under (𝓞 K)) 2
      (by simpa using hl.ne_zero) (by rwa [Ideal.map_span, Set.image_singleton, map_natCast]))
  generalize (w.under (𝓞 K)).valuation K z = a at v
  generalize (w.under (𝓞 K)).valuation K _ = b at k
  rcases eq_or_ne a 0 with rfl | a0
  · exact zero_le
  rcases eq_or_ne b 0 with rfl | index_three
  · exact absurd zero_le k
  rw [← WithZero.exp_log a0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at v
  rw [← WithZero.exp_log index_three, WithZero.exp_le_exp] at k
  rw [← WithZero.exp_log a0, ← WithZero.exp_log index_three, WithZero.exp_le_exp]
  omega

theorem iterated_frobenius : ∃ σ : L ≃ₐ[ℚ] L, (∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ F.frobenius_power_apply w) < 1) ∧
    ∀ x, w.valuation L x ≤ 1 → (∀ ρ, valuation_approximately_fixed w ρ → ρ x = x) → w.valuation L (σ x - x ^ F.frobenius_power_apply w) ≤ w.valuation L (F.frobenius_power_apply w) := by
  have hl := F.residue_char_prime w
  obtain ⟨σ, h⟩ := galois_prime_ideal_splitting (K := ℚ) (w.under (𝓞 ℚ)) _ hl (by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem (w.under (𝓞 ℚ)).asIdeal).2
      (show (F.frobenius_power_apply w : 𝓞 ℚ) ∈ _ from Ideal.mem_comap.2 (by rw [map_natCast]; exact (F.mem_ideal_iff_dvd_char w _).2 dvd_rfl)))
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_self, pow_one] at this
    exact ((Nat.dvd_prime hl).1 this).resolve_left (HeightOneSpectrum.one_lt_absNorm _).ne') w rfl
  have a : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x) ≤ 1 := fun x hx => by
    simpa using Valuation.map_add_le _ (h x hx).le (show w.valuation L (x ^ F.frobenius_power_apply w) ≤ 1 by
      rw [map_pow]; exact pow_le_one' hx _)
  refine ⟨σ, h, fun x hx f => valuation_bound_for_fixed_elements w (fun ρ r => ?_) (h x hx)⟩
  have := f (σ⁻¹ * ρ * σ) fun y hy => by
    by_contra! c
    have k := a _ ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ c))
    have n : σ ((σ⁻¹ * ρ * σ) y - y) ≠ 0 := fun z => by rw [(map_eq_zero σ).1 z] at c; simp at c
    rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n)] at k
    exact (r _ (a y hy)).not_ge (by simpa using k)
  rw [map_sub, map_pow, f ρ r, show ρ (σ x) = σ x by simpa using congrArg σ this]

end
end modular_forms_core.I
