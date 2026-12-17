import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace valuation_algebraic_dependence

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem floor_difference {F K : Type} [Field F] [Field K] [Algebra F K] (hK : purely_transcendental F K) (s b : K) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ MvPolynomial.aeval ![s, b] P = 0 := by
  obtain ⟨⟨t, -, hfin⟩, -⟩ := hK
  have h1 : Algebra.trdeg F K ≤ 1 := by
    have : Algebra.IsAlgebraic F⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsAlgebraic (Algebra.adjoin F ({t} : Set K)) K :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin F ({t} : Set K)) F⟮t⟯ K
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({t} : Set K)
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![s, b] := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra kernel_nonzero
    exact h p kernel_nonzero hp
  have h2 := hind.cardinalMk_le_trdeg
  simp at h2
  have := h2.trans h1
  norm_num at this

theorem radical_of_tensor_ideal {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
    (B : Subalgebra O K)
    (h_main_bound_4 : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) :
    ((IsLocalRing.maximalIdeal O).map (algebraMap O B)).IsRadical := by
  let _ : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have := h_main_bound_4 (O ⧸ IsLocalRing.maximalIdeal O)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (IsLocalRing.maximalIdeal O))
    (AlgEquiv.injective _)

theorem valuation_algebraMap_lt_one_iff {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : weighted_homogeneous_support_condition O W) (a : F) (ha : O.valuation a < 1) :
    W.valuation (algebraMap F K a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at ha ⊢
  rcases ha with h | h
  · left
    simp [h]
  · right
    rw [← map_inv₀, hW]
    exact h

theorem lift_sub_le_iff {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : weighted_homogeneous_support_condition O W) (a : F) (ha : a ∈ O) :
    W.valuation (algebraMap F K a) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).mpr ((hW a).mpr ha)

end valuation_algebraic_dependence

namespace valuation_algebraic_dependence

theorem frame_K_nonzero {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W V : ValuationSubring K} (hW : weighted_homogeneous_support_condition O W) {B : Subalgebra O K} {s b : K}
    (hs : s ∈ B) (hb : b ∈ B) (h_wronskian_vanish : (B : Set K) ⊆ W) (h_prod_eq_one : (B : Set K) ⊆ V)
    (hVW : ∀ x ∈ B, V.valuation x < 1 → W.valuation x < 1)
    (h_prob : ∀ a : F, a ∈ O → O.valuation a < 1 → V.valuation (algebraMap F K a) < 1)
    (h_log_sum_bound : W.valuation s < 1) (h_in_span_2 : V.valuation s = 1)
    (P : MvPolynomial (Fin 2) F) (hP0 : P ≠ 0) (hP : MvPolynomial.aeval ![s, b] P = 0) :
    ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits := by
  classical
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa using hP0
  obtain ⟨m₀, h_max_image_12, hm₀⟩ := Finset.exists_max_image P.support
    (fun m => O.valuation (P.coeff m)) hsupp
  have hc0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp h_max_image_12
  set c : (Fin 2 →₀ ℕ) → F := fun m => (P.coeff m₀)⁻¹ * P.coeff m with h_c_def_4
  have c_choice_2 : ∀ m, c m ∈ O := by
    intro m
    by_cases hm : m ∈ P.support
    · rw [← ValuationSubring.valuation_le_one_iff, h_c_def_4, map_mul, map_inv₀]
      have hpos : O.valuation (P.coeff m₀) ≠ 0 := by simpa using hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hpos), mul_one]
      exact hm₀ m hm
    · simp [h_c_def_4, MvPolynomial.notMem_support_iff.mp hm]
  have h_c_m0_eq_one : c m₀ = 1 := inv_mul_cancel₀ hc0
  have hrel : ∑ m ∈ P.support, algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) = 0 := by
    have h1 : ∑ m ∈ P.support, algebraMap F K (P.coeff m) * s ^ (m 0) * b ^ (m 1) = 0 := by
      rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two, mul_assoc]
    simp only [h_c_def_4, map_mul, mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← mul_assoc, h1, mul_zero]
  set S := P.support with h_s_def_3
  set U := S.filter (fun m => O.valuation (c m) = 1) with submatrix_def
  have hcle : ∀ m, O.valuation (c m) ≤ 1 := fun m =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (c_choice_2 m)
  have norm_sq_eq_3 : ∀ m ∈ S, m ∉ U → O.valuation (c m) < 1 := by
    intro m hm h_mem_nhds
    refine lt_of_le_of_ne (hcle m) ?_
    intro h
    exact h_mem_nhds (Finset.mem_filter.mpr ⟨hm, h⟩)
  have m0_in_u : m₀ ∈ U := Finset.mem_filter.mpr ⟨h_max_image_12, by rw [h_c_m0_eq_one, map_one]⟩
  obtain ⟨m₁, h_min_image_3, hm₁⟩ := Finset.exists_min_image U (fun m => m 0) ⟨m₀, m0_in_u⟩
  set k := m₁ 0 with k_def
  set E := U.filter (fun m => m 0 = k) with h_e_def_2
  have mem_filter_set : m₁ ∈ E := Finset.mem_filter.mpr ⟨h_min_image_3, rfl⟩
  obtain ⟨m₂, h_max_image_3, hm₂⟩ := Finset.exists_max_image E (fun m => m 1) ⟨m₁, mem_filter_set⟩
  set e := m₂ 1 with euler_eval_def
  obtain ⟨h_mem_filter_2, filter_condition⟩ := Finset.mem_filter.mp h_max_image_3
  obtain ⟨mem_filter_elem, hu1⟩ := Finset.mem_filter.mp h_mem_filter_2
  set u := c m₂ with hu_def
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  have u_inv_in_o : u⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have hvb : W.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (h_wronskian_vanish hb)
  have hwb : V.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (h_prod_eq_one hb)
  have h_nonvanishing_14 : ∀ m, algebraMap F K (c m) ∈ B := fun m => B.algebraMap_mem ⟨c m, c_choice_2 m⟩
  set measurability_and_transfer := ∑ m ∈ S.filter (fun m => ¬ m 0 < k), algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1)
    with h_case_4
  have hsplit : s ^ k * measurability_and_transfer =
      - ∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) := by
    rw [eq_neg_iff_add_eq_zero, ← hrel, ← Finset.sum_filter_add_sum_filter_not S (fun m => m 0 < k),
      add_comm, h_case_4, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [show s ^ (m 0) = s ^ k * s ^ (m 0 - k) by rw [← pow_add, Nat.add_sub_cancel' hm']]
    ring
  have h_witness_29 : V.valuation
      (∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_mem_filter_5, main_conjunction_third_group_holds⟩ := Finset.mem_filter.mp hm
    have h_mem_nhds : m ∉ U := fun h => (not_le.mpr main_conjunction_third_group_holds) (hm₁ m h)
    have h1 := h_prob (c m) (c_choice_2 m) (norm_sq_eq_3 m h_mem_filter_5 h_mem_nhds)
    rw [map_mul, map_mul, map_pow, h_in_span_2, one_pow, mul_one]
    calc V.valuation (algebraMap F K (c m)) * V.valuation (b ^ (m 1))
        ≤ V.valuation (algebraMap F K (c m)) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one₀ zero_le hwb
      _ < 1 := by rw [mul_one]; exact h1
  have h_sum_mem_2 : measurability_and_transfer ∈ B := Subalgebra.sum_mem _ fun m _ =>
    mul_mem (mul_mem (h_nonvanishing_14 m) (pow_mem hs _)) (pow_mem hb _)
  have aeval_x_in_q : V.valuation measurability_and_transfer < 1 := by
    have h : V.valuation (s ^ k * measurability_and_transfer) = V.valuation measurability_and_transfer := by
      rw [map_mul, map_pow, h_in_span_2, one_pow, one_mul]
    rw [← h, hsplit, Valuation.map_neg]
    exact h_witness_29
  have h_zmod2 := hVW measurability_and_transfer h_sum_mem_2 aeval_x_in_q
  set S' := S.filter (fun m => ¬ m 0 < k) with filtered_set
  set f : (Fin 2 →₀ ℕ) → K := fun m => algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1) with hf_def
  have sum_filter_split := Finset.sum_filter_add_sum_filter_not S' (fun m => m 0 = k) f
  have global_presentation_existence_conjecture_trivial : W.valuation (∑ m ∈ S'.filter (fun m => ¬ m 0 = k), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨mem_filter_left, main_conjunction_third_group_holds⟩ := Finset.mem_filter.mp hm
    have h_step_result_2 : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp mem_filter_left).2
    have hpos : m 0 - k ≠ 0 := by omega
    rw [hf_def, map_mul, map_mul, map_pow, map_pow]
    have ha := lift_sub_le_iff hW (c m) (c_choice_2 m)
    have homogeneous_submodule_as_span : W.valuation s ^ (m 0 - k) < 1 := pow_lt_one₀ zero_le h_log_sum_bound hpos
    have uniform_height_bound_for_large_k : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ 1 * W.valuation s ^ (m 0 - k) * 1 := by gcongr
      _ < 1 := by rw [one_mul, mul_one]; exact homogeneous_submodule_as_span
  have hv1 : W.valuation (∑ m ∈ S'.filter (fun m => m 0 = k), f m) < 1 := by
    have h := Valuation.map_sub_lt _ (show W.valuation measurability_and_transfer < 1 from h_zmod2) global_presentation_existence_conjecture_trivial
    rwa [h_case_4, ← sum_filter_split, add_sub_cancel_right] at h
  set schwarz_lemma_monotonicity := S'.filter (fun m => m 0 = k) with h_schwarz_support
  have h_sum_filter_split := Finset.sum_filter_add_sum_filter_not schwarz_lemma_monotonicity (fun m => m 1 ≤ e) f
  have h_four_le_v : W.valuation (∑ m ∈ schwarz_lemma_monotonicity.filter (fun m => ¬ m 1 ≤ e), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_mem_filter_9, mem_map_witness⟩ := Finset.mem_filter.mp hm
    obtain ⟨mem_filter_left, main_conjunction_third_group_holds⟩ := Finset.mem_filter.mp h_mem_filter_9
    have h_mem_filter_5 : m ∈ S := (Finset.mem_filter.mp mem_filter_left).1
    have h_mem_nhds : m ∉ U := fun h => mem_map_witness (hm₂ m (Finset.mem_filter.mpr ⟨h, main_conjunction_third_group_holds⟩))
    have ha := valuation_algebraMap_lt_one_iff hW (c m) (norm_sq_eq_3 m h_mem_filter_5 h_mem_nhds)
    rw [hf_def, map_mul, map_mul, map_pow, map_pow]
    have homogeneous_submodule_as_span : W.valuation s ^ (m 0 - k) ≤ 1 := pow_le_one₀ zero_le h_log_sum_bound.le
    have uniform_height_bound_for_large_k : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ W.valuation (algebraMap F K (c m)) * 1 * 1 := by gcongr
      _ < 1 := by rw [mul_one, mul_one]; exact ha
  have h_projection_2 : W.valuation (∑ m ∈ schwarz_lemma_monotonicity.filter (fun m => m 1 ≤ e), f m) < 1 := by
    have h := Valuation.map_sub_lt _ hv1 h_four_le_v
    rwa [← h_sum_filter_split, add_sub_cancel_right] at h
  set bad_set := schwarz_lemma_monotonicity.filter (fun m => m 1 ≤ e) with bad_set_def
  have h_m2_in_bad_set : m₂ ∈ bad_set := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_filter_elem, ?_⟩, filter_condition⟩,
      le_rfl⟩
    omega
  have bad_set_bound : ∀ m ∈ bad_set, m 0 = k ∧ m 1 ≤ e := fun m hm =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩
  let c_in_o : (Fin 2 →₀ ℕ) → O := fun m => ⟨c m * u⁻¹, mul_mem (c_choice_2 m) u_inv_in_o⟩
  have h_eq_one : c_in_o m₂ = 1 := Subtype.ext (by simp [c_in_o, ← hu_def, mul_inv_cancel₀ hu0])
  set g : Polynomial O := ∑ m ∈ bad_set, Polynomial.C (c_in_o m) * Polynomial.X ^ (m 1) with g_def_2
  refine ⟨g, ?_, ?_⟩
  · rw [g_def_2, ← Finset.add_sum_erase bad_set _ h_m2_in_bad_set, h_eq_one, map_one, one_mul]
    apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun m hm => ?_
    obtain ⟨h_eq_bound, mem_erase_pair⟩ := Finset.mem_erase.mp hm
    obtain ⟨main_conjunction_third_group_holds, mem_map_witness⟩ := bad_set_bound m mem_erase_pair
    have kernel_nonzero : m 1 ≠ e := by
      intro h
      apply h_eq_bound
      ext i
      fin_cases i
      · simp [main_conjunction_third_group_holds, filter_condition]
      · simp [h, euler_eval_def]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne mem_map_witness kernel_nonzero)
  · have hg : Polynomial.aeval b g = algebraMap F K u⁻¹ * ∑ m ∈ bad_set, f m := by
      rw [g_def_2, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨main_conjunction_third_group_holds, -⟩ := bad_set_bound m hm
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hf_def]
      simp only [main_conjunction_third_group_holds, Nat.sub_self, pow_zero, mul_one]
      change algebraMap F K (c m * u⁻¹) * b ^ (m 1) = _
      rw [map_mul]
      ring
    rw [ValuationSubring.mem_nonunits_iff, hg, map_mul]
    calc W.valuation (algebraMap F K u⁻¹) * W.valuation (∑ m ∈ bad_set, f m)
        ≤ 1 * W.valuation (∑ m ∈ bad_set, f m) := by gcongr; exact lift_sub_le_iff hW _ u_inv_in_o
      _ < 1 := by rw [one_mul]; exact h_projection_2

end valuation_algebraic_dependence

theorem valuation_algebraic_dependence : scheme_prop_c := by
  intro h_extra_83 hComp F K _ _ _ _ hK O d hO hd B θ hB
  have : IsDiscreteValuationRing O := (h_extra_83 F O hO).1
  have := hB.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have := hB.fraction_ring_representation
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set π : B := algebraMap O B ϖ with pi_def_eq
  have h_level : (π : K) = algebraMap F K (ϖ : F) := rfl
  have h_deformation : (IsLocalRing.maximalIdeal O).map (algebraMap O B) = Ideal.span {π} := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
  have delta_bound_hypothesis : (Ideal.span {π}).IsRadical := h_deformation ▸ valuation_algebraic_dependence.radical_of_tensor_ideal O B hB.red
  have pi_ne_zero_2 : π ≠ 0 := by
    intro h
    apply hϖ.ne_zero
    have h2 : algebraMap F K (ϖ : F) = 0 := by rw [← h_level, h]; rfl
    rw [map_eq_zero_iff _ (algebraMap F K).injective] at h2
    exact Subtype.ext h2
  have h_val_lt_one_15 : O.valuation (ϖ : F) < 1 :=
    (ValuationSubring.valuation_lt_one_iff O ϖ).mp (hmax ▸ Ideal.mem_span_singleton_self ϖ)
  have exists_orthogonal_nilpotent_element := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {π})
  have hC : ∀ q ∈ (Ideal.span {π}).minimalPrimes, ∃ V : ValuationSubring K,
      (∀ f, f ∈ V ↔ ∃ a s : B, s ∉ q ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ V.nonunits ↔ a ∈ q) ∧
        IsCoatom V := by
    intro q hq
    obtain ⟨V, h1, h2, -, h4⟩ := hComp K B.toSubring π q inferInstance hB.fraction_ring_representation pi_ne_zero_2 delta_bound_hypothesis hq
    exact ⟨V, h1, h2, h4⟩
  choose! height_pi_product h_height_pi h_height_prod height_pi_component using hC
  refine ⟨exists_orthogonal_nilpotent_element.toFinset.image height_pi_product, ?_⟩
  intro W h_witness_153 hW h_wronskian_vanish b hb
  have w_ne_top : W ≠ ⊤ := by
    intro h
    apply hO
    ext a
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => (hW a).mp (h ▸ ValuationSubring.mem_top _)⟩
  have h_subring_le : B.toSubring ≤ W.toSubring := fun x hx => h_wronskian_vanish hx
  set p : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion h_subring_le) with poly_map_exists
  have hp : ∀ x : B, x ∈ p ↔ W.valuation (x : K) < 1 := fun x =>
    ValuationSubring.valuation_lt_one_iff W (Subring.inclusion h_subring_le x)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hπp : Ideal.span {π} ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hp π).mpr (valuation_algebraic_dependence.valuation_algebraMap_lt_one_iff hW _ h_val_lt_one_15)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hπp
  have h_prime_3 : q.IsPrime := hq.1.1
  have h_mu_prop_2 : ∀ x : B, W.valuation (x : K) ≤ 1 := fun x =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (h_wronskian_vanish x.2)
  by_cases hpq : p ≤ q
  · exfalso
    apply h_witness_153
    have hle : height_pi_product q ≤ W := by
      intro f hf
      obtain ⟨a, t, ht, rfl⟩ := (h_height_pi q hq f).mp hf
      have ht' : W.valuation (t : K) = 1 :=
        le_antisymm (h_mu_prop_2 t) (not_lt.mp fun h => ht (hpq ((hp t).mpr h)))
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, ht', div_one]
      exact h_mu_prop_2 a
    have heq : height_pi_product q = W := by
      by_contra kernel_nonzero
      exact w_ne_top ((height_pi_component q hq).2 W (lt_of_le_of_ne hle kernel_nonzero))
    rw [Finset.mem_image]
    exact ⟨q, exists_orthogonal_nilpotent_element.mem_toFinset.mpr hq, heq⟩
  · obtain ⟨s, homogeneous_submodule_as_span, hsq⟩ := Set.not_subset.mp hpq
    obtain ⟨P, hP0, hP⟩ := valuation_algebraic_dependence.floor_difference hK (s : K) b
    have h_prod_eq_one : (B : Set K) ⊆ height_pi_product q := by
      intro x hx
      refine (h_height_pi q hq x).mpr ⟨⟨x, hx⟩, 1, ?_, by simp⟩
      exact (Ideal.ne_top_iff_one q).mp h_prime_3.ne_top
    have hwB : ∀ x : B, (height_pi_product q).valuation (x : K) ≤ 1 := fun x =>
      (ValuationSubring.valuation_le_one_iff _ _).mpr (h_prod_eq_one x.2)
    have hVW : ∀ x ∈ B, (height_pi_product q).valuation x < 1 → W.valuation x < 1 := by
      intro x hx hxv
      have h1 : (⟨x, hx⟩ : B) ∈ q := (h_height_prod q hq ⟨x, hx⟩).mp
        ((ValuationSubring.mem_nonunits_iff _).mpr hxv)
      exact (hp ⟨x, hx⟩).mp (hqp h1)
    have h_pi : (height_pi_product q).valuation (π : K) < 1 := by
      have h1 : π ∈ q := hq.1.2 (Ideal.mem_span_singleton_self π)
      exact (ValuationSubring.mem_nonunits_iff _).mp ((h_height_prod q hq π).mpr h1)
    have h_prob : ∀ a : F, a ∈ O → O.valuation a < 1 → (height_pi_product q).valuation (algebraMap F K a) < 1 := by
      intro a ha hav
      have ha' : (⟨a, ha⟩ : O) ∈ Ideal.span {ϖ} := by
        rw [← hmax]
        exact (ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩).mpr hav
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
      have hac : algebraMap F K a = (algebraMap O B c : K) * (π : K) := by
        change algebraMap F K a = algebraMap F K (c : F) * algebraMap F K (ϖ : F)
        rw [← map_mul]
        exact congrArg (algebraMap F K) (congrArg Subtype.val hc).symm
      rw [hac, map_mul]
      calc (height_pi_product q).valuation (algebraMap O B c : K) * (height_pi_product q).valuation (π : K)
          ≤ 1 * (height_pi_product q).valuation (π : K) := by gcongr; exact hwB _
        _ < 1 := by rw [one_mul]; exact h_pi
    have h_log_sum_bound : W.valuation (s : K) < 1 := (hp s).mp homogeneous_submodule_as_span
    have h_in_span_2 : (height_pi_product q).valuation (s : K) = 1 := le_antisymm (hwB s) (not_lt.mp fun h =>
      hsq ((h_height_prod q hq s).mp ((ValuationSubring.mem_nonunits_iff _).mpr h)))
    exact valuation_algebraic_dependence.frame_K_nonzero hW s.2 hb h_wronskian_vanish h_prod_eq_one hVW h_prob h_log_sum_bound h_in_span_2 P hP0 hP

end bounded_height_framework.scheme_height_bounds.Scheme
