import Proofs.derivation_discriminant_valuation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
open valuation_derivation_degree.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem norm_ball_product_coeff {R : Subring K} {p q : K[X]} (hp : ∀ n, p.coeff n ∈ R) (hq : ∀ n, q.coeff n ∈ R) :
    ∀ n, (p * q).coeff n ∈ R := fun n => by
  rw [coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hp _) (hq _)

theorem coeff_finset_prod_in_subring {R : Subring K} {ι : Type} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, ∀ n, (p i).coeff n ∈ R) : ∀ n, (∏ i ∈ s, p i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact norm_ball_product_coeff (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem coeff_linear_factor_in_subring {R : Subring K} {a : K} (ha : a ∈ R) : ∀ n, (X - Polynomial.C a).coeff n ∈ R := by
  intro n
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs
  all_goals first
    | exact R.sub_mem R.one_mem ha
    | exact R.sub_mem R.one_mem R.zero_mem
    | exact R.sub_mem R.zero_mem ha
    | exact R.sub_mem R.zero_mem R.zero_mem

theorem derivative_coeff_in_subring {R : Subring K} {G : K[X][Y]} (hG : ∀ i j, (G.coeff i).coeff j ∈ R) :
    ∀ i j, ((derivative G).coeff i).coeff j ∈ R := fun i j => by
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C]
  exact R.mul_mem (hG _ _) (R.add_mem (natCast_mem R _) R.one_mem)

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L]

theorem existence_of_integral_structure (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q) (hν : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (d : Derivation K L L) (C : valuation_finsupp_type K L)
    (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) (k : ℕ) (η : L) (hη : monic_root_nondeg_deriv W d k (C + ∑ j, scaled_y0 (Q j)) f η)
    (B : PowerBasis K⟮f⟯ L) (D : K[X]) (hz : B.gen ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) (h_bound_14 : ∀ n, D.coeff n ∈ W)
    (h_dual_deriv_3 : W.valuation D.leadingCoeff = 1)
    (h_integrality_5 : aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)) :
    ∃ (c : reduction_problem_data K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧ c.h = Polynomial.C p ∧ c.hahn_series_embedding_condition W ⊤ ∧
      c.good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧ is_unit_in_subring_valuation_ring_axioms (c.ring W.toSubring) (η / c.log_of_bounded Q d ^ k) := by
  classical
  have hf := ν.tr
  have := transcendental_finite_dimensional_valuation_derivation_degree hf
  have hc := h.closure K L W hW f hf
  have hb := h.basic K L W hW
  have kernel_nonzero := hc.2.1
  have h_c_sq_bound := hc.2.2.2.1
  have h_applied_11 := hc.2.2.2.2.1
  have le_valuation_subring := hb.2.2.1
  clear hc hb
  obtain ⟨G, measurable_g, h_dim_bound_4, h_map_eq_meet⟩ := bivariate_poly_factor_of_minpoly h W hW hf hz
  have hQ := filter_indices_by_bool h W hW ν hν
  have hu0 : D.leadingCoeff ≠ 0 := fun e => by simp [e] at h_dual_deriv_3
  have hiff_2 : D.leadingCoeff⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h_dual_deriv_3, inv_one])
  obtain ⟨p, poly_map_exists⟩ : ∃ p : K[X], p = Polynomial.C D.leadingCoeff⁻¹ * D *
      ∏ j, (X - Polynomial.C ((Q j).ev f)) := ⟨_, rfl⟩
  have pm_intertwining : p.Monic := by
    rw [poly_map_exists]
    refine Monic.mul ?_ (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hu0)
  have hpW : ∀ n, p.coeff n ∈ W.toSubring := by
    rw [poly_map_exists]
    refine norm_ball_product_coeff (norm_ball_product_coeff (fun n => ?_) fun n => h_bound_14 n)
      (coeff_finset_prod_in_subring _ _ fun j _ => coeff_linear_factor_in_subring (hQ j).2)
    rw [coeff_C]
    split_ifs
    exacts [hiff_2, W.zero_mem]
  let c : reduction_problem_data K L m := ⟨f, B.gen, G, Polynomial.C p, none⟩
  have hh : c.val c.h = aeval f p := constant_polynomial_val_evaluation c p
  have h_blowup_exists : aeval f p ≠ 0 := fun e => hf ⟨p, pm_intertwining.ne_zero, e⟩
  have h_aeval_eq_19 : aeval f p = algebraMap K L D.leadingCoeff⁻¹ * aeval f D *
      ∏ j, (f - algebraMap K L ((Q j).ev f)) := by
    simp [poly_map_exists, map_prod]
  have hP0 : ∏ j, (f - algebraMap K L ((Q j).ev f)) ≠ 0 := fun e => h_blowup_exists (by rw [h_aeval_eq_19, e, mul_zero])
  have hD0 : aeval f D ≠ 0 := fun e => h_blowup_exists (by rw [h_aeval_eq_19, e, mul_zero, zero_mul])
  have hu' : algebraMap K L D.leadingCoeff⁻¹ ≠ 0 := by simpa using hu0
  have h_inv_in_ring_2 : ∀ R : Subring K, (aeval f p)⁻¹ ∈ c.ring R := fun R => by
    rw [← hh]
    exact mem_gen_of_mem_set (by simp)
  have witt_vector_unit_2 : ∀ R : Subring K, W.toSubring ≤ R → (aeval f D)⁻¹ ∈ c.ring R := fun R hR => by
    have e : (aeval f D)⁻¹ = algebraMap K L D.leadingCoeff⁻¹ * (∏ j, (f - algebraMap K L ((Q j).ev f))) *
        (aeval f p)⁻¹ := by
      rw [h_aeval_eq_19]
      field_simp
      rw [div_self (by simpa using hu0)]
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ (algebra_map_mem_gen (hR hiff_2)) (Subring.prod_mem _ fun j _ =>
      Subring.sub_mem _ (mem_gen_of_mem_set (Set.mem_insert _ _)) (algebra_map_mem_gen (hR (hQ j).2)))) (h_inv_in_ring_2 R)
  have house_pow_le_pow_house : ∀ i : ℕ, B.gen ^ i ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := fun i => Subring.pow_mem _ hz i
  have h_witness_153 : ∀ y, y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f → y ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f := fun y hy => ((h_applied_11 y).1 hy).1
  have hdisc : ∀ R : Subring K, W.toSubring ≤ R →
      ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R := fun R hR => h_integrality_5 ▸ witt_vector_unit_2 R hR
  have subring_prop : ∀ R : Subring K, W.toSubring ≤ R → ∀ y,
      (∀ i : Fin B.dim, ((Algebra.trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) →
        y ∈ c.ring R := fun R hR y hy =>
    mem_ring_via_trace_form B R c rfl rfl (hdisc R hR) (fun i j => gen_mono_x hR le_rfl
      (trace_in_gen_valuation_subring h W hW hf (Subring.mul_mem _ (house_pow_le_pow_house _) (house_pow_le_pow_house _)))) hy
  have adjoin_tendsto_subset : ∀ y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, y ∈ c.ring W.toSubring := fun y hy =>
    subring_prop _ le_rfl y fun i => trace_in_gen_valuation_subring h W hW hf (Subring.mul_mem _ hy (house_pow_le_pow_house _))
  have h_adjoint_in_ring : ∀ y ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f, y ∈ c.ring ⊤ := fun y hy =>
    subring_prop _ le_top y fun i => trace_in_gen_top_subring h hf (Subring.mul_mem _ hy (h_witness_153 _ (house_pow_le_pow_house _)))
  have h_deriv_val : c.val (derivative G) = aeval B.gen (derivative (minpoly K⟮f⟯ B.gen)) := by
    rw [val_one_eq, ← Polynomial.derivative_map, h_map_eq_meet, Polynomial.derivative_map, eval_map_algebraMap]
  have hg'inv : ∀ R : Subring K, W.toSubring ≤ R → (c.val (derivative G))⁻¹ ∈ c.ring R :=
    fun R hR => subring_prop R hR _ fun i => by
      rw [h_deriv_val, trace_inverse_derivative_gen_power B i]
      split_ifs
      · simp
      · simp
  have g_in_span : c.val (derivative G) ∈ c.ring W.toSubring := val_poly_in_subring c (derivative_coeff_in_subring h_dim_bound_4)
  have h_hg_at_zero : c.val (derivative G) ≠ 0 := by
    rw [h_deriv_val]
    exact (Algebra.IsSeparable.isSeparable K⟮f⟯ B.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have bounded_integral_power_and_root : c.val c.G = 0 := by
    change c.val G = 0
    rw [val_one_eq]
    change (G.map (aeval f).toRingHom).eval B.gen = 0
    rw [h_map_eq_meet, eval_map_algebraMap, minpoly.aeval]
  have hpV : ∀ V ∈ relevant_valuations_set W f, aeval f p ∈ V.V := fun V hV => ((le_valuation_subring V).2.2.2 f hV).2 p |>.2 hpW
  have complex_sign_to_zmod2 : ∀ x : L, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) →
      (∀ P : place_type_measure_minkowski_constructions K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 x ≤ 1) → x ∈ c.ring W.toSubring := by
    intro x hxV hxP
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Subring.zero_mem _
    obtain ⟨S, hS⟩ : ∃ S : Finset (place_type_measure_minkowski_constructions K L), ∀ P : place_type_measure_minkowski_constructions K L, P.1 (aeval f p) ≠ 1 → P ∈ S :=
      ⟨(polys_coeff_ne_one_finite h_blowup_exists).toFinset, fun P hP =>
        (Set.Finite.mem_toFinset _).2 (show P ∈ {P : place_type_measure_minkowski_constructions K L | P.1 (aeval f p) ≠ 1} from hP)⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.to_fin_conversion x).toNat := ⟨_, rfl⟩
    have hy : aeval f p ^ n * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
      refine (h_applied_11 _).2 ⟨(h_c_sq_bound _).2 fun P hP => ?_, fun V hV =>
        Subring.mul_mem _ (Subring.pow_mem _ (hpV V hV) _) (hxV V hV)⟩
      by_cases hP1 : P.1 (aeval f p) = 1
      · rw [map_mul, map_pow, hP1, one_pow, one_mul]
        exact hxP P hP hP1
      · have hpP : P.1 (aeval f p) < 1 := lt_of_le_of_ne (valuation_polynomial_eval_bound_valuation_derivation_degree P hP p) hP1
        have h1 : 0 < P.to_fin_conversion (aeval f p) := (P.valuation_of_over_prime_positive h_blowup_exists).2 hpP
        have h2 : (-P.to_fin_conversion x).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.to_fin_conversion x).toNat) (hS P hP1)
        rw [← P.valuation_le_one_implies_int_val_nonneg, P.height_one_valuation_mul (pow_ne_zero _ h_blowup_exists) hx0, ← zpow_natCast, P.valuation_int_pow_scales]
        have h3 : ((-P.to_fin_conversion x).toNat : ℤ) ≤ n := by exact_mod_cast h2
        have h4 : -P.to_fin_conversion x ≤ ((-P.to_fin_conversion x).toNat : ℤ) := Int.self_le_toNat _
        nlinarith
    have e : x = aeval f p ^ n * x * ((aeval f p)⁻¹) ^ n := by
      rw [mul_comm (aeval f p ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ h_blowup_exists, one_pow, mul_one]
    rw [e]
    exact Subring.mul_mem _ (adjoin_tendsto_subset _ hy) (Subring.pow_mem _ (h_inv_in_ring_2 _) _)
  have hreg : ∀ P : place_type_measure_minkowski_constructions K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → ∀ y ∈ c.ring ⊤, P.1 y ≤ 1 := by
    intro P hP hP1 y hy
    have hle : c.ring ⊤ ≤ P.1.valuationSubring.toSubring := by
      refine gen_le_iff.2 ⟨fun a _ => valuation_unit_bound_valuation_derivation_degree P a, fun y hy => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hP
      · exact (h_c_sq_bound _).1 (h_witness_153 _ hz) P hP
      · change P.1 (c.val c.h)⁻¹ ≤ 1
        rw [hh, map_inv₀, hP1, inv_one]
    exact hle hy
  have df_ne_zero : d f ≠ 0 := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd hf
  have h_place_measure_eq : ∀ P : place_type_measure_minkowski_constructions K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (d f) = P.1 (d P.u) := by
    intro P hP hP1
    obtain ⟨w, hw, hw1⟩ := transcendental_polar_exists h hf P hP
    have diagonal_neg_x := derivation_quotient_in_ring_discriminant_resultant_valuation_subring c d df_ne_zero bounded_integral_power_and_root h_hg_at_zero (hg'inv ⊤ le_top) w (h_adjoint_in_ring w hw)
    have e : d w = d w / d f * d f := (div_mul_cancel₀ _ df_ne_zero).symm
    have h1 : P.1 (d w) ≤ P.1 (d f) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' (hreg P hP hP1 _ diagonal_neg_x)
    have h2 := (derivation_of_unit_nonzero_val hd P hw1).2
    exact le_antisymm (derivation_val_bound_by_generator d P hP) (h2 ▸ h1)
  have hoff : ∀ j, (Q j).1 (aeval f p) < 1 := by
    intro j
    rw [h_aeval_eq_19, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, map_mul]
    have h1 := (Q j).valuation_sub_algebra_map_lt_one (hQ j).1
    have h2 : (Q j).1 (∏ i ∈ Finset.univ.erase j, (f - algebraMap K L ((Q i).ev f))) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i _ => (Q j).1.map_sub_le (hQ j).1 (valuation_unit_bound_valuation_derivation_degree _ _)
    have h3 : (Q j).1 (algebraMap K L D.leadingCoeff⁻¹) * (Q j).1 (aeval f D) ≤ 1 :=
      mul_le_one' (valuation_unit_bound_valuation_derivation_degree _ _) (valuation_polynomial_eval_bound_valuation_derivation_degree _ (hQ j).1 D)
    exact ((mul_le_of_le_one_left' h3).trans (mul_le_of_le_one_right' h2)).trans_lt h1
  obtain ⟨kernel_vanishes_on_range_complement, hV0⟩ := kernel_nonzero
  have h_eta_nonzero : η / d f ^ k ≠ 0 := fun e => by simpa [e] using hη.1 kernel_vanishes_on_range_complement hV0
  have h_cc_nonzero : η ≠ 0 := fun e => h_eta_nonzero (by rw [e, zero_div])
  have h_val_in_v : ∀ V ∈ relevant_valuations_set W f, η / d f ^ k ∈ V.V ∧ (η / d f ^ k)⁻¹ ∈ V.V := fun V hV =>
    ⟨(V.V.valuation_le_one_iff _).1 (hη.1 V hV).le,
      (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hη.1 V hV, inv_one])⟩
  have h_place_evaluation : ∀ P : place_type_measure_minkowski_constructions K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (η / d f ^ k) = 1 := by
    intro P hP hP1
    have hPQ : ∀ j, Q j ≠ P := fun j e => (hoff j).ne (e ▸ hP1)
    have ho : P.to_fin_conversion η = k * P.to_fin_conversion (d P.u) := by
      rw [hη.2 P hP]
      simp [hPQ, hC P]
    have bilinear_form_action_on_basis : P.to_fin_conversion (d f) = P.to_fin_conversion (d P.u) := by simp [place_type_measure_minkowski_constructions.to_fin_conversion, h_place_measure_eq P hP hP1]
    have e : η = η / d f ^ k * d f ^ (k : ℤ) := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ df_ne_zero)]
    have surj_witness_2 : P.to_fin_conversion (η / d f ^ k) = 0 := by
      have := congrArg P.to_fin_conversion e
      rw [P.height_one_valuation_mul h_eta_nonzero (zpow_ne_zero _ df_ne_zero), P.valuation_int_pow_scales, bilinear_form_action_on_basis, ho] at this
      linarith
    rw [P.v_factors_through_W h_eta_nonzero, surj_witness_2, neg_zero, WithZero.exp_zero]
  have h_u0 : η / d f ^ k ∈ c.ring W.toSubring := complex_sign_to_zmod2 _ (fun V hV => (h_val_in_v V hV).1)
    fun P hP hP1 => (h_place_evaluation P hP hP1).le
  have inv_in_subring : (η / d f ^ k)⁻¹ ∈ c.ring W.toSubring := complex_sign_to_zmod2 _ (fun V hV => (h_val_in_v V hV).2)
    fun P hP hP1 => by rw [map_inv₀, h_place_evaluation P hP hP1, inv_one]
  have nonvanishing_log_representation : c.log_of_bounded Q d = d f / c.val (derivative G) := by
    simp [reduction_problem_data.log_of_bounded, reduction_problem_data.denominator_2, c]
  have e : η / c.log_of_bounded Q d ^ k = η / d f ^ k * c.val (derivative G) ^ k := by
    rw [nonvanishing_log_representation, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  have total_coeff_degree : G.natDegree = finrank K⟮f⟯ L := by
    have h1 : (G.map (aeval f).toRingHom).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (transcendental_iff_injective.1 hf) G
    rw [← h1, h_map_eq_meet, natDegree_map, B.natDegree_minpoly, B.finrank]
  have htop : K⟮f, B.gen⟯ = ⊤ := by
    have h1 : K⟮f⟯⟮B.gen⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin K⟮f⟯ {B.gen} := by rw [B.adjoin_gen_eq_top]; trivial
      exact IntermediateField.algebra_adjoin_le_adjoin _ _ hx
    rw [← adjoin_simple_adjoin_simple, h1, IntermediateField.restrictScalars_top]
  refine ⟨c, p, rfl, pm_intertwining, rfl, ⟨hz, fun y hy => adjoin_tendsto_subset y hy, fun _ _ => trivial⟩, ?_, ?_⟩
  · refine ⟨hf, measurable_g, total_coeff_degree, bounded_integral_power_and_root, htop, fun i j => ⟨h_dim_bound_4 i j, ?_⟩, hh ▸ h_blowup_exists,
      ⟨derivative G, Set.mem_insert_of_mem _ (Set.mem_insert _ _), h_hg_at_zero, g_in_span, hg'inv _ le_rfl⟩,
      fun j _ => Or.inr (hh ▸ hoff j),
      fun j hj => absurd hj (by simp [c])⟩
    change ((Polynomial.C p).coeff i).coeff j ∈ W.toSubring
    rw [coeff_C]
    split_ifs
    exacts [hpW j, W.zero_mem]
  · rw [e]
    refine ⟨mul_ne_zero h_eta_nonzero (pow_ne_zero _ h_hg_at_zero), Subring.mul_mem _ h_u0 (Subring.pow_mem _ g_in_span _), ?_⟩
    rw [mul_inv, ← inv_pow]
    exact Subring.mul_mem _ inv_in_subring (Subring.pow_mem _ (hg'inv _ le_rfl) _)

end bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
