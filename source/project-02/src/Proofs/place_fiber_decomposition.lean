import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open NumberField Module Real adelic_structure

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private lemma fiber_singleton_uniqueness {v : FinitePlace E} {w w' : FinitePlace F} (h : v ∈ gen_set_at_j E {w})
    (h' : v ∈ gen_set_at_j E {w'}) : w = w' := by
  obtain ⟨a, ha, hva⟩ := h
  obtain ⟨b, hb, hvb⟩ := h'
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hva.symm.trans hvb))

private lemma fiber_decomposition_cone_fundamental_theory {X : Set (FinitePlace F)} {v : FinitePlace E} :
    v ∈ gen_set_at_j E X ↔ ∃ w ∈ X, v ∈ gen_set_at_j E {w} := by
  simp [gen_set_at_j]

private lemma fiber_union (X Y : Set (FinitePlace F)) : gen_set_at_j E (X ∪ Y) = gen_set_at_j E X ∪ gen_set_at_j E Y := by
  ext v
  simp only [gen_set_at_j, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

private lemma fiber_monotone {X Y : Set (FinitePlace F)} (h : X ⊆ Y) : gen_set_at_j E X ⊆ gen_set_at_j E Y :=
  fun _ ⟨w, hw, e⟩ => ⟨w, h hw, e⟩

private lemma fiber_val_inequality (hR : iterative_approximation_estimates) {v : FinitePlace E} {w : FinitePlace F}
    (frame_derivative_formula : v ∈ gen_set_at_j E {w}) {a b : F} (hab : w a ≤ w b) : v (algebraMap F E a) ≤ v (algebraMap F E b) := by
  obtain ⟨w', k, -, hv', house_pow_le_pow_house⟩ := (hR E v).2 F
  obtain rfl := fiber_singleton_uniqueness hv' frame_derivative_formula
  rw [house_pow_le_pow_house, house_pow_le_pow_house]
  exact pow_le_pow_left₀ (apply_nonneg _ _) hab k

private lemma ramified_places_finite [IsGalois F E] :
    {w : FinitePlace F | ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal}.Finite := by
  obtain ⟨b, h_monomial_exists, corollary_Q⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 E))
  set t : 𝓞 F := RingOfIntegers.norm F b with t_def
  have ht : t ≠ 0 := by
    intro h
    have h' : Algebra.norm F (b : E) = 0 := by
      rw [← RingOfIntegers.coe_norm, ← t_def, h]
      rfl
    exact (Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 corollary_Q)) h'
  refine (FinitePlace.hasFiniteMulSupport_int ht).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, Algebra.IsUnramifiedIn, not_forall] at hw
  obtain ⟨P, hP, h_lies_over_2, hunr⟩ := hw
  have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := dvd_differentIdeal_iff.2 hunr
  have h_poly_eval : b ∈ P := Ideal.le_of_dvd hdvd h_monomial_exists
  have htP : algebraMap (𝓞 F) (𝓞 E) t ∈ P := Ideal.mem_of_dvd P (RingOfIntegers.dvd_norm F b) h_poly_eval
  have h_const_apply : t ∈ w.maximalIdeal.asIdeal := by
    rw [h_lies_over_2.over]
    exact Ideal.mem_comap.2 htP
  rw [Function.mem_mulSupport, ← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact ((FinitePlace.norm_lt_one_iff_mem _ _ t).2 h_const_apply).ne

private lemma nonunit_place_count_bound (hA : composite_algebraic_properties_structure.sum_log_bound_dixon_abc_height_bounds) {N : ℕ} (hN : 0 < N) :
    finrank F E * sum_log_abs_norm_places {w : FinitePlace F | w (N : F) ≠ 1} ≤ finrank ℚ E * log N := by
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have cone_hypothesis : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  have hle : ∀ {K : Type} [Field K] [NumberField K] (v : FinitePlace K), v (N : K) ≤ 1 := by
    intro K _ _ v
    rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 K) K) N]
    exact FinitePlace.norm_le_one K v.maximalIdeal (N : 𝓞 K)
  have hsum : ∑ᶠ v : FinitePlace E, -log (v (N : E)) = finrank ℚ E * log N := by
    rw [finsum_neg_distrib, ← Real.log_finprod (fun v => FinitePlace.pos_iff.2 cone_hypothesis),
      FinitePlace.prod_eq_inv_abs_norm cone_hypothesis, ← map_natCast (algebraMap ℚ E) N, Algebra.norm_algebraMap]
    simp [Real.log_inv, Real.log_pow]
  rw [← hsum]
  refine hA F E _ _ (FinitePlace.hasFiniteMulSupport hNF) ?_ ?_ ?_
  · intro v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hle v))
  · refine (FinitePlace.hasFiniteMulSupport cone_hypothesis).subset fun v frame_derivative_formula => ?_
    intro h1
    apply frame_derivative_formula
    simp [h1]
  · intro w hw
    exact ⟨N, hNF, lt_of_le_of_ne (hle w) hw, fun v _ => by rw [map_natCast]⟩

end

theorem cone_main_implication_holds_cone_fundamental_theory_2 : cone_main_implication_cone_fundamental_theory_3 := by
  intro hP h_weighted_bound_6 hA hR F E _ _ _ _ _ _ S N hS hN
  have bound_monotone_exponent := (hP.2.2.1 F E).2.2
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ gen_set_at_j E {w} := by
    intro v
    have frame_derivative_formula : v ∈ gen_set_at_j E (Set.univ : Set (FinitePlace F)) := (hP.2.2.1 F E).1 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := fiber_decomposition_cone_fundamental_theory.1 frame_derivative_formula
    exact ⟨w, hw⟩
  choose below hbelow using hbelow
  choose pair_AD_satisfies val_le_one val_lt_one_2 h_unit_interval_measure h_unit_interval_measure_2 using fun w : FinitePlace F => (hR F w).1
  set efficient_domain_existence : Set (FinitePlace F) := {w | w (N : F) ≠ 1} with h_set_def_3
  set valuation_subring_integral : Set (FinitePlace F) := S ∪ efficient_domain_existence with h_valuation_subring
  set elliptic_curve_derivation_condition : Set (FinitePlace F) :=
    {w | w ∉ valuation_subring_integral ∧ ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal} with h_ramified
  have valuation_bound_submodule_2 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_finite_8 : efficient_domain_existence.Finite := FinitePlace.hasFiniteMulSupport valuation_bound_submodule_2
  have h_finite_3 : valuation_subring_integral.Finite := hS.union h_finite_8
  have finite_primes_subset : elliptic_curve_derivation_condition.Finite := (ramified_places_finite (F := F) (E := E)).subset fun w hw => hw.2
  have subring_disjoint : Disjoint valuation_subring_integral elliptic_curve_derivation_condition := Set.disjoint_left.2 fun w hw hw' => hw'.1 hw
  set ℓ : FinitePlace E → ℝ := fun v => valuation_subring_data_reduced_basis_valuation.cone_height (.inr v) with h_lift_sum
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => Real.log_natCast_nonneg _
  set A := gen_set_at_j E valuation_subring_integral with ha_def_2
  set B := gen_set_at_j E elliptic_curve_derivation_condition with b_def
  have support_finite_2 : A.Finite := (hP.2.2.1 F E).2.1 valuation_subring_integral h_finite_3
  have h_b_finite : B.Finite := (hP.2.2.1 F E).2.1 elliptic_curve_derivation_condition finite_primes_subset
  have h_below_mem : ∀ v ∈ B, below v ∈ elliptic_curve_derivation_condition := by
    intro v frame_derivative_formula
    obtain ⟨w, hw, hvw⟩ := fiber_decomposition_cone_fundamental_theory.1 frame_derivative_formula
    rwa [fiber_singleton_uniqueness (hbelow v) hvw]
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun v h_exists_poly h_mu_prop_2 => ?_
    obtain ⟨w, hw, hvw⟩ := fiber_decomposition_cone_fundamental_theory.1 h_exists_poly
    have := h_below_mem v h_mu_prop_2
    rw [fiber_singleton_uniqueness (hbelow v) hvw] at this
    exact this.1 hw
  have hK1 : ∀ (v : FinitePlace E) (a : F), v (algebraMap F E a) < 1 →
      v (algebraMap F E a) ≤ v (algebraMap F E (pair_AD_satisfies (below v))) := by
    intro v a ha
    have h := bound_monotone_exponent (below v) v (hbelow v) a
    have hwa : below v a < 1 :=
      lt_of_le_of_ne (h.1.1 ha.le) fun h1 => ha.ne (h.2.2 h1)
    exact fiber_val_inequality hR (hbelow v) (h_unit_interval_measure_2 _ a hwa)
  have hK2 : ∀ (v : FinitePlace E) (x : E), x ≠ 0 → v x < 1 → ℓ v + log (v x) ≤ 0 := by
    intro v x hx hvx
    obtain ⟨ϖ, -, -, h_prop_6, h_uniformizer_2⟩ := (hR E v).1
    have hpos : 0 < v x := FinitePlace.pos_iff.2 hx
    have := Real.log_le_log hpos (h_uniformizer_2 x hvx)
    simp only [h_lift_sum]
    linarith
  have unit_interval_measure_pos : ∀ v : FinitePlace E, 0 < v (algebraMap F E (pair_AD_satisfies (below v))) :=
    fun v => FinitePlace.pos_iff.2 ((map_ne_zero _).2 (val_le_one _))
  have h_place_bound_3 : ∀ v : FinitePlace E, v (algebraMap F E (pair_AD_satisfies (below v))) ≤ 1 :=
    fun v => (bound_monotone_exponent (below v) v (hbelow v) _).1.2 (val_lt_one_2 _).le
  set u : FinitePlace E → ℝ := B.indicator fun v => -log (v (algebraMap F E (pair_AD_satisfies (below v)))) with hu_def
  have hu0 : ∀ v, 0 ≤ u v := by
    intro v
    simp only [hu_def]
    refine Set.indicator_nonneg (fun v _ => ?_) v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (h_place_bound_3 v))
  have support_finite_4 : (Function.support u).Finite := h_b_finite.subset (Set.support_indicator_subset)
  set c : FinitePlace E → ℝ := A.indicator ℓ + B.indicator ℓ - u with h_c_def_4
  have hermitian_matrix_eq : ∀ v ∈ A, c v = ℓ v := by
    intro v frame_derivative_formula
    have h_mu_prop_2 : v ∉ B := Set.disjoint_left.1 hdisj frame_derivative_formula
    simp [h_c_def_4, hu_def, frame_derivative_formula, h_mu_prop_2]
  have h_nonvanishing_14 : ∀ v ∈ B, c v = ℓ v + log (v (algebraMap F E (pair_AD_satisfies (below v)))) := by
    intro v frame_derivative_formula
    have h_exists_poly : v ∉ A := Set.disjoint_right.1 hdisj frame_derivative_formula
    simp [h_c_def_4, hu_def, frame_derivative_formula, h_exists_poly]
  have c_choice_2 : ∀ v, v ∉ A → v ∉ B → c v = 0 := by
    intro v h_exists_poly h_mu_prop_2
    simp [h_c_def_4, hu_def, h_exists_poly, h_mu_prop_2]
  refine ⟨c, ?_, fun v => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (support_finite_2.union h_b_finite).subset fun v frame_derivative_formula => ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact frame_derivative_formula (c_choice_2 v h.1 h.2)
  · intro h
    refine hermitian_matrix_eq v ?_
    rcases h with h | h
    · exact fiber_monotone Set.subset_union_left h
    · refine fiber_decomposition_cone_fundamental_theory.2 ⟨below v, Or.inr ?_, hbelow v⟩
      intro h1
      exact h (by simpa using (bound_monotone_exponent (below v) v (hbelow v) (N : F)).2.2 h1)
  · intro h_c_prime_3
    by_cases h_exists_poly : v ∈ A
    · rw [hermitian_matrix_eq v h_exists_poly]; exact hℓ v
    by_cases h_mu_prop_2 : v ∈ B
    · rw [h_nonvanishing_14 v h_mu_prop_2]
      obtain ⟨ϖ, h_varpi_ne_zero, deficiency_eq_one, h_prop_6, -⟩ := (hR E v).1
      obtain ⟨b, hb⟩ := h_c_prime_3 ϖ (IntermediateField.subset_adjoin F _ (Set.mem_univ ϖ))
      have hbu := hK1 v b (by rw [← hb]; exact deficiency_eq_one)
      have := Real.log_le_log (FinitePlace.pos_iff.2 h_varpi_ne_zero) (hb.le.trans hbu)
      simp only [h_lift_sum]
      linarith
    · rw [c_choice_2 v h_exists_poly h_mu_prop_2]
  · rintro c' ⟨a, ha0, hva, hc'⟩
    have h_val_pos_2 : 0 < v (algebraMap F E a) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 ha0)
    by_cases h_exists_poly : v ∈ A
    · rw [hermitian_matrix_eq v h_exists_poly]
      have := Real.log_nonpos h_val_pos_2.le hva.le
      simp only [h_lift_sum]
      linarith
    by_cases h_mu_prop_2 : v ∈ B
    · rw [h_nonvanishing_14 v h_mu_prop_2]
      have := Real.log_le_log h_val_pos_2 (hK1 v a hva)
      simp only [h_lift_sum]
      linarith
    · rw [c_choice_2 v h_exists_poly h_mu_prop_2]
      have := hK2 v _ ((map_ne_zero _).2 ha0) hva
      simp only [h_lift_sum] at this
      linarith
  · have subring_membership := h_weighted_bound_6 F E (valuation_subring_integral ∪ elliptic_curve_derivation_condition) (h_finite_3.union finite_primes_subset) (by
      intro w hw
      by_contra h
      exact hw (Or.inr ⟨fun h' => hw (Or.inl h'), h⟩))
    rw [fiber_union] at subring_membership
    have sum_log_union : sum_log_abs_norm_places (A ∪ B) = sum_log_abs_norm_places A + sum_log_abs_norm_places B := finsum_mem_union hdisj support_finite_2 h_b_finite
    have hpT : sum_log_abs_norm_places (valuation_subring_integral ∪ elliptic_curve_derivation_condition) = sum_log_abs_norm_places valuation_subring_integral + sum_log_abs_norm_places elliptic_curve_derivation_condition :=
      finsum_mem_union subring_disjoint h_finite_3 finite_primes_subset
    have h_sum_log_bound_5 : sum_log_abs_norm_places valuation_subring_integral ≤ sum_log_abs_norm_places S + sum_log_abs_norm_places efficient_domain_existence := by
      have h := finsum_mem_union_inter
        (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) hS h_finite_8
      have h0 := (hP.1 F (S ∩ efficient_domain_existence) (S ∩ efficient_domain_existence)).1
      simp only [sum_log_abs_norm_places] at h0 ⊢
      linarith
    have prod_in_weight_submodule := hA F E elliptic_curve_derivation_condition u finite_primes_subset hu0 support_finite_4 fun w hw => ⟨pair_AD_satisfies w, val_le_one w, val_lt_one_2 w, fun v frame_derivative_formula => by
      have h_mu_prop_2 : v ∈ B := fiber_decomposition_cone_fundamental_theory.2 ⟨w, hw, frame_derivative_formula⟩
      rw [fiber_singleton_uniqueness frame_derivative_formula (hbelow v)]
      simp [hu_def, h_mu_prop_2]⟩
    have hN' := nonunit_place_count_bound (F := F) (E := E) hA hN
    have h_44 : ∑ᶠ v, A.indicator ℓ v = sum_log_abs_norm_places A := (finsum_mem_def _ _).symm
    have h_not_in_ball : ∑ᶠ v, B.indicator ℓ v = sum_log_abs_norm_places B := (finsum_mem_def _ _).symm
    have hc : ∑ᶠ v, c v = sum_log_abs_norm_places A + sum_log_abs_norm_places B - ∑ᶠ v, u v := by
      simp only [h_c_def_4, Pi.sub_apply, Pi.add_apply]
      rw [finsum_sub_distrib, finsum_add_distrib, h_44, h_not_in_ball]
      · exact support_finite_2.subset (Set.support_indicator_subset)
      · exact h_b_finite.subset (Set.support_indicator_subset)
      · exact (support_finite_2.union h_b_finite).subset fun v frame_derivative_formula => by
          by_contra h
          simp only [Set.mem_union, not_or] at h
          simp [Set.indicator_of_notMem h.1, Set.indicator_of_notMem h.2] at frame_derivative_formula
      · exact support_finite_4
    have hmul : (finrank F E : ℝ) * sum_log_abs_norm_places valuation_subring_integral ≤ finrank F E * (sum_log_abs_norm_places S + sum_log_abs_norm_places efficient_domain_existence) :=
      mul_le_mul_of_nonneg_left h_sum_log_bound_5 (Nat.cast_nonneg _)
    rw [hc]
    rw [sum_log_union, hpT] at subring_membership
    nlinarith

end bounded_height_framework.height_bound_conjectures_2.Cone
