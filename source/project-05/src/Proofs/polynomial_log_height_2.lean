module
public import Proofs.structural_transfer
public import Proofs.polynomial_height_bounds_3
public import Proofs.fast_growing_iterate_bounds
public import Proofs.log_height_nat_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.homogeneous_vanishing_height_bounds
open MvPolynomial Module Height NumberField bounded_height_framework.V.algebraic_independence_bounding

variable {k : Type} [Field k] [NumberField k]

private theorem mv_poly_unit_to_univariate {g : ℕ} {H : MvPolynomial Unit ℤ} (hH : H ≠ 0) (hb : bounded_height_number_field_structure g H) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ g ∧ (∀ j, (p.coeff j).natAbs ≤ 2 ^ g) ∧
      ∀ (E : Type) [CommRing E] (e : E), aeval (fun _ : Unit => e) H = Polynomial.aeval e p := by
  classical
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have hs : p = ∑ d ∈ H.support, Polynomial.C (H.coeff d) * Polynomial.X ^ (d ()) := by
    rw [hp]
    conv_lhs => rw [H.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show MvPolynomial.pUnitAlgEquiv ℤ (MvPolynomial.monomial d (H.coeff d)) =
        MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.monomial d (H.coeff d)) from rfl,
      MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
  refine ⟨p, fun h => hH ((MvPolynomial.pUnitAlgEquiv ℤ).injective (by rw [map_zero]; exact h)), ?_, ?_, ?_⟩
  · rw [hs]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hb.1))
    simp [Finsupp.sum_fintype]
  · intro j
    rw [hs, Polynomial.finset_sum_coeff]
    refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum fun d _ => ?_).trans hb.2)
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp
  · intro E _ e
    have h : (Polynomial.aeval e).comp (MvPolynomial.pUnitAlgEquiv ℤ).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun _ => by simp [MvPolynomial.pUnitAlgEquiv]
    exact (AlgHom.congr_fun h H).symm

theorem degree_bound_from_growth {g : ℕ} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : bounded_algebraic_dependence g fun _ : Unit => θ) :
    finrank ℚ k ≤ g := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_nonneg_13⟩ := hex
  obtain ⟨p, hp0, hpd, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := mv_poly_unit_to_univariate h_alg_indep_apply h_second_component_16
  set P := p.map (Int.castRingHom ℚ)
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).2 hp0
  have hP : Polynomial.aeval θ P = 0 := by
    rw [show P = p.map (algebraMap ℤ ℚ) from rfl, Polynomial.aeval_map_algebraMap, ← homogeneous_form_eval_diophantine_approximation_main_2, h_nonneg_13]
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  calc finrank ℚ k = finrank ℚ (⊤ : IntermediateField ℚ k) := IntermediateField.finrank_top'.symm
    _ = finrank ℚ (IntermediateField.adjoin ℚ {θ}) := by rw [hθ]
    _ = (minpoly ℚ θ).natDegree := IntermediateField.adjoin.finrank hint
    _ ≤ P.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ θ hP) hP0
    _ ≤ p.natDegree := Polynomial.natDegree_map_le
    _ ≤ g := hpd

theorem log_height_bound_by_growth {G : ℕ → ℕ} (hR : parametrized_height_bounds.log_height_bounds_2 G) {g : ℕ} {θ : k} (hex : bounded_algebraic_dependence g fun _ : Unit => θ) :
    logHeight₁ θ ≤ finrank ℚ k * G g := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_nonneg_13⟩ := hex
  obtain ⟨p, hp0, hpd, hpc, homogeneous_form_eval_diophantine_approximation_main_2⟩ := mv_poly_unit_to_univariate h_alg_indep_apply h_second_component_16
  set R : Polynomial (MvPolynomial Empty ℤ) := p.map MvPolynomial.C
  have h_transform_set : ∀ j, R.coeff j = monomial 0 (p.coeff j) := fun j => by
    simp only [R, Polynomial.coeff_map, MvPolynomial.C_apply]
  have h_matrix_action : poly_of_mv_poly_bounded_bounded_model_framework g R := by
    refine ⟨Polynomial.natDegree_map_le.trans hpd, fun j => ⟨?_, ?_⟩⟩
    · rw [h_transform_set, ← C_apply, totalDegree_C]
      exact Nat.zero_le _
    · rw [h_transform_set, support_monomial]
      split_ifs
      · simp
      · rw [Finset.sum_singleton, coeff_monomial, if_pos rfl]
        exact hpc j
  have kernel_nonzero : ∃ j, aeval (Empty.elim : Empty → k) (R.coeff j) ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, p.coeff j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hp0 (Polynomial.ext fun j => by simpa using h j)
    exact ⟨j, by simpa [R, Polynomial.coeff_map] using hj⟩
  have bounded_integral_power_and_root : R.eval₂ (aeval (Empty.elim : Empty → k)).toRingHom θ = 0 := by
    rw [Polynomial.eval₂_map]
    have : (aeval (Empty.elim : Empty → k)).toRingHom.comp MvPolynomial.C = algebraMap ℤ k := RingHom.ext_int _ _
    rw [this, ← Polynomial.aeval_def, ← homogeneous_form_eval_diophantine_approximation_main_2, h_nonneg_13]
  have h := hR g k Empty Empty.elim θ R h_matrix_action kernel_nonzero bounded_integral_power_and_root
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one] at h
  have hpos : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  unfold diophantine_approximation_height_bounds.ht at h
  rw [div_le_iff₀ hpos] at h
  linarith

private theorem aeval_monomial_substitution {τ : Type} (θ : k) (d : Option τ →₀ ℕ) (a : ℤ) :
    (aeval (fun v : Option τ => v.elim (C θ) X) (monomial d a) : MvPolynomial τ k) =
      monomial d.some ((a : k) * θ ^ d none) := by
  classical
  rw [aeval_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    monomial_eq, eq_intCast, ← map_intCast (C : k →+* MvPolynomial τ k), C_mul, map_pow]
  simp only [Option.elim]
  ring

private theorem weight_decomposition_as_sum {τ : Type} (p : MvPolynomial τ k) {S : Finset (τ →₀ ℕ)}
    (h : p.support ⊆ S) : polynomial_log_height p = ∑ α ∈ S, logHeight₁ (p.coeff α) :=
  Finset.sum_subset h fun α _ hα => by rw [notMem_support_iff.mp hα, logHeight₁_zero]

private theorem partial_sum_le_log_height {τ : Type} (p : MvPolynomial τ k) (S : Finset (τ →₀ ℕ)) :
    ∑ α ∈ S, logHeight₁ (p.coeff α) ≤ polynomial_log_height p := by
  classical
  rw [weight_decomposition_as_sum p (Finset.subset_union_right (s₁ := S))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => zero_le_logHeight₁ _

private theorem monomial_log_height_bound_bigraded_wronskian_height {τ : Type} (a : τ →₀ ℕ) (c : k) : polynomial_log_height (monomial a c) ≤ logHeight₁ c :=
  (weight_decomposition_as_sum _ support_monomial_subset).le.trans
    (by classical simp [coeff_monomial])

private theorem sum_monomial_log_height_bound {τ ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ k) :
    polynomial_log_height (∑ j ∈ t, f j) ≤
      (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ k * Real.log t.card) + ∑ j ∈ t, polynomial_log_height (f j) := by
  classical
  have hcard : ((∑ j ∈ t, f j).support.card : ℝ) ≤ ∑ j ∈ t, ((f j).support.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card support_sum).trans Finset.card_biUnion_le
  have hw : 0 ≤ (finrank ℚ k : ℝ) * Real.log t.card := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc polynomial_log_height (∑ j ∈ t, f j)
        = ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ (∑ j ∈ t, (f j).coeff α) := by
          simp only [polynomial_log_height, coeff_sum]
    _ ≤ ∑ α ∈ (∑ j ∈ t, f j).support,
          ((finrank ℚ k : ℝ) * Real.log t.card + ∑ j ∈ t, logHeight₁ ((f j).coeff α)) :=
        Finset.sum_le_sum fun α _ => by
          simpa [totalWeight_eq_finrank] using logHeight₁_sum_le t fun j => (f j).coeff α
    _ = ((∑ j ∈ t, f j).support.card : ℝ) * (finrank ℚ k * Real.log t.card) +
          ∑ j ∈ t, ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ ((f j).coeff α) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcard hw)
          (Finset.sum_le_sum fun j _ => partial_sum_le_log_height _ _)

theorem aeval_log_height_bound {τ : Type} {g : ℕ} (θ : k) {q : MvPolynomial (Option τ) ℤ} (hq : bounded_height_number_field_structure g q) :
    polynomial_log_height (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k) ≤
      (g * 2 ^ (g + 1) : ℝ) * (finrank ℚ k + logHeight₁ θ) := by
  classical
  have hp : (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k) =
      ∑ d ∈ q.support, monomial d.some ((q.coeff d : k) * θ ^ d none) := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => aeval_monomial_substitution θ d _
  have hF : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ logHeight₁ θ := zero_le_logHeight₁ θ
  have hcoeff : ∀ d ∈ q.support, (q.coeff d).natAbs ≤ 2 ^ g := fun d hd =>
    (Finset.single_le_sum (f := fun a => (q.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hq.2
  have h_card_bound_30 : q.support.card ≤ 2 ^ g := by
    calc q.support.card = ∑ d ∈ q.support, 1 := by simp
      _ ≤ ∑ d ∈ q.support, (q.coeff d).natAbs :=
          Finset.sum_le_sum fun d hd => Int.natAbs_pos.2 (mem_support_iff.1 hd)
      _ ≤ 2 ^ g := hq.2
  have h_log_two_nonneg : ∀ {N : ℕ}, N ≤ 2 ^ g → Real.log N ≤ g := fun {N} hN => by
    rcases Nat.eq_zero_or_pos N with rfl | valuation_bound_submodule_2
    · simp
    calc Real.log N ≤ Real.log ((2 : ℝ) ^ g) := Real.log_le_log (by exact_mod_cast valuation_bound_submodule_2) (by exact_mod_cast hN)
      _ = g * Real.log 2 := Real.log_pow _ _
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
      _ = g := mul_one _
  have log_height_bound : ∀ d ∈ q.support, polynomial_log_height (monomial d.some ((q.coeff d : k) * θ ^ d none)) ≤
      finrank ℚ k * g + g * logHeight₁ θ := fun d hd => by
    refine (monomial_log_height_bound_bigraded_wronskian_height _ _).trans ((logHeight₁_mul_le _ _).trans ?_)
    rw [logHeight₁_pow]
    have he : d none ≤ g := by
      refine le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hq.1)
      by_cases h0 : d none = 0
      · rw [h0]; exact Nat.zero_le _
      · exact Finset.single_le_sum (f := fun v => d v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h0)
    have hn : logHeight₁ ((q.coeff d : ℤ) : k) ≤ finrank ℚ k * g := by
      have h1 : logHeight₁ ((q.coeff d : ℤ) : k) = logHeight₁ (((q.coeff d).natAbs : ℕ) : k) := by
        rcases Int.natAbs_eq (q.coeff d) with h | h
        · conv_lhs => rw [h]
          simp
        · conv_lhs => rw [h]
          simp
      rw [h1]
      have kernel_nonzero : (q.coeff d).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (mem_support_iff.1 hd)
      exact (bounded_height_framework.V.height_bound_assembly.logHeight1_nat_le k _ kernel_nonzero).trans
        (mul_le_mul_of_nonneg_left (h_log_two_nonneg (hcoeff d hd)) hF)
    have : (d none : ℝ) * logHeight₁ θ ≤ g * logHeight₁ θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast he) hT
    linarith
  have hcard : (q.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast h_card_bound_30
  rw [hp]
  refine (sum_monomial_log_height_bound _ _).trans ?_
  have h1 : (∑ d ∈ q.support, ((monomial d.some ((q.coeff d : k) * θ ^ d none)).support.card : ℝ)) ≤
      q.support.card := by
    have : ∀ d ∈ q.support, ((monomial d.some ((q.coeff d : k) * θ ^ d none)).support.card : ℝ) ≤ 1 :=
      fun d _ => by exact_mod_cast (Finset.card_le_card support_monomial_subset).trans (by simp)
    simpa using Finset.sum_le_sum this
  have h2 : ∑ d ∈ q.support, polynomial_log_height (monomial d.some ((q.coeff d : k) * θ ^ d none)) ≤
      q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) := by
    refine (Finset.sum_le_sum log_height_bound).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (finrank ℚ k : ℝ) * Real.log q.support.card ≤ finrank ℚ k * g :=
    mul_le_mul_of_nonneg_left (h_log_two_nonneg h_card_bound_30) hF
  have hc0 : (0 : ℝ) ≤ q.support.card := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  calc _ ≤ (q.support.card : ℝ) * (finrank ℚ k * g) + q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) := by
        gcongr
    _ ≤ (2 ^ g : ℝ) * (2 * g * (finrank ℚ k + logHeight₁ θ)) := by
        have : (q.support.card : ℝ) * (finrank ℚ k * g) + q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) ≤
            q.support.card * (2 * g * (finrank ℚ k + logHeight₁ θ)) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hg0 hT, mul_nonneg hF hg0]) hc0
        exact this.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = (g * 2 ^ (g + 1) : ℝ) * (finrank ℚ k + logHeight₁ θ) := by ring

theorem aeval_total_degree_leq {τ : Type} (θ : k) (q : MvPolynomial (Option τ) ℤ) :
    (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k).totalDegree ≤ q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial_substitution]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  rw [Finsupp.sum_option_index d (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

theorem main_height_sum_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hR : parametrized_height_bounds.log_height_bounds_2 G) {g r m n : ℕ} {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : bounded_algebraic_dependence g fun _ : Unit => θ) (hmn : m + n + r ≤ g)
    {ρ₁ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (term_fceebf : ∀ i, field_extension_data g θ (ρ₁ i))
    (hls : ∀ j l, ∃ q, bounded_height_number_field_structure g q ∧ aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) :
    ∑ i, polynomial_log_height (ρ₁ i) + ∑ j, ∑ l, polynomial_log_height (law j l) + (finrank ℚ k : ℝ) ≤
      ((G^[2] g : ℕ) : ℝ) ^ (G^[2] g + 12) := by
  set A := G^[2] g with hA
  have hgA : g + 2 ≤ A := (hG.grows_at_least_b_plus_two g).trans (le_trans (by omega) (hG.grows_at_least_b_plus_two (G g)))
  have h_ga_le_as : G g + 2 ≤ A := hG.grows_at_least_b_plus_two (G g)
  have hfin : finrank ℚ k ≤ g := degree_bound_from_growth hθ hex
  have integral_generator : logHeight₁ θ ≤ finrank ℚ k * G g := log_height_bound_by_growth hR hex
  have hK : m + n * (r + 1) ≤ A ^ 3 := by
    have h1 : m + n * (r + 1) ≤ A + A * A := add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
    have h2 : A + A * A ≤ A ^ 3 := by nlinarith
    omega
  have hB : g * 2 ^ (g + 1) ≤ A ^ (A + 1) := by
    have h1 : 2 ^ (g + 1) ≤ A ^ A :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : g + 1 ≤ A)).trans (Nat.pow_le_pow_left (by omega) _)
    calc g * 2 ^ (g + 1) ≤ A * A ^ A := Nat.mul_le_mul (by omega) h1
      _ = A ^ (A + 1) := by ring
  have hs0 : (finrank ℚ k : ℝ) + logHeight₁ θ ≤ (A : ℝ) ^ 3 := by
    have h1 : (finrank ℚ k : ℝ) * G g ≤ (A : ℝ) * A :=
      mul_le_mul (by exact_mod_cast (by omega : finrank ℚ k ≤ A)) (by exact_mod_cast (by omega : G g ≤ A))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : (A : ℝ) + A * A ≤ (A : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
      nlinarith
    have h3 : (finrank ℚ k : ℝ) ≤ A := by exact_mod_cast (by omega : finrank ℚ k ≤ A)
    linarith
  have valuation_subring_integral_2 : (0 : ℝ) ≤ finrank ℚ k + logHeight₁ θ := add_nonneg (Nat.cast_nonneg _) (zero_le_logHeight₁ θ)
  set C₀ : ℝ := ((g * 2 ^ (g + 1) : ℕ) : ℝ) * (finrank ℚ k + logHeight₁ θ) with hC₀
  have h_main_hyp : ∀ i, polynomial_log_height (ρ₁ i) ≤ C₀ := fun i => by
    obtain ⟨q, hq, he⟩ := term_fceebf i
    rw [← he]
    unfold derivations_and_power_series_independence.main_theorem_41
    refine (aeval_log_height_bound θ hq).trans (le_of_eq ?_)
    rw [hC₀]
    push_cast
    ring
  have hlh : ∀ j l, polynomial_log_height (law j l) ≤ C₀ := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    simpa [hC₀] using aeval_log_height_bound θ hq
  have h_sum_bound_18 : ∑ i, polynomial_log_height (ρ₁ i) ≤ m * C₀ := by
    refine (Finset.sum_le_sum fun i _ => h_main_hyp i).trans ?_
    simp
  have h_sum_eq_3 : ∑ j, ∑ l, polynomial_log_height (law j l) ≤ n * ((r + 1) * C₀) := by
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hlh j l).trans ?_
    simp
  have h_c0_bound_2 : C₀ ≤ (A : ℝ) ^ (A + 1) * (A : ℝ) ^ 3 :=
    mul_le_mul (by exact_mod_cast hB) hs0 valuation_subring_integral_2 (by positivity)
  have k_div_r_nonneg : (m : ℝ) + n * (r + 1) ≤ (A : ℝ) ^ 3 := by exact_mod_cast hK
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have valuation_compat_3 : 0 ≤ C₀ := by positivity
  have gen_set_finite : (finrank ℚ k : ℝ) ≤ A := by exact_mod_cast (by omega : finrank ℚ k ≤ A)
  have lt_max_right : (A : ℝ) ≤ (A : ℝ) ^ (A + 7) := le_self_pow₀ (by linarith) (by omega)
  calc ∑ i, polynomial_log_height (ρ₁ i) + ∑ j, ∑ l, polynomial_log_height (law j l) + (finrank ℚ k : ℝ)
      ≤ ((m : ℝ) + n * (r + 1)) * C₀ + A := by nlinarith
    _ ≤ (A : ℝ) ^ 3 * ((A : ℝ) ^ (A + 1) * (A : ℝ) ^ 3) + A := by gcongr
    _ = (A : ℝ) ^ (A + 7) + A := by ring
    _ ≤ 2 * (A : ℝ) ^ (A + 7) := by linarith
    _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 7) := mul_le_mul_of_nonneg_right hA2 (by positivity)
    _ = (A : ℝ) ^ (A + 8) := by ring
    _ ≤ (A : ℝ) ^ (A + 12) := pow_le_pow_right₀ (by linarith) (by omega)

end valuation_height_bounds_4.derivation_height_main.homogeneous_vanishing_height_bounds
