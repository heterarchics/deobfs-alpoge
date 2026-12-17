import Proofs.seminorm_closure_implications
import Proofs.hahn_series_base_change_3
import Proofs.power_series_basis_span
import Proofs.coprime_valuation_curve_bounds
import Proofs.iterated_exp_monotonicity
import Proofs.polynomial_degree_bounds_3

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds

open valuation_bounds_and_coprime_identities iterated_exp_monotonicity lift_growth_iteration

variable {g : ℕ}

private theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {A B σ : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : ρ (aeval x Q) = aeval (ρ ∘ x) Q :=
  MvPolynomial.comp_aeval_apply x ρ.toIntAlgHom Q

private theorem curve_map_commutes_with_evaluation {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (C : step_function_structure_matrix_step_filtration_foundations A g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).pad_with_one co = ρ ∘ C.pad_with_one co := rfl

private theorem ring_seminorm_nat_bound {A : Type} [CommRing A] (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (m : ℕ) :
    ν (m : A) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {k k' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure k P) (hk : k ≤ k') :
    bounded_height_number_field_structure k' P :=
  ⟨h.1.trans hk, h.2.trans (Nat.pow_le_pow_right (by norm_num) hk)⟩

private theorem zero_polynomial_satisfies_property {σ : Type} (k : ℕ) : bounded_height_number_field_structure k (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

private theorem curve_map_id {A : Type} [CommRing A] (C : step_function_structure_matrix_step_filtration_foundations A g) : C.map (RingHom.id A) = C := by
  cases C
  simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
  funext j
  ext n
  rfl

private theorem two_g_dvd_small_g_polynomial_map_injectivity (hg : 0 < g) : 2 * g ∣ small g :=
  Nat.dvd_factorial (by omega) (by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) (4 * g + 2)])

private theorem four_g_plus_two_pow_four_bound (hg : 0 < g) : (4 * g + 2) ^ 4 + 1 ≤ 10000 * g ^ 4 := by
  have : 4 * g + 2 ≤ 6 * g := by omega
  have h := Nat.pow_le_pow_left this 4
  rw [mul_pow] at h
  norm_num at h
  have := Nat.one_le_pow 4 g hg
  omega

private theorem iterate_bound_via_N (hg : 0 < g) : 20 * (g + (12 * (4 * g ^ 2 - 1) + 1) + 1) + 42 ≤ 10000 * g ^ 4 := by
  have h1 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have h2 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h3 := Nat.one_le_pow 4 g hg
  omega

private theorem two_le_ten_thousand_g_four (hg : 0 < g) : 2 ≤ 10000 * g ^ 4 := by
  have := Nat.one_le_pow 4 g hg
  omega

private theorem bounded_by_Q_set_cardinality_iterate_upper_bound (hg : 0 < g) :
    ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 2) * ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 3) ≤ tower_exponential_bound_integral_covering_and_lifting g := by
  have h3 := poly_le_iterated_exp_three hg
  have hK : (4 * g + 2) ^ 4 + 1 ≤ ex^[3] g := by
    refine le_trans ?_ h3
    exact four_g_plus_two_pow_four_bound hg
  have hE : 8 * g + 5 ≤ ex^[3] g := le_trans (by nlinarith [Nat.one_le_pow 4 g hg, Nat.le_self_pow (show 4 ≠ 0 by norm_num) g]) h3
  rw [← pow_add, show 4 * g + 2 + (4 * g + 3) = 8 * g + 5 by ring]
  refine (pow_le_iterated_exp_succ hK hE).trans (iterated_exponential_bounded_by_tower hg ?_)
  nlinarith [Nat.one_le_pow 4 g hg]

theorem compound_implication_7_unconditionally_holds : compound_implication_7 := by
  intro h_intro_var_52 main_representation computable_height_bound_3 h_qexp_compat compound_implication compound_implication_five_2 g N S co hg hS witness_exists hrange
  obtain ⟨R, _, t, C, ht, h_proportionality, hCS, hsurj, huniv, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := compound_implication g N S co hg hS hrange
  set K := (4 * g + 2) ^ 4 with h_k_def_2
  set M := 12 * (4 * g ^ 2 - 1) + 1 with matrix_def_proof
  set n₀ := 20 * (g + M + 1) with hn₀
  have hu : IsUnit (small g : R) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  set t₂ : R := ((small g / (2 * g) : ℕ) : R) * t with h_t_def_4
  have ht₂ : ((2 * g : ℕ) : R) * t₂ = 1 := by
    rw [h_t_def_4, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (two_g_dvd_small_g_polynomial_map_injectivity hg), ht]
  let ι := (Fin (4 * g + 2) → Fin (K + 1)) × (Fin (4 * g + 3) → Fin (K + 1))
  let tower_function_growth_tower_construction : ι → Fin (4 * g + 2) → ℕ := fun i h => (i.1 h : ℕ)
  let anticommutator_eq_scalar : ι → Fin (4 * g + 3) → ℕ := fun i h => (i.2 h : ℕ)
  have hd : ∀ i, ∃ d, C.chain_determinant_condition t₂ (tower_function_growth_tower_construction i) (anticommutator_eq_scalar i) d := fun i => existence_of_solution_valuation_bounds_and_coprime_identities h_qexp_compat h_proportionality hg hu ht₂ _ _
  choose d nat_degree_le_delta using hd
  obtain ⟨ν, h_one_le_nu, norm_component, hrep⟩ := main_representation.1 R (Option (Fin N)) (fun o => o.elim t (C.pad_with_one co)) hsurj
  have coefficients_realizable_as_mvpolynomials := poly_le_iterated_exp_three hg
  have n0_ge_three : 3 ≤ n₀ := by omega
  have hn : 10000 * g ^ 4 ≤ ex^[n₀] g := coefficients_realizable_as_mvpolynomials.trans (iterate_monotone_teichmuller_lift_construction_3 n0_ge_three g)
  have hf : ∀ j ≤ M, bounded_by_m ν (ex^[n₀] g) (C.f j) := by
    intro j hj
    have h := homogeneous_poly_eval_bound_galois_valuation_analytic_structure R (RingHom.id R) ν h_one_le_nu (norm_component none) (fun p => norm_component (some p)) j
    rw [curve_map_id] at h
    exact ((computable_height_bound_3 R ν h_one_le_nu).2.1 _ _ h).1 _ (iterate_monotone_teichmuller_lift_construction_3 (by omega) g)
  have h_j_bound_5 : small g ≤ ex^[5] g := small_le_iterated_exp_five g
  have h2 : 2 ≤ ex^[5] g := (two_le_ten_thousand_g_four hg).trans (coefficients_realizable_as_mvpolynomials.trans (iterate_monotone_teichmuller_lift_construction_3 (by norm_num) g))
  have h_nu_pos : ν t₂ ≤ 2 ^ ex^[n₀] g := by
    have h1 : ν t₂ ≤ (small g / (2 * g) : ℕ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (ring_seminorm_nat_bound ν h_one_le_nu _) (norm_component none) (apply_nonneg _ _)
        (Nat.cast_nonneg _))
    have h3 : (small g / (2 * g)) * 2 ≤ ex^[n₀] g :=
      ((Nat.mul_le_mul_right 2 (Nat.div_le_self _ _)).trans
        (by rw [mul_comm]; exact product_iterate_bound h2 h_j_bound_5)).trans (iterate_monotone_teichmuller_lift_construction_3 (by omega) g)
    refine h1.trans ?_
    exact_mod_cast (h3.trans (Nat.lt_two_pow_self).le)
  have hK : K ≤ ex^[n₀] g := (Nat.le_succ _).trans ((four_g_plus_two_pow_four_bound hg).trans hn)
  have h_fourth_component_8 : ∀ i, ν (d i) ≤ 2 ^ ex^[n₀ + 40] g := fun i =>
    main_diophantine_approximation_bound_diophantine_approximation_degree_bounds h_qexp_compat computable_height_bound_3 hg (nat_degree_le_delta i) (power_series_basis_span.f_k_weierstrass h_proportionality le_rfl)
      (power_series_basis_span.f_k_weierstrass h_proportionality (by omega)) (valuation_bound_of_C_eval h_proportionality (by omega) _) (valuation_bound_of_C_eval h_proportionality (by omega) _)
      (fun F₁ hF₁ => valuation_bound_pderiv_aeval h_qexp_compat h_proportionality hg ht₂ F₁ hF₁)
      (fun F₂ hF₂ y hy => valuation_bound_pderiv_aeval_plus_y h_qexp_compat h_proportionality hg hu _ _ F₂ hF₂ hy)
      ν h_one_le_nu n₀ hn hf h_nu_pos (fun h => (Nat.le_of_lt_succ (i.1 h).2).trans hK)
      (fun h => (Nat.le_of_lt_succ (i.2 h).2).trans hK)
  set s := ex^[n₀ + 40] g with hs
  have hP : ∀ i, ∃ P, bounded_height_number_field_structure (s + 1) P ∧ aeval (fun o : Option (Fin N) => o.elim t (C.pad_with_one co)) P = d i :=
    fun i => hrep (d i) s (h_fourth_component_8 i)
  choose P hPb h_divides using hP
  have hP₀ : ∀ i, ∃ P₀ : MvPolynomial (Fin N) ℤ, bounded_height_number_field_structure ((s + 1) * (small g + 1)) P₀ ∧
      ∀ (A : Type) [CommRing A] (x : Fin N → A) (u : A), (small g : ℕ) * u = 1 →
        aeval x P₀ = (small g : A) ^ (s + 1) * aeval (fun o : Option (Fin N) => o.elim u x) (P i) :=
    fun i => main_representation.2 (Fin N) (small g) (s + 1) (P i) (hPb i)
  choose P₀ h_p_zero_prop eval_p0_zero using hP₀
  have hsize : (s + 1) * (small g + 1) ≤ tower_exponential_bound_integral_covering_and_lifting g := by
    have pfaffian_as_determinant_of_submatrix : 2 ≤ s := h2.trans (iterate_monotone_teichmuller_lift_construction_3 (by omega) g)
    have hss : small g ≤ s := h_j_bound_5.trans (iterate_monotone_teichmuller_lift_construction_3 (by omega) g)
    have hA : 2 * s ≤ ex^[n₀ + 41] g := product_iterate_bound pfaffian_as_determinant_of_submatrix le_rfl
    have hB : (2 * s) * (2 * s) ≤ ex^[n₀ + 42] g := product_iterate_bound hA hA
    have hC : (s + 1) * (small g + 1) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
    exact hC.trans (hB.trans (iterated_exponential_bounded_by_tower hg (iterate_bound_via_N hg)))
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : Fintype.card ι ≤ tower_exponential_bound_integral_covering_and_lifting g := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact bounded_by_Q_set_cardinality_iterate_upper_bound hg
  refine ⟨fun l => if h : (l : ℕ) < Fintype.card ι then P₀ (e.symm ⟨l, h⟩) else 0, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact poly_degree_monotone_algebraic_independence_bounding (h_p_zero_prop _) hsize
    · exact zero_polynomial_satisfies_property _
  intro R' _ D hu' h_etale_chart_2 h_clearable_product h_last_hyp_4 L _ _ ρ
  set D' := D.map ρ with hD'
  have h_scaling_3 : D'.good_hypotheses := BaseChange.map_preserves_surjectivity ρ h_etale_chart_2
  have h_eval_compat_2 : D'.sub_equiv_mapped_inductive := BaseChange.differential_operator_property_preserved ρ h_clearable_product
  have h_small_g_unit : (small g : L) ≠ 0 := by
    have := hu'.map ρ
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨ρ', h_one_le_rho⟩ := huniv L D' h_small_g_unit h_scaling_3 h_eval_compat_2 (by rw [hD', ← h_last_hyp_4]; rfl)
  have h_rho_mul : (small g : L) * ρ' t = 1 := by rw [← map_natCast ρ', ← map_mul, ht, map_one]
  have complex_sign_to_zmod2 : ∀ i, ρ (aeval (D.pad_with_one co) (P₀ i)) = (small g : L) ^ (s + 1) * ρ' (d i) := by
    intro i
    rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems, ← curve_map_commutes_with_evaluation, ← hD', ← h_one_le_rho, curve_map_commutes_with_evaluation, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems, eval_p0_zero i R (C.pad_with_one co) t ht,
      map_mul, map_pow, map_natCast, h_divides]
  have hiff : ∀ i, ρ (aeval (D.pad_with_one co) (P₀ i)) ≠ 0 ↔ ρ' (d i) ≠ 0 := by
    intro i
    rw [complex_sign_to_zmod2]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ h_small_g_unit) h⟩
  have rho_eq_one : ((2 * g : ℕ) : L) * ρ' t₂ = 1 := by rw [← map_natCast ρ', ← map_mul, ht₂, map_one]
  rw [compound_implication_five_2 L g D' (ρ' t₂) hg h_small_g_unit rho_eq_one h_scaling_3]
  have g_is_unit : IsUnit (small g : L) := isUnit_iff_ne_zero.2 h_small_g_unit
  constructor
  · rintro ⟨l, hl⟩
    dsimp only at hl
    split_ifs at hl with h
    · set i := e.symm ⟨l, h⟩
      refine ⟨tower_function_growth_tower_construction i, anticommutator_eq_scalar i, ρ' (d i), fun h' => (Nat.le_of_lt_succ (i.1 h').2),
        fun h' => (Nat.le_of_lt_succ (i.2 h').2), ?_, (hiff i).1 hl⟩
      rw [← h_one_le_rho]
      exact solution_preserved_under_ring_map h_qexp_compat h_proportionality hg hu ht₂ (nat_degree_le_delta i) ρ'
    · exact absurd (by simp) hl
  · rintro ⟨b, b', d', hb, hb', hd', d_prime_nonneg⟩
    let i : ι := (fun h => ⟨b h, Nat.lt_succ_of_le (hb h)⟩, fun h => ⟨b' h, Nat.lt_succ_of_le (hb' h)⟩)
    have main_hypothesis_chain_two_unconditional : tower_function_growth_tower_construction i = b := rfl
    have h_applied_9 : anticommutator_eq_scalar i = b' := rfl
    have is_unit_preserved_under_ring_map : D'.chain_determinant_condition (ρ' t₂) b b' (ρ' (d i)) := by
      rw [← h_one_le_rho, ← main_hypothesis_chain_two_unconditional, ← h_applied_9]
      exact solution_preserved_under_ring_map h_qexp_compat h_proportionality hg hu ht₂ (nat_degree_le_delta i) ρ'
    have heq := uniqueness_of_solution_valuation_bounds_and_coprime_identities h_qexp_compat h_scaling_3 hg g_is_unit rho_eq_one hd' is_unit_preserved_under_ring_map
    refine ⟨⟨e i, (e i).2.trans_le hcard⟩, ?_⟩
    dsimp only
    simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hiff i, ← heq]
    exact d_prime_nonneg

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
