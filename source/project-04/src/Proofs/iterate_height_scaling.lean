import Proofs.mobius_height_dynamics

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.M
open Polynomial NumberField Height Module

theorem vector_x_one_ne_zero {E : Type} [Field E] (x : E) : (![x, 1] : Fin 2 → E) ≠ 0 := fun h => by
  simpa using congrFun h 1

theorem iterate_height_scaling {K : Type} [Field K] [NumberField K] {de : ℕ} (f : coprime_homogeneous_pair K de)
    (kernel_nonzero : ∀ v : Fin 2 → K, v ≠ 0 → f.base_tag_true v ≠ 0)
    (hmul : ∀ v : Fin 2 → K, v ≠ 0 → compatible_valuation_family_structure.fatou_component f (f.base_tag_true v) = de * compatible_valuation_family_structure.fatou_component f v) :
    ∀ (i : ℕ) (v : Fin 2 → K), v ≠ 0 →
      f.base_tag_true^[i] v ≠ 0 ∧ compatible_valuation_family_structure.fatou_component f (f.base_tag_true^[i] v) = (de : ℝ) ^ i * compatible_valuation_family_structure.fatou_component f v := by
  intro i
  induction i with
  | zero => intro v fatou_component; simp [fatou_component]
  | succ i ih =>
    intro v fatou_component
    obtain ⟨h1, h2⟩ := ih v fatou_component
    rw [Function.iterate_succ_apply']
    exact ⟨kernel_nonzero _ h1, by rw [hmul _ h1, h2, pow_succ]; ring⟩

theorem height_bound_set_membership (transfer_integral_closure : compatible_valuation_family_structure.transfer_structure_and_integral_closure) (galois_analytic_div : compatible_valuation_family_structure.teichmuller_lifting_and_ramification) {K : Type} [Field K] [NumberField K] {de : ℕ}
    (hde : 2 ≤ de) (f : coprime_homogeneous_pair K de) (ring_hom_commutes V : ℝ)
    (kernel_nonzero : ∀ v : Fin 2 → K, v ≠ 0 → f.base_tag_true v ≠ 0)
    (h3 : ∀ v : Fin 2 → K, v ≠ 0 → 0 ≤ compatible_valuation_family_structure.fatou_component f v ∧ |compatible_valuation_family_structure.fatou_component f v - logHeight v| ≤ ring_hom_commutes * compatible_valuation_family_structure.S_bound f ∧
      compatible_valuation_family_structure.fatou_component f (f.base_tag_true v) = de * compatible_valuation_family_structure.fatou_component f v)
    (hV : 4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound f ≤ V) (i : ℕ) (hi : 1 ≤ i) :
    sigma_type_of_fin_pairs V (de ^ i) {x : K | ((de ^ i : ℕ) : ℝ) * compatible_valuation_family_structure.fatou_component f ![x, 1] ≤ V} := by
  obtain ⟨g, hg⟩ := transfer_integral_closure K de i f
  refine galois_analytic_div K (de ^ i) g V _ (Nat.one_le_pow _ _ (by omega)) fun x hx => ?_
  obtain ⟨hn, is_match_at⟩ := iterate_height_scaling f kernel_nonzero (fun v fatou_component => (h3 v fatou_component).2.2) i _ (vector_x_one_ne_zero x)
  obtain ⟨h0, hab, -⟩ := h3 _ (vector_x_one_ne_zero x)
  obtain ⟨-, hab', -⟩ := h3 _ hn
  rw [hg, logHeight₁_eq_logHeight]
  have hx' : ((de ^ i : ℕ) : ℝ) * compatible_valuation_family_structure.fatou_component f ![x, 1] ≤ V := hx
  have h2 : (2 : ℝ) ≤ ((de ^ i : ℕ) : ℝ) := by
    have : 2 ≤ de ^ i := le_trans hde (Nat.le_self_pow (by omega) de)
    exact_mod_cast this
  push_cast at hx' h2
  rw [abs_le] at hab hab'
  rw [is_match_at] at hab'
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

theorem coprime_polynomials_nonzero {E : Type} [Field E] (A B : E[X]) (N : ℕ) (hN : 1 ≤ N) (hcop : IsCoprime A B)
    (htop : A.coeff N ≠ 0 ∨ B.coeff N ≠ 0) : B ≠ 0 ∧ ∀ c : E, A - C c * B ≠ 0 := by
  have hconst : ∀ p : E[X], IsUnit p → p.coeff N = 0 := fun p hp => by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), coeff_C, if_neg (by omega)]
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · subst h
    have hu : IsUnit A := isCoprime_zero_right.mp hcop
    rcases htop with h | h
    · exact h (hconst A hu)
    · exact h (by simp)
  · have hAB : A = C c * B := sub_eq_zero.mp h
    have hu : IsUnit B := by
      rw [hAB] at hcop
      obtain ⟨u, v, huv⟩ := hcop
      exact isUnit_iff_exists_inv.mpr ⟨u * C c + v, by rw [← huv]; ring⟩
    rcases htop with h' | h'
    · exact h' (by rw [hAB, coeff_C_mul, hconst B hu, mul_zero])
    · exact h' (hconst B hu)

theorem main_result_assembly_diophantine_approximation_main_2 (m0 : compatible_valuation_family_structure.galois_analytic_division_framework) (implication_chain : compatible_valuation_family_structure.limit_height_properties) (transfer_integral_closure : compatible_valuation_family_structure.transfer_structure_and_integral_closure) (galois_analytic_div : compatible_valuation_family_structure.teichmuller_lifting_and_ramification) (pair_base_change_exists : compatible_valuation_family_structure.pair_base_change_existence) (base_change_height_relations : compatible_valuation_family_structure.base_change_height_measure_relations) :
    compatible_valuation_family_structure.galois_pullback_actions := by
  intro de hde
  obtain ⟨ring_hom_commutes, valuation_bound_4, h3⟩ := implication_chain de hde
  refine ⟨4 * ring_hom_commutes, by linarith, ?_⟩
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ compatible_valuation_family_structure.fatou_component f v ∧ |compatible_valuation_family_structure.fatou_component f v - logHeight v| ≤ ring_hom_commutes * compatible_valuation_family_structure.S_bound f ∧ compatible_valuation_family_structure.fatou_component f (f.base_tag_true v) = de * compatible_valuation_family_structure.fatou_component f v :=
    fun K _ _ f v fatou_component => ⟨(h3 K f v fatou_component).2.1, (h3 K f v fatou_component).2.2.1, (h3 K f v fatou_component).2.2.2.1⟩
  have kernel_nonzero : ∀ (K : Type) [Field K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K), v ≠ 0 → f.base_tag_true v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have h_weight_nonneg : ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de), 0 ≤ compatible_valuation_family_structure.S_bound f := by
    intro K _ _ f
    unfold compatible_valuation_family_structure.S_bound log_height_of_coefficients
    have := logHeight_nonneg (coefficient_matrix_height_comparison_framework de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have h_log_le_linear : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => height_bound_set_membership transfer_integral_closure galois_analytic_div hde f ring_hom_commutes _ (kernel_nonzero K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := pair_base_change_exists K L s de f
  obtain ⟨log_height_upper_bound_height_bounds_and_monotonicity, -, hvs⟩ := base_change_height_relations de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := transfer_integral_closure L de J g
  obtain ⟨h_divides, hq_exists, hcop, htop, -, -, m0_last_cond, -, -⟩ := m0 L (de ^ J) g'
  have tower_degree_lower_bound : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound g) = 4 * ring_hom_commutes * (finrank ℚ K * compatible_valuation_family_structure.S_bound g) := by ring
        _ = 4 * ring_hom_commutes * (finrank ℚ L * compatible_valuation_family_structure.S_bound f) := by rw [log_height_upper_bound_height_bounds_and_monotonicity]
        _ = finrank ℚ L * (4 * ring_hom_commutes * compatible_valuation_family_structure.S_bound f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU tower_degree_lower_bound.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h h_log_le_linear
  have fourier_parity : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := coprime_polynomials_nonzero (compatible_valuation_family_structure.regular_add_scalar g'.F) (compatible_valuation_family_structure.regular_add_scalar g'.G) (de ^ J) fourier_parity hcop htop
  have factorization_2 := fac L g
  have tower_growth_result := iterate_height_scaling g (kernel_nonzero L g) (fun v fatou_component => (factorization_2 v fatou_component).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.m_ge_three
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.m_ge_three
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have h_applied_6 := h_weight_nonneg L g
  refine ⟨⟨fun x => compatible_valuation_family_structure.fatou_component g ![x, 1], fun x => (factorization_2 _ (vector_x_one_ne_zero x)).1, fun x => ?_,
    compatible_valuation_family_structure.regular_add_scalar g'.F, compatible_valuation_family_structure.regular_add_scalar g'.G, by rw [hE]; exact h_divides, by rw [hE]; exact hq_exists, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |compatible_valuation_family_structure.fatou_component g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (factorization_2 _ (vector_x_one_ne_zero x)).2.1
    nlinarith
  ·
    have hw : (![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval x, (compatible_valuation_family_structure.regular_add_scalar g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval x / (compatible_valuation_family_structure.regular_add_scalar g'.G).eval x, 1] : Fin 2 → L) =
        ((compatible_valuation_family_structure.regular_add_scalar g'.G).eval x)⁻¹ • ![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval x, (compatible_valuation_family_structure.regular_add_scalar g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show compatible_valuation_family_structure.fatou_component g ![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval x / (compatible_valuation_family_structure.regular_add_scalar g'.G).eval x, 1] = (P.E : ℝ) * compatible_valuation_family_structure.fatou_component g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← m0_last_cond, hg', (tower_growth_result J _ (vector_x_one_ne_zero x)).2, hE]
    push_cast
    ring
  ·
    show sigma_type_of_fin_pairs (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * compatible_valuation_family_structure.fatou_component g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact height_bound_set_membership transfer_integral_closure galois_analytic_div hde g ring_hom_commutes _ (kernel_nonzero L g) factorization_2 hUg i₀ hi₀
  ·
    show sigma_type_of_fin_pairs (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * compatible_valuation_family_structure.fatou_component g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact height_bound_set_membership transfer_integral_closure galois_analytic_div hde g ring_hom_commutes _ (kernel_nonzero L g) factorization_2 hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨h_mul_self_sqrt, is_match_at⟩ := hvs ![x, 1] (vector_x_one_ne_zero x)
    have e_image_finset : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [e_image_finset] at h_mul_self_sqrt is_match_at
    obtain ⟨c, hc, h_s_c_ne_zero⟩ := is_match_at J
    have hB : (![(compatible_valuation_family_structure.regular_add_scalar g'.F).eval (s x), (compatible_valuation_family_structure.regular_add_scalar g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.base_tag_true^[J] ![x, 1] i) := by
      rw [← m0_last_cond, hg', h_s_c_ne_zero]
    have hb1 := congrFun hB 1
    have corollary_Q := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at corollary_Q hb1
    refine ⟨?_, ?_, ?_⟩
    · show (compatible_valuation_family_structure.regular_add_scalar g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.base_tag_true^[J] ![x, 1] 0 / f.base_tag_true^[J] ![x, 1] 1) =
        (compatible_valuation_family_structure.regular_add_scalar g'.F).eval (s x) / (compatible_valuation_family_structure.regular_add_scalar g'.G).eval (s x)
      rw [corollary_Q, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * compatible_valuation_family_structure.fatou_component g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * compatible_valuation_family_structure.fatou_component g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * compatible_valuation_family_structure.fatou_component g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * compatible_valuation_family_structure.fatou_component f ![x, 1]) := by rw [h_mul_self_sqrt]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * compatible_valuation_family_structure.fatou_component f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         tower_degree_lower_bound.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h h_log_le_linear

end height_comparison_framework.M
