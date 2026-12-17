module
public import Proofs.valuation_height_framework
public import Proofs.degree_bound_growth_iterate

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor Real

private theorem valuation_preserves_powers_valuation_preservation_and_aeval_scaling {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem valuation_preserves_zero_valuation_preservation_and_aeval_scaling {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem]
  exact map_zero z.φ

private theorem valuation_preserves_one_valuation_preservation_and_aeval_scaling {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem]
  exact map_one z.φ

private theorem valuation_preserves_inverses {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a : K} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have h := valuation_val_mul z ha hi
  rw [mul_inv_cancel₀ h0, valuation_preserves_one_valuation_preservation_and_aeval_scaling] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem norm_preserves_powers (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem bound_monotone_in_exponent_height_bound_valuation_framework (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {a c : ℕ}
    (h : a ≤ c) : w.bound (nat_factorial a) ≤ w.bound (nat_factorial c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : nat_factorial c = nat_factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (nat_factorial a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (nat_factorial a) 1).1) (hl ⟨m, hm0⟩ 1).1

private theorem aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {σ F : Type} [Field F] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (x : σ → F) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem monomial_genericity {σ : Type} (s : σ) {k g : ℕ} (h : k ≤ g) : bounded_height_number_field_structure g (X s ^ k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, ?_⟩
  rw [support_X_pow]
  simp [X_pow_eq_monomial, Nat.one_le_two_pow]

private theorem aeval_maps_into_valuation_subring_valuation_preservation_and_aeval_scaling {K ι : Type} [Field K] (O : ValuationSubring K) (w : ι → K) (hw : ∀ l, w l ∈ O)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem valuation_of_inverse_ge_one {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O)
    (h0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 := (O.valuation_le_one_iff c).2 hc
  have hm : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := hm.symm
    _ ≤ 1 * O.valuation c⁻¹ := by gcongr
    _ = O.valuation c⁻¹ := one_mul _

private theorem valuation_of_unit_eq_one {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O) (hi : c⁻¹ ∈ O)
    (h0 : c ≠ 0) : O.valuation c = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff c).2 hc) ?_
  simpa using valuation_of_inverse_ge_one O hi (inv_ne_zero h0)

private theorem exists_unit_with_valuation_bound {P : Pair} {m k : ℕ} {f : P.K} (hf : valuation_ring_condition_height_bound_valuation_framework P m k f) (rational_in_zmultiples_implies_zero : f ≠ 0)
    (b : Fin (P.M + 1)) (O : ValuationSubring P.K) (hO : n_residue_valuation_subring ℚ P.n O) (ht : ∀ i, P.x i / P.x b ∈ O) :
    ∃ u : Fin P.n → P.K, P.determinant_ratio u ≠ 0 ∧ 1 ≤ O.valuation (P.x b ^ k / f * P.determinant_ratio u ^ m) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1) := by
  obtain ⟨u, left_kernel_of_one_minus_eps, hc, hu⟩ := hf O b hO ht
  refine ⟨u, left_kernel_of_one_minus_eps, ?_, hu⟩
  have hc0 : f / (P.x b ^ k * P.determinant_ratio u ^ m) ≠ 0 :=
    div_ne_zero rational_in_zmultiples_implies_zero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ left_kernel_of_one_minus_eps))
  have he : P.x b ^ k / f * P.determinant_ratio u ^ m = (f / (P.x b ^ k * P.determinant_ratio u ^ m))⁻¹ := by
    rw [inv_div]; ring
  rw [he]
  exact valuation_of_inverse_ge_one O hc hc0

private theorem weight_inequality_for_pair (hPL : main_hypotheses_bundle_main_approximation_theorem) (P : Pair) {F ι : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (c : ι → F) (w : valuation_subring_data_reduced_basis_valuation F) (h : ¬ ∃ v, w = .inr v ∧ ¬ chart_data_matrix_quadratic_forms.bad_finite_place_condition P y v) :
    cone_relative_height w c ≤ place_weight_height_bound_valuation_framework P y w := by
  have hn : 0 ≤ w.cone_height := ((hPL F).2.1 w 1 1).2.2.1
  have hc : cone_relative_height w c ≤ w.cone_height := by
    unfold cone_relative_height; split_ifs
    · exact le_rfl
    · exact hn
  rcases w with v | v
  · have h0 : place_weight_height_bound_valuation_framework P y (.inl v) ≥ 0 := by
      unfold place_weight_height_bound_valuation_framework; split_ifs
      · exact hn
      · exact le_rfl
    exact hc.trans ((show valuation_subring_data_reduced_basis_valuation.cone_height (Sum.inl v : valuation_subring_data_reduced_basis_valuation F) = 0 from rfl).le.trans h0)
  · have hm : chart_data_matrix_quadratic_forms.bad_finite_place_condition P y v := by
      by_contra hm; exact h ⟨v, rfl, hm⟩
    unfold place_weight_height_bound_valuation_framework
    rw [if_pos ⟨v, rfl, hm⟩]
    exact hc

theorem main_result_61 : conditional_transfer_to_prime := by
  intro hPL G G' h_inj_result hS h_weighted_homog_sum h_intro_42 field_ext_intro g P T m k N f h_witness_117 hT hDiv rational_in_zmultiples_implies_zero F _ _ z w hz
  have hG := h_inj_result.1
  have theta_in_nonunits := h_witness_117.1
  have h_35 := h_witness_117.2.1
  have bilinear_form_sub_left := (h_weighted_homog_sum g P T m k N f h_witness_117 hT).1
  let E : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, theta_in_nonunits.2.1⟩
  have h_extra_48 := hS.1
  have h_intro_var_49 := hS.2.1
  have g_leq_g_g : g + 2 ≤ G g := grows_at_least_b_plus_two hG g
  have c0 : g ≤ G g := (Nat.le_add_right g 2).trans g_leq_g_g
  have c1 : G g ≤ G (G g) := hG.1 c0
  have c2 : G (G g) ≤ G (G (G g)) := hG.1 c1
  have matrix_divisibility_implies_subspace_preservation : G (G (G g)) ≤ G (G (G (G g))) := hG.1 c2
  have hfin : G (G (G (G g))) ≤ G' g :=
    (iterate_monotone_teichmuller_lift_construction_3 hG (show 4 ≤ 99 by norm_num) g).trans (h_inj_result.2 g)
  have hA : ∀ {s : ℕ} {x : P.K}, s ≤ G (G (G (G g))) → bounded_dependence_with_constant s (P.x ∘ T) x → x ∈ z.A :=
    fun hs hx => hz _ (evaluation_divisibility_monotone (hs.trans hfin) hx)
  have hgen : exponent_bound_membership (G (G (G (G g)))) (P.x ∘ T) z := fun x hx => hz x (evaluation_divisibility_monotone hfin hx)
  have hM : P.M + 1 + 1 ≤ G (G (G g)) := by
    have := grows_at_least_b_plus_two hG g
    have := theta_in_nonunits.1
    omega
  have hm1 : m ≤ G (G (G g)) := by have := h_35; omega
  have hxs : ∀ b, bounded_dependence_with_constant g (P.x ∘ T) (P.x b) := theta_in_nonunits.2.2.1
  have inv_in_set_2 : ∀ b, bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => (h_extra_48 E g _ _ (hxs b) (hxs b)).2.2.2.1
  have height_one_spectrum_of_maximal : ∀ b j, bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (P.x j / P.x b) := fun b j => by
    rw [div_eq_mul_inv]; exact (h_extra_48 E (G g) _ _ (evaluation_divisibility_monotone c0 (hxs j)) (inv_in_set_2 b)).2.1
  have valuation_subring_cond_2 : ∀ i, bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (f i)⁻¹ := fun i => (h_extra_48 E (G g) _ _ (bilinear_form_sub_left i) (bilinear_form_sub_left i)).2.2.2.1
  have hbs : ∀ b i, f i ≠ 0 → bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (P.x b ^ k / f i) := by
    intro b i hi
    refine (h_intro_var_49 E (G g) (Option (Fin (P.M + 1)))).1 (fun o => o.elim (f i) P.x) _ ?_ ?_
    · intro o; cases o with
      | none => exact bilinear_form_sub_left i
      | some c => exact evaluation_divisibility_monotone c0 (hxs c)
    · refine ⟨X (some b) ^ k, X none ^ 1, monomial_genericity _ (by omega), monomial_genericity _ (by omega), ?_, ?_⟩
      · simpa using hi
      · simp only [map_pow, aeval_X, Option.elim, pow_one]; field_simp
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hA (by omega) (hxs b)
  have inv_x_in_z_a : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hA (by omega) (inv_in_set_2 b)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA (by omega) (bilinear_form_sub_left i)
  have h_inverse_in_z : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hA (by omega) (valuation_subring_cond_2 i)
  have hl := (hPL F).1 w
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := (hPL F).2.1 w
  have norm_zero_2 : ∀ x : F, 0 ≤ w.norm x := fun x => (hl x x).2.2.1
  have norm_pos_2 : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (norm_zero_2 x) (fun h => hx ((hl x x).2.2.2.1.1 h.symm))
  obtain ⟨index_three, corollary_Q⟩ := exists_eq_ciSup_of_finite (f := fun b => w.norm (z.val (P.x b)))
  have hle : ∀ b, w.norm (z.val (P.x b)) ≤ w.norm (z.val (P.x index_three)) := fun b => by
    rw [corollary_Q]; exact le_ciSup (f := fun b => w.norm (z.val (P.x b))) (Finite.bddAbove_range _) b
  have hb01 : 1 ≤ w.norm (z.val (P.x index_three)) := by
    have := hle 0
    rwa [P.x_zero, valuation_preserves_one_valuation_preservation_and_aeval_scaling, ← pow_zero (1 : F), norm_preserves_powers hPL, pow_zero] at this
  have h_norm_pos_5 : 0 < w.norm (z.val (P.x index_three)) := zero_lt_one.trans_le hb01
  obtain ⟨choice_I2_lower_bound, hi1⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact rational_in_zmultiples_implies_zero (funext h)
  haveI : Nonempty (Fin N) := ⟨choice_I2_lower_bound⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (z.val (f i)))
  have h_deriv_ne : ∀ i, w.norm (z.val (f i)) ≤ w.norm (z.val (f i0)) := fun i => by
    rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi]; exact le_ciSup (f := fun i => w.norm (z.val (f i))) (Finite.bddAbove_range _) i
  have h_val_ne_zero_2 : z.val (f choice_I2_lower_bound) ≠ 0 := by
    have h := valuation_val_mul z (hfA choice_I2_lower_bound) (h_inverse_in_z choice_I2_lower_bound)
    rw [mul_inv_cancel₀ hi1, valuation_preserves_one_valuation_preservation_and_aeval_scaling] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have h_norm_pos_3 : 0 < w.norm (z.val (f i0)) := (norm_pos_2 _ h_val_ne_zero_2).trans_le (h_deriv_ne choice_I2_lower_bound)
  have z_val_ne_zero : z.val (f i0) ≠ 0 := fun h => by rw [h, (hl 0 0).2.2.2.1.2 rfl] at h_norm_pos_3; exact lt_irrefl _ h_norm_pos_3
  have f_ne_zero_x : f i0 ≠ 0 := fun h => z_val_ne_zero (by rw [h, valuation_preserves_zero_valuation_preservation_and_aeval_scaling])
  obtain ⟨tower_function_growth_tower_construction, h_place_height_2⟩ : ∃ tower_function_growth_tower_construction, tower_function_growth_tower_construction = P.x index_three ^ k / f i0 := ⟨_, rfl⟩
  have h_tower_growth_2 : tower_function_growth_tower_construction ≠ 0 := by rw [h_place_height_2]; exact div_ne_zero (pow_ne_zero _ (P.x_ne index_three)) f_ne_zero_x
  have bounded_dependence_19 : bounded_dependence_with_constant (G (G g)) (P.x ∘ T) tower_function_growth_tower_construction := h_place_height_2 ▸ hbs index_three i0 f_ne_zero_x
  have tower_val_eq : z.val tower_function_growth_tower_construction = z.val (P.x index_three) ^ k * (z.val (f i0))⁻¹ := by
    rw [h_place_height_2, div_eq_mul_inv, valuation_val_mul z (z.A.pow_mem (hxA index_three) k) (h_inverse_in_z i0), valuation_preserves_powers_valuation_preservation_and_aeval_scaling z (hxA index_three),
      valuation_preserves_inverses z (hfA i0) (h_inverse_in_z i0) f_ne_zero_x]
  have norm_product_eq : w.norm (z.val tower_function_growth_tower_construction) = w.norm (z.val (P.x index_three)) ^ k * (w.norm (z.val (f i0)))⁻¹ := by
    rw [tower_val_eq, (hl _ _).1, norm_preserves_powers hPL, (hl _ 1).2.1]
  have h_norm_pos_7 : 0 < w.norm (z.val tower_function_growth_tower_construction) := by rw [norm_product_eq]; positivity
  have v_le_bound_expr : log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) =
      -log (w.norm (z.val tower_function_growth_tower_construction)) := by
    rw [← corollary_Q, ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi, norm_product_eq, log_mul (pow_ne_zero _ h_norm_pos_5.ne') (inv_ne_zero h_norm_pos_3.ne'), log_pow, log_inv]
    ring
  obtain ⟨t, htd⟩ : ∃ t : Fin (P.M + 1) → P.K, t = fun j => P.x j / P.x index_three := ⟨_, rfl⟩
  have main_theorem_conjugation_vanishing : ∀ j, t j = P.x j / P.x index_three := fun j => by rw [htd]
  have htA : ∀ j, t j ∈ z.A := fun j => main_theorem_conjugation_vanishing j ▸ hA (by omega) (height_one_spectrum_of_maximal index_three j)
  have hvt : ∀ j, z.val (t j) = z.val (P.x j) * (z.val (P.x index_three))⁻¹ := fun j => by
    rw [main_theorem_conjugation_vanishing, div_eq_mul_inv, valuation_val_mul z (hxA j) (inv_x_in_z_a index_three), valuation_preserves_inverses z (hxA index_three) (inv_x_in_z_a index_three) (P.x_ne index_three)]
  have hnt : ∀ j, w.norm (z.val (t j)) ≤ 1 := fun j => by
    rw [hvt, (hl _ _).1, (hl _ 1).2.1, ← div_eq_mul_inv, div_le_one h_norm_pos_5]
    exact hle j
  have gauss_valuation_on_polynomials := fun O hO (h_comap_bound : ∀ j, t j ∈ O) =>
    exists_unit_with_valuation_bound (hDiv i0) f_ne_zero_x index_three O hO (fun j => main_theorem_conjugation_vanishing j ▸ h_comap_bound j)
  have hB : log (w.bound (nat_factorial (G (G (G (G g)))))) ≤ log (w.bound (nat_factorial (G' g))) :=
    log_le_log (zero_lt_one.trans_le (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ 1).1) (bound_monotone_in_exponent_height_bound_valuation_framework hPL w hfin)
  have struct_factor_bound_def : 0 ≤ ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    add_nonneg (Finset.sum_nonneg fun i _ => posLog_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => posLog_nonneg))
  have l_pos : 0 ≤ (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
      ((g : ℝ) + 1) := div_nonneg struct_factor_bound_def (by positivity)
  by_cases p_j_eq_two_false : ∃ v, w = .inr v ∧ ¬ chart_data_matrix_quadratic_forms.bad_finite_place_condition P (z.val ∘ P.x) v
  ·
    obtain ⟨v, hwv, hnm⟩ := p_j_eq_two_false
    have third_component_9 : place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w = 0 := by
      unfold place_weight_height_bound_valuation_framework
      rw [if_neg]
      rintro ⟨v', hv', hm⟩
      rw [hwv] at hv'
      obtain rfl := Sum.inr_injective hv'
      exact hnm hm
    simp only [chart_data_matrix_quadratic_forms.bad_finite_place_condition, not_forall, not_exists, not_lt] at hnm
    obtain ⟨j, hj⟩ := hnm
    obtain ⟨h, h_div_case⟩ : ∃ h, h = aeval t (P.g j) := ⟨_, rfl⟩
    have x_minus_base := val_respects_aeval z t htA (P.g j)
    rw [← h_div_case] at x_minus_base
    have h_tensor_table_evaluate : z.val h = (z.val (P.x index_three))⁻¹ ^ P.deg j * aeval (fun b => z.val (P.x b)) (P.g j) := by
      rw [x_minus_base.2, ← aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling (P.homogeneous j)]
      have h_sum_elim_eq_2 : (fun l => z.val (t l)) = fun i => (z.val (P.x index_three))⁻¹ * z.val (P.x i) :=
        funext fun l => by rw [hvt, mul_comm]
      rw [h_sum_elim_eq_2]
    have aux_result : 1 ≤ w.norm (z.val h) := by
      rw [h_tensor_table_evaluate, (hl _ _).1, norm_preserves_powers hPL, (hl _ 1).2.1, inv_pow, ← div_eq_inv_mul,
        one_le_div (pow_pos h_norm_pos_5 _), hwv]
      simp only [valuation_subring_data_reduced_basis_valuation.norm]
      exact hj index_three
    have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := fun h0 => by
      rw [h0, valuation_preserves_zero_valuation_preservation_and_aeval_scaling, (hl 0 0).2.2.2.1.2 rfl] at aux_result; exact absurd aux_result (by norm_num)
    have h_bounded_dependence_24 : bounded_dependence_with_constant (G (G (G g))) (P.x ∘ T) h⁻¹ := by
      refine (h_intro_var_49 E (G (G g)) (Fin (P.M + 1))).1 t h⁻¹ (fun l => main_theorem_conjugation_vanishing l ▸ height_one_spectrum_of_maximal index_three l) ⟨X 0 ^ 0, P.g j,
        monomial_genericity _ (Nat.zero_le _), poly_degree_monotone_algebraic_independence_bounding (c0.trans c1) (theta_in_nonunits.2.2.2 j), h_div_case ▸ height_bound_with_discriminant_height_and_lattice_definitions, ?_⟩
      rw [← h_div_case, mul_inv_cancel₀ height_bound_with_discriminant_height_and_lattice_definitions]; simp
    have h_inv_in_z_a_2 : h⁻¹ ∈ z.A := hA (by omega) h_bounded_dependence_24
    have h_norm_bound_10 : w.norm (z.val h⁻¹) ≤ 1 := by
      rw [valuation_preserves_inverses z x_minus_base.1 h_inv_in_z_a_2 height_bound_with_discriminant_height_and_lattice_definitions, (hl _ 1).2.1]; exact inv_le_one_of_one_le₀ aux_result
    obtain ⟨t', h_t_prime_ne_zero, ht's⟩ : ∃ t' : Fin (P.M + 1 + 1) → P.K, t' 0 = h⁻¹ ∧ ∀ j, t' j.succ = t j :=
      ⟨Fin.cons h⁻¹ t, rfl, fun j => rfl⟩
    have h_o_exists : good_configuration_height_bound_valuation_framework (G (G (G g))) P T m t' tower_function_growth_tower_construction := by
      refine ⟨pair_bound_monotone (c0.trans (c1.trans c2)) theta_in_nonunits, hT, hM, hm1, Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩,
        evaluation_divisibility_monotone c2 bounded_dependence_19, h_tower_growth_2, ?_⟩
      · rw [h_t_prime_ne_zero]; exact h_bounded_dependence_24
      · rw [ht's, main_theorem_conjugation_vanishing]; exact evaluation_divisibility_monotone c2 (height_one_spectrum_of_maximal index_three l)
      · intro O hO hC
        have h_nonvanish_4 : ∀ l, t l ∈ O := fun l => ht's l ▸ hC.2 l.succ
        obtain ⟨u, -, h1, hu⟩ := gauss_valuation_on_polynomials O hO h_nonvanish_4
        refine ⟨u, hu ⟨j, ?_⟩, h_place_height_2 ▸ h1⟩
        have hm : aeval (fun i => P.x i / P.x index_three) (P.g j) = h := by rw [h_div_case, htd]
        rw [hm]
        exact valuation_of_unit_eq_one O (h_div_case ▸ aeval_maps_into_valuation_subring_valuation_preservation_and_aeval_scaling O t h_nonvanish_4 (P.g j)) (h_t_prime_ne_zero ▸ hC.2 0) height_bound_with_discriminant_height_and_lattice_definitions
    obtain ⟨u, hu, hineq⟩ := field_ext_intro (G (G (G g))) P T m (P.M + 1 + 1) t' tower_function_growth_tower_construction h_o_exists F z w hgen
      (Fin.forall_fin_succ.2 ⟨by rw [h_t_prime_ne_zero]; exact h_norm_bound_10, fun l => by rw [ht's]; exact hnt l⟩)
    refine ⟨u, ⟨fun l => evaluation_divisibility_monotone hfin (hu.1 l), hu.2⟩, ?_⟩
    rw [v_le_bound_expr, third_component_9, add_zero]
    have hinv : log⁺ (w.norm (z.val tower_function_growth_tower_construction))⁻¹ ≤ ∑ i, log⁺ (w.norm (z.val (f i))) := by
      refine (posLog_le_posLog (by linarith [inv_nonneg.2 (norm_zero_2 (z.val tower_function_growth_tower_construction))]) ?_).trans
        (Finset.single_le_sum (f := fun i => log⁺ (w.norm (z.val (f i)))) (fun i _ => posLog_nonneg)
          (Finset.mem_univ i0))
      rw [norm_product_eq, mul_inv, inv_inv]
      exact mul_le_of_le_one_left (norm_zero_2 _) (inv_le_one_of_one_le₀ (one_le_pow₀ hb01))
    have hgg : (g : ℝ) + 1 ≤ (G (G (G g)) : ℕ) + 1 := by
      have : g ≤ G (G (G g)) := c0.trans (c1.trans c2)
      exact_mod_cast Nat.add_le_add_right this 1
    have hdl : (log⁺ (w.norm (z.val tower_function_growth_tower_construction))⁻¹ + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
        ((G (G (G g)) : ℕ) + 1 : ℝ) ≤
        (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((g : ℝ) + 1) :=
      (div_le_div_of_nonneg_right (by linarith [hinv]) (by positivity)).trans
        (div_le_div_of_nonneg_left struct_factor_bound_def (by positivity) hgg)
    linarith
  ·
    obtain ⟨u, i, hu, left_kernel_of_one_minus_eps, hineq⟩ := h_intro_42 (G (G (G g))) P T (P.M + 1) 1 m t (fun _ => tower_function_growth_tower_construction)
      (pair_bound_monotone (c0.trans (c1.trans c2)) theta_in_nonunits) hT (by omega) (by omega) hm1
      (fun l => by rw [main_theorem_conjugation_vanishing]; exact evaluation_divisibility_monotone c2 (height_one_spectrum_of_maximal index_three l)) (fun _ => evaluation_divisibility_monotone c2 bounded_dependence_19) ⟨0, h_tower_growth_2⟩
      (fun O hO hC => by obtain ⟨u, -, h1, -⟩ := gauss_valuation_on_polynomials O hO hC.2; exact ⟨u, 0, h_place_height_2 ▸ h1⟩) F z w hgen
      (fun l => (hnt l).trans (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ 1).1)
    beta_reduce at hineq
    refine ⟨u, ⟨fun l => evaluation_divisibility_monotone hfin (hu l), left_kernel_of_one_minus_eps⟩, ?_⟩
    rw [v_le_bound_expr]
    have preservation := weight_inequality_for_pair hPL P (z.val ∘ P.x) (z.val ∘ u) w p_j_eq_two_false
    have hB1 : 0 < w.bound (nat_factorial (G (G (G (G g))))) := zero_lt_one.trans_le (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ 1).1
    have h_in_restrict_support : 0 < w.norm (z.val (P.determinant_ratio u)) ^ m := by
      refine lt_of_le_of_ne (pow_nonneg (norm_zero_2 _) _) fun h0 => ?_
      rw [← h0, mul_zero, mul_zero] at hineq
      exact absurd hineq (by norm_num)
    have nonvanishing_log_representation := log_le_log one_pos hineq
    rw [log_one, log_mul hB1.ne' (mul_pos h_norm_pos_7 h_in_restrict_support).ne', log_mul h_norm_pos_7.ne' h_in_restrict_support.ne', log_pow] at nonvanishing_log_representation
    have unitary_inverse_product : 0 ≤ (m : ℝ) * (place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w - cone_relative_height w (z.val ∘ u)) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 preservation)
    have he : (m : ℝ) * (log (w.norm (z.val (P.determinant_ratio u))) - cone_relative_height w (z.val ∘ u) +
        place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w) = m * log (w.norm (z.val (P.determinant_ratio u))) +
        m * (place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w - cone_relative_height w (z.val ∘ u)) := by ring
    rw [he]
    linarith

end bounded_height_framework.height_bound_valuation_framework
