import Proofs.flat_approximation
import Proofs.house_height_bounds_2

open scoped BigOperators
open Classical
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace flat_main_implication_chain
variable {F : Type} [Field F] [NumberField F]

section correlation_vanishing_condition
variable {r : ℕ}

theorem element_in_special_subring (h2 : kahler_zero_implies_two_div) (hloc : kahler_differential_ideal_bound) {x : 𝓞 F} (hx : x ∈ different_radical_ideal F) : approximation_by_surjective_eval 2 x := by
  refine h2 _ x (hloc F x fun v e he _ => ?_)
  have frame_derivative_formula : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine ⟨0, Ideal.absNorm v.asIdeal ^ (e - 1), ?_, Nat.pos_of_ne_zero (pow_ne_zero _ frame_derivative_formula), ?_⟩
  · push_cast; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  · rw [zero_pow (pow_ne_zero _ frame_derivative_formula), sub_zero]; exact Ideal.le_of_dvd he hx

theorem valuation_of_one_is_zero_valuation_height_bounds_9 : log_house (1 : 𝓞 F) = 0 := by
  simp [log_house, house_eq_sup']

theorem log_house_submultiplicative (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := (quotient_etale_pderiv_vanishing.height_submultiplicative_main F x y).1

theorem height_pow_ineq (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  induction n with
  | zero => simp [valuation_of_one_is_zero_valuation_height_bounds_9]
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [log_house_submultiplicative (x ^ n) x]

theorem valuation_finprod_submultiplicative (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) : log_house (∏ i ∈ s, g i) ≤ ∑ i ∈ s, log_house (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [valuation_of_one_is_zero_valuation_height_bounds_9]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    linarith [log_house_submultiplicative (g i) (∏ i ∈ s, g i)]

theorem height_one_valuation_mul (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    to_fin_conversion v (x * y) = to_fin_conversion v x + to_fin_conversion v y := by
  unfold to_fin_conversion
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem height_one_valuation_one (v : HeightOneSpectrum (𝓞 F)) : to_fin_conversion v (1 : 𝓞 F) = 0 := by
  unfold to_fin_conversion; rw [Ideal.span_singleton_one]
  have norm_sq_eq_3 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit norm_sq_eq_3 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem valuation_nat_pow_scales (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : to_fin_conversion v (x ^ n) = n * to_fin_conversion v x := by
  induction n with
  | zero => simp [height_one_valuation_one]
  | succ n ih => rw [pow_succ, height_one_valuation_mul v (pow_ne_zero _ hx) hx, ih]; ring

theorem valuation_product_equals_sum (v : HeightOneSpectrum (𝓞 F)) (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) (hg : ∀ i, g i ≠ 0) :
    to_fin_conversion v (∏ i ∈ s, g i) = ∑ i ∈ s, to_fin_conversion v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [height_one_valuation_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, height_one_valuation_mul v (hg i) (Finset.prod_ne_zero_iff.2 fun j _ => hg j), ih]

theorem height_one_valuation_ideal_membership (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ to_fin_conversion v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem basis_ne_zero_x (f : combinatorial_data_structure r) : f.e ≠ 0 := by
  rcases f with f | f <;> simp [combinatorial_data_structure.e]

def surjective_cover (f : combinatorial_data_structure r) : move_type r → move_type r := Sum.map id fun x => (f, x.2)

theorem rename_fixes_flat_valuation_multiplicativity_2 (f : combinatorial_data_structure r) (i : Fin 5) : rename (surjective_cover f) (f.var_inr i) = f.var_inr i := by
  simp [combinatorial_data_structure.var_inr, surjective_cover]

theorem rename_fixes_flat_valuation_multiplicativity_3 (f : combinatorial_data_structure r) : rename (surjective_cover f) f.fst_3 = f.fst_3 := by
  unfold combinatorial_data_structure.fst_3; generalize f.build_frame = j; fin_cases j <;> simp [surjective_cover]

theorem rename_fixes_snd (f : combinatorial_data_structure r) : rename (surjective_cover f) f.snd = f.snd := by
  unfold combinatorial_data_structure.snd; generalize f.build_frame = j; fin_cases j <;> simp [surjective_cover]

theorem rename_fixes_flat_valuation_multiplicativity_4 (f : combinatorial_data_structure r) : rename (surjective_cover f) f.stdBasis_x = f.stdBasis_x := by
  unfold combinatorial_data_structure.stdBasis_x; split_ifs <;> simp [rename_fixes_flat_valuation_multiplicativity_2]

theorem rename_fixes_top (f : combinatorial_data_structure r) : rename (surjective_cover f) f.top = f.top := by
  unfold combinatorial_data_structure.top; split_ifs <;> simp [rename_fixes_flat_valuation_multiplicativity_2, rename_fixes_flat_valuation_multiplicativity_3, rename_fixes_snd]

theorem rename_fixes_flat_valuation_multiplicativity_5 (f : combinatorial_data_structure r) : rename (surjective_cover f) f.constraint_vector = f.constraint_vector := by
  simp [combinatorial_data_structure.constraint_vector, rename_fixes_flat_valuation_multiplicativity_2, rename_fixes_top, rename_fixes_flat_valuation_multiplicativity_4, rename_fixes_snd]

theorem rename_preserves_vertex_value (f : combinatorial_data_structure r) (s : Fin 6) : rename (surjective_cover f) (f.submodule_2 s) = f.submodule_2 s := by
  fin_cases s <;> simp [combinatorial_data_structure.submodule_2, rename_fixes_flat_valuation_multiplicativity_2, rename_fixes_top, rename_fixes_flat_valuation_multiplicativity_3, rename_fixes_snd]

theorem rename_preserves_lead (f : combinatorial_data_structure r) : rename (surjective_cover f) f.lead = f.lead := by
  simp [combinatorial_data_structure.lead, rename_fixes_flat_valuation_multiplicativity_2, rename_fixes_top, rename_fixes_flat_valuation_multiplicativity_4]


theorem pos_flat_valuation_multiplicativity (r : ℕ) (hr : 1 ≤ r) : 0 < omega_tprod r := by unfold omega_tprod; omega

theorem fifty_times_product_le (r : ℕ) (hr : 1 ≤ r) : 50 * omega_tprod r * flat_degree_bound r ≤ flat_polynomial_degree r := by
  unfold flat_polynomial_degree
  have h1 : 50 ≤ omega_tprod r * flat_degree_bound r := by
    unfold omega_tprod flat_degree_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 50 * omega_tprod r * flat_degree_bound r = 50 * (omega_tprod r * flat_degree_bound r) := by ring
    _ ≤ (omega_tprod r * flat_degree_bound r + 1) ^ 2 := by nlinarith
    _ ≤ (omega_tprod r * flat_degree_bound r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem product_plus_one_le (r : ℕ) (hr : 1 ≤ r) : omega_tprod r * flat_degree_bound r + 1 ≤ flat_polynomial_degree r := by
  unfold flat_polynomial_degree; exact Nat.le_self_pow (by norm_num) _

theorem top_upper_bound_threshold_count_coefficient_bounds (r : ℕ) (hr : 1 ≤ r) : 250000 * r + 1 ≤ flat_polynomial_degree r := by
  have := product_plus_one_le r hr
  have z_sub_x_ne_zero : 8 ≤ flat_degree_bound r := by unfold flat_degree_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  unfold omega_tprod at this; nlinarith

theorem chain_antitone (r : ℕ) (hr : 1 ≤ r) : 3 * omega_tprod r * flat_degree_bound r + 12 ≤ flat_polynomial_degree r := by
  unfold flat_polynomial_degree
  have h1 : 50 ≤ omega_tprod r * flat_degree_bound r := by
    unfold omega_tprod flat_degree_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 3 * omega_tprod r * flat_degree_bound r + 12 = 3 * (omega_tprod r * flat_degree_bound r) + 12 := by ring
    _ ≤ (omega_tprod r * flat_degree_bound r + 1) ^ 2 := by nlinarith
    _ ≤ (omega_tprod r * flat_degree_bound r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem exponent_lt (r : ℕ) (hr : 1 ≤ r) (f : combinatorial_data_structure r) : f.e < flat_polynomial_degree r := by
  have hD : r ^ 2 ≤ omega_tprod r * flat_degree_bound r := by
    unfold omega_tprod flat_degree_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  have := product_plus_one_le r hr
  have he : f.e ≤ r ^ 2 := by
    rcases f with ⟨_, _, i, _⟩ | j
    · simp only [combinatorial_data_structure.e, Sum.elim_inl]; exact i.isLt
    · simp only [combinatorial_data_structure.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
  omega
end correlation_vanishing_condition

def top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => to_fin_conversion v (![a, b, a + b] i)) Finset.univ_nonempty).choose

theorem index_bounded_by_top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (i : Fin 3) :
    to_fin_conversion v (![a, b, a + b] i) ≤ to_fin_conversion v (![a, b, a + b] (top a b v)) :=
  (Finset.univ.exists_max_image (fun i => to_fin_conversion v (![a, b, a + b] i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def low (a b : 𝓞 F) (v : InfinitePlace F) : Fin 3 :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose

theorem low_le_K (a b : 𝓞 F) (v : InfinitePlace F) (i : Fin 3) :
    v ((![a, b, a + b] (low a b v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F) :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def defect_at_b (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  to_fin_conversion v (![a, b, a + b] (top a b v)) - to_fin_conversion v (![b, a, a] (top a b v))

theorem perm_entry_in_triple (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (j : Fin 3) :
    ∃ i, ![b, a, a] j = ![a, b, a + b] i := by
  fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

theorem valuation_decomposition_flat_valuation_multiplicativity (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    to_fin_conversion v (![a, b, a + b] (top a b v)) = to_fin_conversion v (![b, a, a] (top a b v)) + defect_at_b a b v := by
  obtain ⟨i, hi⟩ := perm_entry_in_triple a b v (top a b v)
  have := index_bounded_by_top a b v i
  rw [← hi] at this
  unfold defect_at_b
  omega

def prime_count_in_range (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * (a + b)}) (by simpa using h)).toFinset

theorem mem_prime_factors_iff_dvd (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ prime_count_in_range a b h ↔ a * b * (a + b) ∈ v.asIdeal := by
  simp [prime_count_in_range, Ideal.dvd_span_singleton]


theorem real_parametric_inequality_bound (r d ht θ normalized_varying_places_height normalized_log_discriminant_height_bounds_and_theta_series_appro bounded_subspace_existence analytic_independent_extension SL param_ineq w_param_2 h_39 P : ℝ) (hr : 10 ≤ r) (hd : 0 < d) (hθ : θ ≤ 500 * ht)
    (h_approx_bound_16 : 40 * r ^ 2 ≤ ht) (hineq : normalized_varying_places_height + (1 + 2 / r) * normalized_log_discriminant_height_bounds_and_theta_series_appro ≤ (1 / 2 - 4 / r) * ht) (hSM : 0 ≤ bounded_subspace_existence) (hP : 0 ≤ P)
    (hL : r * SL ≤ r * w_param_2 + (r + 2) * h_39 + bounded_subspace_existence) (exists_orthogonal_nilpotent_element : w_param_2 ≤ d * normalized_varying_places_height) (hδ : h_39 ≤ d * normalized_log_discriminant_height_bounds_and_theta_series_appro)
    (hX : d * (θ - ht - 4) ≤ analytic_independent_extension) (hM : d * (3 * ht - 8) ≤ bounded_subspace_existence + P) (hN : param_ineq + P ≤ d * (3 * θ)) :
    d * ((250000 * r + 1 + 4) * θ) ≤ 100000 * r * bounded_subspace_existence + (250000 * r - 1 / 2) * analytic_independent_extension - (100000 * r + 3) * SL -
      6 * param_ineq + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d := by
  have hr0 : 0 < r := by linarith
  have h_height_inequality : r * normalized_varying_places_height + (r + 2) * normalized_log_discriminant_height_bounds_and_theta_series_appro ≤ (r / 2 - 4) * ht := by
    have := mul_le_mul_of_nonneg_left hineq hr0.le
    have e1 : r * (normalized_varying_places_height + (1 + 2 / r) * normalized_log_discriminant_height_bounds_and_theta_series_appro) = r * normalized_varying_places_height + (r + 2) * normalized_log_discriminant_height_bounds_and_theta_series_appro := by field_simp; try ring
    have e2 : r * ((1 / 2 - 4 / r) * ht) = (r / 2 - 4) * ht := by field_simp; try ring
    linarith
  have hL2 : r * SL ≤ d * ((r / 2 - 4) * ht) + bounded_subspace_existence := by
    have h1 : r * w_param_2 ≤ r * (d * normalized_varying_places_height) := mul_le_mul_of_nonneg_left exists_orthogonal_nilpotent_element hr0.le
    have h2 : (r + 2) * h_39 ≤ (r + 2) * (d * normalized_log_discriminant_height_bounds_and_theta_series_appro) := mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : d * (r * normalized_varying_places_height + (r + 2) * normalized_log_discriminant_height_bounds_and_theta_series_appro) ≤ d * ((r / 2 - 4) * ht) := mul_le_mul_of_nonneg_left h_height_inequality hd.le
    ring_nf at h1 h2 h3 hL ⊢
    linarith
  have ht_nonneg : 0 ≤ ht := by nlinarith [sq_nonneg r]
  suffices h : r * (d * ((250000 * r + 1 + 4) * θ)) ≤ r * (100000 * r * bounded_subspace_existence + (250000 * r - 1 / 2) * analytic_independent_extension -
      (100000 * r + 3) * SL - 6 * param_ineq + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d) from
    le_of_mul_le_mul_left h hr0
  have c0 : 0 ≤ 100000 * r ^ 2 - 100003 * r := by nlinarith
  have ceiling_quotient_formula : (100000 * r ^ 2 - 100003 * r) * (d * (3 * ht - 8)) ≤ (100000 * r ^ 2 - 100003 * r) * (bounded_subspace_existence + P) :=
    mul_le_mul_of_nonneg_left hM c0
  have degree_formula_local_embedding_approximation : r * (250000 * r - 1 / 2) * (d * (θ - ht - 4)) ≤ r * (250000 * r - 1 / 2) * analytic_independent_extension :=
    mul_le_mul_of_nonneg_left hX (by nlinarith)
  have unit_shift_lemma : (100000 * r + 3) * (r * SL) ≤ (100000 * r + 3) * (d * ((r / 2 - 4) * ht) + bounded_subspace_existence) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have pair_four_eq_neg_2 : 6 * r * (param_ineq + P) ≤ 6 * r * (d * (3 * θ)) := mul_le_mul_of_nonneg_left hN (by linarith)
  have pair_five_eq_inv : 0 ≤ (3 * r - 3) * bounded_subspace_existence := mul_nonneg (by linarith) hSM
  have bounded_isotropic_set_cardinality : 0 ≤ 6 * r * P := by positivity
  have ackermann_7_realization : d * ((47 / 2) * r * θ) ≤ d * ((47 / 2) * r * (500 * ht)) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have ackermann_8_realization : d * (88240 * r * (40 * r ^ 2)) ≤ d * (88240 * r * ht) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have ackermann_9_realization : d * (1800020 * r ^ 2) ≤ d * (2929600 * r ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have ackermann_10_realization : 0 ≤ d * (800026 * r + 12 * ht) := by positivity
  ring_nf at ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv bounded_isotropic_set_cardinality ackermann_7_realization ackermann_8_realization ackermann_9_realization ackermann_10_realization ⊢
  linarith

end flat_main_implication_chain
end bounded_height_framework.Flat.paired_orthogonality
