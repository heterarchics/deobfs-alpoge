import Proofs.valuation_covering_conditions
import Proofs.delta_integrality
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.diophantine_power_bounds.W
open MvPolynomial Set
open derivation_approximation_framework (cone_small_valuation full_diophantine_data cubic_rational_function_identity ht)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open Fintype (card)
open transcendence_main_conjectures.W (bounded_by_m E)
theorem e_bound_implies_bounded_by_power {q s a : ℕ} (h : a ≤ E q s) : bounded_by_m 7 (q + 1 + 1 + 1 + 1) s (s * a * (2 * s + 1)) :=
  bounded_by_m.mul (bounded_by_m.mul bounded_by_m.le_of_le_R (bounded_by_m.mono h (by omega))) (bounded_by_m.step_succ (bounded_by_m.mul bounded_by_m.le_of_le_default bounded_by_m.le_of_le_R))
theorem norm_tuple (encard_cover_bound : transcendence_main_conjectures.W.parametric_abhyankar_scholch) (iterate_eval : transcendence_main_conjectures.W.valuation_encard_bound) (main_result_12 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) (opaque_implication_2 : transcendence_main_conjectures.valuation_inequality_step_transcendence_main_conjectures) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.derivation_vanishing_on_adjoin_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) : transcendence_main_conjectures.W.valuation_ideal_bound := by
  obtain ⟨c, cc, hc⟩ := encard_cover_bound
  refine ⟨fun s => s * c s * (2 * s + 1), fun s => bounded_by_m.mono (e_bound_implies_bounded_by_power (cc s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval _ _ _ M bounded_integral_matrix x l u x1 top _ rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics m m0 convolution_shift_identity_witt_vector_measure O b J π ⟨pd, go⟩ un
  replace hc := hc s k K fg σ z D teichmuller_rep_eval
  beta_reduce
  generalize c s = a at hc ⊢
  have gl_int_to_matrix_R : ∀ {m m' w w' g g'}, full_diophantine_data D m w g → full_diophantine_data D m' w' g' → full_diophantine_data D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((height_function_diameter_properties_from_analyticity k K fg σ z D teichmuller_rep_eval O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, full_diophantine_data D m w g → ∀ n, full_diophantine_data D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using gl_int_to_matrix_R ih p
  obtain ⟨g, degree_bound_s, poly_grade⟩ := fin_function_fin_equiv_combinatorics m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le convolution_shift_identity_witt_vector_measure.le
  obtain ⟨g', h_g_exists_3, h_fin_equiv⟩ := fin_function_fin_equiv_combinatorics m' (by omega)
  have ⟨index_three, weighted_assignment_eval, v, i, monomial_weight, _⟩ := pd
  have height_data_distance := (valuation_extension_property_instance k K fg σ O v i monomial_weight).1
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have max_valuation : ∀ {w}, (∀ m g γ, cone_small_valuation D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → ∀ (q : K) n (u : σ → K), (∀ j, u j ∈ O) → O.valuation (q * wronskian_det_derivation_valuation_bounds_6 D u ^ n) ≤ O.valuation (q * w ^ n) :=
    fun iff q n u hu => by
      have := (iff 1 (wronskian_det_derivation_valuation_bounds_6 D u) 1).1 ⟨u, hu, by simp⟩
      rw [one_mul, pow_one] at this
      rw [map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' this n) _
  have key : ∀ w ≠ (0 : K), (∀ m g γ, cone_small_valuation D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → (∀ i, x (J i) / x b ∈ O) → AlgebraicIndependent k (fun i => x (J i) / x b) →
      (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval (fun i => x (J i) / x b) p)) →
      atom_collection D ((m + m') * (2 * s + 1)) O π ∨ O.valuation (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) ≤ O.valuation g := fun w kronecker_delta_index iff measurable_option_wrap independent_2 low => by
    refine (lt_or_ge (O.valuation g) _).imp_left fun lt j t' ht' => ?_
    rcases Nat.eq_zero_or_pos j with rfl | ring_int_embedding
    · rw [pow_zero]
      exact derivation_approximation_framework.pred_intersection_iff.1 ht' O height_data_distance
    have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
      rw [← div_le_one₀ (pos index_three), ← map_div₀]
      exact (O.valuation_le_one_iff _).2 (weighted_assignment_eval l)
    have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
      ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
    have tm : (g * g' * u ^ (2 * s)) ^ j ∈ cubic_rational_function_identity D ((m + m') * ((2 * s + 1) * j)) := derivation_approximation_framework.pred_intersection_iff.2 fun U d => by
      have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
      have := gp (gl_int_to_matrix_R (gl_int_to_matrix_R poly_grade h_fin_equiv) (gp algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 (2 * s))) j U d
      beta_reduce at this
      rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
    rw [mul_assoc] at ht' ⊢
    obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => independent_2.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le bounded_integral_matrix))
      _ x _ u b J algebraic_dependence_scaling_algebraic_dependence_bounds independent_2 _ (by positivity) t' ht' _ tm
    replace hp := hp O height_data_distance.2
    rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (measurable_option_wrap i)), one_pow, ← mul_div_assoc,
      map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero degree_bound_s h_g_exists_3) (pow_ne_zero _ algebraic_dependence_scaling_algebraic_dependence_bounds.2.1)))), map_mul] at hp
    have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le (Nat.mul_le_mul_left s dp)).trans (low p p0))
    have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (s * a * (2 * s + 1)) un.1) (pow_ne_zero s index_three)) (pow_ne_zero m kronecker_delta_index)
    have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
    rw [map_div₀, div_le_iff₀ (pos n)] at a2
    have a3 := (iff _ _ _).1 (h_fin_equiv O height_data_distance)
    have a_le_t_minus_invR_times_J_with_Q := (iff _ _ _).1 (algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 O height_data_distance)
    refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
    simp only [map_mul, map_pow, hb] at a2 a3 a_le_t_minus_invR_times_J_with_Q ⊢
    refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' a_le_t_minus_invR_times_J_with_Q _)) j).trans_eq ?_
    simp only [← map_inv₀, ← map_pow, ← map_mul]
    refine congrArg O.valuation ?_
    rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
      π * π ^ (s * a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ index_three)]
    ring
  generalize s * a * (2 * s + 1) = e at key ⊢
  by_cases eval_shifted : valuation_subring_integrality_condition_def k O fun a => x (J a) / x b
  · obtain ⟨kronecker_delta_index, iff, low⟩ := main_result_12 k K fg σ z D teichmuller_rep_eval O _ height_data_distance.2 eval_shifted
    have st : ∀ e m c g, full_diophantine_data D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (wronskian_det_derivation_valuation_bounds_6 D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
        ∃ g', full_diophantine_data D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
          O.valuation (x b ^ (c + 4 * card σ * e) * (wronskian_det_derivation_valuation_bounds_6 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
      induction e with
      | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
      | succ e ih =>
        intro m c g p q
        obtain ⟨g', p', q'⟩ := opaque_implication_2 k K fg σ z D teichmuller_rep_eval _ x O b J π m c e g x1 pd eval_shifted un p q
        rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
        exact ih _ _ g' p' q'
    refine (key _ kronecker_delta_index iff eval_shifted.1 (let ⟨_, f, _⟩ := eval_shifted.2; f.tb.1) fun p p0 =>
      (pow_le_pow_right_of_le_one' un.2.1.le (Nat.le_mul_of_pos_left _ (b.pos.trans_le bounded_integral_matrix))).trans (low π un p p0)).imp_right fun h => ?_
    obtain ⟨G, p, q⟩ := st e m s g poly_grade h
    exact ⟨0, Nat.zero_le _, fun _ => rfl, G, p, fun u hu => by rw [pow_zero, one_mul]; exact (max_valuation iff _ _ u hu).trans q⟩
  obtain ⟨sub, i', vanishing_on_invertible_R_matrices⟩ := go.resolve_left eval_shifted
  obtain ⟨low, -, up⟩ := (iterate_eval k K fg σ z D teichmuller_rep_eval _ x top s _ i' x1 rel sub).2 O π vanishing_on_invertible_R_matrices un
  have du := (valuation_extension_property_instance k K fg σ O v i monomial_weight).2.2.2.1 π un
  have iff := fun m g γ => (height_function_diameter_properties_from_analyticity k K fg σ z D teichmuller_rep_eval O height_data_distance).2.1 _ i m g γ du (by rwa [Function.update_self])
  replace up := up _ (valuation_extension_property_instance k K fg σ O _ i du).2.1
  generalize wronskian_det_derivation_valuation_bounds_6 D (Function.update v i π) = w at iff up
  have kronecker_delta_index : w ≠ 0 := by
    rintro rfl
    simpa using (iff _ _ _).1 (height_function_diameter_properties_from_analyticity k K fg σ z D teichmuller_rep_eval O height_data_distance).1
  have y_is_nonzero : (wronskian_det_derivation_valuation_bounds_6 D fun a => x (J a) / x b) ≠ 0 := (map_ne_zero O.valuation).1 ((pos (mul_ne_zero (pow_ne_zero s un.1) kronecker_delta_index)).trans_le up).ne'
  refine (key w kronecker_delta_index iff (valuation_extension_property_instance k K fg σ O _ i' vanishing_on_invertible_R_matrices).2.1 vanishing_on_invertible_R_matrices.1.1 low).imp_right fun h => ⟨_, le_rfl, fun q => (eval_shifted q).elim,
    g * ((x b ^ (2 * card σ) * wronskian_det_derivation_valuation_bounds_6 D fun a => x (J a) / x b) ^ 2) ^ e, ?_, fun u hu => (max_valuation iff _ _ u hu).trans ?_⟩
  · clear h key
    induction e with
    | zero => simpa using poly_grade
    | succ e ih =>
      rw [show m + 2 * (e + 1) = m + 2 * e + 2 by ring, show s + 4 * card σ * (e + 1) = s + 4 * card σ * e + 4 * card σ by ring, pow_succ _ e, ← mul_assoc g]
      exact (delta_integrality_discriminant.advance_and_pair lifted_char_poly_eval derivation_valuation_dichotomy shift_deriv height_function_diameter_properties_from_analyticity teichmuller_rep_eval index_three (y := fun a => x (J a) / x b) (u := fun a => x (J a) / x b) (i := i) (fun j => ⟨J j, rfl⟩) (fun j _ => ⟨J j, rfl⟩) y_is_nonzero ih).1
  · rw [show π ^ (e * (2 * s + 1)) * x b ^ (s + 4 * card σ * e) * w ^ (m + 2 * e) = π ^ e * x b ^ s * w ^ m * ((x b ^ (2 * card σ) * (π ^ s * w)) ^ 2) ^ e by ring,
      map_mul, map_mul _ g, map_pow _ _ e, map_pow _ _ e, map_pow _ _ 2, map_pow _ _ 2, map_mul _ (x b ^ _), map_mul _ (x b ^ _)]
    exact mul_le_mul' h (pow_le_pow_left' (pow_le_pow_left' (mul_le_mul_right up _) 2) e)
end transcendence_main_conjectures.diophantine_power_bounds.W
