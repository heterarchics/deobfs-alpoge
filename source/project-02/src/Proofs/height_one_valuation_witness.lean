import Proofs.graded_ideal_witt_constructions
import Proofs.height_one_valuation

open scoped BigOperators
open Classical
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace flat_main_implication_chain
variable {F : Type} [Field F] [NumberField F]

section Choice
variable {r : ℕ} (hcc : flat_parameter_existence) (hr : 2 ≤ r)

def mk_word (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : combinatorial_data_structure r :=
  (hcc r (defect_at_b a b v) (different_multiplicity v) (top a b v) hr).choose

def evaluate_y_over_D (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (hcc r (defect_at_b a b v) (different_multiplicity v) (top a b v) hr).choose_spec.choose

theorem limit_additivity_and_step_formula (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (mk_word hcc hr a b v).build_frame = top a b v ∧ tendsto_cubic_bound (mk_word hcc hr a b v) (defect_at_b a b v) (different_multiplicity v) (evaluate_y_over_D hcc hr a b v) ∧
      r * lift_scale_factor (mk_word hcc hr a b v) (defect_at_b a b v) (different_multiplicity v) (evaluate_y_over_D hcc hr a b v) ≤
        r * min (defect_at_b a b v) 1 + (r + 2) * different_multiplicity v + defect_at_b a b v :=
  (hcc r (defect_at_b a b v) (different_multiplicity v) (top a b v) hr).choose_spec.choose_spec

def height_one_adjustment_value (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  lift_scale_factor (mk_word hcc hr a b v) (defect_at_b a b v) (different_multiplicity v) (evaluate_y_over_D hcc hr a b v)

def good_function_structure_probabilistic_independence_bounds (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (f : combinatorial_data_structure r) (t : Fin 5 → 𝓞 F) : Prop :=
  flat_auxiliary_condition f θ a b t ∧
  (∀ v ∈ S, mk_word hcc hr a b v = f →
    f.weight_constraint (flat_height_one_spectrum_eval f a b t v) (flat_height_one_spectrum_eval f a b t v 0 + flat_height_one_spectrum_eval f a b t v 1 - height_one_adjustment_value hcc hr a b v) ∧
    ∑ s, flat_height_one_spectrum_eval f a b t v s ≤ 6 * to_fin_conversion v (a * b * (a + b)) + 3 * height_one_adjustment_value hcc hr a b v) ∧
  ∀ v : InfinitePlace F, f = .inr (low a b v) →
    f.weight_constraint (flat_infinite_place_defect f θ a b t v)
      (flat_infinite_place_defect f θ a b t v 0 + flat_infinite_place_defect f θ a b t v 1 - (flat_infinite_place_defect f θ a b t v 0 / r + 6 * r)) ∧
    ∑ s, flat_infinite_place_defect f θ a b t v s ≤ 3 * flat_infinite_place_defect f θ a b t v 0 + 20 * r

theorem exists_good_tuple (hfin : flat_height_one_construction) (hinf : flat_one_log_place_bounds) {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : transcendental_extension_setup x θ a b)
    (hθ : 4 * r ≤ θ) (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal)
    (f : combinatorial_data_structure r) : ∃ t, good_function_structure_probabilistic_independence_bounds hcc hr θ a b S f t := by
  rcases f with pair_zero_eq_encode_decode_state | j
  · obtain ⟨t, hF, ht⟩ := hfin F x θ a b r (.inl pair_zero_eq_encode_decode_state) (S.filter fun v => mk_word hcc hr a b v = .inl pair_zero_eq_encode_decode_state) (defect_at_b a b)
      (evaluate_y_over_D hcc hr a b) hb (by simp) (by
        intro v frame_derivative_formula
        obtain ⟨frame_derivative_formula, hc⟩ := Finset.mem_filter.1 frame_derivative_formula
        obtain ⟨hfr, h_witt, -⟩ := limit_additivity_and_step_formula hcc hr a b v
        rw [hc] at hfr h_witt
        refine ⟨(hS v).1 frame_derivative_formula, ?_, h_witt⟩
        rw [hfr]
        exact valuation_decomposition_flat_valuation_multiplicativity a b v)
    refine ⟨t, hF, fun v frame_derivative_formula hc => ?_, fun v h => absurd h (by simp)⟩
    unfold height_one_adjustment_value
    rw [hc]
    exact ht v (Finset.mem_filter.2 ⟨frame_derivative_formula, hc⟩)
  · obtain ⟨t, hF, ht⟩ := hinf F x θ a b r j hr hθ hb
    refine ⟨t, hF, fun v _ hc => ?_, fun v h => ?_⟩
    · have := (limit_additivity_and_step_formula hcc hr a b v).2.1.1
      rw [hc] at this
      simp at this
    · obtain rfl : j = low a b v := Sum.inr_injective h
      have := ht v (low_le_K a b v)
      exact ⟨this.1, this.2.2⟩

end Choice

section Cover
variable {r : ℕ} (hcc : flat_parameter_existence) (hr : 2 ≤ r) (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (t : combinatorial_data_structure r → Fin 5 → 𝓞 F)

def evaluation_2 : move_type r → 𝓞 F := Sum.elim ![a, b] fun x => t x.1 x.2

theorem aeval_rename_invariance (f : combinatorial_data_structure r) {g : MvPolynomial (move_type r) ℤ} (hg : rename (surjective_cover f) g = g) :
    aeval (evaluation_2 a b t) g = aeval (flat_vector_construction a b (t f)) g := by
  have : flat_vector_construction a b (t f) = evaluation_2 a b t ∘ surjective_cover f := by
    funext l; rcases l with i | ⟨g, i⟩ <;> rfl
  rw [this, ← aeval_rename, hg]

theorem valuation_eq_one_implies_ne_zero {f : combinatorial_data_structure r} (hF : flat_auxiliary_condition f θ a b (t f)) : aeval (flat_vector_construction a b (t f)) f.stdBasis_x ≠ 0 := by
  unfold combinatorial_data_structure.stdBasis_x
  split_ifs with hs
  · intro h0
    have hn := (hF.form 5).1
    have hL := (hF.form 2).1
    have := hF.rel
    simp only [combinatorial_data_structure.constraint_vector, combinatorial_data_structure.stdBasis_x, if_pos hs, map_sub, map_mul, map_pow] at this
    rw [h0, zero_mul, mul_zero, zero_pow (basis_ne_zero_x f), mul_zero, sub_zero] at this
    exact pow_ne_zero _ (mul_ne_zero hn hL) this
  · simp

theorem aeval_lead_nonzero_alt {f : combinatorial_data_structure r} (hF : flat_auxiliary_condition f θ a b (t f)) : aeval (evaluation_2 a b t) f.lead ≠ 0 := by
  rw [aeval_rename_invariance a b t f (rename_preserves_lead f)]
  simp only [combinatorial_data_structure.lead, map_mul, map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (valuation_eq_one_implies_ne_zero θ a b t hF)) (pow_ne_zero _ (hF.form 5).1))
    (pow_ne_zero _ (hF.form 2).1)

theorem height_bound_leading_coefficient {f : combinatorial_data_structure r} (hF : flat_auxiliary_condition f θ a b (t f)) (hθ : 0 ≤ θ) :
    log_house (aeval (evaluation_2 a b t) f.lead) ≤ f.height_bound_flat_polynomial_setup * θ := by
  rw [aeval_rename_invariance a b t f (rename_preserves_lead f)]
  simp only [combinatorial_data_structure.lead, map_mul, map_pow]
  have hu : log_house (aeval (flat_vector_construction a b (t f)) f.stdBasis_x) ≤ (if f.shift then 7 else 0) * θ := by
    unfold combinatorial_data_structure.stdBasis_x
    split_ifs with hs
    · have := (hF.flat.2 3).2
      have h7 : f.masked_perturbed_ratio_flat_main_constructions 3 = 7 := by rcases f with f | f <;> rfl
      simpa [combinatorial_data_structure.var_inr, flat_vector_construction, h7] using this
    · simp [valuation_of_one_is_zero_valuation_height_bounds_9]
  have hn := (hF.form 5).2
  have hL := (hF.form 2).2
  have h1 := log_house_submultiplicative (aeval (flat_vector_construction a b (t f)) f.stdBasis_x ^ 2 * aeval (flat_vector_construction a b (t f)) (f.var_inr 2) ^ f.e)
    (aeval (flat_vector_construction a b (t f)) f.top ^ (f.e - 1))
  have h2 := log_house_submultiplicative (aeval (flat_vector_construction a b (t f)) f.stdBasis_x ^ 2) (aeval (flat_vector_construction a b (t f)) (f.var_inr 2) ^ f.e)
  have h3 := height_pow_ineq (aeval (flat_vector_construction a b (t f)) f.stdBasis_x) 2
  have h4 := height_pow_ineq (aeval (flat_vector_construction a b (t f)) (f.var_inr 2)) f.e
  have h5 := height_pow_ineq (aeval (flat_vector_construction a b (t f)) f.top) (f.e - 1)
  have eval_zero_neg_poly_eq_t_minus_three_sq : f.submodule_2 5 = f.var_inr 2 := rfl
  have e2 : f.submodule_2 2 = f.top := rfl
  have h_val_eq_max : f.weight_tuple 5 = f.masked_perturbed_ratio_flat_main_constructions 2 := rfl
  rw [eval_zero_neg_poly_eq_t_minus_three_sq, h_val_eq_max] at hn
  rw [e2] at hL
  have h_log_height_10 : (f.height_bound_flat_polynomial_setup : ℝ) = (if f.shift then 14 else 0) + f.e * f.masked_perturbed_ratio_flat_main_constructions 2 + ((f.e - 1 : ℕ) : ℝ) * f.weight_tuple 2 := by
    unfold combinatorial_data_structure.height_bound_flat_polynomial_setup; split_ifs <;> push_cast <;> ring
  rw [h_log_height_10]
  have : ((if f.shift then 7 else 0 : ℝ)) * 2 = (if f.shift then 14 else 0) := by split_ifs <;> norm_num
  have hn' : (f.e : ℝ) * log_house (aeval (flat_vector_construction a b (t f)) (f.var_inr 2)) ≤ f.e * (f.masked_perturbed_ratio_flat_main_constructions 2 * θ) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have hL' : ((f.e - 1 : ℕ) : ℝ) * log_house (aeval (flat_vector_construction a b (t f)) f.top) ≤ ((f.e - 1 : ℕ) : ℝ) * (f.weight_tuple 2 * θ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  push_cast at h3
  nlinarith

variable (F) in
abbrev valuation_subring_data_reduced_basis_valuation : Type := HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F

def local_vector (f : combinatorial_data_structure r) : valuation_subring_data_reduced_basis_valuation F → Fin 6 → ℝ := Sum.elim (flat_height_one_spectrum_eval f a b (t f)) (flat_infinite_place_defect f θ a b (t f))

def modified_energy_functional (f : combinatorial_data_structure r) : valuation_subring_data_reduced_basis_valuation F → ℝ
  | .inl v => local_vector θ a b t f (.inl v) 0 + local_vector θ a b t f (.inl v) 1 - height_one_adjustment_value hcc hr a b v
  | .inr v => local_vector θ a b t f (.inr v) 0 + local_vector θ a b t f (.inr v) 1 - (local_vector θ a b t f (.inr v) 0 / r + 6 * r)

def relevant_place (f : combinatorial_data_structure r) : valuation_subring_data_reduced_basis_valuation F → Prop
  | .inl v => v ∈ S ∧ mk_word hcc hr a b v = f
  | .inr v => f = .inr (low a b v)

def local_target (f : combinatorial_data_structure r) (w : valuation_subring_data_reduced_basis_valuation F) : ℝ :=
  omega_tprod r * (f.weight_sum_flat_polynomial_setup (local_vector θ a b t f w) + modified_energy_functional hcc hr θ a b t f w +
    (1 / 2 - 1 / (2 * omega_tprod r)) * local_vector θ a b t f w 1) - ∑ s, local_vector θ a b t f w s

def use (f : combinatorial_data_structure r) : Finset (Fin 6 → Fin (omega_tprod r * flat_degree_bound r + 1)) :=
  Finset.univ.filter fun ψ => ∀ w, relevant_place hcc hr a b S f w → local_target hcc hr θ a b t f w ≤ ∑ s, (ψ s : ℕ) * local_vector θ a b t f w s

def up (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌈local_target hcc hr θ a b t (mk_word hcc hr a b v) (.inl v)⌉₊

def defect_quantity (v : InfinitePlace F) : ℝ :=
  local_target hcc hr θ a b t (.inr (low a b v)) (.inr v) -
    omega_tprod r * combinatorial_data_structure.weight_sum_flat_polynomial_setup (Sum.inr (low a b v) : combinatorial_data_structure r) (local_vector θ a b t (.inr (low a b v)) (.inr v))

theorem aeval_first_component_equals_vector_eval (f : combinatorial_data_structure r) : aeval (flat_vector_construction a b (t f)) f.fst_3 = ![a, b, a + b] f.build_frame := by
  unfold combinatorial_data_structure.fst_3; generalize f.build_frame = j; fin_cases j <;> simp [flat_vector_construction]

theorem aeval_second_component_equals_vector_eval (f : combinatorial_data_structure r) : aeval (flat_vector_construction a b (t f)) f.snd = ![b, a, a] f.build_frame := by
  unfold combinatorial_data_structure.snd; generalize f.build_frame = j; fin_cases j <;> simp [flat_vector_construction]

theorem valuation_zero_eventually {f : combinatorial_data_structure r} (hF : flat_auxiliary_condition f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.weight_constraint (flat_height_one_spectrum_eval f a b (t f) v) G) : to_fin_conversion v (aeval (flat_vector_construction a b (t f)) f.stdBasis_x) = 0 := by
  have hu := valuation_eq_one_implies_ne_zero θ a b t hF
  unfold combinatorial_data_structure.stdBasis_x at hu ⊢
  split_ifs with hs
  · rw [if_pos hs] at hu
    have kernel_nonzero : ∀ s, aeval (flat_vector_construction a b (t f)) (f.submodule_2 s) ≠ 0 := fun s => (hF.form s).1
    have hrel := hF.rel
    simp only [combinatorial_data_structure.constraint_vector, combinatorial_data_structure.stdBasis_x, if_pos hs, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
    have h5 : aeval (flat_vector_construction a b (t f)) (f.var_inr 2) ≠ 0 := kernel_nonzero 5
    have h2 : aeval (flat_vector_construction a b (t f)) f.top ≠ 0 := kernel_nonzero 2
    have h3 : aeval (flat_vector_construction a b (t f)) (f.var_inr 0) ≠ 0 := kernel_nonzero 3
    have h4 : aeval (flat_vector_construction a b (t f)) (f.var_inr 1) ≠ 0 := kernel_nonzero 4
    have h1 : aeval (flat_vector_construction a b (t f)) f.snd ≠ 0 := kernel_nonzero 1
    have := congrArg (to_fin_conversion v) hrel
    rw [valuation_nat_pow_scales v (mul_ne_zero h5 h2), height_one_valuation_mul v h5 h2,
      height_one_valuation_mul v (pow_ne_zero _ h3) (pow_ne_zero _ (mul_ne_zero h4 (mul_ne_zero hu h1))), valuation_nat_pow_scales v h3,
      valuation_nat_pow_scales v (mul_ne_zero h4 (mul_ne_zero hu h1)), height_one_valuation_mul v h4 (mul_ne_zero hu h1), height_one_valuation_mul v hu h1] at this
    have hr := hG.rel
    have e : (f.e : ℝ) * to_fin_conversion v (aeval (flat_vector_construction a b (t f)) (f.var_inr 3)) = 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      simp only [Nat.cast_add, Nat.cast_mul] at this
      simp only [flat_height_one_spectrum_eval] at hr
      have eval_zero_neg_poly_eq_t_minus_three_sq : f.submodule_2 5 = f.var_inr 2 := rfl
      have e2 : f.submodule_2 2 = f.top := rfl
      have eval_one_neg_three_sum_twelve : f.submodule_2 3 = f.var_inr 0 := rfl
      have eval_one_plus_three_sum_twelve : f.submodule_2 4 = f.var_inr 1 := rfl
      have e1 : f.submodule_2 1 = f.snd := rfl
      rw [eval_zero_neg_poly_eq_t_minus_three_sq, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, e1] at hr
      linear_combination hr - this
    have he : (f.e : ℝ) ≠ 0 := by exact_mod_cast basis_ne_zero_x f
    exact_mod_cast (mul_eq_zero.1 e).resolve_left he
  · simp [height_one_valuation_one]

theorem valuation_lead_coefficient_power_identity {f : combinatorial_data_structure r} (hF : flat_auxiliary_condition f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.weight_constraint (flat_height_one_spectrum_eval f a b (t f) v) G) :
    (to_fin_conversion v (aeval (evaluation_2 a b t) (f.lead ^ omega_tprod r)) : ℝ) = omega_tprod r * f.weight_sum_flat_polynomial_setup (flat_height_one_spectrum_eval f a b (t f) v) := by
  have hu := valuation_eq_one_implies_ne_zero θ a b t hF
  have h5 : aeval (flat_vector_construction a b (t f)) (f.var_inr 2) ≠ 0 := (hF.form 5).1
  have h2 : aeval (flat_vector_construction a b (t f)) f.top ≠ 0 := (hF.form 2).1
  rw [map_pow, aeval_rename_invariance a b t f (rename_preserves_lead f)]
  simp only [combinatorial_data_structure.lead, map_mul, map_pow]
  rw [valuation_nat_pow_scales v (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2)),
    height_one_valuation_mul v (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2),
    height_one_valuation_mul v (pow_ne_zero _ hu) (pow_ne_zero _ h5), valuation_nat_pow_scales v hu, valuation_nat_pow_scales v h5, valuation_nat_pow_scales v h2,
    valuation_zero_eventually θ a b t hF v hG]
  simp only [combinatorial_data_structure.weight_sum_flat_polynomial_setup, flat_height_one_spectrum_eval]
  have eval_zero_neg_poly_eq_t_minus_three_sq : f.submodule_2 5 = f.var_inr 2 := rfl
  have e2 : f.submodule_2 2 = f.top := rfl
  rw [eval_zero_neg_poly_eq_t_minus_three_sq, e2]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (basis_ne_zero_x f))]
  ring

theorem main_inequality_lower_bound (ht : ∀ f, good_function_structure_probabilistic_independence_bounds hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (frame_derivative_formula : v ∈ S) :
    omega_tprod r * defect_at_b a b v + (5 * omega_tprod r / 2 - 1 / 2) * to_fin_conversion v (![b, a, a] (top a b v)) -
      (omega_tprod r + 3) * height_one_adjustment_value hcc hr a b v - 6 * to_fin_conversion v (a * b * (a + b)) ≤
    (up hcc hr θ a b t v : ℝ) - to_fin_conversion v (aeval (evaluation_2 a b t) ((mk_word hcc hr a b v).lead ^ omega_tprod r)) := by
  have hfr := (limit_additivity_and_step_formula hcc hr a b v).1
  have bound_monotone_exponent : local_target hcc hr θ a b t (mk_word hcc hr a b v) (.inl v) ≤ up hcc hr θ a b t v := Nat.le_ceil _
  generalize hf : mk_word hcc hr a b v = f at hfr bound_monotone_exponent ⊢
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v frame_derivative_formula hf
  rw [valuation_lead_coefficient_power_identity θ a b t (ht f).1 v hG]
  have hT : (0 : ℝ) < omega_tprod r := by exact_mod_cast pos_flat_valuation_multiplicativity r (by omega)
  have h0 : flat_height_one_spectrum_eval f a b (t f) v 0 = to_fin_conversion v (![b, a, a] (top a b v)) + defect_at_b a b v := by
    show (to_fin_conversion v (aeval (flat_vector_construction a b (t f)) f.fst_3) : ℝ) = _
    rw [aeval_first_component_equals_vector_eval, hfr, valuation_decomposition_flat_valuation_multiplicativity]; push_cast; ring
  have h1 : flat_height_one_spectrum_eval f a b (t f) v 1 = to_fin_conversion v (![b, a, a] (top a b v)) := by
    show (to_fin_conversion v (aeval (flat_vector_construction a b (t f)) f.snd) : ℝ) = _
    rw [aeval_second_component_equals_vector_eval, hfr]
  have hg : modified_energy_functional hcc hr θ a b t f (.inl v) = flat_height_one_spectrum_eval f a b (t f) v 0 + flat_height_one_spectrum_eval f a b (t f) v 1 -
      height_one_adjustment_value hcc hr a b v := rfl
  have hn : local_target hcc hr θ a b t f (.inl v) = omega_tprod r * (f.weight_sum_flat_polynomial_setup (flat_height_one_spectrum_eval f a b (t f) v) +
      modified_energy_functional hcc hr θ a b t f (.inl v) + (1 / 2 - 1 / (2 * omega_tprod r)) * flat_height_one_spectrum_eval f a b (t f) v 1) -
      ∑ s, flat_height_one_spectrum_eval f a b (t f) v s := rfl
  rw [hn, hg, h0, h1] at bound_monotone_exponent
  have e : (omega_tprod r : ℝ) * (1 / (2 * omega_tprod r)) = 1 / 2 := by field_simp
  nlinarith [e, hsum, bound_monotone_exponent]

theorem exponent_bounded_by_r_squared (hr1 : 1 ≤ r) (f : combinatorial_data_structure r) : f.e ≤ r ^ 2 := by
  rcases f with ⟨_, _, i, _⟩ | j
  · simp only [combinatorial_data_structure.e, Sum.elim_inl]; exact i.isLt
  · simp only [combinatorial_data_structure.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)

theorem valuation_nonneg_on_ideal_flat_valuation_multiplicativity (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (frame_derivative_formula : x ∈ v.asIdeal) : 1 ≤ to_fin_conversion v x := by
  unfold to_fin_conversion
  refine (FiniteMultiplicity.of_not_isUnit ?_ ?_).le_multiplicity_of_pow_dvd ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  · rw [pow_one, Ideal.dvd_span_singleton]; exact frame_derivative_formula

theorem up_q_S_plus_z_pow_C_bound (ht : ∀ f, good_function_structure_probabilistic_independence_bounds hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (frame_derivative_formula : v ∈ S)
    (hN : 1 ≤ to_fin_conversion v (a * b * (a + b))) (hex : defect_at_b a b v ≤ to_fin_conversion v (a * b * (a + b))) :
    (up hcc hr θ a b t v : ℝ) ≤ 16 * omega_tprod r * (r ^ 2 + 2) * ((to_fin_conversion v (a * b * (a + b)) : ℝ) + different_multiplicity v) := by
  have hN1 : (1 : ℝ) ≤ to_fin_conversion v (a * b * (a + b)) := by exact_mod_cast hN
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : (height_one_adjustment_value hcc hr a b v : ℝ) ≤ 3 * to_fin_conversion v (a * b * (a + b)) + 2 * different_multiplicity v := by
    have h1 : (r : ℝ) * height_one_adjustment_value hcc hr a b v ≤ r * ((min (defect_at_b a b v) 1 : ℕ) : ℝ) + (r + 2) * different_multiplicity v + defect_at_b a b v := by
      exact_mod_cast (limit_additivity_and_step_formula hcc hr a b v).2.2
    have exists_orthogonal_nilpotent_element : ((min (defect_at_b a b v) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
    have hM : (defect_at_b a b v : ℝ) ≤ to_fin_conversion v (a * b * (a + b)) := by exact_mod_cast hex
    have hδ : (0 : ℝ) ≤ different_multiplicity v := by positivity
    have ceiling_quotient_formula : (r : ℝ) * ((min (defect_at_b a b v) 1 : ℕ) : ℝ) ≤ r := by nlinarith
    have degree_formula_local_embedding_approximation : (r + 2 : ℝ) * different_multiplicity v ≤ 2 * r * different_multiplicity v := by nlinarith
    have unit_shift_lemma : (defect_at_b a b v : ℝ) ≤ r * to_fin_conversion v (a * b * (a + b)) := by nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < r)]
  have hfr := (limit_additivity_and_step_formula hcc hr a b v).1
  have hc : (up hcc hr θ a b t v : ℝ) ≤ max (local_target hcc hr θ a b t (mk_word hcc hr a b v) (.inl v)) 0 + 1 := by
    unfold up
    rcases le_or_gt (local_target hcc hr θ a b t (mk_word hcc hr a b v) (.inl v)) 0 with h | h
    · have h0 := le_max_right (local_target hcc hr θ a b t (mk_word hcc hr a b v) (.inl v)) 0
      rw [Nat.ceil_eq_zero.2 h]
      push_cast
      linarith
    · have := Nat.ceil_lt_add_one h.le; rw [max_eq_left h.le]; linarith
  obtain ⟨f, hf⟩ : ∃ f, mk_word hcc hr a b v = f := ⟨_, rfl⟩
  rw [hf] at hfr hc
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v frame_derivative_formula hf
  have hn : local_target hcc hr θ a b t f (.inl v) = omega_tprod r * (f.weight_sum_flat_polynomial_setup (flat_height_one_spectrum_eval f a b (t f) v) +
      (flat_height_one_spectrum_eval f a b (t f) v 0 + flat_height_one_spectrum_eval f a b (t f) v 1 - height_one_adjustment_value hcc hr a b v) +
      (1 / 2 - 1 / (2 * omega_tprod r)) * flat_height_one_spectrum_eval f a b (t f) v 1) - ∑ s, flat_height_one_spectrum_eval f a b (t f) v s := rfl
  rw [hn] at hc
  have ho := hG.nonneg
  have hT : (1 : ℝ) ≤ omega_tprod r := by
    have h1 : 1 ≤ r := by omega
    have := pos_flat_valuation_multiplicativity r h1
    exact_mod_cast this
  have he : (f.e : ℝ) ≤ r ^ 2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast exponent_bounded_by_r_squared h1 f
  have he1 : (1 : ℝ) ≤ f.e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (basis_ne_zero_x f)
  have h_dual_pair_2 := Fin.sum_univ_six (flat_height_one_spectrum_eval f a b (t f) v)
  have l_pos : (0 : ℝ) ≤ height_one_adjustment_value hcc hr a b v := by positivity
  have hlo : f.weight_sum_flat_polynomial_setup (flat_height_one_spectrum_eval f a b (t f) v) ≤ r ^ 2 * ∑ s, flat_height_one_spectrum_eval f a b (t f) v s := by
    unfold combinatorial_data_structure.weight_sum_flat_polynomial_setup
    rw [h_dual_pair_2]
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hq : (0 : ℝ) ≤ 1 / (2 * omega_tprod r) := by positivity
  have opaque_X_property_from_group_data : f.weight_sum_flat_polynomial_setup (flat_height_one_spectrum_eval f a b (t f) v) +
      (flat_height_one_spectrum_eval f a b (t f) v 0 + flat_height_one_spectrum_eval f a b (t f) v 1 - height_one_adjustment_value hcc hr a b v) +
      (1 / 2 - 1 / (2 * omega_tprod r)) * flat_height_one_spectrum_eval f a b (t f) v 1 ≤ (r ^ 2 + 2) * ∑ s, flat_height_one_spectrum_eval f a b (t f) v s := by
    rw [h_dual_pair_2] at hlo ⊢
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have h_sig_le_lam : ∑ s, flat_height_one_spectrum_eval f a b (t f) v s ≤ 15 * to_fin_conversion v (a * b * (a + b)) + 6 * different_multiplicity v := by
    linarith
  have sum_nonneg_2 : 0 ≤ ∑ s, flat_height_one_spectrum_eval f a b (t f) v s := Finset.sum_nonneg fun s _ => ho s
  have hA : (1 : ℝ) ≤ omega_tprod r * (r ^ 2 + 2) := by nlinarith
  have hδ : (0 : ℝ) ≤ different_multiplicity v := by positivity
  have ceiling_quotient_formula : (omega_tprod r : ℝ) * (f.weight_sum_flat_polynomial_setup (flat_height_one_spectrum_eval f a b (t f) v) +
      (flat_height_one_spectrum_eval f a b (t f) v 0 + flat_height_one_spectrum_eval f a b (t f) v 1 - height_one_adjustment_value hcc hr a b v) +
      (1 / 2 - 1 / (2 * omega_tprod r)) * flat_height_one_spectrum_eval f a b (t f) v 1) ≤ omega_tprod r * ((r ^ 2 + 2) * ∑ s, flat_height_one_spectrum_eval f a b (t f) v s) :=
    mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by linarith)
  have degree_formula_local_embedding_approximation : (omega_tprod r : ℝ) * ((r ^ 2 + 2) * ∑ s, flat_height_one_spectrum_eval f a b (t f) v s) ≤
      omega_tprod r * (r ^ 2 + 2) * (15 * to_fin_conversion v (a * b * (a + b)) + 6 * different_multiplicity v) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h_sig_le_lam (by linarith)
  have unit_shift_lemma : (1 : ℝ) ≤ omega_tprod r * (r ^ 2 + 2) * to_fin_conversion v (a * b * (a + b)) := by nlinarith
  have pair_four_eq_neg_2 : (0 : ℝ) ≤ omega_tprod r * (r ^ 2 + 2) * different_multiplicity v := by positivity
  have hmax : max (omega_tprod r * (f.weight_sum_flat_polynomial_setup (flat_height_one_spectrum_eval f a b (t f) v) +
      (flat_height_one_spectrum_eval f a b (t f) v 0 + flat_height_one_spectrum_eval f a b (t f) v 1 - height_one_adjustment_value hcc hr a b v) +
      (1 / 2 - 1 / (2 * omega_tprod r)) * flat_height_one_spectrum_eval f a b (t f) v 1) - ∑ s, flat_height_one_spectrum_eval f a b (t f) v s) 0 ≤
      omega_tprod r * (r ^ 2 + 2) * (15 * to_fin_conversion v (a * b * (a + b)) + 6 * different_multiplicity v) :=
    max_le (by linarith) (by positivity)
  have hfin : (up hcc hr θ a b t v : ℝ) ≤ omega_tprod r * (r ^ 2 + 2) * (15 * to_fin_conversion v (a * b * (a + b)) + 6 * different_multiplicity v) + 1 := by
    linarith
  linarith

theorem infinite_place_lower_bound_flat_valuation_multiplicativity (ht : ∀ f, good_function_structure_probabilistic_independence_bounds hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    (100000 * r - 100003 : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) -
      (600000 * r ^ 2 + 20 * r) ≤ defect_quantity hcc hr θ a b t v := by
  unfold defect_quantity
  generalize hj : low a b v = j
  have hG := (ht (.inr j)).2.2 v (by rw [hj])
  obtain ⟨hG, hsum⟩ := hG
  have hT : (omega_tprod r : ℝ) = 100000 * r := by unfold omega_tprod; push_cast; ring
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : flat_infinite_place_defect (Sum.inr j : combinatorial_data_structure r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.fst_3 (Sum.inr j : combinatorial_data_structure r)) : 𝓞 F) : F)) = _
    rw [aeval_first_component_equals_vector_eval]; simp [combinatorial_data_structure.build_frame]
  have hlo : combinatorial_data_structure.weight_sum_flat_polynomial_setup (Sum.inr j : combinatorial_data_structure r) (local_vector θ a b t (.inr j) (.inr v)) = local_vector θ a b t (.inr j) (.inr v) 5 := by
    simp [combinatorial_data_structure.weight_sum_flat_polynomial_setup, combinatorial_data_structure.e]
  unfold local_target
  rw [hlo]
  show (100000 * r - 100003 : ℝ) * _ - _ ≤ omega_tprod r * (flat_infinite_place_defect _ θ a b (t (.inr j)) v 5 +
    (flat_infinite_place_defect _ θ a b (t (.inr j)) v 0 + flat_infinite_place_defect _ θ a b (t (.inr j)) v 1 -
      (flat_infinite_place_defect _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * omega_tprod r)) * flat_infinite_place_defect _ θ a b (t (.inr j)) v 1) -
    ∑ s, flat_infinite_place_defect _ θ a b (t (.inr j)) v s - omega_tprod r * flat_infinite_place_defect _ θ a b (t (.inr j)) v 5
  rw [← h0]
  have h_eq_image := hG.nonneg 1
  have h_o_nonneg := hG.nonneg 0
  have type_nonempty : (omega_tprod r : ℝ) ≠ 0 := ne_of_gt (by rw [hT]; linarith)
  have h_r_ne_zero_2 : (r : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (omega_tprod r : ℝ) * (1 / (2 * omega_tprod r)) = 1 / 2 := by field_simp
  have e2 : (omega_tprod r : ℝ) * (flat_infinite_place_defect (Sum.inr j : combinatorial_data_structure r) θ a b (t (.inr j)) v 0 / r) =
      100000 * flat_infinite_place_defect (Sum.inr j : combinatorial_data_structure r) θ a b (t (.inr j)) v 0 := by
    rw [hT]; field_simp
  have h_nonneg_defect : 0 ≤ (omega_tprod r : ℝ) * flat_infinite_place_defect (Sum.inr j : combinatorial_data_structure r) θ a b (t (.inr j)) v 1 := by positivity
  rw [hT] at h_nonneg_defect e e2 ⊢
  nlinarith [e, e2, hsum, h_nonneg_defect, h_eq_image, h_o_nonneg]

theorem theta_minus_log_nonneg (ht : ∀ f, good_function_structure_probabilistic_independence_bounds hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    0 ≤ θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)) := by
  generalize hj : low a b v = j
  have hG := ((ht (.inr j)).2.2 v (by rw [hj])).1.nonneg 0
  have h0 : flat_infinite_place_defect (Sum.inr j : combinatorial_data_structure r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.fst_3 (Sum.inr j : combinatorial_data_structure r)) : 𝓞 F) : F)) = _
    rw [aeval_first_component_equals_vector_eval]; simp [combinatorial_data_structure.build_frame]
  rw [h0] at hG; exact hG

theorem absolute_value_bound_at_infinite_place (ht : ∀ f, good_function_structure_probabilistic_independence_bounds hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    |defect_quantity hcc hr θ a b t v| ≤ (8 * omega_tprod r + 3) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) +
      (46 * omega_tprod r + 20) * r := by
  unfold defect_quantity
  generalize hj : low a b v = j
  obtain ⟨hG, hsum⟩ := (ht (.inr j)).2.2 v (by rw [hj])
  have h0 : flat_infinite_place_defect (Sum.inr j : combinatorial_data_structure r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.fst_3 (Sum.inr j : combinatorial_data_structure r)) : 𝓞 F) : F)) = _
    rw [aeval_first_component_equals_vector_eval]; simp [combinatorial_data_structure.build_frame]
  have hlo : combinatorial_data_structure.weight_sum_flat_polynomial_setup (Sum.inr j : combinatorial_data_structure r) (local_vector θ a b t (.inr j) (.inr v)) = local_vector θ a b t (.inr j) (.inr v) 5 := by
    simp [combinatorial_data_structure.weight_sum_flat_polynomial_setup, combinatorial_data_structure.e]
  unfold local_target
  rw [hlo]
  show |omega_tprod r * (flat_infinite_place_defect _ θ a b (t (.inr j)) v 5 +
    (flat_infinite_place_defect _ θ a b (t (.inr j)) v 0 + flat_infinite_place_defect _ θ a b (t (.inr j)) v 1 -
      (flat_infinite_place_defect _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * omega_tprod r)) * flat_infinite_place_defect _ θ a b (t (.inr j)) v 1) -
    ∑ s, flat_infinite_place_defect _ θ a b (t (.inr j)) v s - omega_tprod r * flat_infinite_place_defect _ θ a b (t (.inr j)) v 5| ≤ _
  rw [← h0]
  have ho := hG.nonneg
  have h_dual_pair_2 := Fin.sum_univ_six (flat_infinite_place_defect (Sum.inr j : combinatorial_data_structure r) θ a b (t (.inr j)) v)
  have hT : (1 : ℝ) ≤ omega_tprod r := by
    have h1 : 1 ≤ r := by omega
    have := pos_flat_valuation_multiplicativity r h1
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  set o := flat_infinite_place_defect (Sum.inr j : combinatorial_data_structure r) θ a b (t (.inr j)) v with h_defn_eq
  have e2 : (omega_tprod r : ℝ) * ((1 / 2 - 1 / (2 * omega_tprod r)) * o 1) = omega_tprod r * o 1 / 2 - o 1 / 2 := by
    field_simp
  have p1 : 0 ≤ (omega_tprod r : ℝ) * (o 0 - o 0 / r) := mul_nonneg (by linarith) (sub_nonneg.2 (div_le_self (ho 0) hr1))
  have o_one_le : o 1 ≤ 3 * o 0 + 20 * r := by
    rw [h_dual_pair_2] at hsum; linarith [ho 0, ho 2, ho 3, ho 4, ho 5]
  have p2 : (omega_tprod r : ℝ) * o 1 ≤ omega_tprod r * (3 * o 0 + 20 * r) := mul_le_mul_of_nonneg_left o_one_le (by linarith)
  have two_pow_le_ack_three : 0 ≤ (omega_tprod r : ℝ) * o 1 := mul_nonneg (by linarith) (ho 1)
  have pow_four_le_two_pow : 0 ≤ (omega_tprod r : ℝ) * (o 0 / r) := mul_nonneg (by linarith) (div_nonneg (ho 0) (by linarith))
  have primrec2_const_second : 0 ≤ (omega_tprod r : ℝ) * o 0 := mul_nonneg (by linarith) (ho 0)
  have hecke_Hv_satisfies_condition : 0 ≤ (omega_tprod r : ℝ) * r := by nlinarith
  have sum_nonneg_2 : 0 ≤ ∑ s, o s := Finset.sum_nonneg fun s _ => ho s
  rw [abs_le]
  constructor <;> nlinarith [e2, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, primrec2_const_second, hecke_Hv_satisfies_condition, hsum, sum_nonneg_2, ho 0, ho 1]

theorem existence_of_good_bound_at_place (ht : ∀ f, good_function_structure_probabilistic_independence_bounds hcc hr θ a b S f (t f)) (f : combinatorial_data_structure r) (w : valuation_subring_data_reduced_basis_valuation F) (hw : relevant_place hcc hr a b S f w) :
    f.weight_constraint (local_vector θ a b t f w) (modified_energy_functional hcc hr θ a b t f w) := by
  rcases w with v | v
  · exact ((ht f).2.1 v hw.1 hw.2).1
  · exact ((ht f).2.2 v hw).1

end Cover
end flat_main_implication_chain

end bounded_height_framework.Flat.paired_orthogonality
