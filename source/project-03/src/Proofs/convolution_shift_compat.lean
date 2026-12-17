module

public import Proofs.probabilistic_independence_bounds_2
public import Proofs.tower_lift_interpolation
import Proofs.measurable_independence

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair
open normed_smul_metric_space renaming_stabilizer_and_projections
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (x y : modular_function_space W n) : Prop :=
  ∀ L L', uniform_random_variable (computable_pair_computable_function_closure_5_2 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem combined_seq_pair_property {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂)) (s : ℤ) : uniform_random_variable (computable_pair_computable_function_closure_5_2 (span_scaled_element E₁ E₂ s) E₂) := by
  obtain ⟨u₁, sum_problem_instance_parameters, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  obtain ⟨v, iterated_covering_nonvanishing⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨v, sum_problem_instance_parameters, iterated_covering_nonvanishing⟩

variable {x y z : modular_function_space W n}
theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.smul (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) (c : ℝ≥0) : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (modular_function_space.mul c x) (modular_function_space.mul c y) := fun L L' hL => by
  rw [← smul_sup_x, ← smul_sup_x, h L L' hL]

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_congruence (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (span_scaled_element E₁ E₂ s) ⊞₂ y E₂ = x (span_scaled_element E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (span_scaled_element E₁ E₂ (t + p)) ⊞₂ y E₂ = x (span_scaled_element E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (combined_seq_pair_property hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [span_scaled_element]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev pair_index_to_nat (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.eval_add_shift_formula (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂)) (s : ℤ) :
    approximation_step_frobenius_approximation_convergence x y E₁ E₂ (pair_index_to_nat p s) = x (span_scaled_element E₁ E₂ s) ⊞₂ y E₂ := by
  have line : one_point_linear_combination E₁ E₂ (pair_index_to_nat p s) = span_scaled_element E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [span_scaled_element, one_point_linear_combination, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.convolution_shift_compat_mod_congruence hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.trans [W.IsDense] (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) (hx : Eqv x) (hy : eqv_and_measurable_structure y) (hz : Eqv z) (h' : Le y z) :
    convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hL
  have cubic_polynomial_log_height_main_inequality := fun A : product_finite_type → ZMod (p ^ n) => (hz.holds_operator_norm_indicator_properties u').mono (relation_right_projection A L')
  have h_shift_bound_3 : ∀ {A D}, independent_pair_structure A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.phi_satisfies_property D t.proper_action_data_2
    have successor_x := hy.eqv.holds_operator_norm_indicator_properties t.proper_action_data_2
    rw [(isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z n successor_x ((hx.holds_operator_norm_indicator_properties t.proper_action_data).mono (relation_left_projection A L')) (cubic_polynomial_log_height_main_inequality A)).2,
      (isometry_and_assoc_independent t'.indep_pair_D_vs_AD_Z n successor_x ((hx.holds_operator_norm_indicator_properties t'.proper_action_data).mono (relation_left_projection _ L')) (cubic_polynomial_log_height_main_inequality _)).2, add2_comm (y D),
      add2_comm (y D), h A D t.pair_AD_satisfies]
  have move₂ : ∀ {A D}, independent_pair_structure A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.holds_operator_norm_indicator_properties t.proper_action_data).mono (relation_left_projection A L')
    rw [add2_comm (x A), (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z (hy.phi_satisfies_property D t.proper_action_data_2) (hy.eqv.holds_operator_norm_indicator_properties t.proper_action_data_2) (cubic_polynomial_log_height_main_inequality A) fx).2,
      (isometry_and_assoc_independent t'.indep_pair_D_vs_AD_Z (hy.phi_satisfies_property _ t'.proper_action_data_2) (hy.eqv.holds_operator_norm_indicator_properties t'.proper_action_data_2) (cubic_polynomial_log_height_main_inequality A) fx).2,
      h' D L' (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨t.proper_action_data_2, u', t.derivation_poly_independence_multi⟩)]
  obtain ⟨D, t⟩ := existence_polynomial_nonvanishing u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← h_shift_bound_3 t₁, ← move₂ (t₁.left fun c => p * c.1), sum, h_shift_bound_3 (t.right fun c => c), move₂ t]
  have f₁ : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 L L') (x fun ω => L ω + p * L' ω) :=
    (hx.holds_operator_norm_indicator_properties t₁.proper_action_data).mono (relation_composition_right (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (computable_pair_computable_function_closure_5_2 L L'))
  rw [← dist_eq_zero, ← (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z (hy.phi_satisfies_property D t.proper_action_data_2) (hy.eqv.holds_operator_norm_indicator_properties t.proper_action_data_2)
    ((config_range_nonempty_closed _).1.box _ f₁ _ (cubic_polynomial_log_height_main_inequality L)) ((config_range_nonempty_closed _).1.box _ ((hx.holds_operator_norm_indicator_properties u).mono (relation_left_projection L L')) _ (cubic_polynomial_log_height_main_inequality L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def sl3_generators (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => pair_index_to_nat p (c i)

theorem pair_index_injective (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => pair_index_to_nat p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem three_point_set_card (hc : Function.Injective fun i => (c i : ZMod p)) : (sl3_generators p c).card = k := by
  classical
  rw [sl3_generators, Finset.card_image_of_injective _ (pair_index_injective hc), Finset.card_univ, Fintype.card_fin]

theorem cast_one_point_eq_coe (s : ℤ) : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p (pair_index_to_nat p s) = ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) s)

theorem sum_eval_eq_integral_eval {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (pair_index_to_nat p (c i)) = z i) (s : ℤ) : morphism_evaluation_at_points p c z s = map_fiber_function p (sl3_generators p c) w (pair_index_to_nat p s) := by
  classical
  have image : (sl3_generators p c).map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) =
      Finset.univ.image fun i => ((c i : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    ext v
    simp [sl3_generators, cast_one_point_eq_coe]
  rw [morphism_evaluation_at_points, map_fiber_function, cast_one_point_eq_coe]
  refine (congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_).trans (congrArg (limit_of_frobenius_twists p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = v := by simpa using boolean_component_weight
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← cast_one_point_eq_coe, Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective]

theorem injective_nat_to_zmod_p (hp : 7 ≤ p) : Function.Injective fun v => (((degree_triple v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, degree_triple v < p := fun v => by fin_cases v <;> simp [degree_triple] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [degree_triple]

theorem image_finset_eq_univ : sl3_generators p (fun v => (degree_triple v : ℤ)) = small_primes_finset p := by
  ext v
  simp [sl3_generators, small_primes_finset, degree_triple, Fin.exists_fin_succ, pair_index_to_nat]

end entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair
