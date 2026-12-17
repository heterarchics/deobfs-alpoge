module

public import Proofs.probabilistic_independence_bounds
public import Proofs.convex_lift_invariance
import Proofs.stochastic_independence

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair
open normed_smul_metric_space renaming_stabilizer_and_projections
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (x y : modular_function_space W n) : Prop :=
  ∀ L L', uniform_random_variable (shifted_pair L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem uniformity_scaled_pair {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂)) (s : ℤ) :
    uniform_random_variable (shifted_pair (span_scaled_element E₁ E₂ s) E₂) :=
  hE.add_shift fun e => (s : ZMod (p ^ n)) * e

variable {x y z : modular_function_space W n}
theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.smul (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) (c : ℝ≥0) : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (modular_function_space.mul c x) (modular_function_space.mul c y) :=
  fun L L' hL => by simp only [modular_function_space.mul]; rw [← smul_dist_add, h L L' hL, smul_dist_add]

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_p_congruence (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    {s s' : ℤ} (hs : (p : ℤ) ∣ s - s') : x (span_scaled_element E₁ E₂ s) ⊞₂ y E₂ = x (span_scaled_element E₁ E₂ s') ⊞₂ y E₂ := by
  obtain ⟨t, ht⟩ := hs
  obtain rfl : s' = s - p * t := by linarith
  have step : ∀ u : ℤ, x (span_scaled_element E₁ E₂ (u + p)) ⊞₂ y E₂ = x (span_scaled_element E₁ E₂ u) ⊞₂ y E₂ := fun u => by
    have e : span_scaled_element E₁ E₂ (u + p) = fun ω => span_scaled_element E₁ E₂ u ω + p * E₂ ω := by
      funext ω; simp only [span_scaled_element]; push_cast; ring
    rw [e]; exact h _ _ (uniformity_scaled_pair hE u)
  have key (t : ℤ) : x (span_scaled_element E₁ E₂ (s - p * t)) ⊞₂ y E₂ = x (span_scaled_element E₁ E₂ s) ⊞₂ y E₂ := by
    induction t using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; convert (step (s - p * (k + 1))).symm using 4; ring
    | pred k ih => rw [← ih]; convert step (s - p * -k) using 4; ring
  exact (key t).symm

abbrev slope_at_prime (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.filtration_step_shift_convolution_identity (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (s : ℤ) : approximation_step_frobenius_approximation_convergence x y E₁ E₂ (slope_at_prime p s) = x (span_scaled_element E₁ E₂ s) ⊞₂ y E₂ := by
  have e : one_point_linear_combo (p := p) E₁ E₂ (slope_at_prime p s) = span_scaled_element E₁ E₂ ((s : ZMod p).val : ℤ) := by
    funext ω; simp [one_point_linear_combo, span_scaled_element]
  simp only [approximation_step_frobenius_approximation_convergence, e, one_point_swap_combo, slope_at_prime]
  exact h.convolution_shift_compat_mod_p_congruence hE (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp)

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.trans [W.IsDense] (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) (hx : Eqv x) (hy : eqv_and_measurable_structure y) (hz : Eqv z)
    (h' : Le y z) : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x z := by
  intro L L' hL
  obtain ⟨D, uD, total_index_bound⟩ := exists_independent_rename (ZMod (p ^ n)) hL.1
  have U : uniform_random_variable (shifted_pair D (shifted_pair L L')) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨uD, hL, total_index_bound⟩
  let derivation_structure_standard_etale_charts (b : ZMod (p ^ n)) : product_finite_type → ZMod (p ^ n) := fun ω => D ω + b * L' ω
  let galois_representation_structure_sigma_decomposition_and_lattice (a c : ZMod (p ^ n)) : product_finite_type → ZMod (p ^ n) := fun ω => L ω + a * D ω + c * L' ω
  have partial_unit_update (a b c) : uniform_random_variable (shifted_pair (derivation_structure_standard_etale_charts b) (shifted_pair (galois_representation_structure_sigma_decomposition_and_lattice a c) L')) :=
    U.comp (equiv_is_valid
      { toFun := fun q => (q.1 + b * q.2.2, q.2.1 + a * q.1 + c * q.2.2, q.2.2)
        invFun := fun q => (q.1 - b * q.2.2, q.2.1 - a * (q.1 - b * q.2.2) - c * q.2.2, q.2.2)
        left_inv := fun q => by ext <;> simp <;> ring
        right_inv := fun q => by ext <;> simp <;> ring })
  let T (a b c) := y (derivation_structure_standard_etale_charts b) ⊞₂ (x (galois_representation_structure_sigma_decomposition_and_lattice a c) ⊞₂ z L')
  have grp (a b c) : T a b c = (y (derivation_structure_standard_etale_charts b) ⊞₂ x (galois_representation_structure_sigma_decomposition_and_lattice a c)) ⊞₂ z L' ∧
      y (derivation_structure_standard_etale_charts b) ⊞₂ (z L' ⊞₂ x (galois_representation_structure_sigma_decomposition_and_lattice a c)) = (y (derivation_structure_standard_etale_charts b) ⊞₂ z L') ⊞₂ x (galois_representation_structure_sigma_decomposition_and_lattice a c) := by
    obtain ⟨u, v, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (partial_unit_update a b c)
    have fx := (hx.span_implies v.fst_2).mono (Z' := shifted_pair (galois_representation_structure_sigma_decomposition_and_lattice a c) L') fun _ _ e => congrArg Prod.fst e
    have cubic_polynomial_log_height_main_inequality := (hz.span_implies v.snd).mono (Z' := shifted_pair (galois_representation_structure_sigma_decomposition_and_lattice a c) L') fun _ _ e => congrArg Prod.snd e
    exact ⟨(dist_add_indep_eq i (hy.apply_satisfies _ u) (hy.eqv.span_implies u) fx cubic_polynomial_log_height_main_inequality).2,
      (dist_add_indep_eq i (hy.apply_satisfies _ u) (hy.eqv.span_implies u) cubic_polynomial_log_height_main_inequality fx).2⟩
  have h_t_periodic (a b c) : T (a + p) b (c + p * b) = T a b c := by
    obtain ⟨u, v, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (partial_unit_update a b c)
    have e : galois_representation_structure_sigma_decomposition_and_lattice (a + p) (c + p * b) = fun ω => galois_representation_structure_sigma_decomposition_and_lattice a c ω + p * derivation_structure_standard_etale_charts b ω := by
      funext ω; simp only [galois_representation_structure_sigma_decomposition_and_lattice, derivation_structure_standard_etale_charts]; ring
    have i' := (i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e).symm
    rw [(grp _ b _).1, (grp a b c).1, op_commutativity (y _), op_commutativity (y _), e,
      h (galois_representation_structure_sigma_decomposition_and_lattice a c) (derivation_structure_standard_etale_charts b) (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨v.fst_2, u, i'⟩)]
  have t_succ_right (a b c) : T a (b + 1) c = T a b c := by
    obtain ⟨u, -, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (partial_unit_update a b c)
    have e : derivation_structure_standard_etale_charts (b + 1) = fun ω => derivation_structure_standard_etale_charts b ω + L' ω := by funext ω; simp only [derivation_structure_standard_etale_charts]; ring
    have i' := i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e
    simp only [T]
    rw [op_commutativity (x _), (grp a (b + 1) c).2, (grp a b c).2, e,
      h' (derivation_structure_standard_etale_charts b) L' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u, hL.snd, i'⟩)]
  have m1 := h_t_periodic 0 0 p
  have double_poly_map := t_succ_right p 0 p
  have implication_chain_3 := h_t_periodic 0 1 0
  have galois_division_valuation := t_succ_right 0 0 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at m1 double_poly_map implication_chain_3 galois_division_valuation
  obtain ⟨u, v, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (partial_unit_update 0 0 p)
  have pair_zero_eq_encode_decode_state := (hx.span_implies (partial_unit_update 0 0 0).snd.fst_2).mono
      fun ω ω' (e : shifted_pair (galois_representation_structure_sigma_decomposition_and_lattice 0 p) L' ω = shifted_pair (galois_representation_structure_sigma_decomposition_and_lattice 0 p) L' ω') => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [galois_representation_structure_sigma_decomposition_and_lattice] at e1 ⊢
    linear_combination e1 - (p : ZMod (p ^ n)) * e2
  have partial_sum_mul_element := (hx.span_implies v.fst_2).mono (Z' := shifted_pair (galois_representation_structure_sigma_decomposition_and_lattice 0 p) L') fun _ _ e => congrArg Prod.fst e
  have cubic_polynomial_log_height_main_inequality := (hz.span_implies v.snd).mono (Z' := shifted_pair (galois_representation_structure_sigma_decomposition_and_lattice 0 p) L') fun _ _ e => congrArg Prod.snd e
  have d := (dist_add_indep_eq i (hy.apply_satisfies _ u) (hy.eqv.span_implies u) ((fixed_set_of_cocycle_nonempty_closed _).1.box _ partial_sum_mul_element _ cubic_polynomial_log_height_main_inequality)
    ((fixed_set_of_cocycle_nonempty_closed _).1.box _ pair_zero_eq_encode_decode_state _ cubic_polynomial_log_height_main_inequality)).1
  simp only [T] at m1 double_poly_map implication_chain_3 galois_division_valuation
  rw [← m1, ← double_poly_map, implication_chain_3, galois_division_valuation, dist_self] at d
  have e1 : galois_representation_structure_sigma_decomposition_and_lattice 0 p = fun ω => L ω + p * L' ω := by funext ω; simp [galois_representation_structure_sigma_decomposition_and_lattice]
  have e0 : galois_representation_structure_sigma_decomposition_and_lattice 0 0 = L := by funext ω; simp [galois_representation_structure_sigma_decomposition_and_lattice]
  rw [← e1, ← e0]; exact dist_eq_zero.1 d.symm

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def threshold_Y_S (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun i => slope_at_prime p (c i)

theorem fin_to_rat_injective (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => slope_at_prime p (c i) :=
  OnePoint.coe_injective.comp hc

theorem three_elements_card (hc : Function.Injective fun i => (c i : ZMod p)) : (threshold_Y_S p c).card = k := by
  classical
  rw [threshold_Y_S, Finset.card_image_of_injective _ (fin_to_rat_injective hc), Finset.card_univ,
    Fintype.card_fin]

theorem onepoint_embedding_cast_identity (s : ℤ) : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (slope_at_prime p s) = ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

theorem eval_eq_image_sum_mod_p {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (slope_at_prime p (c i)) = z i) (s : ℤ) : one_point_weighted_sum_probabilistic_independence_bounds p c z s = fibonacci_map_zmod_p p (threshold_Y_S p c) w (slope_at_prime p s) := by
  classical
  have hN : (threshold_Y_S p c).map (onepoint_embedding_zmodp_to_k p) =
      Finset.univ.image fun i => ((c i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
    rw [threshold_Y_S, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => onepoint_embedding_cast_identity (c i)
  rw [one_point_weighted_sum_probabilistic_independence_bounds, fibonacci_map_zmod_p, hN, onepoint_embedding_cast_identity]
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  have ex : ∃ j, ((c j : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = ((c i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := ⟨i, rfl⟩
  have T_r_injective : slope_at_prime p (c ex.choose) = slope_at_prime p (c i) :=
    (onepoint_embedding_zmodp_to_k p).injective (by rw [onepoint_embedding_cast_identity, onepoint_embedding_cast_identity, ex.choose_spec])
  have back : Function.invFun (onepoint_embedding_zmodp_to_k p) ((c i : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = slope_at_prime p (c i) := by
    rw [← onepoint_embedding_cast_identity]; exact Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w T_r_injective).trans (h i))

theorem nat_to_zmod_injective_p_ge_7 (hp : 7 ≤ p) : Function.Injective fun v => (((degree_triple v : ℕ) : ℤ) : ZMod p) := by
  have small : ∀ v, degree_triple v < p := fun v => by fin_cases v <;> simp [degree_triple] <;> omega
  have inj : Function.Injective degree_triple := by decide
  intro i j hij
  simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at hij
  exact inj hij

theorem coefficient_map_equals_small_primes_finset : threshold_Y_S p (fun v => (degree_triple v : ℤ)) = small_primes_finset p := by
  ext v; simp [threshold_Y_S, small_primes_finset, slope_at_prime, degree_triple, Fin.exists_fin_succ, eq_comm]

end entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair
