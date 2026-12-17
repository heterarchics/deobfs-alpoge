module

public import Proofs.probabilistic_independence_4
public import Proofs.convex_lift_tower_data
import Proofs.stochastic_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space renaming_stabilizer_and_projections
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (x y : divisibility_structure W n) : Prop :=
  ∀ L L', proper_analytic_action_data (pair_height_add L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem uniformity_scaled_pair {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : ℤ) :
    proper_analytic_action_data (pair_height_add (height_inv_real_le_two E₁ E₂ s) E₂) :=
  hE.add_shift fun e => (s : ZMod (p ^ n)) * e

variable {x y z : divisibility_structure W n}
theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.smul (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) (c : ℝ≥0) : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (divisibility_structure.mul c x) (divisibility_structure.mul c y) :=
  fun L L' hL => by simp only [divisibility_structure.mul]; rw [← box_equivariant, h L L' hL, box_equivariant]

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_p_congruence (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {s s' : ℤ} (hs : (p : ℤ) ∣ s - s') : x (height_inv_real_le_two E₁ E₂ s) ⊞₂ y E₂ = x (height_inv_real_le_two E₁ E₂ s') ⊞₂ y E₂ := by
  obtain ⟨t, ht⟩ := hs
  obtain rfl : s' = s - p * t := by linarith
  have step : ∀ u : ℤ, x (height_inv_real_le_two E₁ E₂ (u + p)) ⊞₂ y E₂ = x (height_inv_real_le_two E₁ E₂ u) ⊞₂ y E₂ := fun u => by
    have e : height_inv_real_le_two E₁ E₂ (u + p) = fun ω => height_inv_real_le_two E₁ E₂ u ω + p * E₂ ω := by
      funext ω; simp only [height_inv_real_le_two]; push_cast; ring
    rw [e]; exact h _ _ (uniformity_scaled_pair hE u)
  have key (t : ℤ) : x (height_inv_real_le_two E₁ E₂ (s - p * t)) ⊞₂ y E₂ = x (height_inv_real_le_two E₁ E₂ s) ⊞₂ y E₂ := by
    induction t using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; convert (step (s - p * (k + 1))).symm using 4; ring
    | pred k ih => rw [← ih]; convert step (s - p * -k) using 4; ring
  exact (key t).symm

abbrev negated_fin_embedding (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.filtration_step_shift_convolution_identity (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (s : ℤ) : scaled_ker_projection x y E₁ E₂ (negated_fin_embedding p s) = x (height_inv_real_le_two E₁ E₂ s) ⊞₂ y E₂ := by
  have e : one_point_linear_combo (p := p) E₁ E₂ (negated_fin_embedding p s) = height_inv_real_le_two E₁ E₂ ((s : ZMod p).val : ℤ) := by
    funext ω; simp [one_point_linear_combo, height_inv_real_le_two]
  simp only [scaled_ker_projection, e, one_point_swap_combo, negated_fin_embedding]
  exact h.convolution_shift_compat_mod_p_congruence hE (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp)

theorem convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.trans [W.IsDense] (h : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x y) (hx : Eqv x) (hy : eqv_and_measurable_structure y) (hz : Eqv z)
    (h' : Le y z) : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds x z := by
  intro L L' hL
  obtain ⟨D, uD, total_index_bound⟩ := integer_module_rank_bound (ZMod (p ^ n)) hL.1
  have U : proper_analytic_action_data (pair_height_add D (pair_height_add L L')) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨uD, hL, total_index_bound⟩
  let p_adic_valuation_bound_spectral_decomposition_core (b : ZMod (p ^ n)) : saturation_set → ZMod (p ^ n) := fun ω => D ω + b * L' ω
  let approx_vec (a c : ZMod (p ^ n)) : saturation_set → ZMod (p ^ n) := fun ω => L ω + a * D ω + c * L' ω
  have three_way_shifted_sum (a b c) : proper_analytic_action_data (pair_height_add (p_adic_valuation_bound_spectral_decomposition_core b) (pair_height_add (approx_vec a c) L')) :=
    U.comp (equiv_is_measurable
      { toFun := fun q => (q.1 + b * q.2.2, q.2.1 + a * q.1 + c * q.2.2, q.2.2)
        invFun := fun q => (q.1 - b * q.2.2, q.2.1 - a * (q.1 - b * q.2.2) - c * q.2.2, q.2.2)
        left_inv := fun q => by ext <;> simp <;> ring
        right_inv := fun q => by ext <;> simp <;> ring })
  let T (a b c) := y (p_adic_valuation_bound_spectral_decomposition_core b) ⊞₂ (x (approx_vec a c) ⊞₂ z L')
  have grp (a b c) : T a b c = (y (p_adic_valuation_bound_spectral_decomposition_core b) ⊞₂ x (approx_vec a c)) ⊞₂ z L' ∧
      y (p_adic_valuation_bound_spectral_decomposition_core b) ⊞₂ (z L' ⊞₂ x (approx_vec a c)) = (y (p_adic_valuation_bound_spectral_decomposition_core b) ⊞₂ z L') ⊞₂ x (approx_vec a c) := by
    obtain ⟨u, v, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (three_way_shifted_sum a b c)
    have fx := (hx.span_implies v.prod_fst_x).mono (Z' := pair_height_add (approx_vec a c) L') fun _ _ e => congrArg Prod.fst e
    have frobenius_lift_degree_bound_result := (hz.span_implies v.snd).mono (Z' := pair_height_add (approx_vec a c) L') fun _ _ e => congrArg Prod.snd e
    exact ⟨(dist_add_indep_eq i (hy.valid_implies_well_formed _ u) (hy.eqv.span_implies u) fx frobenius_lift_degree_bound_result).2,
      (dist_add_indep_eq i (hy.valid_implies_well_formed _ u) (hy.eqv.span_implies u) frobenius_lift_degree_bound_result fx).2⟩
  have h_t_periodic (a b c) : T (a + p) b (c + p * b) = T a b c := by
    obtain ⟨u, v, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (three_way_shifted_sum a b c)
    have e : approx_vec (a + p) (c + p * b) = fun ω => approx_vec a c ω + p * p_adic_valuation_bound_spectral_decomposition_core b ω := by
      funext ω; simp only [approx_vec, p_adic_valuation_bound_spectral_decomposition_core]; ring
    have i' := (i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e).symm
    rw [(grp _ b _).1, (grp a b c).1, op_commutativity (y _), op_commutativity (y _), e,
      h (approx_vec a c) (p_adic_valuation_bound_spectral_decomposition_core b) (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨v.prod_fst_x, u, i'⟩)]
  have t_succ_right (a b c) : T a (b + 1) c = T a b c := by
    obtain ⟨u, -, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (three_way_shifted_sum a b c)
    have e : p_adic_valuation_bound_spectral_decomposition_core (b + 1) = fun ω => p_adic_valuation_bound_spectral_decomposition_core b ω + L' ω := by funext ω; simp only [p_adic_valuation_bound_spectral_decomposition_core]; ring
    have i' := i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e
    simp only [T]
    rw [op_commutativity (x _), (grp a (b + 1) c).2, (grp a b c).2, e,
      h' (p_adic_valuation_bound_spectral_decomposition_core b) L' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u, hL.snd, i'⟩)]
  have m1 := h_t_periodic 0 0 p
  have double_poly_map := t_succ_right p 0 p
  have ad_J_is_idempotent_cubed := h_t_periodic 0 1 0
  have galois_division_valuation := t_succ_right 0 0 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation
  obtain ⟨u, v, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (three_way_shifted_sum 0 0 p)
  have f_i_nonzero := (hx.span_implies (three_way_shifted_sum 0 0 0).snd.prod_fst_x).mono
      fun ω ω' (e : pair_height_add (approx_vec 0 p) L' ω = pair_height_add (approx_vec 0 p) L' ω') => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [approx_vec] at e1 ⊢
    linear_combination e1 - (p : ZMod (p ^ n)) * e2
  have partial_sum_mul_element := (hx.span_implies v.prod_fst_x).mono (Z' := pair_height_add (approx_vec 0 p) L') fun _ _ e => congrArg Prod.fst e
  have frobenius_lift_degree_bound_result := (hz.span_implies v.snd).mono (Z' := pair_height_add (approx_vec 0 p) L') fun _ _ e => congrArg Prod.snd e
  have d := (dist_add_indep_eq i (hy.valid_implies_well_formed _ u) (hy.eqv.span_implies u) ((fixed_set_of_cocycle_nonempty_closed _).1.box _ partial_sum_mul_element _ frobenius_lift_degree_bound_result)
    ((fixed_set_of_cocycle_nonempty_closed _).1.box _ f_i_nonzero _ frobenius_lift_degree_bound_result)).1
  simp only [T] at m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation
  rw [← m1, ← double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, dist_self] at d
  have e1 : approx_vec 0 p = fun ω => L ω + p * L' ω := by funext ω; simp [approx_vec]
  have e0 : approx_vec 0 0 = L := by funext ω; simp [approx_vec]
  rw [← e1, ← e0]; exact dist_eq_zero.1 d.symm

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def onepoint_image_finset_probabilistic_independence_bounds (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun i => negated_fin_embedding p (c i)

theorem onepoint_image_injective (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => negated_fin_embedding p (c i) :=
  OnePoint.coe_injective.comp hc

theorem onepoint_image_card_eq_k (hc : Function.Injective fun i => (c i : ZMod p)) : (onepoint_image_finset_probabilistic_independence_bounds p c).card = k := by
  classical
  rw [onepoint_image_finset_probabilistic_independence_bounds, Finset.card_image_of_injective _ (onepoint_image_injective hc), Finset.card_univ,
    Fintype.card_fin]

theorem onepoint_embedding_cast_identity (s : ℤ) : proportional_entries_from (K := positive_valuation_set p) p (negated_fin_embedding p s) = ((s : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (positive_valuation_set p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

theorem one_point_weighted_sum_evaluation_identity {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (negated_fin_embedding p (c i)) = z i) (s : ℤ) : one_point_weighted_sum_probabilistic_independence_bounds p c z s = fibonacci_map_zmod_p p (onepoint_image_finset_probabilistic_independence_bounds p c) w (negated_fin_embedding p s) := by
  classical
  have hN : (onepoint_image_finset_probabilistic_independence_bounds p c).map (proportional_entries_from p) =
      Finset.univ.image fun i => ((c i : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := by
    rw [onepoint_image_finset_probabilistic_independence_bounds, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => onepoint_embedding_cast_identity (c i)
  rw [one_point_weighted_sum_probabilistic_independence_bounds, fibonacci_map_zmod_p, hN, onepoint_embedding_cast_identity]
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  have ex : ∃ j, ((c j : positive_valuation_set p) : OnePoint (positive_valuation_set p)) = ((c i : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := ⟨i, rfl⟩
  have joint_condition_transfer : negated_fin_embedding p (c ex.choose) = negated_fin_embedding p (c i) :=
    (proportional_entries_from p).injective (by rw [onepoint_embedding_cast_identity, onepoint_embedding_cast_identity, ex.choose_spec])
  have back : Function.invFun (proportional_entries_from p) ((c i : positive_valuation_set p) : OnePoint (positive_valuation_set p)) = negated_fin_embedding p (c i) := by
    rw [← onepoint_embedding_cast_identity]; exact Function.leftInverse_invFun (proportional_entries_from p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w joint_condition_transfer).trans (h i))

theorem nat_to_zmod_injective_p_ge_7 (hp : 7 ≤ p) : Function.Injective fun v => (((degree_triple v : ℕ) : ℤ) : ZMod p) := by
  have small : ∀ v, degree_triple v < p := fun v => by fin_cases v <;> simp [degree_triple] <;> omega
  have inj : Function.Injective degree_triple := by decide
  intro i j hij
  simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at hij
  exact inj hij

theorem coefficient_map_equals_small_primes_finset : onepoint_image_finset_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) = small_primes_finset p := by
  ext v; simp [onepoint_image_finset_probabilistic_independence_bounds, small_primes_finset, negated_fin_embedding, degree_triple, Fin.exists_fin_succ, eq_comm]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair
