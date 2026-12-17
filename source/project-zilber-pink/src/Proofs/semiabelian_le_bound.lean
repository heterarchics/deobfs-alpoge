import Proofs.multivariate_vanishing_bound
import Proofs.lie_algebra_polynomial_separation
import Proofs.parameter_relation_monotone

set_option autoImplicit false
noncomputable section
namespace good_triples_height.S
open matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_polynomial_separation
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le)
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

section
variable {i j R a b : ℕ}
theorem ad (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a + b) :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))
theorem filter_mul_step (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a * b) :=
  (h.mono (le_max_left _ _)).mul (h'.mono (le_max_right _ _))
theorem proj_omega_action (h : Le i R a) (h' : Le j R b) : Le (max i j + 2) R (a ^ b) :=
  (h.mono (le_max_left _ _)).pow (h'.mono (le_max_right _ _))
theorem existence_bounded_morphism (k : ℕ) (h : Le i R a) : Le (k + i) R (iterated_power_tower_bounded_height_finiteness k a) := fun hR => (approximation_growth_bounds.mono_right_2 k (h hR)).trans (approximation_growth_bounds.polynomial_ring_hom_composition _ _ _).le
theorem nat_poly_bound_growth_bound_predicates (a N x : ℕ) : a * (N + 2) ^ x + 1 ≤ (N + 2) ^ (a + x) := by
  have h1 : a + 1 ≤ (N + 2) ^ a := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ (N + 2) ^ x := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  nlinarith
theorem box_monotonicity (n N e : ℕ) : (box n ((N + 2) ^ e)).card ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n)))) := by
  have := nat_poly_bound_growth_bound_predicates 2 N e
  rw [box, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _
end

def main_spec_existence : Prop := ∀ g M, OpSubgroupStructure 6 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∃ e ≤ E 29 R, lie_algebra_span_property g r e
def main_spec_uniqueness : Prop := ∀ g M, OpSubgroupStructure 6 g M → ∀ r 𝔲 (D : cell_lifting_data g r M 𝔲), D.Spec

theorem delta_bound_existence (cn : analytic_continuation_principle_good_triples_height) {g r M R : ℕ} (choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M) (amf_construction : size_bound_condition_good_triples_height g r M R) (δ : ℕ) :
    analytic_continuation_property_lie_algebra_polynomial_separation g r M δ (iterated_power_tower_bounded_height_finiteness (Fintype.card Empty + 40) (δ + 1 + Fintype.card Empty + E 9 R)) := fun L β S f Q a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => by
  obtain ⟨p, bound_iterated, -, -, T, d, k_leq_R_bound, -, card_le_two_pow_T, -, -, block_matrix_assembly, le_two_pow_T⟩ := cn g M choice_H_plus_one_le_2_b r R amf_construction δ 1 Empty L β 1 S (fun _ => Empty.elim) f Q one_pos
    le_rfl a1 a2 (fun p hp => ⟨⟨(a3 p hp).1.1, p, (a3 p hp).1, fun i j => by simp⟩, (a3 p hp).2.1, (a3 p hp).2.2 _,
      fun i => i.elim⟩) (by rw [Real.one_rpow, mul_one]; exact Nat.cast_lt.2 a_le_t_minus_invR_times_J_with_Q)
  exact ⟨p, bound_iterated, T, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, fun t ht => ⟨(le_two_pow_T t ht).1, _, (le_two_pow_T t ht).2⟩⟩

theorem ex_in_set_for_positive_M {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.algebraic_closure_Q_in_C := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hζ : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [theta_series_lie_algebra.B.exp_power_rule, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM)), ex, mul_one, Complex.exp_two_pi_mul_I]
  exact mem_algebraicClosure_iff.2 ⟨_, (Polynomial.monic_X_pow_sub_C (1 : ℚ) (n := 2 * M ^ 2) (by positivity)).ne_zero, by
    rw [map_sub, map_pow, Polynomial.aeval_X, hζ, map_one, map_one, sub_self]⟩

theorem theta_ratio_finset {R R' Q n M i x r w e c z N B : ℕ} (hR : growth_param_conditions R') (h : R ≤ R') (hQ : Q ≤ R') (hn : n ≤ R) (hM : M ≤ R) (hi : i ≤ R)
    (hr : r ≤ R) (hx : x ≤ r * r + 1) (he : e ≤ R') (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hz : z = 0) (hw : w ≤ R)
    (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))))) : c * B + 1 ≤ (N + 2) ^ iterated_power_tower_bounded_height_finiteness 99 R' ∧
      (w + 1) * (iterated_power_tower_bounded_height_finiteness (z + 40) (R + (4 * (n * n) + 1) * 2 + 1 + z + Q) * (i ^ x * (c * B))) + 1 ≤ (N + 2) ^ iterated_power_tower_bounded_height_finiteness 99 R' := by
  subst hz
  have A : ∀ {a}, a ≤ R → Le 0 R' a := fun a => .le_of_le_R (a.trans h)
  have n0 : Le 0 R' 0 := .rational_num_bound
  have n1 : Le 0 R' 1 := .rational_num_bound
  have shift_two : Le 0 R' 2 := .rational_num_bound
  have square_cubic_bound : Le 0 R' 4 := .rational_num_bound
  have cast_to_complex : Le 2 R' x := (ad (filter_mul_step (A hr) (A hr)) n1).Le_antitone hx
  have cg : Le 6 R' c := ((filter_mul_step (A hi).le_factorial (proj_omega_action (filter_mul_step square_cubic_bound (A hM)) (filter_mul_step cast_to_complex (A hi)))).Le_antitone hc).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 R' _ := (filter_mul_step (ad shift_two (Le.le_of_le_R (j := 0) he)) (filter_mul_step (filter_mul_step c2 c2) (filter_mul_step c2 c2))).mono (by norm_num)
  have fin : ∀ a, Le 98 R' a → a * B + 1 ≤ (N + 2) ^ iterated_power_tower_bounded_height_finiteness 99 R' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((nat_poly_bound_growth_bound_predicates _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h.add ce hR)))
  have large_bound_formula : Le 60 R' _ := (existence_bounded_morphism (0 + 40) (ad (ad (ad (ad (A le_rfl) (filter_mul_step (ad (filter_mul_step square_cubic_bound (filter_mul_step (A hn) (A hn))) n1) shift_two)) n1) n0)
    (Le.le_of_le_R (j := 0) hQ))).mono (by norm_num)
  generalize iterated_power_tower_bounded_height_finiteness (0 + 40) _ = K at large_bound_formula ⊢
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_
    (fin _ ((filter_mul_step (ad (A hw) n1) (filter_mul_step large_bound_formula (filter_mul_step (proj_omega_action (A hi) cast_to_complex) cg))).mono (by norm_num)))⟩
  ring

theorem main_result_exponential_bound_arithmetic (f : approximation_growth_bounds.symplectic_structure) (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (gl_int_to_matrix_R : main_prop_statement_good_triples_height) (cn : analytic_continuation_principle_good_triples_height) (al : main_spec_uniqueness) (ms : main_spec_existence) :
    bounded_counting_condition := fun g M lv r 𝔲 D R amf_construction N => by
  have choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨amf_construction, f1, f2, -⟩ := amf_construction
  have hg := (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b).good
  obtain ⟨m1, double_poly_map⟩ := (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b).pure.1.1.le
  have hR : growth_param_conditions R := lv.product_with_multiplier.mono (m1.trans amf_construction.1)
  obtain ⟨e, e1, ms⟩ := ms g M choice_H_plus_one_le_2_b r R amf_construction
  obtain ⟨Γ, g1, hΓ⟩ := (lie_representation_data G l b).finite_transversal_existence_galois_action_height_bounds (g := g) (r := r) lv.1 (dvd_trans ⟨2, rfl⟩ hg.compatible_structure_canonical_family.2.1)
  have hs := al g M choice_H_plus_one_le_2_b r 𝔲 D
  have nu := fun w (hw : w ≤ R) => theta_ratio_finset (i := Fintype.card (separating_model_data g M)) (x := Fintype.card (optional_ordered_pair r)) (hR.E 29) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 29 R)
    (approximation_growth_bounds.E_mono_left (show 9 ≤ 29 by norm_num) R) amf_construction.2 (m1.trans amf_construction.1) (by simpa [two_mul] using double_poly_map.trans amf_construction.1)
    ((Nat.le_add_left _ _).trans amf_construction.2) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) e1
    (g1.trans_eq (by rw [Fintype.card_prod])) Fintype.card_empty hw (box_monotonicity (g + r) N e)
  have up : (N + 2) ^ iterated_power_tower_bounded_height_finiteness 99 (E 29 R) ≤ (N + 2) ^ E 30 R :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (approximation_growth_bounds.approximate_function (k := 29) hR fun _ => le_rfl)
  refine ⟨(ncard_bound_by_box G l b fin_n_vector hg ms hΓ D N).trans ((Nat.le_succ _).trans ((nu 0 R.zero_le).1.trans up)), fun S h1 h2 c => ?_⟩
  have e2_matrix_product := (hs.sub S h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, two_pow_le_ack_three⟩, -⟩, pow_four_le_two_pow⟩ := multivariate_polynomial_vanishing_bound_exponential_bound_arithmetic f D.model hs (ex_in_set_for_positive_M lv.1) h1 rfl
    (main_cardinality_bound_definable_cardinality_bounds G l b fin_n_vector hg ms hΓ D (delta_bound_existence cn choice_H_plus_one_le_2_b amf_construction _) (fun i => (f2 i).trans le_self_add) le_add_self e2_matrix_product.1 h2) c
  rw [Fintype.card_fun (α := optional_ordered_pair r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((approximation_growth_bounds.transcendence_degree.dim_bound_for_special_set f D.model e2_matrix_product).trans ((Fintype.card_fin _).trans_le f1))).2.trans up),
    two_pow_le_ack_three⟩, fun _ => trivial⟩, pow_four_le_two_pow⟩

end good_triples_height.S
