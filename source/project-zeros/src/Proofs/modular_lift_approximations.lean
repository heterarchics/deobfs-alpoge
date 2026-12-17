module
public import Proofs.modular_data_recursive_lift
public import Proofs.digit_lift_modulus_recurrence
public import Proofs.graded_zmod_evaluation_maps

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace modular_data_structure
variable (L : modular_data_structure)

theorem outer_measure_monotone_modular_lift_approximations {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem outer_measure_subadditivity_finite_independence_outer_measure (s : Finset ℕ) (A : ℕ → product_finite_type → Prop) :
    probability_x (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, probability_x (A k) := by
  unfold probability_x
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem mod_div_mul_identity (a : ℤ) {c d : ℤ} (hc : 0 < c) (hd : 0 < d) : a % (c * d) / c = a / c % d := by
  conv_rhs => rw [← Int.mul_ediv_add_emod a (c * d)]
  rw [show c * d * (a / (c * d)) + a % (c * d) = a % (c * d) + c * (d * (a / (c * d))) by ring,
    Int.add_mul_ediv_left _ _ hc.ne', Int.add_mul_emod_self_left]
  have h0 : 0 ≤ a % (c * d) / c := Int.ediv_nonneg (Int.emod_nonneg _ (mul_pos hc hd).ne') hc.le
  have h1 : a % (c * d) / c < d := by
    apply Int.ediv_lt_of_lt_mul hc
    have := Int.emod_lt_of_pos a (mul_pos hc hd)
    linarith [mul_comm c d]
  exact (Int.emod_eq_of_lt h0 h1).symm

theorem field_generator_existence {j : ℕ} (hj : j < L.N) : ∃ g : equiv_relabeling_as_monodromy_matrix,
    (∀ k < L.n, loc_action g (L.X k) = shift_label (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O (L.sign_order_encard_bounds j) ω)) ∧
      loc_action g L.Z = L.polynomial_closure j := by
  let V' : product_finite_type → L.assignment_family × L.zmod_q0_pow_b0 := fun ω =>
    ((fun k : Fin L.n => shift_label (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O (L.sign_order_encard_bounds j) ω) ω), L.polynomial_closure j ω)
  have hV := L.of_Z
  have hV' : uniform_random_variable V' := by
    obtain ⟨hE, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp (L.of_indexed_pair hj)
    have := (Indep.rel_update hE hi fun r : L.zmod_q0_pow_b1 => Equiv.addRight
      ((fun k : Fin L.n => (((L.q₀ : ℤ) ^ (L.n - k) * (r.val : ℤ) : ℤ) :
        ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))), (0 : L.zmod_q0_pow_b0))).1
    convert this using 1
    funext ω
    refine Prod.ext ?_ ?_
    · rfl
    · exact (add_zero _).symm
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (independent_family_measure.independent_implies_2 hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

def V (j k : ℕ) : product_finite_type → ℤ := fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O (L.sign_order_encard_bounds j) ω

theorem s_eq_times_q0 : (L.s : ℤ) = (L.q0_pow_2b_minus_1 : ℤ) * (L.q₀ : ℤ) := by
  have := L.b_at_least_one
  simp only [s, q0_pow_2b_minus_1]
  push_cast
  rw [← pow_succ]
  congr 1
  omega

theorem power_identity_s_q0 {k : ℕ} (hk : k ≤ L.n) :
    (L.s : ℤ) ^ k * (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) ^ L.n * (L.q0_pow_2b_minus_1 : ℤ) ^ k := by
  rw [L.s_eq_times_q0, mul_pow, mul_assoc, ← pow_add, show k + (L.n - k) = L.n by omega]
  ring

theorem M_zero_eq_q0_pow_n_times : (L.M 0 : ℤ) = (L.q₀ : ℤ) ^ L.n * (L.diag_neg_one_conjugation : ℤ) := by
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.b_at_least_one; omega)
  have he : 2 * L.b * (L.n - 0) + L.b₀ = L.n + (2 * L.b * L.n + L.b₀ - L.n) := by
    rw [Nat.sub_zero]
    omega
  simp only [M, diag_neg_one_conjugation]
  rw [he, pow_add]
  push_cast
  ring

theorem top_eq_g_smul {j : ℕ} {g : equiv_relabeling_as_monodromy_matrix} (hg : (∀ k < L.n, loc_action g (L.X k) = shift_label (L.X k) (L.V j k)) ∧ loc_action g L.Z = L.polynomial_closure j)
    (ω : product_finite_type) (hω : ∀ k ∈ Finset.range L.n, lift_vec_to_O (shift_label (L.X k) (L.V j k)) ω = lift_vec_to_O (L.X k) ω + L.V j k ω) :
    loc_action g (fun ω => L.lambda_at_least_100 0 ω / (L.q₀ : ℤ) ^ L.n) ω = lift_vec_to_O (L.divisibility_witness j) ω := by
  have zero_character_bounded_denominator : (0 : ℤ) < (L.q₀ : ℤ) := by exact_mod_cast L.q₀.2.pos
  have hX : ∀ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift_vec_to_O (L.X k) (g.1.symm ω) =
      (L.s : ℤ) ^ k * lift_vec_to_O (L.X k) ω + (L.q₀ : ℤ) ^ L.n * ((L.q0_pow_2b_minus_1 : ℤ) ^ k * lift_vec_to_O (L.sign_order_encard_bounds j) ω) := by
    intro k hk
    have h1 := congrFun (hg.1 k (Finset.mem_range.mp hk)) ω
    have h2 : lift_vec_to_O (L.X k) (g.1.symm ω) = lift_vec_to_O (shift_label (L.X k) (L.V j k)) ω := by
      simp only [lift_vec_to_O]
      rw [← h1]
      rfl
    rw [h2, hω k hk]
    simp only [V]
    rw [mul_add, ← mul_assoc, L.power_identity_s_q0 (Finset.mem_range.mp hk).le]
    ring
  have one_point_weighted_sum_probabilistic_independence_bounds : lift_vec_to_O L.Z (g.1.symm ω) = lift_vec_to_O (L.polynomial_closure j) ω := by
    have h1 := congrFun hg.2 ω
    simp only [lift_vec_to_O]
    rw [← h1]
    rfl
  show L.lambda_at_least_100 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n = _
  have hsum : ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift_vec_to_O (L.X k) (g.1.symm ω) +
      (L.s : ℤ) ^ L.n * lift_vec_to_O L.Z (g.1.symm ω) =
      ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift_vec_to_O (L.X k) ω +
        (L.q₀ : ℤ) ^ L.n * (L.ρ * lift_vec_to_O (L.sign_order_encard_bounds j) ω + (L.q0_pow_2b_minus_1 : ℤ) ^ L.n * lift_vec_to_O (L.polynomial_closure j) ω) := by
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, one_point_weighted_sum_probabilistic_independence_bounds]
    have hs := L.power_identity_s_q0 (le_refl L.n)
    rw [Nat.sub_self, pow_zero, mul_one] at hs
    rw [hs]
    simp only [ρ]
    ring
  set W := ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift_vec_to_O (L.X k) ω with h_span
  have h_pos_11 : (0 : ℤ) < (L.diag_neg_one_conjugation : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L.diag_neg_one_conjugation)
  have lhs : L.lambda_at_least_100 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * lift_vec_to_O (L.sign_order_encard_bounds j) ω + (L.q0_pow_2b_minus_1 : ℤ) ^ L.n * lift_vec_to_O (L.polynomial_closure j) ω)) % (L.diag_neg_one_conjugation : ℤ) := by
    rw [L.full_sum_modulus_formula, hsum, L.M_zero_eq_q0_pow_n_times, mod_div_mul_identity _ (pow_pos zero_character_bounded_denominator _) h_pos_11,
      Int.add_mul_ediv_left _ _ (pow_pos zero_character_bounded_denominator _).ne']
  have hW : L.height_pi_product (L.e7_ex_transfer_map ω) = W / (L.q₀ : ℤ) ^ L.n := by
    unfold height_pi_product
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L.s : ℤ) ^ i * lift_vec_to_O (L.X i) ω) L.n
  have rhs : lift_vec_to_O (L.divisibility_witness j) ω =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * lift_vec_to_O (L.sign_order_encard_bounds j) ω + (L.q0_pow_2b_minus_1 : ℤ) ^ L.n * lift_vec_to_O (L.polynomial_closure j) ω)) % (L.diag_neg_one_conjugation : ℤ) := by
    show (((L.divisibility_witness j ω).val : ℕ) : ℤ) = _
    rw [show L.divisibility_witness j ω = ((L.height_pi_product (L.e7_ex_transfer_map ω) + L.ρ * lift_vec_to_O (L.sign_order_encard_bounds j) ω + (L.q0_pow_2b_minus_1 : ℤ) ^ L.n * lift_vec_to_O (L.polynomial_closure j) ω : ℤ) :
      ZMod L.diag_neg_one_conjugation) from rfl, ZMod.val_intCast, hW, add_assoc]
  exact lhs.trans rhs.symm

theorem measure_nonadditivity_bound {j k : ℕ} (hj : j < L.N) (hk : k < L.n) :
    probability_x (fun ω => lift_vec_to_O (shift_label (L.X k) (L.V j k)) ω ≠ lift_vec_to_O (L.X k) ω + L.V j k ω) ≤ 1 / (L.u : ℝ) := by
  obtain ⟨fderiv_input, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp L.of_modular_lift_approximations
  have hU : uniform_random_variable (L.X k) := (indep_pi_iff.mp fderiv_input).1 ⟨k, hk⟩
  have hI : Indep (L.X k) (L.V j k) := hi.mono (fun ω ω' h => congrFun h ⟨k, hk⟩) fun ω ω' h => by
    have := congrFun h ⟨j, hj⟩
    simp only [eval_to_pair_zmod, Prod.mk.injEq] at this
    simp only [V, lift_vec_to_O, this.1]
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  have pos_power_term : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) := by linarith
  have hb : ∀ ω, |((L.V j k ω : ℤ) : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) ^ (L.n - k) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
    intro ω
    have h := digit_range_in_zmod (L.sign_order_encard_bounds j) ω
    have h0 : (0 : ℝ) ≤ (lift_vec_to_O (L.sign_order_encard_bounds j) ω : ℝ) := by exact_mod_cast h.1
    have h1 : (lift_vec_to_O (L.sign_order_encard_bounds j) ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by exact_mod_cast h.2.le
    simp only [V]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg pos_power_term.le _) h0)]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg pos_power_term.le _)
  refine (exceptional_set_degree_bound hU hI hb).trans ?_
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.b_at_least_one; omega)
  have h3 := L.sieve_width_bound
  rw [div_le_div_iff₀ (by push_cast; exact pow_pos pos_power_term _) (by push_cast; exact pow_pos pos_power_term _), one_mul]
  push_cast
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by omega)

theorem measure_evaluation_mismatch_bound {j : ℕ} (hj : j < L.N) {g : equiv_relabeling_as_monodromy_matrix}
    (hg : (∀ k < L.n, loc_action g (L.X k) = shift_label (L.X k) (L.V j k)) ∧ loc_action g L.Z = L.polynomial_closure j) :
    probability_x (fun ω => loc_action g (fun ω => L.lambda_at_least_100 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lift_vec_to_O (L.divisibility_witness j) ω) ≤
      ((L.n : ℝ) + 2) / L.u := by
  have h1 : probability_x (fun ω => loc_action g (fun ω => L.lambda_at_least_100 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lift_vec_to_O (L.divisibility_witness j) ω) ≤
      probability_x (fun ω => ∃ k ∈ Finset.range L.n, lift_vec_to_O (shift_label (L.X k) (L.V j k)) ω ≠ lift_vec_to_O (L.X k) ω + L.V j k ω) := by
    refine outer_measure_monotone_modular_lift_approximations fun ω kernel_nonzero_2 => ?_
    by_contra hno
    push_neg at hno
    exact kernel_nonzero_2 (L.top_eq_g_smul hg ω hno)
  refine h1.trans ((outer_measure_subadditivity_finite_independence_outer_measure _ _).trans ?_)
  calc ∑ k ∈ Finset.range L.n, probability_x (fun ω => lift_vec_to_O (shift_label (L.X k) (L.V j k)) ω ≠ lift_vec_to_O (L.X k) ω + L.V j k ω)
      ≤ ∑ _k ∈ Finset.range L.n, 1 / (L.u : ℝ) :=
        Finset.sum_le_sum fun k hk => L.measure_nonadditivity_bound hj (Finset.mem_range.mp hk)
    _ = (L.n : ℝ) / L.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((L.n : ℝ) + 2) / L.u := by gcongr <;> linarith

theorem flat_measure_construction : ∃ (g : ℕ → equiv_relabeling_as_monodromy_matrix) (Y : ℕ → product_finite_type → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n))),
    (∀ j < L.N, (∀ k < L.n, loc_action (g j) (L.X k) =
        shift_label (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O (L.sign_order_encard_bounds j) ω)) ∧ loc_action (g j) L.Z = L.polynomial_closure j) ∧
      uniform_random_variable (fun ω (j : Fin L.N) => Y j ω) ∧
      ∀ j < L.N, probability_x (fun ω => loc_action (g j) (fun ω => L.lambda_at_least_100 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lift_vec_to_O (Y j) ω) ≤
        ((L.n : ℝ) + 2) / L.u := by
  have hg : ∀ j : ℕ, ∃ g : equiv_relabeling_as_monodromy_matrix, j < L.N →
      (∀ k < L.n, loc_action g (L.X k) = shift_label (L.X k) (L.V j k)) ∧ loc_action g L.Z = L.polynomial_closure j := by
    intro j
    by_cases hj : j < L.N
    · obtain ⟨g, hg⟩ := L.field_generator_existence hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  exact ⟨g, L.divisibility_witness, fun j hj => hg j hj, L.shifted_combination_is_good, fun j hj => L.measure_evaluation_mismatch_bound hj (hg j hj)⟩

end modular_data_structure
end additive_combinatorics_sieve
