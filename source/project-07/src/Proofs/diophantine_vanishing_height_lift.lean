module
public import Proofs.commuting_derivations_height
public import Proofs.height_log_bounds
public import Proofs.valuation_ring_hom_properties_2
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval curried_module)
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.height_bound_siegel_lemma

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hg, he⟩

private theorem ht_nonneg_derivation_lift_properties_4 (q : ℚ) : 0 ≤ ht q := by
  rw [ht_eq_log_max_num_den_diophantine_approximation_main_6]; exact Real.log_natCast_nonneg _

private theorem mono_exponent_x {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' e e' : ℕ} {J : ℝ} (h : X.valuation_compatibility_state_machine_expansion g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.valuation_compatibility_state_machine_expansion g' e' J := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.valuation_compatibility_state_machine_expansion filtration_data_structure_submodule_filtration_floor_decomposition.size_bound_class filtration_data_structure_submodule_filtration_floor_decomposition.height_bound_embedding_conditions_and_enumeration filtration_data_structure_submodule_filtration_floor_decomposition.height_bound_algebraic_independence at h ⊢
  obtain ⟨hs, hT, group_action_jet_smoothness, hgen⟩ := h
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ J := (Nat.cast_nonneg e).trans group_action_jet_smoothness.1
  have h_g_le_n_3 : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heR : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨⟨hs.indep, hs.base, hs.top, hs.card_le.trans hg, fun j => approximation_monotone_in_degree_approximation_ring_operations (hs.size.1 j) hg,
    fun l => approximation_monotone_in_degree_approximation_ring_operations (hs.size.2.1 l) hg, fun i => approximation_monotone_in_degree_approximation_ring_operations (hs.size.2.2 i) hg⟩,
    ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_g_le_n_3 left_kernel_of_one_minus_eps),
      fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_g_le_n_3 left_kernel_of_one_minus_eps)⟩,
    ⟨heR.trans group_action_jet_smoothness.1, fun k => (mul_le_mul_of_nonneg_right heR (ht_nonneg_derivation_lift_properties_4 _)).trans (group_action_jet_smoothness.2 k)⟩,
    fun f hf => hgen f (approximation_monotone_in_degree_approximation_ring_operations hf he)⟩

private theorem val_aeval_on_A {K : Type} [Field K] (z : valuation_data_diophantine_approximation_framework_2 K ℚ) {N : ℕ} (u : Fin N → K)
    (hu : ∀ l, u l ∈ z.A) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval u P ∈ z.A ∧
      z.val (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun l => z.val (u l)) P := by
  induction P using MvPolynomial.induction_on
  next c =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A c, bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_sends_integers_to_integers z c⟩
  next p q hp hq =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by
      rw [bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.add_preserves_val z hp.1 hq.1, hp.2, hq.2]⟩
  next p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu n), by
      rw [bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hp.1 (hu n), hp.2]⟩

private theorem denominator_clearing_bound_derivation_lift_properties {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (q : Fin N → ℚ) (d : ℕ) (B : ℝ)
    (hd : P.totalDegree ≤ d) (hq : ∀ n, ht (q n) ≤ B) :
    is_integer_bounded_by ((∏ n, ((q n).den : ℚ) ^ d) * MvPolynomial.aeval q P)
      ((∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * Real.exp B ^ (N * d)) := by
  classical
  have hsum : MvPolynomial.aeval q P = ∑ α ∈ P.support, (P.coeff α : ℚ) * ∏ n, q n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine is_integer_bounded_by.finsum_x P.support
    (fun α => (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n))
    (fun α => ((P.coeff α).natAbs : ℝ) * Real.exp B ^ (N * d)) fun α hα => ?_
  have h_alpha_snd : ∀ n, α n ≤ d := fun n => (MvPolynomial.monomial_le_degreeOf n hα).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ n).trans hd)
  have hsplit : (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n) =
      (P.coeff α : ℚ) * ∏ n, (((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n) := by
    have h : ∀ n, ((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n =
        ((q n).den : ℚ) ^ d * q n ^ α n := by
      intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (h_alpha_snd n)]
    simp_rw [h, Finset.prod_mul_distrib]
    ring
  have exp_nilpotent_intertiner : Real.exp B ^ (N * d) = ∏ n : Fin N, (Real.exp B ^ (d - α n) * Real.exp B ^ α n) := by
    rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (h_alpha_snd n), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
  rw [hsplit, exp_nilpotent_intertiner]
  refine is_integer_bounded_by.mul ⟨P.coeff α, rfl, by rw [Nat.cast_natAbs, Int.cast_abs]⟩
    (is_integer_bounded_by.finset_prod_x _ _ _ fun n _ => ?_)
  exact (((is_integer_bounded_by.natCast _).mono ((den_le_exp_ht _).trans (Real.exp_le_exp.2 (hq n)))).pow _).mul
    (((den_mul_rat_is_integer_bounded _).mono (Real.exp_le_exp.2 (hq n))).pow _)

private theorem inf_step_bound {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G' g ∧
    g + 1 + G (g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g +
      g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g)) ≤ G' g ∧
    G (G g) ≤ G' g := by
  have h := hL.1
  have e1 : g + 1 ≤ G^[1] g := h.lower_tail_sup g
  have h_finrank_sum_eq : G g ≤ G^[1] g := le_rfl
  have g1 : g ≤ G^[1] g := h.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g
  have c1 : G (G g) ≤ G^[2] g := le_rfl
  have e2 : G g * g ≤ G^[2] g := h.entropy_subadditive h_finrank_sum_eq g1
  have matrix_divisibility_implies_subspace_preservation : g + 1 + G g * g ≤ G^[3] g := h.c_plus_8_le_C (h.up (j := 2) e1 (by norm_num)) e2
  have galois_division_valuation : G g * (g + 1 + G g * g) ≤ G^[4] g := h.entropy_subadditive (h.up (j := 3) h_finrank_sum_eq (by norm_num)) matrix_divisibility_implies_subspace_preservation
  have transfer_integral_closure : G g * (g + 1 + G g * g) * G (G g) ≤ G^[5] g :=
    h.entropy_subadditive galois_division_valuation (h.up (j := 4) c1 (by norm_num))
  have iterate_grow_lower_bound : 2 ≤ G^[5] g := by have := h.sum_le_iterate_bound 5 g; omega
  have galois_analytic_div : G g * (g + 1 + G g * g) * G (G g) + 2 ≤ G^[6] g := h.c_plus_8_le_C transfer_integral_closure iterate_grow_lower_bound
  have p2 : (g + 1) ^ g ≤ G^[2] g := h.two_pow_q_le_C e1 g1
  have ackermann_7_realization : (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[7] g :=
    h.entropy_subadditive galois_analytic_div (h.up (j := 6) p2 (by norm_num))
  have h_iterate_bound_3 : g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g) ≤ G^[8] g :=
    h.entropy_subadditive (h.up (j := 7) g1 (by norm_num)) ackermann_7_realization
  have s2 : g + (g + 1) ≤ G^[2] g := h.c_plus_8_le_C g1 e1
  have h_combined_bound : g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[8] g :=
    h.c_plus_8_le_C (h.up (j := 7) s2 (by norm_num)) ackermann_7_realization
  have h_shift_result := h.c_plus_8_le_C h_combined_bound h_iterate_bound_3
  have nine_le_witness := h.iterate_bound_apply_g h_shift_result
  have c_coeff := h.c_plus_8_le_C (h.up (j := 10) e1 (by norm_num)) nine_le_witness
  exact ⟨hL.le ackermann_7_realization (by norm_num), hL.le c_coeff (by norm_num), hL.le c1 (by norm_num)⟩

theorem diophantine_vanishing_from_dual_and_height : lift_preserves_derivation_lift_properties_4 := by
  intro G G' hL values bounded_length_list_set degree g
  classical
  obtain ⟨h_alg_map_mem, hbG, power_series_homogenized_eval⟩ := inf_step_bound hL g
  have hmono : Monotone G := hL.1.1
  set c1 : ℕ := G (G g) with hc1
  set matrix_divisibility_implies_subspace_preservation : ℕ := g + 1 + G g * g with hc3
  set matrix_entries_in_subalgebra_galois_analytic_approximation : ℕ := G g * matrix_divisibility_implies_subspace_preservation * c1 with m_le_threshold
  set k : ℕ := (matrix_entries_in_subalgebra_galois_analytic_approximation + 2) * (g + 1) ^ g with hk
  set rank_bound_condition_rank_bound_group_action : ℕ := G (g + (g + 1) + k + g * k) with approx_comap_prop
  have transition_matrix_existence : 0 < k := by positivity
  refine ⟨k, h_alg_map_mem, transition_matrix_existence, fun X r v i J h_val_compat_2 h_generic hcomm => ?_⟩
  have hr : X.size_bound_class g ∧ X.height_bound_embedding_conditions_and_enumeration g J ∧ X.height_bound_algebraic_independence (G' g) J ∧ exponent_bound_membership (G' g) X.y X.z := h_val_compat_2
  have log_height_upper_bound_height_bounds_and_monotonicity : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hr.1
  have left_kernel_of_one_minus_eps : ((G' g : ℕ) : ℝ) ≤ J := hr.2.2.1.1
  have j_squared_eq_neg_one : 0 ≤ J := (Nat.cast_nonneg _).trans left_kernel_of_one_minus_eps
  have place_log_norm_eq : r ≤ g := by
    have h1 := (bounded_length_list_set X g (Fin r) v hr.1 h_generic).1
    have h2 := log_height_upper_bound_height_bounds_and_monotonicity.card_le
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨N, u, hN, hu, hP⟩ := degree X r g v hr.1 h_generic
  have h_val_compat : X.valuation_compatibility_state_machine_expansion (G g) (G (G g)) J := mono_exponent_x h_val_compat_2 (hL.1.lower_tail_sup g).le power_series_homogenized_eval
  have h_span_relation_cone : exponent_bound_membership (G (G g)) X.y X.z := h_val_compat.2.2.2
  have complex_sign_to_zmod2 : ∀ l, u l ∈ X.z.A ∧ ht (X.z.val (u l)) ≤ (c1 : ℝ) * J := fun l =>
    ⟨h_span_relation_cone (u l) (approximation_monotone_in_degree_approximation_ring_operations (hu l) (hL.1.lower_tail_sup _).le),
      ((values X (G g) J).2 h_val_compat (u l) (hu l)).2.1⟩
  let x : (Fin r → Fin (g * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, fiber_card p.2 j = e j then
      product_eval (v ∘ h.choose.2) (curried_module (X.T ∘ i) b) else 0
  have hx : ∀ m < g * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b,
      product_eval (v ∘ a) (curried_module (X.T ∘ i) b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (g * k) := fun j => ⟨fiber_card a j, (count_scaled a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, fiber_card p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = product_eval (v ∘ h.choose.2) (curried_module (X.T ∘ i) b) := by
      simp only [x, dite_eq_left h]
    rw [hxe, commuting_derivations_equal_count_implies_equal_product v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hPx : ∀ e b, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ matrix_divisibility_implies_subspace_preservation * k ∧
      ∑ α ∈ P.support, (P.coeff α).natAbs ≤ 2 ^ rank_bound_condition_rank_bound_group_action ∧ MvPolynomial.aeval u P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, fiber_card p.2 j = e j
    · obtain ⟨P, h_divides, hPb, hPe⟩ := hP (r + 1) k h.choose.1 i h.choose.2 b
      have hm : (h.choose.1 : ℕ) < g * k := h.choose.1.2
      refine ⟨P, h_divides.trans ?_, hPb.2.trans (Nat.pow_le_pow_right two_pos (hmono ?_)), ?_⟩
      · calc (r + 1) * k + G g * (h.choose.1 : ℕ) ≤ (g + 1) * k + G g * (g * k) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hm.le)
          _ = matrix_divisibility_implies_subspace_preservation * k := by rw [hc3]; ring_nf
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (by omega) g) k) hm.le
      · rw [hPe]; simp only [x, dite_eq_left h]
    · exact ⟨0, by simp, by simp, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P h_divides hPc hPe using hPx
  set Δ : ℚ := ∏ l, ((X.z.val (u l)).den : ℚ) ^ (matrix_divisibility_implies_subspace_preservation * k) with hΔ
  have h_ne_zero_right : Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Rat.den_nz _))
  have hvx : ∀ e b, X.z.val (x e b) = MvPolynomial.aeval (fun l => X.z.val (u l)) (P e b) :=
    fun e b => by rw [← hPe e b]; exact (val_aeval_on_A X.z u (fun l => (complex_sign_to_zmod2 l).1) (P e b)).2
  set B : ℝ := rank_bound_condition_rank_bound_group_action + matrix_entries_in_subalgebra_galois_analytic_approximation * k * J with hB
  have hB0 : 0 ≤ B := by positivity
  have hentry : ∀ e b, is_integer_bounded_by (Δ * X.z.val (x e b)) (Real.exp B) := by
    intro e b
    rw [hvx]
    refine (denominator_clearing_bound_derivation_lift_properties (P e b) _ (matrix_divisibility_implies_subspace_preservation * k) (c1 * J) (h_divides e b) fun l => (complex_sign_to_zmod2 l).2).mono ?_
    have hc : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ Real.exp rank_bound_condition_rank_bound_group_action := by
      have h1 : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ (2 : ℝ) ^ rank_bound_condition_rank_bound_group_action := by
        exact_mod_cast hPc e b
      refine h1.trans ?_
      calc (2 : ℝ) ^ rank_bound_condition_rank_bound_group_action ≤ Real.exp 1 ^ rank_bound_condition_rank_bound_group_action :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
        _ = Real.exp rank_bound_condition_rank_bound_group_action := by rw [← Real.exp_nat_mul, mul_one]
    have he : Real.exp (c1 * J) ^ (N * (matrix_divisibility_implies_subspace_preservation * k)) ≤ Real.exp (matrix_entries_in_subalgebra_galois_analytic_approximation * k * J) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h_reduction_bound : (N : ℝ) ≤ G g := by exact_mod_cast hN
      have h0 : 0 ≤ (matrix_divisibility_implies_subspace_preservation : ℝ) * k * (c1 * J) := by positivity
      rw [m_le_threshold]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h_reduction_bound h0]
    calc _ ≤ Real.exp rank_bound_condition_rank_bound_group_action * Real.exp (matrix_entries_in_subalgebra_galois_analytic_approximation * k * J) :=
          mul_le_mul hc he (by positivity) (by positivity)
      _ = Real.exp B := by rw [← Real.exp_add]
  let M : Matrix (Fin r → Fin (g * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hentry e b).choose
  have scaled_torsion_identity : ∀ e b, (M e b : ℚ) = Δ * X.z.val (x e b) := fun e b => (hentry e b).choose_spec.1
  have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B := fun e b => (hentry e b).choose_spec.2
  have logHeight_nat_bound : (matrix_entries_in_subalgebra_galois_analytic_approximation + 2) * (g * k) ^ r ≤ k ^ (r + 1) := by
    have hg : g ^ r ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (Nat.le_succ g) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos g) place_log_norm_eq)
    calc (matrix_entries_in_subalgebra_galois_analytic_approximation + 2) * (g * k) ^ r = (matrix_entries_in_subalgebra_galois_analytic_approximation + 2) * g ^ r * k ^ r := by ring_nf
      _ ≤ (matrix_entries_in_subalgebra_galois_analytic_approximation + 2) * (g + 1) ^ g * k ^ r := Nat.mul_le_mul_right _     (Nat.mul_le_mul_left _ hg)
      _ = k ^ (r + 1) := by rw [hk]; ring_nf
  have card_fin_arrow : Fintype.card (Fin r → Fin (g * k)) = (g * k) ^ r := by simp
  have w_card_bound : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  have hlt : (g * k) ^ r < k ^ (r + 1) := by
    have : 0 < k ^ (r + 1) := pow_pos transition_matrix_existence _
    rcases Nat.eq_zero_or_pos ((g * k) ^ r) with h0 | h0
    · omega
    · nlinarith [Nat.zero_le (matrix_entries_in_subalgebra_galois_analytic_approximation * (g * k) ^ r)]
  have hsize : (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B) ≤
      (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) := by
    have main_result_ref : ((matrix_entries_in_subalgebra_galois_analytic_approximation : ℝ) + 2) * (((g * k) ^ r : ℕ) : ℝ) ≤ ((k ^ (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast logHeight_nat_bound
    have r_nonneg : (0 : ℝ) ≤ (((g * k) ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast transition_matrix_existence
    have nonvanishing_log_representation : Real.log ((k ^ (r + 1) : ℕ) : ℝ) ≤ (g + 1) * k := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.succ_le_succ place_log_norm_eq
      have h3 : 0 ≤ Real.log k := Real.log_nonneg from_membership
      have h4 : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul h2 h1 h3 (by positivity)]
    have g_plus_rank_le_j : (g : ℝ) + 1 + rank_bound_condition_rank_bound_group_action ≤ J := by
      have : ((g + 1 + rank_bound_condition_rank_bound_group_action : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hbG
      push_cast at this
      linarith
    have h_inv_k_le_h_j : 0 ≤ (k : ℝ) * J := by positivity
    have h_tower_growth_bound : (0 : ℝ) ≤ rank_bound_condition_rank_bound_group_action := Nat.cast_nonneg _
    have first_map_eq : ((g : ℝ) + 1) * k + rank_bound_condition_rank_bound_group_action ≤ k * J := by
      nlinarith [mul_le_mul_of_nonneg_left g_plus_rank_le_j (by positivity : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_right from_membership h_tower_growth_bound]
    have hL' : Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B ≤ ((matrix_entries_in_subalgebra_galois_analytic_approximation : ℝ) + 1) * (k * J) := by
      rw [hB]; nlinarith
    calc (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B)
        ≤ (((g * k) ^ r : ℕ) : ℝ) * (((matrix_entries_in_subalgebra_galois_analytic_approximation : ℝ) + 1) * (k * J)) := mul_le_mul_of_nonneg_left hL' r_nonneg
      _ = ((matrix_entries_in_subalgebra_galois_analytic_approximation : ℝ) + 1) * (((g * k) ^ r : ℕ) : ℝ) * (k * J) := by ring_nf
      _ ≤ (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) :=
          mul_le_mul_of_nonneg_right (by linarith) h_inv_k_le_h_j
  obtain ⟨t, height_of_finite_family_nonneg, m_eq_n_mul_two_t, product_valuation_bound_relation_valuation_construction⟩ := siegel_lemma M B (k * J) hB0 hMb
    (by rw [card_fin_arrow, w_card_bound]; exact hlt) (by rw [card_fin_arrow, w_card_bound]; exact hsize)
  refine ⟨fun b => (t b : ℚ), fun h => height_of_finite_family_nonneg (funext fun b => by have := congrFun h b; simpa using this), ?_, ?_⟩
  · intro w b
    cases w with
    | none => simpa [weighted_norm_adelic_transcendence_setup, bound] using product_valuation_bound_relation_valuation_construction b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (t b)
      simp only [weighted_norm_adelic_transcendence_setup, bound, Option.elim]
      exact_mod_cast this
  · intro m hm a
    obtain ⟨e, he⟩ := hx m hm a
    have h := congrFun m_eq_n_mul_two_t e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Δ * ∑ b, (t b : ℚ) * X.z.val (x e b) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * t b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [scaled_torsion_identity]
      ring_nf
    rw [show (∑ b, (t b : ℚ) * X.z.val (product_eval (v ∘ a) (curried_module (X.T ∘ i) b))) =
        ∑ b, (t b : ℚ) * X.z.val (x e b) from Finset.sum_congr rfl fun b _ => by rw [he b]]
    exact (mul_eq_zero.1 h').resolve_left h_ne_zero_right

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
