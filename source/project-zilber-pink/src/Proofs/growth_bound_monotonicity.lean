import Proofs.rational_bounded_decomposition
import Proofs.quadratic_form_bounded_approx
import Proofs.group_action_invariance_2
import Proofs.ackermann_bound_monotonicity
import Proofs.group_action_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness
open Matrix almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (triplet_structure lift_matrix_invariance approx_mod_integer)
open approximation_growth_bounds (growth_param_conditions E Le bounded_degree_cut approximate_function le_one_of_le_enum up le_R_implies_le_E E_geq_R_monotone_lower_bound)
open approximation_growth_bounds.U (A)

theorem bounded_finiteness_of_irreducible_components.mono {n : ℕ} {L : structure_alt_jac n} {J Γ} {C C' : ℕ → ℕ} (h : bounded_finiteness_of_irreducible_components L J Γ C) (l : ∀ δ, C δ ≤ C' δ) : bounded_finiteness_of_irreducible_components L J Γ C' :=
  fun V v => ⟨(h V v).1, fun δ c => let ⟨a, b, d⟩ := (h V v).2 δ c
    ⟨a, b.trans (l δ), fun W w => let ⟨Z, ⟨T, t1, t2⟩, z⟩ := d W w
      ⟨Z, ⟨T, fun f m => (t1 f m).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t2⟩, z⟩⟩⟩
theorem witt_congruence_pair.mono {D : data_bundle_almost_complex_lattice_automorphic} {R R' : ℕ} (h : witt_congruence_pair D R) (l : R ≤ R') : witt_congruence_pair D R' :=
  ⟨h.1.mono l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩,
    h.2.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 l)⟩⟩
theorem mono_monotonicity_growth_bounds_2 {n g m R R' : ℕ} {L : structure_alt_jac n} {J} {c : automorphic_forms_lie_algebra.group_action_separation_structure L J g m} (h : coefficients_bounded_by_fast_growing_bounds_algebraic c R) (l : R ≤ R') : coefficients_bounded_by_fast_growing_bounds_algebraic c R' :=
  ⟨h.1.trans l, h.2.1.trans l, fun i a b => bounded_monotone_monotonicity_growth_bounds (h.2.2.1 i a b) l, fun i a b => bounded_monotone_monotonicity_growth_bounds (h.2.2.2 i a b) l⟩
theorem property_R_monotone_with_params {n R R' : ℕ} {L : structure_alt_jac n} {J Γ} (h : witt_eval2_map_commute L J Γ R) (l : R ≤ R') : witt_eval2_map_commute L J Γ R' :=
  ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem theta_specialization {κ : Type} {a b : ℕ} {P : MvPolynomial κ ℂ} (h : approximation_growth_bounds.complex_structure_matrix Set.univ a P) (l : a ≤ b) : approximation_growth_bounds.complex_structure_matrix Set.univ b P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem a_E_j_commute {m x k a : ℕ} (pair_set_bounded_dependence_structure : growth_param_conditions x) (h : A m x k a) (j : ℕ) : A m x (k + 2 * j) (E j a) := by
  induction j with
  | zero => rwa [approximation_growth_bounds.E_zero_equals_identity]
  | succ j ih => rw [add_comm j, ← approximation_growth_bounds.E_add_cancel, mul_add, add_comm (2 * 1), ← add_assoc]; exact ih.A_succ2_E1 pair_set_bounded_dependence_structure
theorem A_triple_iterated_Ackermann (M y : ℕ) (b : growth_param_conditions y) (l : M ≤ y) (n : ℕ) : A 3 y (3 * n) ((fun δ => ack 8 (δ + M + 3))^[n] y) := by
  induction n with
  | zero => exact A.le_of_le_R le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (A.submodule_of_sub b (Le.add (Le.add (Le.le_of_le_R ih) (Le.le_of_le_R (A.le_of_le_R l))) Le.rational_num_bound)).A_succ_ack_step
theorem fin (x : ℕ) : ack 10 (x + 65536 + 400) ≤ ack 12 (x + 1) := by
  have a : x + 12 ≤ ack 12 x := (add_comm x 12).trans_le (add_lt_ack 12 x).le
  refine le_trans ?_ ((ack_le_ack (le_refl 11) a).trans_eq (ack_succ_succ 11 x).symm)
  refine approximation_growth_bounds.U.ackermann_monotone_step 10 (y := x + 11) (le_trans ?_ (approximation_growth_bounds.U.ackermann_monotone_step 10 (y := x + 10) (add_lt_ack _ _).le))
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 10 by norm_num) le_rfl)
  have := Nat.lt_two_pow_self (n := x)
  rw [ack_three, show 10 + 1 + (x + 10) + 3 = x + 24 by ring, pow_add]
  omega
theorem rational_num_bound {s g R M N q b Δ R' δ : ℕ} (g1 : g ≤ E 8 (s + 65536)) (r : R = E 8 (s + 65536) + E 20 (approximation_growth_bounds.tag_of g)) (m : M ≤ E 21 R) (n : N ≤ M)
    (q_bracket_bound : q ≤ R) (bound_iterated : b ≤ E 1 M) (d : Δ ≤ E 60 R) (r' : R' ≤ E 60 R) :
    E 1 (2 * q * b * ((fun δ => ack 8 (δ + M + 3))^[g ^ 2 + 2] (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) ^ (g ^ 2 + 2) + 4 ^ g) + R') ≤
      ack 12 (δ + s + 1) := by
  refine le_trans ?_ (fin (δ + s))
  have pair_set_bounded_dependence_structure : growth_param_conditions (δ + s + 65536) := Nat.le_add_left _ _
  have a0 : A 4 (δ + s + 65536) 16 (E 8 (s + 65536)) := a_E_j_commute pair_set_bounded_dependence_structure (A.le_of_le_R (k := 0) (by omega)) 8
  have component_x : A 4 (δ + s + 65536) 16 g := g1.trans a0
  have a1 : A 4 (δ + s + 65536) 21 (approximation_growth_bounds.tag_of g) := A.submodule_of_sub pair_set_bounded_dependence_structure (Le.le_factorial (Le.le_of_le_R (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R component_x) Le.rational_num_bound)).A_succ_ack_step))
  have a2 : A 4 (δ + s + 65536) 63 R := r.trans_le (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R a0.mono) (Le.le_of_le_R (a_E_j_commute pair_set_bounded_dependence_structure a1 20))))
  have a3 : A 4 (δ + s + 65536) 183 (E 60 R) := a_E_j_commute pair_set_bounded_dependence_structure a2 60
  have am : A 4 (δ + s + 65536) 183 M := (up m).trans a3
  have ad_orthogonality : A 4 (δ + s + 65536) 185 b := bound_iterated.trans (am.A_succ2_E1 pair_set_bounded_dependence_structure)
  have a_le_t_minus_invR_times_J_with_Q : A 4 (δ + s + 65536) 186 (ack 8 (Δ + M + 3)) := (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.le_of_le_R (d.trans a3)) (Le.le_of_le_R am)) Le.rational_num_bound)).A_succ_ack_step
  have ackermann_bound_by_A : A 4 (δ + s + 65536) 187 (E 1 (δ + R')) := (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R (A.le_of_le_R (by omega))) (Le.le_of_le_R (r'.trans a3)))).A_succ2_E1 pair_set_bounded_dependence_structure
  have l : M + 65536 ≤ ack 8 (Δ + M + 3) := by
    refine le_trans ?_ (approximation_growth_bounds.U.ackermann_monotone_step 7 (y := Δ + M + 2) (approximation_growth_bounds.U.ackermann_monotone_step 7 (y := Δ + M + 1) (add_lt_ack _ _).le))
    refine le_trans ?_ (ack_le_ack (show 3 ≤ 7 by norm_num) (add_lt_ack _ _).le)
    have := Nat.lt_two_pow_self (n := Δ + M)
    rw [ack_three, show 7 + (7 + 1 + (Δ + M + 1)) + 3 = Δ + M + 19 by ring, pow_add _ _ 19]
    omega
  have iterate_ack_four_le_ack_six : A 4 (δ + s + 65536) 189 (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) := A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.mul (Le.le_of_le_R
    (d.trans a3.mono)) (Le.mul (Le.mul Le.rational_num_bound (Le.le_of_le_R ad_orthogonality.mono)) (Le.le_of_le_R ackermann_bound_by_A))) (Le.le_of_le_R a_le_t_minus_invR_times_J_with_Q.mono))
  have i := A_triple_iterated_Ackermann M (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) (le_trans (by omega) (l.trans (Nat.le_add_left _ _)))
    (le_trans (by omega) (l.trans (Nat.le_add_left _ _))) (g ^ 2 + 2)
  have gg : ∀ k j, Le (j + 3) (ack (4 + 6) (δ + s + 65536 + (16 + k))) (g ^ 2 + 2) := fun k j =>
    Le.add (Le.pow (Le.le_of_le_R (component_x.mono (Nat.le_add_right _ _))) Le.rational_num_bound) Le.rational_num_bound
  have a7 := i.trans (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R iterate_ack_four_le_ack_six) (Le.mul Le.rational_num_bound (gg 173 _)))).A_succ_ack_step
  exact ((A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.mul (Le.mul (Le.mul Le.rational_num_bound (Le.le_of_le_R (q_bracket_bound.trans a2.mono))) (Le.le_of_le_R ad_orthogonality.mono)) (Le.add (Le.pow (Le.le_of_le_R a7)
    (gg 176 _)) (Le.pow Le.rational_num_bound (Le.le_of_le_R component_x.mono)))) (Le.le_of_le_R (r'.trans a3.mono)))).A_succ2_E1 pair_set_bounded_dependence_structure).mono

theorem top (pt : automorphic_forms_lie_algebra.hodge_locus_property) (on : automorphic_forms_lie_algebra.local_trivialization_exists) : goal_g := fun bounded_search_existence bal cocycle_image_convex den sep witt_ideal B_holds mul subset_zero_set_bound zero_set_implies_polynomial_factorization_monotonicity_growth_bounds_3 fib h_search_param few_optimal_unfold main_convergence_proved dim_implies_structural_property fintype_index good existence_of_bounded_coefficients_bounded_approximation_properties_3
    n L J₀ Γ s g₀ m₀ c₀ h₀ h₁ h₂ h₃ h₄ => by
  let D : data_bundle_almost_complex_lattice_automorphic := ⟨n, L, J₀, h₀⟩
  have n0 : witt_congruence_pair D (s + 65536) := ⟨Nat.le_add_left _ _, ⟨h₁.1.trans (Nat.le_add_right _ _), fun i j k => (h₁.2 i j k).trans
    (Nat.cast_le.2 (Nat.le_add_right _ _))⟩, h₄.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩⟩
  obtain ⟨g, m, c, q, q0, q_bracket_bound, cs, reindex_family_via_equiv_structure_transfer_via_reindexing⟩ := bal D g₀ m₀ c₀ _ n0 (mono_monotonicity_growth_bounds_2 h₃ (Nat.le_add_right _ _))
  obtain ⟨y, u, tr, -⟩ := bounded_search_existence D _ n0
  choose! τ p_lifts_to_ring using on g _ m _ _ c D.mem
  obtain ⟨R, hR⟩ : ∃ R, R = E 8 (s + 65536) + E 20 (approximation_growth_bounds.tag_of g) := ⟨_, rfl⟩
  have r1 : E 8 (s + 65536) ≤ R := (Nat.le_add_right _ _).trans_eq hR.symm
  have r2 : E 20 (approximation_growth_bounds.tag_of g) ≤ R := (Nat.le_add_left _ _).trans_eq hR.symm
  have n1 := n0.mono ((E_geq_R_monotone_lower_bound 8 _).trans r1)
  have b := n1.1
  have c1 := mono_monotonicity_growth_bounds_2 cs r1
  have g_at_base := good g _ (Nat.factorial_pos _) dvd_rfl
  have ad_scaling_real_extended : (0 : ℝ) < 1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g := one_div_pos.2 (by exact_mod_cast matrix_quadratic_form_bounds.N.positivity_siegel_theta_bound_2 g)
  have integrality_conditions_main : (1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g : ℝ)⁻¹ ≤ R := by rw [one_div, inv_inv]; exact_mod_cast g_at_base.red.2.2.trans r2
  have gamma_existence_2 : ∀ k, bounded_inverse_approximation g (E k R) := fun k => ⟨_, ad_scaling_real_extended, approximation_growth_bounds.le_R_implies_le_E_real k integrality_conditions_main, fun σ h => (g_at_base.red.1 σ h).imp fun _ => g_at_base.red.2.1 _⟩
  obtain ⟨B, bound_iterated, matrix_map_subtype⟩ := cocycle_image_convex D g m c R n1 c1 q τ q0 reindex_family_via_equiv_structure_transfer_via_reindexing p_lifts_to_ring
  obtain ⟨N₀, d1, d2⟩ := den D g m c R n1 c1
  obtain ⟨N, triangular_action_conditions, height_bound_implications, sp⟩ := sep D g m c R n1 c1 (approximation_growth_bounds.E_zero_equals_identity R ▸ gamma_existence_2 0) τ p_lifts_to_ring
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N * approximation_growth_bounds.tag_of g := ⟨_, rfl⟩
  have M0 : 0 < M := (Nat.mul_pos (Nat.mul_pos three_pos triangular_action_conditions) (Nat.factorial_pos _)).trans_eq hM.symm
  have good_point_struct : M ≤ E 21 R := hM.trans_le (approximate_function b (.mul (.mul .rational_num_bound (.le_of_le_R height_bound_implications)) (.le_of_le_R (le_R_implies_le_E _ ((E_geq_R_monotone_lower_bound 20 _).trans r2)))))
  have M2 : ∀ k, E k M ≤ E (k + 21) R := fun k => (approximation_growth_bounds.E_monotone k good_point_struct).trans_eq (approximation_growth_bounds.E_add_cancel _ _ _)
  have product_height : approximation_growth_bounds.tag_of g ∣ M := by rw [hM]; exact dvd_mul_left _ _
  obtain ⟨bM, ceil_ratio_k⟩ := approximation_growth_bounds.U.divides_implies_bound M0 product_height
  obtain ⟨lv, complex_analytic_bound, twist_map⟩ := few_optimal_unfold g M M0 product_height
  obtain ⟨graded_alg_hom_iterated, cg⟩ := mul g M _ lv.1
  obtain ⟨𝒥, coefficient_true_branch⟩ := B_holds D g _ τ B q y u matrix_map_subtype tr
  have fx : ∀ v : vec_2 D.n ℝ, W.over_morphism_component_properties 1 *ᵥ v = v := fun v => by rw [show W.over_morphism_component_properties 1 = 1 from almost_complex_lattice_automorphic.L.coe_matrix_one, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (gl_int D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ lift_matrix_invariance g M, gamma_delta_compatibility τ γ δ :=
    ⟨(matrix_determinant_diophantine_approximation.R.e7_structure matrix_map_subtype 1 ⊓ (lift_matrix_invariance g M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have lm : transfer_structure_linear_algebra_transfer τ M Λ := ⟨hΛ, fun δ d x hx x' hx' e => by
    have dvd_map : (N : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact ((dvd_mul_left N 3).mul_right _).mul_left 2)
    obtain k | k := (good g M M0 product_height).base.gamma_component_divisibility δ d
    · exact sp δ (fun i j => dvd_map.trans (k i j)) x hx x' hx' e
    have star_pair_index := fun x hx => automorphic_forms.Top.group_action_neg_invariant_group_action_lie_algebra matrix_quadratic_form_bounds.helper_lemma δ (p_lifts_to_ring x hx).1.1
    obtain ⟨γ, t⟩ := sp ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => dvd_map.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (star_pair_index x hx).symm)
    exact ⟨γ, t.1, fun x hx => (t.2 x hx).trans (star_pair_index x hx)⟩⟩
  have i_two_ge_one := witt_ideal D g _ τ B q (2 * M ^ 2) (E 22 R) Λ (n1.mono (E_geq_R_monotone_lower_bound _ _)) matrix_map_subtype (gamma_existence_2 22) (le_R_implies_le_E _ c1.1) (up bound_iterated) (le_R_implies_le_E _ (q_bracket_bound.trans r1))
    (by positivity) (approximate_function b (.mul .rational_num_bound (.pow (.le_of_le_R good_point_struct) .rational_num_bound))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => matrix_determinant_diophantine_approximation.R.gamma_in_level3_implies_L_property k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩
  have ad := automorphic_forms_lie_algebra.B.good_filter matrix_quadratic_form_bounds.gl_secondary_theorem (p_lifts_to_ring _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  obtain ⟨⟨Z, integer_matrix_one, total_scale⟩, up'⟩ := h_search_param g M _ _ _ lv ad (fib g M _ _ (E 44 R) N₀ _ _ (good g M M0 product_height) complex_analytic_bound (up (M2 20)) (M2 23)
    ((existence_of_bounded_coefficients_bounded_approximation_properties_3 g _ R b c1.1 ad_scaling_real_extended integrality_conditions_main).mono (approximation_growth_bounds.le_E_up_real le_rfl)) ad d2 (up d1))
  rw [approximation_growth_bounds.E_add_cancel] at i_two_ge_one integer_matrix_one up'
  have index_three : 0 < 8 * M ^ 2 * (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)).factorial := by positivity
  have k_leq_R_bound : 8 * M ^ 2 * (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)).factorial ≤ E 1 M := le_one_of_le_enum bM (.mul (.mul .rational_num_bound (.pow (.le_of_le_R le_rfl) .rational_num_bound))
    (.le_factorial (.Le_antitone (by simp) (.pow (.le_of_le_R le_rfl) (.add (.le_of_le_R ceil_ratio_k) (.le_of_le_R ceil_ratio_k))))))
  have ev : Even (8 * M ^ 2 * (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)).factorial = β at graded_alg_hom_iterated index_three k_leq_R_bound ev
  have cm : Monotone fun δ => ack 8 (δ + M + 3) := fun _ _ h => ack_le_ack le_rfl (by omega)
  have am : Monotone fun k => E (2 + 44) R * (2 * β * k) + ack 8 (E (2 + 44) R + M + 3) := fun _ _ h => by beta_reduce; gcongr
  have sum_bounded_by_next_growth : 3 ∣ M := by rw [hM]; exact (dvd_mul_right 3 N).mul_right _
  refine bounded_finiteness_of_irreducible_components.mono (fintype_index D Λ Γ _ _ (b.E _) i_two_ge_one (property_R_monotone_with_params h₂ (le_R_implies_le_E _ ((Nat.le_add_right _ _).trans ((E_geq_R_monotone_lower_bound 8 _).trans r1)))) ?_
    (dim_implies_structural_property D g m c τ M Λ _ (fun ω => 2 * q * β * (ω + 4 ^ g)) _ p_lifts_to_ring lv lm am
      (fun x => (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (subset_zero_set_bound D g m c τ M _ Λ _ β 𝒥 p_lifts_to_ring lv.1 sum_bounded_by_next_growth lm (by omega) index_three ev graded_alg_hom_iterated coefficient_true_branch) (fun k f h => ?_) fun δ V v o =>
        main_convergence_proved g M _ _ _ V lv cm (fun x => le_trans (by omega) (lt_ack_right 8 _).le) twist_map total_scale.1 (((twist_map _ Z integer_matrix_one).2.2 _ total_scale).imp fun _ k =>
          ⟨fun P p => theta_specialization (k.1 P p) (Nat.le_add_left _ _), k.2⟩) v o))
    fun δ => rational_num_bound cs.1 hR good_point_struct le_rfl (q_bracket_bound.trans r1) k_leq_R_bound (up le_rfl) (up le_rfl)
  · exact fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (cm.iterate _ (am h)) _) _)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := zero_set_implies_polynomial_factorization_monotonicity_growth_bounds_3 D g m c τ M _ Λ _ β 𝒥 p_lifts_to_ring lv.1 sum_bounded_by_next_growth lm (by omega) index_three ev graded_alg_hom_iterated coefficient_true_branch k f h
  have e : τ '' int_to_real_matrix_map D f = {σ ∈ matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod | w σ = 0} := Set.ext fun σ => ⟨by
    rintro ⟨x, hx, rfl⟩
    exact ⟨(p_lifts_to_ring x hx.1).1, (w_of_WEx_identity x hx.1).2 hx⟩, fun ⟨h1, h2⟩ => by
      obtain ⟨x, hx, o⟩ := pt g _ m _ _ c D.mem σ h1
      obtain rfl : τ x = σ := (matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 (p_lifts_to_ring x hx).1.1 h1.1 ((p_lifts_to_ring x hx).2.trans o.2.symm)
      exact ⟨x, (w_of_WEx_identity x hx).1 h2, rfl⟩⟩
  rw [e]
  exact ⟨(up' _ w w_of_EE_identity).1, fun Y one_le_y_x y2 h_zero_set_cover => ((up' _ w w_of_EE_identity).2 Y one_le_y_x y2 h_zero_set_cover).imp fun _ k => ⟨theta_specialization k.1 (Nat.le_add_right _ _), k.2⟩⟩

end fast_growing_bounds_algebraic.B
