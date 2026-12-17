import Proofs.symmetric_analytic_derivatives
import Proofs.iterated_power_tower

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework)
variable {g : ℕ}

theorem analytic_derivative_composition {ν : Type} [Fintype ν] {φ : ν → upper_triangle_function g → ℂ} {b b' : ℕ} {X : upper_triangle_function g → upper_triangle_function g} {f : upper_triangle_function g → ℂ} (op : IsOpen (reduction_structure_residue_map_module_structure g))
    (and_of_pred : ∀ a, AnalyticOnNhd ℂ (φ a) (reduction_structure_residue_map_module_structure g)) (hX : ∀ a, place_type_measure_minkowski_constructions φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : place_type_measure_minkowski_constructions φ b f) :
    AnalyticOnNhd ℂ f (reduction_structure_residue_map_module_structure g) ∧ place_type_measure_minkowski_constructions φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ reduction_structure_residue_map_module_structure g, analytic_at_with_derivative v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v ratio_le_sum_cross
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using analytic_at_with_derivative.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨and_of_pred a v ratio_le_sum_cross, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v ratio_le_sum_cross => (k P v ratio_le_sum_cross).congr (h := f) (mem_of_superset (op.mem_nhds ratio_le_sum_cross) fun u hu => (h2 u hu).symm)
  refine ⟨fun v ratio_le_sum_cross => (k' v ratio_le_sum_cross).1, (place_type_measure_minkowski_constructions.G_sum Finset.univ fun a => place_type_measure_minkowski_constructions.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v ratio_le_sum_cross => (k' v ratio_le_sum_cross).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem implies_final_result_instance : implies_final_result := by
  intro weighted_step_sum e_operator_linear_combination shift_deriv alg g M b gt_implies_trivial_gt
  classical
  have hM : delta_integrality_condition g M := ⟨gt_implies_trivial_gt.low, dvd_trans ⟨16, rfl⟩ gt_implies_trivial_gt.dvd⟩
  obtain ⟨e1, e2, phi_preserves_sum_condition⟩ := e_operator_linear_combination g M hM
  obtain ⟨and_of_pred, d⟩ := shift_deriv g M hM
  have op : IsOpen (reduction_structure_residue_map_module_structure g) := (weighted_step_sum g).2.2.2.2.1
  have sc_iterate_predicate := gt_implies_trivial_gt.sigma_tendsto_at_top
  have gb := gt_implies_trivial_gt.g_le_b
  set N := Fintype.card (finset_inr_univ g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have h_sc_reaches : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ iterated_power_tower_bounded_height_finiteness 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (iterate_monotone_approximation_growth_bounds (show 2 ≤ 3 by norm_num) (g + 8)).trans (gt_implies_trivial_gt.low.trans gt_implies_trivial_gt.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have card_le_two_pow_threshold : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (le_one_of_le_enum sc_iterate_predicate (((Le.le_of_le_R le_rfl).mul Le.le_of_le_default).Le_antitone h))
  have index_three : 65536 ≤ b := sc_iterate_predicate
  let φ : Option (theta_nonvanishing_bound g M) → upper_triangle_function g → ℂ := fun o => o.elim (fun v => (taylor_expand_map M v).det⁻¹) (weighted_root_sum M)
  have fin_n_vector : ∀ {k f}, place_type_measure_minkowski_constructions (weighted_root_sum M) k f → place_type_measure_minkowski_constructions φ k f := fun h => h.rename some fun _ => rfl
  have pd : place_type_measure_minkowski_constructions (weighted_root_sum M) (N * 200) fun v => (taylor_expand_map M v).det := place_type_measure_minkowski_constructions.det fun p k => (d p).2.1 k
  have w_field_2 : ∀ v ∈ reduction_structure_residue_map_module_structure g, (taylor_expand_map M v).det ≠ 0 := fun v ratio_le_sum_cross => (phi_preserves_sum_condition v ratio_le_sum_cross).2.2.1
  have morphism_lift_with_section : ∀ k p, place_type_measure_minkowski_constructions φ (1 + N * 200) fun v => (taylor_expand_map M v)⁻¹ k p := fun k p =>
    ((place_type_measure_minkowski_constructions.G_base_variable (φ := φ) none).mul (fin_n_vector (place_type_measure_minkowski_constructions.det (A := fun v => (taylor_expand_map M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [place_type_measure_minkowski_constructions.const _, (d i).2.1 j]))).congr fun v _ => inverse_entry_formula_theta_series_analytic_framework _ k p
  let δ : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g := fun k v => ∑ p, (taylor_expand_map M v)⁻¹ k p • shifted_basis_vector M p v
  have fd : ∀ (f : upper_triangle_function g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (taylor_expand_map M v)⁻¹ k p * fderiv ℂ f v (shifted_basis_vector M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analytic_derivative_composition (X := 0) (b' := 0) op and_of_pred (fun a => (place_type_measure_minkowski_constructions.const 0).congr fun _ _ => by simp) pd).1
  choose Ω h_omega_exists_2 sym_implies using fun p => (d p).2.2
  refine ⟨Option (theta_nonvanishing_bound g M), inferInstance, φ, teichmuller_product M, δ, exists_renaming_subgroup M, fun v => (spec_condition_a M v)⁻¹, ?_, ?_, e1, fun k v ratio_le_sum_cross => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (taylor_expand_map M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v ratio_le_sum_cross i j => ?_⟩, fun v ratio_le_sum_cross => ?_,
    fun i j v ratio_le_sum_cross => ?_, ?_, fun c => ⟨some (.inl c), fun v ratio_le_sum_cross => ⟨inv_ne_zero (nonvanishing_of_opaque_evaluation e_operator_linear_combination hM ratio_le_sum_cross 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact gt_implies_trivial_gt.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (le_one_of_le_enum sc_iterate_predicate ?_)
    repeat' first | exact Le.le_of_le_R hm | exact Le.le_of_le_R gb | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v ratio_le_sum_cross => (ad v ratio_le_sum_cross).fun_inv (w_field_2 v ratio_le_sum_cross), and_of_pred a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (w_field_2 v ratio_le_sum_cross).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, place_type_measure_minkowski_constructions φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (shifted_basis_vector M p v) := fun p => by
      rcases a with _ | a
      · refine (((fin_n_vector (analytic_derivative_composition op and_of_pred (d p).1 pd).2).mul ((place_type_measure_minkowski_constructions.G_base_variable none).mul (place_type_measure_minkowski_constructions.G_base_variable none))).int_neg_primrec).congr fun v ratio_le_sum_cross => ?_
        exact (analytic_at_with_derivative.comp ⟨ad v ratio_le_sum_cross, rfl⟩ (analyticAt_inv (w_field_2 v ratio_le_sum_cross)) (hasDerivAt_inv (w_field_2 v ratio_le_sum_cross))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (fin_n_vector ((d p).1 a)).mono (by omega)
    exact ((place_type_measure_minkowski_constructions.G_sum Finset.univ fun p => (morphism_lift_with_section k p).mul (this p)).mono (card_le_two_pow_threshold (by omega))).congr fun v _ => fd _ k v
  · exact ((place_type_measure_minkowski_constructions.G_sum Finset.univ fun p => (morphism_lift_with_section k p).mul (fin_n_vector (h_omega_exists_2 p i j))).mono (card_le_two_pow_threshold (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [sym_implies p v ratio_le_sum_cross, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have exponential_growth_bounds_4 := (phi_preserves_sum_condition v ratio_le_sum_cross).2.1
    have h2 := mul_nonsing_inv _ exponential_growth_bounds_4.isUnit
    have h3 : (theta_matrix_first_moment M v)⁻¹ᵀ * (theta_matrix_first_moment M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (mul_mem_pow_subgroup M v)ᵀ = mul_mem_pow_subgroup M v := by ext i j; simp [mul_mem_pow_subgroup, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, sym_transpose_eq_self]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [exists_renaming_subgroup, fromBlocks_multiply]
    · simpa [exists_renaming_subgroup, fromBlocks_multiply] using exponential_growth_bounds_4
  · obtain ⟨nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := e2 i j v ratio_le_sum_cross
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast card_le_two_pow_threshold (a := 4) (by omega)
    exact ⟨nat_index_eq, pair_two_eq_add.trans this, fun Δ => (pair_three_eq_mul Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := alg g M b gt_implies_trivial_gt _ _ (place_type_measure_minkowski_constructions.const 1) (pd.mono h_sc_reaches) w_field_2
      exact ⟨P, nat_index_eq, up pair_two_eq_add, fun v ratio_le_sum_cross => by have := pair_three_eq_mul v ratio_le_sum_cross; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := alg g M b gt_implies_trivial_gt _ _ ((place_type_measure_minkowski_constructions.G_base_variable a).mono (by omega)) (place_type_measure_minkowski_constructions.const 1) fun _ _ => one_ne_zero
      exact ⟨P, nat_index_eq, up pair_two_eq_add, fun v ratio_le_sum_cross => by have := pair_three_eq_mul v ratio_le_sum_cross; simp only [div_one] at this; exact this⟩
  · rw [← ((weighted_step_sum g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

end approximation_growth_bounds.P
