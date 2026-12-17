import Proofs.symmetric_analytic_derivatives
import Proofs.iterated_power_tower

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g : ℕ}

theorem analytic_derivative_composition {ν : Type} [Fintype ν] {φ : ν → upper_triangle_function g → ℂ} {b b' : ℕ} {X : upper_triangle_function g → upper_triangle_function g} {f : upper_triangle_function g → ℂ} (op : IsOpen (divisibility_structure g))
    (analytic : ∀ a, AnalyticOnNhd ℂ (φ a) (divisibility_structure g)) (hX : ∀ a, transcendental_witness φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : transcendental_witness φ b f) :
    AnalyticOnNhd ℂ f (divisibility_structure g) ∧ transcendental_witness φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ divisibility_structure g, matrix_analytic_at v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v boolean_component_weight
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using matrix_analytic_at.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨analytic a v boolean_component_weight, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v boolean_component_weight => (k P v boolean_component_weight).congr (h := f) (mem_of_superset (op.mem_nhds boolean_component_weight) fun u hu => (h2 u hu).symm)
  refine ⟨fun v boolean_component_weight => (k' v boolean_component_weight).1, (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun a => transcendental_witness.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v boolean_component_weight => (k' v boolean_component_weight).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem implies_final_result_instance : implies_final_result := by
  intro weighted_step_sum twisted_eval_hom shift_deriv alg g M b h_mu_property
  classical
  have hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M := ⟨h_mu_property.low, dvd_trans ⟨16, rfl⟩ h_mu_property.dvd⟩
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := twisted_eval_hom g M hM
  obtain ⟨analytic, d⟩ := shift_deriv g M hM
  have op : IsOpen (divisibility_structure g) := (weighted_step_sum g).2.2.2.2.1
  have f_preserves_bound := h_mu_property.tower_one_lower_bound
  have gb := h_mu_property.g_le_b
  set N := Fintype.card (finset_inr_univ g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have h_sc_reaches : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ iterated_power_tower_bounded_height_finiteness 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (iterated_op_monotone (show 2 ≤ 3 by norm_num) (g + 8)).trans (h_mu_property.low.trans h_mu_property.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have card_le_two_pow_T : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (le_one_of_le_enum f_preserves_bound (((Le.le_of_le_R le_rfl).mul Le.rational_num_bound).Le_antitone h))
  have index_three : 65536 ≤ b := f_preserves_bound
  let φ : Option (triangular_action_conditions g M) → upper_triangle_function g → ℂ := fun o => o.elim (fun v => (weighted_sum_construction_probabilistic_independence_bounds M v).det⁻¹) (real_to_complex M)
  have fin_n_vector : ∀ {k f}, transcendental_witness (real_to_complex M) k f → transcendental_witness φ k f := fun h => h.rename some fun _ => rfl
  have pd : transcendental_witness (real_to_complex M) (N * 200) fun v => (weighted_sum_construction_probabilistic_independence_bounds M v).det := transcendental_witness.det fun p k => (d p).2.1 k
  have w_field_2 : ∀ v ∈ divisibility_structure g, (weighted_sum_construction_probabilistic_independence_bounds M v).det ≠ 0 := fun v boolean_component_weight => (g_inverse_lipschitz v boolean_component_weight).2.2.1
  have project_onto_lie_g : ∀ k p, transcendental_witness φ (1 + N * 200) fun v => (weighted_sum_construction_probabilistic_independence_bounds M v)⁻¹ k p := fun k p =>
    ((transcendental_witness.projection_2 (φ := φ) none).mul (fin_n_vector (transcendental_witness.det (A := fun v => (weighted_sum_construction_probabilistic_independence_bounds M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [transcendental_witness.const _, (d i).2.1 j]))).congr fun v _ => inverse_entry_formula_theta_series_analytic_framework _ k p
  let δ : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g := fun k v => ∑ p, (weighted_sum_construction_probabilistic_independence_bounds M v)⁻¹ k p • shifted_basis_vector M p v
  have fd : ∀ (f : upper_triangle_function g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (weighted_sum_construction_probabilistic_independence_bounds M v)⁻¹ k p * fderiv ℂ f v (shifted_basis_vector M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analytic_derivative_composition (X := 0) (b' := 0) op analytic (fun a => (transcendental_witness.const 0).congr fun _ _ => by simp) pd).1
  choose Ω h_omega_exists sym_implies using fun p => (d p).2.2
  refine ⟨Option (triangular_action_conditions g M), inferInstance, φ, min_gap_nnreal M, δ, exists_renaming_subgroup M, fun v => (spec_condition_a M v)⁻¹, ?_, ?_, e1, fun k v boolean_component_weight => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (weighted_sum_construction_probabilistic_independence_bounds M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v boolean_component_weight i j => ?_⟩, fun v boolean_component_weight => ?_,
    fun i j v boolean_component_weight => ?_, ?_, fun c => ⟨some (.inl c), fun v boolean_component_weight => ⟨inv_ne_zero (nonvanishing_of_opaque_evaluation twisted_eval_hom hM boolean_component_weight 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact h_mu_property.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (le_one_of_le_enum f_preserves_bound ?_)
    repeat' first | exact Le.le_of_le_R hm | exact Le.le_of_le_R gb | (apply Le.self_2; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v boolean_component_weight => (ad v boolean_component_weight).fun_inv (w_field_2 v boolean_component_weight), analytic a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (w_field_2 v boolean_component_weight).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, transcendental_witness φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (shifted_basis_vector M p v) := fun p => by
      rcases a with _ | a
      · refine (((fin_n_vector (analytic_derivative_composition op analytic (d p).1 pd).2).mul ((transcendental_witness.projection_2 none).mul (transcendental_witness.projection_2 none))).neg_2).congr fun v boolean_component_weight => ?_
        exact (matrix_analytic_at.comp ⟨ad v boolean_component_weight, rfl⟩ (analyticAt_inv (w_field_2 v boolean_component_weight)) (hasDerivAt_inv (w_field_2 v boolean_component_weight))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (fin_n_vector ((d p).1 a)).mono (by omega)
    exact ((transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun p => (project_onto_lie_g k p).mul (this p)).mono (card_le_two_pow_T (by omega))).congr fun v _ => fd _ k v
  · exact ((transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun p => (project_onto_lie_g k p).mul (fin_n_vector (h_omega_exists p i j))).mono (card_le_two_pow_T (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [sym_implies p v boolean_component_weight, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have exponential_growth_bounds_4 := (g_inverse_lipschitz v boolean_component_weight).2.1
    have h2 := mul_nonsing_inv _ exponential_growth_bounds_4.isUnit
    have h3 : (shifted_basis_orthogonal M v)⁻¹ᵀ * (shifted_basis_orthogonal M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (factorial_power_bound_inductive_growth_and_conjugacy_bounds M v)ᵀ = factorial_power_bound_inductive_growth_and_conjugacy_bounds M v := by ext i j; simp [factorial_power_bound_inductive_growth_and_conjugacy_bounds, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, sym_transpose_eq_self]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [exists_renaming_subgroup, fromBlocks_multiply]
    · simpa [exists_renaming_subgroup, fromBlocks_multiply] using exponential_growth_bounds_4
  · obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := e2 i j v boolean_component_weight
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast card_le_two_pow_T (a := 4) (by omega)
    exact ⟨matrix_right_inverse, matrix_left_inverse.trans this, fun Δ => (unit_shift_lemma Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := alg g M b h_mu_property _ _ (transcendental_witness.const 1) (pd.mono h_sc_reaches) w_field_2
      exact ⟨P, matrix_right_inverse, up matrix_left_inverse, fun v boolean_component_weight => by have := unit_shift_lemma v boolean_component_weight; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := alg g M b h_mu_property _ _ ((transcendental_witness.projection_2 a).mono (by omega)) (transcendental_witness.const 1) fun _ _ => one_ne_zero
      exact ⟨P, matrix_right_inverse, up matrix_left_inverse, fun v boolean_component_weight => by have := unit_shift_lemma v boolean_component_weight; simp only [div_one] at this; exact this⟩
  · rw [← ((weighted_step_sum g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

end approximation_growth_bounds.P
