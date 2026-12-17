import Proofs.uniform_norm_bounds
import Proofs.subfield_eval_algebraic_closure
import Proofs.adjoint_trace_form
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds is_algebraically_dependent)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

theorem uniform_ratio_holds {κ : Type} [Fintype κ] {Ω : Set (κ → ℂ)} (op : IsOpen Ω) {𝓗 : Subalgebra ℂ ((κ → ℂ) → ℂ)}
    (analytic : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F Ω) (shift_deriv : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) {h : (κ → ℂ) → ℂ} (hh : h ∈ 𝓗) :
    ∃ 𝓠 : Subalgebra ℂ ((κ → ℂ) → ℂ), 𝓗 ≤ 𝓠 ∧ (∀ φ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v) ∧
      (∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠) ∧ ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v) ∧
      ∀ φ : (κ → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠 := by
  refine ⟨{ carrier := {φ | ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v}
            mul_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, mul_mem a a', fun v x y => by
              rw [Pi.mul_apply, Pi.mul_apply, ← b v x y, ← b' v x y]; ring⟩
            add_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, add_mem (mul_mem a (pow_mem hh e'))
              (mul_mem a' (pow_mem hh e)), fun v x y => by
                simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← b v x y, ← b' v x y]; ring⟩
            algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ _ => by simp⟩ },
    fun F a => ⟨0, F, a, fun v _ _ => by simp⟩, fun φ ⟨e, F, a, b⟩ => ?_, fun φ ψ ⟨e, F, a, b⟩ k =>
      ⟨e + 1, F, a, fun v x y => by
        rw [← b v x y, pow_succ', ← mul_assoc]
        nth_rewrite 1 [← k v x y]
        rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul (k v x y ▸ y))]⟩⟩
  have ev : ∀ v ∈ Ω, h v ≠ 0 → ∀ᶠ y in 𝓝 v, y ∈ Ω ∧ h y ≠ 0 := fun v x y =>
    Filter.Eventually.and (op.mem_nhds x) ((analytic h hh v x).continuousAt.eventually_ne y)
  have a1 : ∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v := fun v x y =>
    ((analytic F a v x).div ((analytic h hh v x).pow e) (pow_ne_zero e y)).congr ((ev v x y).mono fun u z =>
      (eq_div_of_mul_eq (pow_ne_zero e z.2) (b u z.1 z.2)).symm)
  refine ⟨a1, fun z => ⟨e + e, _, sub_mem (mul_mem (shift_deriv F a z) (pow_mem hh e)) (mul_mem a (shift_deriv _ (pow_mem hh e) z)),
    fun v x y => ?_⟩, e, F, a, b⟩
  have : F =ᶠ[𝓝 v] φ * h ^ e := (ev v x y).mono fun u z => (b u z.1 z.2).symm
  simp only [Pi.sub_apply, Pi.mul_apply, this.fderiv_eq, ← b v x y, fderiv_mul (a1 v x y).differentiableAt
    (analytic _ (pow_mem hh e) v x).differentiableAt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Pi.pow_apply]
  ring
theorem matrix_inverse_in_subalgebra {X n : Type} [Fintype n] [DecidableEq n] {𝓜 : Subalgebra ℂ (X → ℂ)} {f : X → Matrix n n ℂ} (h : matrix_meromorphic_entries 𝓜 f)
    (d : (fun v => (f v).det⁻¹) ∈ 𝓜) : matrix_meromorphic_entries 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h.val_adjugate.smul d
theorem wronskian_det_formula {N : ℕ} (t : ℂ) (x d : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (h0 : W 0 = Fin.cons t d) (h : ∀ k, W k.succ = Fin.cons (x k * t) fun p => t * J k p + x k * d p) :
    W.det = t ^ (N + 1) * J.det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons t d) fun k => Fin.cons 0 ((t • J) k)))
    (Fin.cons 0 x) 0 rfl fun i j => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [h0]
      · refine Fin.cases ?_ (fun p => ?_) j <;> simp [h], det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun k _ => by simp, pow_succ', mul_assoc t, show t ^ N * J.det = (t • J).det by simp]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
  rfl
theorem chordal_function_identity {D : data_bundle_almost_complex_lattice_automorphic} (ch : N.arc_relation_property) (aut : N.structural_axioms) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    (1 - D.filter_add_step D.y₀) * D.e2 (-D.co D.y₀ y) * D.filter_add_step y = 0 := by
  obtain ⟨a1, a2, -⟩ := ((ch D).1 _ polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace).2 y hy
  have i := polynomial_data_structure.e2_product_one D.mem (a1 ▸ polynomial_data_structure.J_pm_eigenvalue D.mem _ : D.embed_right_real D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y)
  have g := ((aut D).1 _ (((aut D).2.2 _ polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace).2.1 _ a1)).2 (unit_conjugate D.y₀)
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have e := polynomial_data_structure.J_eigenvalue (polynomial_data_structure.X_subset_of_L hy) (Pi.single k 1)
  have z := polynomial_data_structure.w_is_grade_zero (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ (unit_conjugate y - D.e2 (D.co D.y₀ y) *ᵥ unit_conjugate D.y₀)).mulVecLin) I_mul_I
    (polynomial_data_structure.uniform_ball (polynomial_data_structure.X_subset_of_L hy)) (polynomial_data_structure.shift (a2.2 ▸ polynomial_data_structure.J_eigenvalue (polynomial_data_structure.X_subset_of_L hy) _)) e
  rw [mulVecLin_apply, L.ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_eq_zero] at z
  rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, polynomial_data_structure.fixes_I_eigenvector (y := D.y₀), sub_self]
  rw [← mulVec_smul, ← e, show D.embed_right_real y *ᵥ _ = _ from z, mulVec_mulVec _ (D.embed_right_real _), mulVec_mulVec _ (D.e2 _), data_bundle_almost_complex_lattice_automorphic.embed_right_real,
    ← mul_one (ad D.L ℂ (_ *ᵥ _)), ← mul_eq_one_comm.1 i, ← mul_assoc (ad _ _ _), ← g, ← mul_assoc, ← mul_assoc, i, one_mul]

def twisted_discriminant {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun k p => fderiv ℂ (x k) v (Pi.single p 1)
theorem fderiv_x_eq_matrix_vec_mul {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v w : Fin N → ℂ) (k : Fin N) : fderiv ℂ (x k) v w = (twisted_discriminant x v *ᵥ w) k := by
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
section
variable {N n : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (G : (Fin N → ℂ) → sq_matrix n ℂ)
def inverse_jacobian_column (k : Fin N) (v : Fin N → ℂ) : sq_matrix n ℂ := ∑ p, (twisted_discriminant x v)⁻¹ p k • ((G v)⁻¹ * matrix_fderiv ℂ G v (Pi.single p 1))
variable {x G} {v : Fin N → ℂ}
theorem inverse_matrix_decomposition (h : IsUnit (twisted_discriminant x v).det) (h' : IsUnit (G v).det) (w : Fin N → ℂ) :
    matrix_fderiv ℂ G v w = G v * ∑ k, (twisted_discriminant x v *ᵥ w) k • inverse_jacobian_column x G k v := by
  simp only [inverse_jacobian_column, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.mul_sum]
  conv_lhs => rw [pi_eq_sum_univ' w, fderiv_linear_in_direction]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ h']
  congr 1
  conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ h, ← mulVec_mulVec]
  generalize twisted_discriminant x v *ᵥ w = u
  simp only [mulVec, dotProduct, mul_comm]
theorem inverse_jacobian_column_invariance {s : (Fin N → ℂ) → Fin N → ℂ} {z : sq_matrix n ℂ} (combine_tori : DifferentiableAt ℂ s v)
    (h : ∀ u, u = v ∨ u = s v → IsUnit (twisted_discriminant x u).det ∧ IsUnit (G u).det ∧ (∀ k, AnalyticAt ℂ (x k) u) ∧
      ∀ i l, AnalyticAt ℂ (fun y => G y i l) u) (e : ∀ᶠ y in 𝓝 v, G (s y) = z * G y ∧ ∀ k, x k y = x k (s y)) (k : Fin N) :
    inverse_jacobian_column x G k (s v) = inverse_jacobian_column x G k v := by
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := h v (.inl rfl)
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := h _ (.inr rfl)
  have e2 : ∀ w, twisted_discriminant x (s v) *ᵥ fderiv ℂ s v w = twisted_discriminant x v *ᵥ w := fun w => funext fun l => by
    have : x l =ᶠ[𝓝 v] x l ∘ s := e.mono fun y hy => hy.2 l
    rw [← fderiv_x_eq_matrix_vec_mul, ← fderiv_x_eq_matrix_vec_mul, this.fderiv_eq, fderiv_comp v (card_le_two_pow_T l).differentiableAt combine_tori]
    rfl
  have g_inverse_lipschitz := inverse_matrix_decomposition bound_iterated k_leq_R_bound (fderiv ℂ s v ((twisted_discriminant x v)⁻¹ *ᵥ Pi.single k 1))
  rw [← matrix_chain_rule (fun i l => (block_matrix_assembly i l).differentiableAt) combine_tori, fderiv_congr_eventuallyEq (e.mono fun _ hy => hy.1), fderiv_const_matrix_mul _ a_le_t_minus_invR_times_J_with_Q,
    inverse_matrix_decomposition a1 a2, e2, ← mul_assoc, ← e.self_of_nhds.1, mulVec_mulVec, mul_nonsing_inv _ a1, one_mulVec] at g_inverse_lipschitz
  simpa [Pi.single_apply] using (((isUnit_iff_isUnit_det _).2 k_leq_R_bound).mul_left_cancel g_inverse_lipschitz).symm
theorem subalgebra_membership_main {Ω : Set (Fin N → ℂ)} {𝓠 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)} {h t special_element_condition_special_element_closure_congruence : (Fin N → ℂ) → ℂ} {j k' : ℕ}
    {T : Fin N → (Fin N → ℂ) → ℂ} (q_bracket_bound : ∀ φ ∈ 𝓠, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠)
    (pm_identity : ∀ φ : (Fin N → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠) (m0 : t ∈ 𝓠)
    (image_in_domain : ∀ k, T k ∈ 𝓠) (mG : matrix_meromorphic_entries 𝓠 G) (double_poly_map : special_element_condition_special_element_closure_congruence ∈ 𝓠) (paired_weight_bracket_h_e_o : ∀ v, h v = (G v).det ^ 2 * t v * special_element_condition_special_element_closure_congruence v ^ (k' + 1))
    (embed_torsion : ∀ v ∈ Ω, t v ≠ 0 → special_element_condition_special_element_closure_congruence v = t v ^ (N + 1) * (twisted_discriminant (fun k y => T k y / t y) v).det) :
    (∀ k, (fun y => T k y / t y) ∈ 𝓠) ∧ (matrix_meromorphic_entries 𝓠 fun v => (t v ^ j)⁻¹ • G v) ∧
      ∀ k, matrix_meromorphic_entries 𝓠 (inverse_jacobian_column (fun k y => T k y / t y) (fun v => (t v ^ j)⁻¹ • G v) k) := by
  have n1 : ∀ v, h v ≠ 0 → t v ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (paired_weight_bracket_h_e_o v ▸ n))
  have m1 := mG.det
  have ad_J_is_idempotent_cubed := pm_identity t _ (mul_mem (pow_mem m1 2) (pow_mem double_poly_map (k' + 1))) fun v _ _ => by
    simp only [paired_weight_bracket_h_e_o, Pi.mul_apply, Pi.pow_apply]; ring
  have galois_division_valuation : matrix_meromorphic_entries 𝓠 fun v => (t v ^ j)⁻¹ • G v := by
    simp only [← inv_pow]
    exact matrix_meromorphic_entries.smul (pow_mem ad_J_is_idempotent_cubed j) mG
  have transfer_integral_closure := matrix_inverse_in_subalgebra galois_division_valuation (pm_identity _ _ (mul_mem (pow_mem (pow_mem m0 j) n) (mul_mem (mul_mem m1 m0) (pow_mem double_poly_map (k' + 1))))
    fun v _ z => by
      have := n1 v z
      simp only [paired_weight_bracket_h_e_o, Pi.mul_apply, Pi.pow_apply, det_smul, Fintype.card_fin, inv_pow]
      clear * - this
      field_simp)
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ k, (fun y => T k y / t y) ∈ 𝓠 := fun k => by
    simp only [div_eq_mul_inv]
    exact mul_mem (image_in_domain k) ad_J_is_idempotent_cubed
  have stabilizer_axioms := matrix_inverse_in_subalgebra (f := twisted_discriminant fun k y => T k y / t y) (fun k p => q_bracket_bound _ (max_bound_bounded_arithmetic_instances_3_2 k) _) (pm_identity _ _ (mul_mem (pow_mem m0 (N + 1))
    (mul_mem (mul_mem (pow_mem m1 2) m0) (pow_mem double_poly_map k'))) fun v boolean_component_weight z => by
      simp only [paired_weight_bracket_h_e_o, Pi.mul_apply, Pi.pow_apply]
      rw [← mul_assoc, mul_comm (det _), ← embed_torsion v boolean_component_weight (n1 v z)]; ring)
  refine ⟨max_bound_bounded_arithmetic_instances_3_2, galois_division_valuation, fun k i l => ?_⟩
  simp only [inverse_jacobian_column, Matrix.sum_apply]
  exact finset_sum_meromorphic _ fun p => matrix_meromorphic_entries.smul (stabilizer_axioms p k) (transfer_integral_closure.mul fun i l => q_bracket_bound _ (galois_division_valuation i l) _) i l
theorem jacobian_determinant_formula_approximation_data_main {t : (Fin N → ℂ) → ℂ} {T : Fin N → (Fin N → ℂ) → ℂ} (a0 : AnalyticAt ℂ t v) (a : ∀ k, AnalyticAt ℂ (T k) v)
    (z : t v ≠ 0) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (h0 : W 0 = Fin.cons (t v) fun p => fderiv ℂ t v (Pi.single p 1))
    (h : ∀ k, W k.succ = Fin.cons (T k v) fun p => fderiv ℂ (T k) v (Pi.single p 1)) :
    W.det = t v ^ (N + 1) * (twisted_discriminant (fun k y => T k y / t y) v).det := by
  refine wronskian_det_formula _ (fun k => T k v / t v) _ _ h0 fun k => ?_
  have : T k =ᶠ[𝓝 v] t * fun y => T k y / t y := (a0.continuousAt.eventually_ne z).mono
    fun y hy => (mul_div_cancel₀ _ hy).symm
  rw [h, div_mul_cancel₀ _ z, this.fderiv_eq, fderiv_mul a0.differentiableAt ((a k).fun_div a0 z).differentiableAt]
  rfl
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {M : ℕ} (a : D.tag_of M → (Fin c.N → ℂ) → Fin c.N → ℂ) (𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ))
def equivariant_function_weight (w : ℕ) (F : (Fin c.N → ℂ) → ℂ) : Prop := F ∈ 𝓗 ∧ ∀ γ, ∀ v ∈ c.Ω, F (a γ v) = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ w * F v
variable {a 𝓗} {w w' : ℕ} {F F' : (Fin c.N → ℂ) → ℂ}
theorem equivariant_function_weight.mul (x : equivariant_function_weight a 𝓗 w F) (y : equivariant_function_weight a 𝓗 w' F') : equivariant_function_weight a 𝓗 (w + w') (F * F') :=
  ⟨mul_mem x.1 y.1, fun γ v boolean_component_weight => by rw [Pi.mul_apply, Pi.mul_apply, x.2 γ v boolean_component_weight, y.2 γ v boolean_component_weight]; ring⟩
theorem equivariant_function_weight.pow (x : equivariant_function_weight a 𝓗 w F) (e : ℕ) : equivariant_function_weight a 𝓗 (w * e) (F ^ e) :=
  ⟨pow_mem x.1 e, fun γ v boolean_component_weight => by rw [Pi.pow_apply, Pi.pow_apply, x.2 γ v boolean_component_weight, mul_pow, pow_mul]⟩
theorem equivariant_function_weight.det {G : (Fin c.N → ℂ) → sq_matrix D.n ℂ} (m : matrix_meromorphic_entries 𝓗 G)
    (e : ∀ γ, ∀ v ∈ c.Ω, G (a γ v) = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ w • (integer_cast_bound_at_level D γ.1 * G v)) :
    equivariant_function_weight a 𝓗 (w * (D.n * 2)) ((fun v => (G v).det) ^ 2) := ⟨pow_mem m.det 2, fun γ v boolean_component_weight => by
  have : (integer_cast_bound_at_level D γ.1).det ^ 2 = 1 := by
    rw [integer_cast_bound_at_level, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  rw [Pi.pow_apply, Pi.pow_apply, e γ v boolean_component_weight, det_smul, det_mul, Fintype.card_fin, mul_pow, mul_pow, this, one_mul, ← pow_mul,
    ← pow_mul]⟩
theorem equivariant_function_weight.rational_num_bound {h φ : (Fin c.N → ℂ) → ℂ} {e : ℕ} (x : equivariant_function_weight a 𝓗 w h) (m : F ∈ 𝓗) (b : ∀ v ∈ c.Ω, h v ≠ 0 → φ v * h v ^ e = F v)
    (i : ∀ γ, ∀ v ∈ c.Ω, h v ≠ 0 → a γ v ∈ c.Ω ∧ h (a γ v) ≠ 0 ∧ φ (a γ v) = φ v) : equivariant_function_weight a 𝓗 (w * (e + 1)) (F * h) :=
  ⟨mul_mem m x.1, fun γ v boolean_component_weight => by
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases n : h v = 0
    · rw [x.2 γ v boolean_component_weight, n, mul_zero, mul_zero, mul_zero, mul_zero]
    · obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := i γ v boolean_component_weight n
      rw [← b v boolean_component_weight n, ← b _ i_two_ge_one inv_gamma_mul_eq_one, iterate_three_eq_compose, x.2 γ v boolean_component_weight, pow_mul]
      ring⟩

theorem pre (intertwining_smul : matrix_entrywise_analytic_complex_structure_analytic_matrices.equivariance_of_matrix_family) (product_height : m_property) (growth_rate_existence : jacobian_determinant_bound_group_action_analytic_solution) {ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation} (pair_relation_preserves_integrality : compatible_polynomial_data c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → sq_matrix D.n ℂ) (μ h : (Fin c.N → ℂ) → ℂ), matrix_analytic_on ℂ G c.Ω ∧ AnalyticOnNhd ℂ μ c.Ω ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.filter_add_step (c.pt v)) * G v * D.filter_add_step D.y₀ = 0 ∧ ∀ γ, ∃ s : ℂ, s ≠ 0 ∧ G (a γ v) = s • (integer_cast_bound_at_level D γ.1 * G v)) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → (μ v ≠ 0 ∧ (G v).det ≠ 0) ∧ IsUnit (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit ((μ v)⁻¹ • G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => inverse_jacobian_column (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k y i l) v ∧
        MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q' ≠ 0 ∧
        inverse_jacobian_column (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k v i l =
          MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q * (MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, shift_deriv, -, jet_implies⟩ := product_height D c
  have pi_type_subset := fun v boolean_component_weight => (c.bij.1 v boolean_component_weight).1
  have analytic : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((jet_implies _).1 ((hH F).1 h).1).congr c.op.1 fun v boolean_component_weight => congrArg F (c.bij.1 v boolean_component_weight).2
  have up : ∀ φ ∈ D.tempered_analytic_functions, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (membership_preserved_on_X h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.symplectic_change_of_basis M w φ → equivariant_function_weight a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v boolean_component_weight =>
    (congrArg φ (pair_relation_preserves_integrality.scaled_y0 γ boolean_component_weight)).trans (h.2 _ γ.2 _ (pi_type_subset v boolean_component_weight))⟩
  obtain ⟨k₀, kappa_injective, full⟩ := hB.full
  have f2 : ∀ {w F}, equivariant_function_weight a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(pair_relation_preserves_integrality.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v boolean_component_weight n => ?_⟩
    rw [← theta_series_lie_algebra.good_uniformization_hypotheses.hom_preserves_smul q_bracket_bound, ← congrArg F (c.bij.1 v boolean_component_weight).2, pm_identity _ (pi_type_subset v boolean_component_weight)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have h_fintype : ∀ k, D.symplectic_change_of_basis M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have term_frggho : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (h_fintype k)).2
  have h_aeval := fun k => (f1 (h_fintype k)).1
  have ring_int_embedding : ∀ γ : D.tag_of M, ∀ v ∈ c.Ω, D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ≠ 0 := fun γ v boolean_component_weight z => hB.model.ne _ (pi_type_subset _ (h₁ γ v boolean_component_weight).1)
    (funext fun k => (term_frggho k γ v boolean_component_weight).trans (by rw [z, zero_pow kappa_injective.ne', zero_mul]; rfl))
  obtain ⟨j, tower_fixed_subgroup, g1, g2, eta2_over_eta3_cubed⟩ := ((tendsto_id.const_mul_atTop' kappa_injective).eventually (intertwining_smul D M hM h3 _ (pi_type_subset _ hv1))).exists
  have analytic_zeta_polynomial_dependence_result : ∀ γ, ∀ v ∈ c.Ω, tower_fixed_subgroup (c.pt (a γ v)) = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ (k₀ * j) • (integer_cast_bound_at_level D γ.1 * tower_fixed_subgroup (c.pt v)) :=
    fun γ v boolean_component_weight => (congrArg tower_fixed_subgroup (pair_relation_preserves_integrality.scaled_y0 γ boolean_component_weight)).trans ((eta2_over_eta3_cubed _ (pi_type_subset v boolean_component_weight)).2 _ γ.2)
  have mG : matrix_meromorphic_entries 𝓗 fun v => tower_fixed_subgroup (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨special_element_condition_special_element_closure_congruence, twist_map, embed_torsion⟩ : ∃ special_element_condition_special_element_closure_congruence, equivariant_function_weight a 𝓗 ((c.N + 1) * k₀ + 1) special_element_condition_special_element_closure_congruence ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      special_element_condition_special_element_closure_congruence v = θ (c.pt v) c₀ ^ (c.N + 1) * (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (growth_rate_existence D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => h_fintype _), fun v boolean_component_weight n => by
      rw [(c.bij.1 v boolean_component_weight).2]
      exact jacobian_determinant_formula_approximation_data_main (analytic _ (h_aeval c₀) v boolean_component_weight) (fun k => analytic _ (h_aeval (f k)) v boolean_component_weight) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero kappa_injective.ne'
  obtain ⟨h, w, paired_weight_bracket_h_e_op_o, paired_weight_bracket_h_e_o⟩ : ∃ h w, equivariant_function_weight a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (tower_fixed_subgroup (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * special_element_condition_special_element_closure_congruence v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), cast (congrArg (equivariant_function_weight a 𝓗 · _) (by ring))
      (((equivariant_function_weight.det mG analytic_zeta_polynomial_dependence_result).mul (f1 (h_fintype c₀))).mul (twist_map.pow (k' + 1))), fun _ => rfl⟩
  clear f1 h_fintype full hH jet_implies up intertwining_smul product_height growth_rate_existence
  obtain ⟨𝓠, le, q_bracket_bound, pm_identity⟩ := uniform_ratio_holds c.op.1 analytic shift_deriv paired_weight_bracket_h_e_op_o.1
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := subalgebra_membership_main (j := j) (G := fun v => tower_fixed_subgroup (c.pt v)) (fun φ x => (q_bracket_bound φ x).2.1) pm_identity (le (h_aeval c₀))
    (fun k => le (h_aeval (f k))) (fun i l => le (mG i l)) (le twist_map.1) paired_weight_bracket_h_e_o embed_torsion
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (paired_weight_bracket_h_e_o v ▸ n))
  have shift_two : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (tower_fixed_subgroup (c.pt v)).det ≠ 0) ∧
      IsUnit (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • tower_fixed_subgroup (c.pt v)).det := fun v boolean_component_weight n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [paired_weight_bracket_h_e_o, embed_torsion v boolean_component_weight y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  refine ⟨fun v => tower_fixed_subgroup (c.pt v), fun v => θ (c.pt v) c₀ ^ j, h, fun i l => analytic _ (mG i l), analytic _ (pow_mem (h_aeval c₀) j), analytic _ paired_weight_bracket_h_e_op_o.1,
    fun v boolean_component_weight => ⟨(eta2_over_eta3_cubed _ (pi_type_subset v boolean_component_weight)).1, fun γ => ⟨_, pow_ne_zero _ (ring_int_embedding γ v boolean_component_weight), analytic_zeta_polynomial_dependence_result γ v boolean_component_weight⟩⟩, fun x y => ?_, shift_two, fun k i l => ?_⟩
  · rw [paired_weight_bracket_h_e_o, embed_torsion v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, lift_upper_half_plane⟩ := q_bracket_bound _ (ad_J_is_idempotent_cubed k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ paired_weight_bracket_h_e_op_o.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ paired_weight_bracket_h_e_op_o.rational_num_bound mF lift_upper_half_plane fun γ v boolean_component_weight n => by
    have n' : h (a γ v) ≠ 0 := (paired_weight_bracket_h_e_op_o.2 γ v boolean_component_weight).trans_ne (mul_ne_zero (pow_ne_zero _ (ring_int_embedding γ v boolean_component_weight)) n)
    have k := fun u hu z => And.intro (shift_two u hu z).2.1 (And.intro (shift_two u hu z).2.2
      (And.intro (fun k => (q_bracket_bound _ (m1 k)).1 u hu z) fun i l => (q_bracket_bound _ (double_poly_map i l)).1 u hu z))
    refine ⟨(h₁ γ v boolean_component_weight).1, n', congrFun (congrFun (inverse_jacobian_column_invariance (z := integer_cast_bound_at_level D γ.1) (h₁ γ v boolean_component_weight).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ boolean_component_weight n, k _ (h₁ γ v boolean_component_weight).1 n'])
      (mem_of_superset (c.op.1.mem_nhds boolean_component_weight) fun y hy => ⟨?_, fun k => ?_⟩) _) i) l⟩
    · have := pow_ne_zero ((k' + 1) * j) (ring_int_embedding γ y hy)
      beta_reduce
      rw [analytic_zeta_polynomial_dependence_result γ y hy, term_frggho c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ this]
    · beta_reduce
      rw [term_frggho _ γ y hy, term_frggho _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (ring_int_embedding γ y hy))])
  refine ⟨Q, Q', fun v boolean_component_weight n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v boolean_component_weight (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v boolean_component_weight n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v boolean_component_weight (n1 v n), mul_left_comm, ← p2 v boolean_component_weight (n1 v n), Pi.mul_apply, Pi.pow_apply, ← lift_upper_half_plane v boolean_component_weight n, pow_succ, mul_assoc]

theorem exp_nilpotent_mem_group : hypotheses_h_implies_local_chart_const := by
  intro _ _ n0 ch aut intertwining_smul product_height growth_rate_existence etale_nonvanishing_coefficient D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.unit_sum_preservation_hypothesis_r3 1 (one_mem _)
  obtain ⟨G, μ, h, a1, a2, a3, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := pre intertwining_smul product_height growth_rate_existence pair_relation_preserves_integrality
    (fun γ v boolean_component_weight => ⟨((h₁ v boolean_component_weight).2 γ).1, ((h₁ v boolean_component_weight).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have coordinate_condition_implies_unit_variable : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v boolean_component_weight k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds boolean_component_weight)
      fun y hy => (hU y hy).2 (f k))) w).trans (fderiv_x_eq_matrix_vec_mul (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have decomposition_preserved_under_polynomial_op : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v boolean_component_weight => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.analytic v boolean_component_weight) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => coordinate_condition_implies_unit_variable v boolean_component_weight k w))
  have al : ∀ l, algebraic_dependence_symmetric_matrix_foundation {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (etale_nonvanishing_coefficient _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v boolean_component_weight => z.2 v boolean_component_weight.1⟩
  refine ⟨⟨G, μ, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l => (a1 i l).mono sub, fun γ _ v boolean_component_weight => ?_,
    fun v boolean_component_weight => ?_, isOpen_iff_mem_nhds.2 fun v boolean_component_weight => Filter.Eventually.and (U.isOpen.mem_nhds boolean_component_weight.1)
      ((a3 v (sub v boolean_component_weight.1)).continuousAt.eventually_ne boolean_component_weight.2), ⟨hv1, k_leq_R_bound (hU _ hv1).1 ((decomposition_preserved_under_polynomial_op _ hv1).1 inj)⟩, fun _ boolean_component_weight => boolean_component_weight.1,
    fun v boolean_component_weight => (decomposition_preserved_under_polynomial_op v boolean_component_weight.1).2 (card_le_two_pow_T v (sub v boolean_component_weight.1) boolean_component_weight.2).2.1, fun v boolean_component_weight => a2 v (sub v boolean_component_weight.1),
    fun v boolean_component_weight => (card_le_two_pow_T v (sub v boolean_component_weight.1) boolean_component_weight.2).1, fun k i l v boolean_component_weight => (block_matrix_assembly k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v boolean_component_weight.1) boolean_component_weight.2).1, fun v boolean_component_weight z => (inverse_matrix_decomposition (card_le_two_pow_T v (sub v boolean_component_weight.1) boolean_component_weight.2).2.1 (card_le_two_pow_T v (sub v boolean_component_weight.1) boolean_component_weight.2).2.2 z).trans
        (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (coordinate_condition_implies_unit_variable v boolean_component_weight.1 k z).symm)), al, fun k i l => ?_⟩, rfl⟩
  · rw [extend_action_on_domain γ (sub v boolean_component_weight)]
    exact ((bound_iterated v (sub v boolean_component_weight)).2 γ).imp fun s x => ⟨x.1, x.2.trans
      (congrArg (fun z : sq_matrix D.n ℤ => s • (z.map (Int.cast : ℤ → ℂ) * G v)) (pair_relation_preserves_integrality.1 γ v).2.symm)⟩
  · have e := (bound_iterated v (sub v boolean_component_weight)).1
    have boolean_component_weight := sub v boolean_component_weight
    change (1 - D.filter_add_step D.y₀) * bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v) * G v * D.filter_add_step D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(pair_relation_preserves_integrality.2 v).2, ← c.co boolean_component_weight, mul_assoc, e, ← mul_assoc, chordal_function_identity ch aut (c.bij.1 v boolean_component_weight).1, zero_mul]
  · obtain ⟨Q, Q', p⟩ := block_matrix_assembly k i l
    obtain ⟨r1, -, r2, minimum_exponential_sum_implies_zero_derivative, -⟩ := n0 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, algebraic_dependence_symmetric_matrix_foundation {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v boolean_component_weight => (congrArg _ ((hU v boolean_component_weight.1).2 k).symm).trans (z.2 v boolean_component_weight)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (minimum_exponential_sum_implies_zero_derivative _ (r1 _ _ Q' ar) fun v boolean_component_weight => (p v (sub v boolean_component_weight.1) boolean_component_weight.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v boolean_component_weight => (congrArg _ (p v (sub v boolean_component_weight.1) boolean_component_weight.2).2.2).trans (z.2 v boolean_component_weight)⟩
end almost_complex_lattice_automorphic.group_action_analytic_solution
