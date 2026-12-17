import Proofs.subalgebra_preservation_maps
import Proofs.poly_lie_span_rank
import Proofs.trace_norm_bounds

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.N
open Matrix Complex Filter Topology Metric MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct valid_params_probabilistic_independence_bounds is_algebraically_dependent omega_is_good)
open matrix_quadratic_form_bounds.noetherian_fiberwise_analysis (root_of_unity_map)
open matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry (unitary_embedding)
open almost_complex_lattice_automorphic.N.analytic_path_existence (polynomial_function_subalgebra)
open almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue (h_lift_zmod hi_expand)
open theta_series_lie_algebra.N (exists_decomposition)
variable {g r : ℕ} {B : augmented_filter_structure g} {α β : Type}

abbrev separating_model_data (B : augmented_filter_structure g) (r : ℕ) := ((fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) × fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) ⊕ Fin B.E.n × Fin B.E.n
def vec_mul_matrix_col_expansion {R : Type} (d : separating_model_data B r → R) : sq_matrix B.E.n R := of fun i j => d (.inr (i, j))
def finite_generation_bound (μ : ℕ × ℕ) (d : separating_model_data B r → ℂ) (T : triplet_structure (g + r)) : Prop :=
  theta_series_lie_algebra.module_finite_bound (exists_decomposition fun e => d (.inl e)) T ≤ μ.1 ∧ theta_series_lie_algebra.bilinear_rank (exists_decomposition fun e => d (.inl e)) T ≤ μ.2
def respects_quadratic_scaling (μ : ℕ × ℕ) (d : separating_model_data B r → ℂ) (x : B.P r) : Prop := finite_generation_bound μ d x.1 ∧ B.E.good_matrix_predicate (vec_mul_matrix_col_expansion d) (B.shifted_value x)
def path_bound_pair (l : B.L r) (x : B.P r) : ℕ × ℕ := (theta_series_lie_algebra.module_finite_bound (theta_series_lie_algebra.cons_bit l.1) x.1, theta_series_lie_algebra.bilinear_rank (theta_series_lie_algebra.cons_bit l.1) x.1)
structure quaternion_structure (l : B.L r) (Y : ℝ) (v : separating_model_data B r → ℤ) : Prop where
  extract_witness_from_existential_bounded_field_degree_framework : ∀ e, |(v e : ℝ)| ≤ Y
  sp : (exists_decomposition fun e => (v (.inl e) : ℂ)) = theta_series_lie_algebra.cons_bit l.1
  du : ∃ L : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → matrix_over (g + r) ℤ, (∀ k i j, |(L k i j : ℝ)| ≤ Y) ∧
    ∀ W, W ∈ theta_series_lie_algebra.cons_bit l.1 ↔ ∀ k, (theta_series_lie_algebra.toC (omega_is_good (L k)) * W).trace = 0
  pj : ∃ N, B.E.projection_structure_step_filtration_projection l.2 N (vec_mul_matrix_col_expansion v)
theorem vanishing_iff_conditions (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) {l : B.L r} {Y v} (h : quaternion_structure l Y v) {p x : B.P r} (hp : good_sequence_properties l p) (hx : x ∈ B.X r) :
    respects_quadratic_scaling (path_bound_pair l p) (fun e => v e) x ↔ good_sequence_properties l x := by
  obtain ⟨N, pj⟩ := h.pj
  refine and_congr (by rw [finite_generation_bound, h.sp]; exact (((a.l.main_boundedness g r).1 _ _ hp.1).1 _ hx.1).symm)
    (((b.le_H_plus_one_times_pi _ _ _ (transcendence_degree.membership_gives_decomposition hp.2)).2.2.2.2.2.2.2.2 N _ pj _ (maps_into_E_X hx)).trans ⟨fun u => ?_, transcendence_degree.membership_gives_decomposition⟩)
  exact ((b.lie_algebra_decomp _ _ _).1 hp.2).1 _ (transcendence_degree.kernel_membership_iff_stability b.le_H_plus_one_times_pi b.galois_gl_finite_fiber_3 hp.2 u)

abbrev symplectic_change_of_basis (α β : Type) (δ : ℕ) := {f : β → MvPolynomial α ℂ // ∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e}
variable (Θ : B.P r → α → ℂ) {δ : ℕ}
def good_element_structure_graded_factorization_step (c : ℝ) (f : symplectic_change_of_basis α β δ) (Y : ℝ) (p : B.P r) (l : B.L r) : Prop :=
  (∀ k, eval (Θ p) (f.1 k) = 0) ∧ theta_series_lie_algebra.bounded_element_condition c p.1 ∧ good_sequence_properties l p ∧ ∃ v, quaternion_structure l Y v
def approximation_data_structure_inner_product_convergence (f : symplectic_change_of_basis α β δ) (p : B.P r) (l : B.L r) : Prop := ∃ (Y : ℝ) (v : separating_model_data B r → ℤ) (p' : B.P r) (x : ℂ → B.P r) (d : ℂ → separating_model_data B r → ℂ),
  quaternion_structure l Y v ∧ good_sequence_properties l p' ∧ is_good_embedding_p_adic_galois_framework x ∧ x 0 = p ∧ matrix_quadratic_form_bounds.smooth_decay_condition d ∧ (d 0 = fun e => (v e : ℂ)) ∧ is_algebraically_dependent 1 d ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (Θ (x t)) (f.1 k) = 0) ∧ respects_quadratic_scaling (path_bound_pair l p') (d t) (x t)
variable {Θ}
theorem evaluation_invariance (f : symplectic_change_of_basis α β δ) {x y : α → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : (∀ k, eval x (f.1 k) = 0) ↔ ∀ k, eval y (f.1 k) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  refine forall_congr' fun k => ?_
  obtain ⟨e, -, u⟩ := f.2 k
  rw [analytic_path_existence.hom u, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
theorem ad_action_inverse {D : data_bundle_almost_complex_lattice_automorphic} {u v G G' : sq_matrix D.n ℂ} (a : is_good_transform D G) (a' : is_good_transform D G') (e : G' = u * G) (c : u * v = v * u) :
    h_lift_zmod G' * v * G' = h_lift_zmod G * v * G := by
  refine left_cancel_invertible_matrix a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, hi_expand a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, hi_expand a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem ad_entry_is_zero {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℂ} (h : all_entries_in_trivial_subring x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [almost_complex_lattice_automorphic.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)

theorem eval_family_on_support {K : ℕ} {κ : Type} {Λ : (Fin K → ℂ) →ₗ[ℂ] triplet_structure (g + r)} {Z : (Fin K → ℂ) →ₗ[ℂ] vec_2 B.E.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ}
    (z : (∀ ζ, all_entries_in_trivial_subring ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ preserves_trivial_subring Z ∧ preserves_trivial_subring A) {c : ℝ} (hc : 0 ≤ c) : ∃ c' : ℝ, 1 ≤ c' ∧
    ∀ (l : B.L r) Y v, 1 ≤ Y → quaternion_structure l Y v → ∃ A' : (Fin K → ℂ) →ₗ[ℂ] ((fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) ⊕ theta_series_lie_algebra.grid_pair B.E.n) ⊕ κ → ℂ, preserves_trivial_subring A' ∧
      (∀ s, A' s = 0 → unitary_embedding (Λ s) ∈ theta_series_lie_algebra.cons_bit l.1 ∧ Commute (vec_mul_matrix_col_expansion fun e => (v e : ℂ)) (ad B.E.L ℂ (Z s)) ∧ A s = 0) ∧
      ∀ ζ, ∀ W ∈ theta_series_lie_algebra.cons_bit l.1, ∀ w, (∀ i j, ‖unitary_embedding (Λ ζ) i j - W i j‖ ≤ c) → Commute (vec_mul_matrix_col_expansion fun e => (v e : ℂ)) (ad B.E.L ℂ w) →
        ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, index_three, hb⟩ := analytic_path_existence.tuple_x (D := B.E)
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m = (g + r : ℕ) + (g + r : ℕ) := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ m * m * c := by positivity
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨m * m * c + b * c + c + 1, by linarith, fun l Y v y h => ?_⟩
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := h.du
  have eval_subst_valuation : ‖(fun i j => (v (.inr (i, j)) : ℂ) : bracket_structure B.E.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h.extract_witness_from_existential_bounded_field_degree_framework _)
  replace hb : ∀ w i j, ‖(ad B.E.L ℂ w * (vec_mul_matrix_col_expansion fun e => (v e : ℂ)) - (vec_mul_matrix_col_expansion fun e => (v e : ℂ)) * ad B.E.L ℂ w) i j‖ ≤ _ := fun w => hb w _
  have gl_lift_valuation_cover : ∀ i j, (vec_mul_matrix_col_expansion fun e => (v e : ℂ)) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize (vec_mul_matrix_col_expansion fun e => (v e : ℂ)) = V at *
  refine ⟨sum_elim_linear_map_subalgebra_preservation_and_linear_maps (sum_elim_linear_map_subalgebra_preservation_and_linear_maps (LinearMap.pi fun k => traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (theta_series_lie_algebra.toC (omega_is_good (L k))) ∘ₗ unitary_embedding ∘ₗ Λ)
    (option_bool_swap ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ transcendence_degree.ad_linear_map_simultaneous_diagonalization_lie B.E.L ℂ ∘ₗ Z)) A, fun ζ u => ?_, fun s u =>
      ⟨(choice_q_H_pi_bound _).2 fun k => congrFun u (.inl (.inl k)), (sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (.inr (i, j))))).symm,
        funext fun k => congrFun u (.inr k)⟩, fun ζ W w_of_EE_identity w w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen h_val_eq_max => ?_⟩
  · rintro ((k | ⟨i, j⟩) | k)
    · exact (theta_series_lie_algebra.N.trace_sum_identity (L k) (Λ ζ)).subst (motive := (· ∈ (⊥ : Subring ℂ)))
        (sum_mem fun e _ => mul_mem (intCast_mem _ _) (z.1 ζ u _ _))
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (ad_entry_is_zero (z.2.1 ζ u) i e) (gl_lift_valuation_cover e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (gl_lift_valuation_cover i e) (ad_entry_is_zero (z.2.1 ζ u) e j))
    · exact z.2.2 ζ u k
  · rintro ((k | ⟨i, j⟩) | k)
    · have := theta_series_lie_algebra.N.iterate_subset_prev (Y := unitary_embedding (Λ ζ) - W) (l1 k) w_of_WEx_identity
      rw [Matrix.mul_sub, trace_sub, (choice_q_H_pi_bound W).1 w_of_EE_identity k, sub_zero, ← hm] at this
      exact this.trans (by nlinarith)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left W_Ex_zero_if_EE_eigen index_three) eval_subst_valuation (norm_nonneg _) p2)
      rw [transcendence_degree.ad_additive_adjoint_structure_constants, add_mul, mul_add, W_cubed_zero.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (h_val_eq_max k).trans (by nlinarith)

section
variable {K : ℕ} {κ : Type} {X : (Fin K → ℂ) → B.P r} {Λ z₀ G Z} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} {differential_matrix_data 𝔉 c F}
  (h : structure_main_data_bundle Θ X Λ z₀ G Z A differential_matrix_data 𝔉 c F) (μ : ℕ × ℕ)
def right_divisibility (_ : structure_main_data_bundle Θ X Λ z₀ G Z A differential_matrix_data 𝔉 c F) (μ : ℕ × ℕ) (d : separating_model_data B r → ℂ) (ζ : Fin K → ℂ) : Prop :=
  (finite_generation_bound μ d (Λ ζ) ∧ B.E.good_matrix_predicate (h_lift_zmod (G ζ) * vec_mul_matrix_col_expansion d * G ζ) z₀) ∧ differential_matrix_data ζ
theorem combined_condition_on_direct_sum (a : main_hypotheses_bundle_automorphic_transfer_framework_3) : matrix_entries_are_polynomials_of_degree_le (polynomial_function_subalgebra (separating_model_data B r ⊕ Fin K)) fun x => right_divisibility h μ (fun e => x (.inl e)) fun j => x (.inr j) := by
  obtain ⟨L, _, R, hR⟩ := theta_series_lie_algebra.N.choose_bounded_ideal_data a.k (g + r) μ.1 μ.2 (fin_g_coproduct (g + r) × fin_g_coproduct (g + r))
  have p : is_polynomial_function_analytic_geometry_and_lie_algebra (polynomial_function_subalgebra (separating_model_data B r ⊕ Fin K)) fun x j => x (.inr j) := fun j => coordinate_projection_in_ring (Sum.inr j)
  obtain ⟨p1, p2⟩ := h.pm _ _ p
  have two_pow_le_ack_three : matrix_entrywise_polynomial_growth_bound (polynomial_function_subalgebra (separating_model_data B r ⊕ Fin K)) fun x => vec_mul_matrix_col_expansion fun e => x (.inl e) := fun i j => coordinate_projection_in_ring (Sum.inl (Sum.inr (i, j)))
  have pow_four_le_two_pow : is_polynomial_function_analytic_geometry_and_lie_algebra (polynomial_function_subalgebra (separating_model_data B r ⊕ Fin K)) fun x => Sum.elim (fun e => x (.inl (.inl e))) (theta_series_lie_algebra.eval_grid_pair (Λ fun j => x (.inr j))) := by
    rintro (e | e)
    exacts [coordinate_projection_in_ring (Sum.inl (Sum.inl e)), linear_map_preserves_ring p (option_bool_swap ∘ₗ Λ) e]
  have ad_H_is_diagonalizable : matrix_entries_are_polynomials_of_degree_le (polynomial_function_subalgebra (separating_model_data B r ⊕ Fin K)) fun x => finite_generation_bound μ (fun e => x (.inl e)) (Λ fun j => x (.inr j)) :=
    ⟨L, inferInstance, fun x l => eval (Sum.elim (fun e => x (.inl (.inl e))) (theta_series_lie_algebra.eval_grid_pair (Λ fun j => x (.inr j)))) (R l),
      fun l => eval_polynomial_in_ring pow_four_le_two_pow (R l), fun x => (hR _ _).1.symm⟩
  exact (ad_H_is_diagonalizable.tower_le_prod (parametrized_family_preserves_meromorphic_at_point (((conjugate_preserves_meromorphic p1).mul two_pow_le_ack_three).mul p1) z₀)).tower_le_prod p2
variable {μ}
theorem combined_condition_equiv (b : full_theorem_hypotheses) {ζ d} (t : is_fixed_point_condition B.E (G ζ) z₀ (B.shifted_value (X ζ))) : right_divisibility h μ d ζ ↔ respects_quadratic_scaling μ d (X ζ) ∧ differential_matrix_data ζ := by
  rw [right_divisibility, respects_quadratic_scaling, h.fst, (((b.aut _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (hi_expand (h.aut ζ))]
theorem combined_condition_additive (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {l : B.L r} {Y v p} (boolean_component_weight : quaternion_structure l Y v) (hp : good_sequence_properties l p) {ζ t} (e1 : unitary_embedding (Λ t) ∈ theta_series_lie_algebra.cons_bit l.1)
    (e2 : Commute (vec_mul_matrix_col_expansion fun e => (v e : ℂ)) (ad B.E.L ℂ (Z t))) (g_inverse_lipschitz : A t = 0) (u : right_divisibility h μ (fun e => v e) ζ) :
    right_divisibility h μ (fun e => v e) (ζ + t) := by
  obtain ⟨eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := ((a.l.main_boundedness g r).1 _ _ hp.1).2.1 (Λ ζ) (Λ t) e1
  rw [right_divisibility, ad_action_inverse (h.aut ζ) (h.aut _) (h.add ζ t g_inverse_lipschitz).1
    (((Commute.one_right _).add_right e2).add_right ((e2.pow_right 2).smul_right _)).eq.symm, finite_generation_bound, boolean_component_weight.sp, map_add, eventually_property_c_at_top, bounded_height_and_index_main_implication, ← boolean_component_weight.sp]
  exact ⟨u.1, (h.add ζ t g_inverse_lipschitz).2 u.2⟩
theorem lift_zmod_equidistribution_approximation (b : full_theorem_hypotheses) {l : B.L r} {Y v p'} (boolean_component_weight : quaternion_structure l Y v) (hp' : good_sequence_properties l p') (f : symplectic_change_of_basis α β δ) {p} (hp : p ∈ 𝔉)
    (k : matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.Germ (fun d ζ => (∀ k, eval (F (root_of_unity_map ζ)) (f.1 k) = 0) ∧ right_divisibility h (path_bound_pair l p') d ζ) v p) : approximation_data_structure_inner_product_convergence Θ f (X p) l := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := k
  choose H H0 hH using h7
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := h.perturbed_matrix ζ h2 hp
  obtain ⟨ρ, r1, r2⟩ := analytic_path_existence.bounded_power_scalar_mul (bound_iterated.eventually_analyticAt.and (h1.eventually_analyticAt.and (k_leq_R_bound.and
    (reduction_coordinate_height_dichotomy.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have o := analytic_path_existence.jet_implies (f := fun s => to_lex_ordering (X (ζ s))) fun t ht => (r1 t ht).1
  refine ⟨Y, v, p', fun t => X (ζ (ρ * t)), fun t => d (ρ * t), boolean_component_weight, hp', ⟨⟨fun i => o (.inl i), fun t ht => (r1 t ht).2.2.1.1.1⟩,
      fun i => o (.inr i), fun t ht => (r1 t ht).2.2.1.1.2, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht =>
        (r1 t ht).2.2.1.2.2.2 (r1 t ht).2.2.2.1.2.2 (by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩))⟩,
    by simp only [mul_zero], analytic_path_existence.jet_implies (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero, h4],
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨(evaluation_invariance f (r1 t ht).2.2.1.2.2.1).1 (r1 t ht).2.2.2.1.1,
      ((combined_condition_equiv h b (r1 t ht).2.2.1.2.1).1 (r1 t ht).2.2.2.1.2).1⟩⟩
  refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
  fin_cases i <;> rfl
end

theorem finsupp_of_tuple (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) [Fintype α] [Fintype β] {𝔊} (h : is_special_element_def Θ 𝔊) {c₁ ε : ℝ} (hc : 0 < c₁) (hε : 0 < ε) (μ : ℕ × ℕ) :
    nat_le_mul_bound ε (good_element_structure_graded_factorization_step (β := β) (δ := δ) Θ c₁) (approximation_data_structure_inner_product_convergence Θ) {q | q.1 ∈ 𝔊 ∧ path_bound_pair q.2 q.1 = μ} := by
  classical
  obtain ⟨K, κ, _, X, Λ, z₀, G, Z, A, differential_matrix_data, 𝔉, c, F, h, s⟩ := h
  obtain ⟨C₁, fiber_norm_scaling⟩ := (a.l.main_boundedness g r).2 c₁ hc
  obtain ⟨C, hC⟩ := main_parametrized_luftig a.G.theorem_statement δ (((fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) ⊕ theta_series_lie_algebra.grid_pair B.E.n) ⊕ κ) β (fun ζ m => (h.box ζ m).1) h.analytic
    (combined_condition_on_direct_sum h μ a) hε
  obtain ⟨x₁, x1⟩ := Finite.exists_le fun e : Fin K × fin_g_coproduct (g + r) × fin_g_coproduct (g + r) => ‖unitary_embedding (Λ (Pi.single e.1 1)) e.2.1 e.2.2 - 0‖
  obtain ⟨x₂, c0_prime_bound⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, n0_times_c0_cubed_bound⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, C₁, x₁, x₂, x₃]
  obtain ⟨c', main_result_step_three, box_projection_property⟩ := eval_family_on_support h.int (c0 0)
  refine ⟨C * c' ^ ε, fun f Y S l y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := X)).1 fun p hp => s (hS p hp).1.1
  replace hS := fun ζ (m : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ m)
  have rk : ∀ ζ ∈ S', path_bound_pair (l (X ζ)) (X ζ) = μ := fun ζ m => (hS ζ m).1.2
  choose! v boolean_component_weight using fun ζ m => (hS ζ m).2.2.2.2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) main_result_step_three
  have approx_of_leq_R := fun ζ (m : ζ ∈ S') => (h.perturbed_matrix (fun _ => ζ) analyticAt_const (hS' m)).2.self_of_nhds
  have ad : ∀ p' ∈ S', ∀ p ∈ S', respects_quadratic_scaling μ (fun e => v p' e) (X p) ↔ good_sequence_properties (l (X p')) (X p) := fun p' m' p m => by
    rw [← rk p' m']
    exact vanishing_iff_conditions a b (boolean_component_weight p' m') (hS p' m').2.2.2.1 (approx_of_leq_R p m).1
  obtain ⟨p, hp, p', hp', k⟩ := hC (c' * Y) S' v f.1 (y.trans y')
    (fun k => (f.2 k).elim fun e u => u.2.totalDegree_le.trans u.1)
    (fun p m => ⟨hS' m, (evaluation_invariance f (approx_of_leq_R p m).2.2.1).2 (hS p m).2.1, (combined_condition_equiv h b (approx_of_leq_R p m).2.1).2 ⟨(ad p m p m).2 (hS p m).2.2.2.1,
      (h.box p (hS' m)).2.2.2⟩, fun e => ((boolean_component_weight p m).extract_witness_from_existential_bounded_field_degree_framework e).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := box_projection_property _ Y _ y (boolean_component_weight p' m')
      refine ⟨A', a1, fun j => a3 _ 0 (zero_mem _) 0 (fun i i' => (x1 (j, i, i')).trans (c0 3))
        (by rw [transcendence_degree.ad_trivial_kernel]; exact Commute.zero_right _) ((c0_prime_bound j).trans (c0 4)) fun k => (n0_times_c0_cubed_bound (j, k)).trans (c0 5),
        fun t ζ e => combined_condition_additive h a (boolean_component_weight p' m') (hS p' m').2.2.2.1 (a2 t e).1 (a2 t e).2.1 (a2 t e).2.2, fun p m u => ?_⟩
      have u1 := ((combined_condition_equiv h b (approx_of_leq_R p m).2.1).1 u).1
      obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := fiber_norm_scaling _ _ (hS p m).2.2.1 ((ad p' m' p m).1 u1).1
      obtain ⟨-, bound_iterated, k_leq_R_bound, -⟩ := h.box p (hS' m)
      rw [h.fst] at w_of_WEx_identity
      refine a3 p W w_of_EE_identity _ (fun i j => (w_of_WEx_identity i j).trans (c0 2)) ?_ (k_leq_R_bound.trans (c0 1)) fun k => (bound_iterated k).trans (c0 1)
      rw [transcendence_degree.ad_smul_linear_bilinear_symplectic_bounds]
      exact Commute.smul_right (analytic_path_existence.monotone_sub b.aut (maps_into_E_X (approx_of_leq_R p m).1) (v := vec_mul_matrix_col_expansion (v p')) u1.2) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  rw [← rk p' hp'] at k
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', lift_zmod_equidistribution_approximation h b (boolean_component_weight p' hp') (hS p' hp').2.2.2.1 f (hS' hp) k⟩
end automorphic_transfer_framework.N
