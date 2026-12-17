import Proofs.linear_form_interpolation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.rational_polynomial_bounds
open MvPolynomial W W.weighted_homogeneous_constructions A K

def alternating_bilinear_form_siegel_parabolic_covering {e : ℕ} (s : Fin (e + 1) → ℂ) (a G : ℂ) (m : ℕ) (o : Option (Option (Fin e))) : ℂ :=
  o.elim (G / s 0 ^ m) (·.elim (a / s 0) fun j => s j.succ / s 0)

theorem loc_nonvanishing_eventually {α : Type} {Y : Set α} {e : ℕ} {s : α → Fin (e + 1) → ℂ} (h : is_good_basis Y s) (F : MvPolynomial (Fin e) ℂ)
    (k : ∀ x ∈ Y, s x 0 ≠ 0 → eval (fun j => s x j.succ / s x 0) F = 0) : F = 0 := by
  obtain ⟨N, R, a, b⟩ : ∃ N, ∃ R : MvPolynomial (Fin (e + 1)) ℂ, R.IsHomogeneous N ∧ ∀ x : Fin (e + 1) → ℂ, x 0 ≠ 0 →
      eval x R = x 0 ^ N * eval (fun j => x j.succ / x 0) F := by
    clear k
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ a, by simp⟩
    | add _ _ p q =>
      obtain ⟨N, R, a, b⟩ := p
      obtain ⟨N', R', a', b'⟩ := q
      exact ⟨N + N', _, (a.mul (isHomogeneous_X_pow 0 N')).add ((isHomogeneous_X_pow 0 N).mul a'), fun x u => by
        simp only [map_add, map_mul, map_pow, eval_X, b x u, b' x u]; ring⟩
    | mul_X _ j p =>
      obtain ⟨N, R, a, b⟩ := p
      exact ⟨N + 1, _, a.mul (isHomogeneous_X ℂ j.succ), fun x u => by simp only [map_mul, eval_X, b x u]; field_simp; ring⟩
  have := h _ _ (a.mul (isHomogeneous_X ℂ 0)) fun x m => by
    rw [map_mul, eval_X]
    exact mul_eq_zero.2 ((ne_or_eq _ 0).imp_left fun u => by rw [b _ u, k x m u, mul_zero])
  obtain rfl := (mul_eq_zero.1 this).resolve_right (X_ne_zero _)
  exact MvPolynomial.funext fun p => by simpa using (b (Fin.cons 1 p) one_ne_zero).symm

theorem nonvanishing_component_inl {α : Type} {Y : Set α} {e r n : ℕ} {u : α → Option (Fin r) → ℂ} {A : Fin (e + 1) → Fin r → ℂ} {s : α → Fin (e + 1) → ℂ}
    (hs : ∀ x j, ∑ k, A j k * u x (some k) = s x j) (fa : ∀ T, compatible_subring_structure T → (∀ j, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y (option_degree_weight n) u (height_inv_real_le_two some (A j)) ∈ T) → ∀ x, x ∈ T)
    (approx_of_leq_R : ∀ t ∈ polynomial_closure Y (option_degree_weight n) u, t none ≠ 0 → t ∈ differential_matrix_data Y (option_degree_weight n) u) {d₁ d₂ : ℂ} {i : Fin r} {v : Option (Option (Fin e)) → ℂ}
    (ld : ∀ P, (∀ x ∈ Y, s x 0 ≠ 0 → eval (alternating_bilinear_form_siegel_parabolic_covering (s x) (d₁ * u x (some i)) (d₂ * u x none) n) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ Y, s x 0 ≠ 0 ∧ v = alternating_bilinear_form_siegel_parabolic_covering (s x) (d₁ * u x (some i)) (d₂ * u x none) n := by
  have lc : ∀ (l : ℂ) x j, eval (fun o => l ^ option_degree_weight n o * u x o) (height_inv_real_le_two some (A j)) = l * s x j := fun l x j => by
    rw [eval_comp_matrix_hom, ← hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [option_degree_weight, Option.elim_some]; ring
  let g : Option (Option (Option (Fin e))) → MvPolynomial (Option (Fin r)) ℂ := fun o =>
    o.elim (height_inv_real_le_two some (A 0)) (·.elim (C d₂ * X none) (·.elim (C d₁ * X (some i)) fun j => height_inv_real_le_two some (A j.succ)))
  have ge : ∀ x o, eval (fun o => (s x 0)⁻¹ ^ option_degree_weight n o * u x o) (g (some o)) = alternating_bilinear_form_siegel_parabolic_covering (s x) (d₁ * u x (some i)) (d₂ * u x none) n o := by
    rintro x (_ | _ | j)
    · simp only [g, alternating_bilinear_form_siegel_parabolic_covering, option_degree_weight, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · simp only [g, alternating_bilinear_form_siegel_parabolic_covering, option_degree_weight, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · exact (lc _ x _).trans (inv_mul_eq_div _ _)
  obtain ⟨t, a, b⟩ := up g (fun T k s => fa T k (Fin.cases (s none) fun j => s (some (some (some j))))) (·.elim 1 v) fun F k => by
    have e : ∀ v : Option (Option (Fin e)) → ℂ, eval v (aeval (fun o : Option _ => o.elim 1 X) F) = eval (·.elim 1 v) F :=
      fun v => (aeval_evaluation_formula _ _ _).trans (congrArg (eval · F) (_root_.funext fun o => by cases o <;> simp))
    rw [← e]
    refine ld _ fun x a s0 => ?_
    rw [e, ← cayley_transform_equation.1 k _ ⟨x, a, (s x 0)⁻¹, rfl⟩, aeval_evaluation_formula]
    exact congrArg (eval · F) (_root_.funext fun o => o.casesOn ((lc _ x 0).trans (inv_mul_cancel₀ s0)).symm fun o => (ge x o).symm)
  obtain ⟨x, a', l, rfl⟩ := approx_of_leq_R t a fun q => v0 ((b (some none)).symm.trans (by simp [g, q]))
  have k : l * s x 0 = 1 := (lc l x 0).symm.trans (b none)
  obtain rfl := eq_inv_of_mul_eq_one_left k
  exact ⟨x, a', right_ne_zero_of_mul_eq_one k, _root_.funext fun o => (b (some o)).symm.trans (ge x o)⟩

theorem rational_num_bound {a s W δ F K C u t : ℝ} {n w e : ℕ} (a0 : 0 ≤ a) (s0 : 0 < s) (vanishing_propagation : 0 < W) (ackermann_13 : 0 ≤ F) (u0 : 0 ≤ u) (t0 : 0 < t)
    (C0 : 0 ≤ C) (l : F ≤ C * δ) (h : a ^ (n * e) * (s ^ e * δ) ^ (w * (n + 1) * e + 1) ≤ K * W ^ (w * (n + 1) * e)) :
    (u * a / s / (t * W ^ w / s ^ (w * e + 1)) * F ^ w) ^ (n * e) * F ^ (w * e + 1) ≤
      (u / t) ^ (n * e) * C ^ (w * (n + 1) * e + 1) * K / t ^ e * (t * W ^ w / s ^ (w * e + 1)) ^ e :=
  calc _ = (u / t) ^ (n * e) * (a ^ (n * e) * (s ^ e * F) ^ (w * (n + 1) * e + 1)) / (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by
        simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring
    _ ≤ (u / t) ^ (n * e) * (a ^ (n * e) * (s ^ e * (C * δ)) ^ (w * (n + 1) * e + 1)) / (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by
        gcongr
    _ = (u / t) ^ (n * e) * (C ^ (w * (n + 1) * e + 1) * (a ^ (n * e) * (s ^ e * δ) ^ (w * (n + 1) * e + 1))) /
          (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by rw [mul_left_comm (s ^ e), mul_pow C, mul_left_comm (a ^ _)]
    _ ≤ (u / t) ^ (n * e) * (C ^ (w * (n + 1) * e + 1) * (K * W ^ (w * (n + 1) * e))) /
          (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by gcongr
    _ = _ := by simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring

variable {D : data_bundle_almost_complex_lattice_automorphic} {M w r Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {y : vec_2 D.n ℝ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ}
  {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {A : Fin (derivation_as_end D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
variable (w z β A lam d₁ d₂ i) in
abbrev label_set (x : vec_2 D.n ℝ) : Option (Option (Fin (derivation_as_end D))) → ℂ :=
  alternating_bilinear_form_siegel_parabolic_covering (sc_from_ack_two z A x) (d₁ * z x i) (d₂ * (lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w)) (w * (derivation_as_end D + 1) + 1)

theorem main_theorem_vanishing_implication (bs : divisibility_base_property) (bounded_of_succ : generic_point_dense_in_prime_variety_smoothness_elimination_density_2) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (c : local_chart_structure_nonvanishing_interpolation D β cd) (E : embedding_data_automorphic_transfer_framework D M w z Δ) (proper_subgroup_existence : symmetric_matrix_def z A) {v}
    (ld : ∀ P, (∀ x ∈ D.X, sc_from_ack_two z A x 0 ≠ 0 → eval (label_set w z β A lam d₁ d₂ i x) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ D.X, sc_from_ack_two z A x 0 ≠ 0 ∧ v = label_set w z β A lam d₁ d₂ i x :=
  have S : automorphic_data_structure_automorphic_equivariance_bounds M w z (option_degree_weight (w * (derivation_as_end D + 1) + 1)) (fun x o => o.elim (lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w) (z x)) some :=
    ⟨fun o => o.casesOn (bounded_fn_smul lam (power_of_bounded_function_q_submodule_and_formal_series (composed_map_symplectic_at_scaled_weight pr E c.bs A) w)) fun k => (mul_one w).symm ▸ E.theta_specialization k, fun _ => rfl, fun _ _ => rfl⟩
  nonvanishing_component_inl (s := sc_from_ack_two z A) (fun _ _ => rfl) (subalgebra_containment E E.pos.2.1 S proper_subgroup_existence) (fun t a b => c.eval_at_o bs bounded_of_succ E S (isWeightedHomogeneous_X ℂ _ none)
    (by simp only [eval_X]; exact c.asymptotic_decay_of_linear_combination E A lam) a (by rwa [eval_X])) ld v0

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.rational_polynomial_bounds
