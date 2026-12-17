import Proofs.cartan_involution_form

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.sl2_triple_quadratic_forms
open almost_complex_lattice_automorphic.N.A Module

theorem step_2a5_reduction {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {E H F : A} (r1 : E * F = F * E + H)
    (r2 : H * E = E * H + 2 * E) (minimum_exponential_sum_implies_zero_derivative : H * F = F * H - 2 * F) (c : E * E * E = 0) :
    E * E * H = -(2 * (E * E)) ∧ E * H * H * H + 3 * (E * H * H) + 2 * (E * H) = 0 ∧ H * H * H * H * H = 5 * (H * H * H) - 4 * H := by
  have d : ∀ (n : ℕ) (x : A), n ≠ 0 → n • x = 0 → x = 0 := fun n x h e => by
    rw [← Nat.cast_smul_eq_nsmul K] at e
    exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h)
  have a : E * E * F = F * E * E + 2 * (E * H) + 2 * E := by
    linear_combination (norm := noncomm_ring) E * r1 + r1 * E + r2
  have a1 : E * E * H + 2 * (E * E) = 0 := d 3 _ (by norm_num) (by
    linear_combination (norm := noncomm_ring) c * F - F * c - E * a - r1 * E * E - r2 * E - E * r2)
  have a2 : E * H * H + E * H - F * E * E = 0 := d 2 _ (by norm_num) (by
    linear_combination (norm := noncomm_ring) a1 * F - E * E * minimum_exponential_sum_implies_zero_derivative - a * H - F * a1)
  have a3 : H * H * H - 3 * (H * H) + 2 * H + F * E * H * H - 5 * (F * E * H) - F * F * E * E = 0 := by
    linear_combination (norm := noncomm_ring) a2 * F + F * a - E * H * minimum_exponential_sum_implies_zero_derivative - E * minimum_exponential_sum_implies_zero_derivative * H + E * minimum_exponential_sum_implies_zero_derivative - r1 * (H * H - 3 * H + 2)
  have a_le_t_minus_invR_times_J_with_Q : E * H * H * H + 3 * (E * H * H) + 2 * (E * H) = 0 := by
    linear_combination (norm := noncomm_ring) a2 * (H + 2) + F * a1
  exact ⟨eq_neg_of_add_eq_zero_left a1, a_le_t_minus_invR_times_J_with_Q, by
    linear_combination (norm := noncomm_ring) a3 * (H * H + 3 * H + 2) - F * a_le_t_minus_invR_times_J_with_Q * (H - 5) + F * F * a1 * (H + 1)⟩

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {e h f y u v w : G} {l : ℝ}
structure irreducible_triple_structure (e h f : G) : Prop where
  c : ∀ u : G, ⁅e, ⁅e, ⁅e, u⁆⁆⁆ = 0
  eval_shifted : ⁅e, f⁆ = h
  he : ⁅h, e⁆ = (2 : ℝ) • e
  hf : ⁅h, f⁆ = (-2 : ℝ) • f

namespace irreducible_triple_structure
variable (T : irreducible_triple_structure e h f)
include T
theorem operator_selector (u : G) : ⁅e, ⁅e, ⁅h, u⁆⁆⁆ = (-2 : ℝ) • ⁅e, ⁅e, u⁆⁆ ∧
    ⁅h, ⁅h, ⁅h, ⁅h, ⁅h, u⁆⁆⁆⁆⁆ = (5 : ℝ) • ⁅h, ⁅h, ⁅h, u⁆⁆⁆ - (4 : ℝ) • ⁅h, u⁆ := by
  obtain ⟨a, -, b⟩ := step_2a5_reduction (K := ℝ) (E := ad e) (H := ad h) (F := ad f)
    (LinearMap.ext fun x => by simp [← T.eval_shifted]) (LinearMap.ext fun x => by
      have := leibniz_lie h e x
      simp [this, T.he, two_smul, two_mul, add_comm]) (LinearMap.ext fun x => by
      have := leibniz_lie h f x
      simp [this, T.hf, two_smul, two_mul, sub_eq_neg_add]) (LinearMap.ext T.c)
  have a := LinearMap.congr_fun a u
  have b := LinearMap.congr_fun b u
  simp only [End.mul_apply, LieAlgebra.ad_apply, LinearMap.neg_apply, LinearMap.sub_apply, End.ofNat_apply] at a b
  exact ⟨by rw [a]; module, by rw [b]; module⟩
theorem up (a : ⁅h, u⁆ = l • u) : ⁅h, ⁅e, u⁆⁆ = (2 + l) • ⁅e, u⁆ := bracket_eigenvalue_sum T.he a
theorem bounded_of_succ (a : ⁅h, u⁆ = l • u) : ⁅h, ⁅f, u⁆⁆ = (-2 + l) • ⁅f, u⁆ := bracket_eigenvalue_sum T.hf a
theorem w_is_grade_zero (a : ⁅h, u⁆ = l • u) (n : 2 < |l|) : u = 0 := by
  have b := (T.operator_selector u).2
  simp only [a, lie_smul, smul_smul, ← sub_smul] at b
  have k : 4 < l * l := by rw [← abs_mul_abs_self]; nlinarith
  refine (smul_eq_zero.1 (show (l * ((l * l - 1) * (l * l - 4))) • u = 0 by rw [← sub_eq_zero.2 b]; module)).resolve_left
    (mul_ne_zero (fun z => by rw [z] at k; linarith) (mul_pos (by linarith) (by linarith)).ne')
theorem tower_one_lower_bound {k : ℝ} (a : ⁅h, u⁆ = l • u) (b : ⁅h, v⁆ = k • v) (n : 2 < l + k) : ⁅u, v⁆ = 0 :=
  T.w_is_grade_zero (bracket_eigenvalue_sum a b) (n.trans_le (le_abs_self _))
theorem double_bracket_ef_eigenvalue (a : ⁅h, u⁆ = l • u) (n : 0 < l) : ⁅e, ⁅f, u⁆⁆ = l • u := by
  rw [leibniz_lie, T.eval_shifted, a, T.tower_one_lower_bound T.he a (by linarith), lie_zero, add_zero]
theorem c_vertex_element (u : G) : ∃ a b c d g : G, u = a + b + c + d + g ∧ ⁅h, a⁆ = (-2 : ℝ) • a ∧ ⁅h, b⁆ = (-1 : ℝ) • b ∧
    ⁅h, c⁆ = (0 : ℝ) • c ∧ ⁅h, d⁆ = (1 : ℝ) • d ∧ ⁅h, g⁆ = (2 : ℝ) • g := by
  let s := fun a b c d g : ℝ => a • u + b • ⁅h, u⁆ + c • ⁅h, ⁅h, u⁆⁆ + d • ⁅h, ⁅h, ⁅h, u⁆⁆⁆ + g • ⁅h, ⁅h, ⁅h, ⁅h, u⁆⁆⁆⁆
  refine ⟨s 0 (1 / 12) (-1 / 24) (-1 / 12) (1 / 24), s 0 (-2 / 3) (2 / 3) (1 / 6) (-1 / 6), s 1 0 (-5 / 4) 0 (1 / 4),
    s 0 (2 / 3) (2 / 3) (-1 / 6) (-1 / 6), s 0 (-1 / 12) (-1 / 24) (1 / 12) (1 / 24), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [s, lie_add, lie_smul, (T.operator_selector u).2] <;> module
end irreducible_triple_structure

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem kappa_uv_vanishes_nonzero_eigenvalue_sum (C : cartan_involution_structure κ θ) {k : ℝ} (a : ⁅h, u⁆ = l • u) (b : ⁅h, v⁆ = k • v) (n : l + k ≠ 0) : κ u v = 0 := by
  have := C.action_preserves_membership h u v
  simp only [a, b, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linarith)).resolve_left n
theorem irreducible_triple_structure.integrable_zero_2 (T : irreducible_triple_structure e h f) (C : cartan_involution_structure κ θ) (a : ⁅h, u⁆ = l • u) (n : ∀ w, ⁅h, w⁆ = -l • w → κ w u = 0) : u = 0 := by
  have z : ∀ (k : ℝ) w, ⁅h, w⁆ = k • w → κ u w = 0 := fun k w b =>
    (eq_or_ne (l + k) 0).elim (fun c => (C.symm _ _).trans (n w (by rwa [neg_eq_of_add_eq_zero_right c]))) (kappa_uv_vanishes_nonzero_eigenvalue_sum C a b)
  obtain ⟨a, b, c, d, g, s, a1, bound_iterated, c1, d1, g1⟩ := T.c_vertex_element (θ u)
  exact C.q_vanishes_beyond_n (by simp only [cartan_involution_structure.twisted_bilinear_form_eval, s, map_add, z _ _ a1, z _ _ bound_iterated, z _ _ c1, z _ _ d1, z _ _ g1, add_zero, neg_zero])
theorem irreducible_triple_structure.eigenvalue_2_decomposition_partial (T : irreducible_triple_structure e h f) (C : cartan_involution_structure κ θ) (n : ∀ w, ⁅h, w⁆ = (2 : ℝ) • w → κ w u = 0) : ∃ b c d g : G, u = b + c + d + g ∧
    ⁅h, b⁆ = (-1 : ℝ) • b ∧ ⁅h, c⁆ = (0 : ℝ) • c ∧ ⁅h, d⁆ = (1 : ℝ) • d ∧ ⁅h, g⁆ = (2 : ℝ) • g ∧
      ((∀ w, ⁅h, w⁆ = (1 : ℝ) • w → κ w u = 0) → b = 0) := by
  obtain ⟨a, b, c, d, g, rfl, a1, bound_iterated, c1, d1, g1⟩ := T.c_vertex_element u
  obtain rfl : a = 0 := T.integrable_zero_2 C a1 fun w m => by
    rw [neg_neg] at m
    simpa [kappa_uv_vanishes_nonzero_eigenvalue_sum C m bound_iterated (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C m c1 (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C m d1 (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C m g1 (by norm_num)] using n w m
  exact ⟨b, c, d, g, by rw [zero_add], bound_iterated, c1, d1, g1, fun n => T.integrable_zero_2 C bound_iterated fun w m => by
    rw [neg_neg] at m
    simpa [kappa_uv_vanishes_nonzero_eigenvalue_sum C m c1 (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C m d1 (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C m g1 (by norm_num)] using n w m⟩
theorem irreducible_triple_structure.lift (T : irreducible_triple_structure e h f) (C : cartan_involution_structure κ θ) (a : ⁅h, u⁆ = (1 : ℝ) • u) (b : ⁅h, v⁆ = (2 : ℝ) • v)
    (n : ∀ w, ⁅h, w⁆ = (1 : ℝ) • w ∨ ⁅h, w⁆ = (2 : ℝ) • w → κ w (θ (h + u + v)) = 0) : θ (h + u + v) = -(h + u + v) := by
  obtain ⟨b', c, d, g, s, -, c1, d1, g1, z⟩ := T.eigenvalue_2_decomposition_partial C fun w m => n w (.inr m)
  obtain rfl := z fun w m => n w (.inl m)
  have h0 : ⁅h, h⁆ = (0 : ℝ) • h := by simp
  have t : ∀ w : G, ⁅h, w⁆ = (2 : ℝ) • w → ⁅h + u + v, w⁆ = (2 : ℝ) • w ∧ ⁅θ (h + u + v), w⁆ = ⁅c, w⁆ := fun w m => by
    simp [s, m, T.tower_one_lower_bound a m (by norm_num), T.tower_one_lower_bound b m (by norm_num), T.tower_one_lower_bound d1 m (by norm_num), T.tower_one_lower_bound g1 m (by norm_num), -map_add]
  have k : ⁅c, e⁆ + (2 : ℝ) • e = 0 := C.q_vanishes_beyond_n (by
    have m : ⁅h, ⁅c, e⁆ + (2 : ℝ) • e⁆ = (2 : ℝ) • (⁅c, e⁆ + (2 : ℝ) • e) := by rw [lie_add, bracket_eigenvalue_sum c1 T.he, lie_smul, T.he]; module
    have := C.twisted_form_bracket_identity (θ (h + u + v)) e (⁅c, e⁆ + (2 : ℝ) • e)
    rw [C.sq, (t _ m).1, (t _ T.he).2, map_smul] at this
    rw [map_add (quasi_parallelogram_law κ θ), LinearMap.add_apply, this, map_smul (quasi_parallelogram_law κ θ), LinearMap.smul_apply, neg_add_cancel])
  have matrix_left_inverse : κ h (h + c) = 0 := by
    have := C.action_preserves_membership e f (h + c)
    rw [T.eval_shifted, ← lie_skew, add_lie, T.he, add_comm _ ⁅c, e⁆, k] at this
    simpa using this
  have unit_shift_lemma : κ (h + u + v) (h + u + v + θ (h + u + v)) = 0 := by
    rw [s]
    rw [map_add] at matrix_left_inverse
    simp [kappa_uv_vanishes_nonzero_eigenvalue_sum C h0 a, kappa_uv_vanishes_nonzero_eigenvalue_sum C h0 b, kappa_uv_vanishes_nonzero_eigenvalue_sum C h0 d1, kappa_uv_vanishes_nonzero_eigenvalue_sum C h0 g1, kappa_uv_vanishes_nonzero_eigenvalue_sum C a h0, kappa_uv_vanishes_nonzero_eigenvalue_sum C b h0, kappa_uv_vanishes_nonzero_eigenvalue_sum C a c1, kappa_uv_vanishes_nonzero_eigenvalue_sum C b c1, matrix_left_inverse,
      kappa_uv_vanishes_nonzero_eigenvalue_sum C a a, kappa_uv_vanishes_nonzero_eigenvalue_sum C b b, kappa_uv_vanishes_nonzero_eigenvalue_sum C a d1, kappa_uv_vanishes_nonzero_eigenvalue_sum C b g1, kappa_uv_vanishes_nonzero_eigenvalue_sum C a b (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C b a (by norm_num),
      kappa_uv_vanishes_nonzero_eigenvalue_sum C a g1 (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C b d1 (by norm_num)]
  generalize h + u + v = H at *
  refine eq_neg_of_add_eq_zero_right (C.q_vanishes_beyond_n ?_)
  have : θ (H + θ H) = H + θ H := by rw [map_add, C.sq, add_comm]
  rw [cartan_involution_structure.twisted_bilinear_form_eval, this, map_add κ, LinearMap.add_apply, C.iso, this, unit_shift_lemma, add_zero, neg_zero]

structure triplet_structure (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) : Prop extends cartan_involution_structure κ θ where
  coefficient_true_branch : ∀ u, θ u = u + (2 : ℝ) • ⁅y, ⁅y, u⁆⁆
  tuple_x : ∀ u : G, ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = -⁅y, u⁆
namespace triplet_structure
variable (P : triplet_structure κ θ y)
include P
theorem top_level_sigma_equals_base (u : G) : θ ⁅y, u⁆ = -⁅y, u⁆ := by rw [P.coefficient_true_branch, P.tuple_x]; module
theorem pos_sqrt_matrix (u v : G) : quasi_parallelogram_law κ θ u ⁅y, v⁆ = κ u ⁅y, v⁆ := by rw [cartan_involution_structure.twisted_bilinear_form_eval, P.top_level_sigma_equals_base, map_neg, neg_neg]
theorem imag_det_def (u : G) : quasi_parallelogram_law κ θ u u = 2 * quasi_parallelogram_law κ θ ⁅y, u⁆ ⁅y, u⁆ - κ u u := by
  rw [P.pos_sqrt_matrix, P.action_preserves_membership, cartan_involution_structure.twisted_bilinear_form_eval, P.coefficient_true_branch, map_add, map_smul, smul_eq_mul]; ring
theorem pm_identity (u : G) : quasi_parallelogram_law κ θ ⁅y, ⁅y, u⁆⁆ ⁅y, ⁅y, u⁆⁆ = quasi_parallelogram_law κ θ ⁅y, u⁆ ⁅y, u⁆ := by rw [P.pos_sqrt_matrix, P.pos_sqrt_matrix, P.action_preserves_membership, P.tuple_x, map_neg, neg_neg]
theorem neg_2 (T : irreducible_triple_structure e h f) {c : G} (a : ⁅h, u⁆ = (1 : ℝ) • u) (b : ⁅h, v⁆ = (2 : ℝ) • v) (d : ⁅h, c⁆ = (2 : ℝ) • c)
    (m : ⁅y, h + u + v - ⁅y, c⁆⁆ = 0) : θ (h + u + v) = -(h + u + v) := T.lift P.tocartan_involution_structure a b fun w n => by
  obtain ⟨l, p_adic_prime_nonzero, n⟩ : ∃ l : ℝ, 0 < l ∧ ⁅h, w⁆ = l • w := n.elim (⟨1, one_pos, ·⟩) (⟨2, two_pos, ·⟩)
  have := P.action_preserves_membership c w y
  rw [T.tower_one_lower_bound d n (by linarith), ← lie_skew c] at this
  rw [lie_sub, sub_eq_zero] at m
  rw [P.coefficient_true_branch, m, P.tuple_x]
  simpa [kappa_uv_vanishes_nonzero_eigenvalue_sum P.tocartan_involution_structure n (k := 0) (v := h) (by simp) (by linarith), kappa_uv_vanishes_nonzero_eigenvalue_sum P.tocartan_involution_structure n a (by linarith),
    kappa_uv_vanishes_nonzero_eigenvalue_sum P.tocartan_involution_structure n b (by linarith)] using this.symm
variable [FiniteDimensional ℝ G]
theorem star (T : irreducible_triple_structure e h f) (hy : ∀ a m w : G, ⁅y, m⁆ = a → ⁅y, a⁆ = -m → ⁅h, w⁆ = (1 : ℝ) • w → ∀ ε > 0, ∃ (t : ℝ) (θ' : G →ₗ[ℝ] G),
    cartan_involution_structure κ θ' ∧ quasi_parallelogram_law κ θ' w w ≤ ε ∧ θ' (m + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, m⁆⁆) = -(m + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, m⁆⁆)) :
    ∃ u v c : G, ⁅h, u⁆ = (1 : ℝ) • u ∧ ⁅h, v⁆ = (2 : ℝ) • v ∧ ⁅h, c⁆ = (2 : ℝ) • c ∧ ⁅y, h + u + v - ⁅y, c⁆⁆ = 0 := by
  have C := P.tocartan_involution_structure
  obtain ⟨_, ⟨_, r1, rfl⟩, o⟩ := P.proj ((ev h 1 ⊔ ev h 2 ⊔ (ev h 2).map (ad y)).map (ad y)) ⁅y, h⁆
  obtain ⟨_, r2, _, ⟨c, c1, rfl⟩, rfl⟩ := Submodule.mem_sup.1 r1
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 r2
  refine ⟨-u, -v, c, J_mem_ev_J.1 (neg_mem u1), J_mem_ev_J.1 (neg_mem v1), J_mem_ev_J.1 c1, ?_⟩
  have e1 : ⁅y, h⁆ - ad y (u + v + ad y c) = ⁅y, h + -u + -v - ⁅y, c⁆⁆ := by
    simp only [LieAlgebra.ad_apply, ← lie_sub]; congr 1; abel
  have one_le_two_pow_nat : quasi_parallelogram_law κ θ ⁅y, h⁆ ⁅y, h + -u + -v - ⁅y, c⁆⁆ = quasi_parallelogram_law κ θ ⁅y, h + -u + -v - ⁅y, c⁆⁆ ⁅y, h + -u + -v - ⁅y, c⁆⁆ := by
    rw [← e1, map_sub (quasi_parallelogram_law κ θ), LinearMap.sub_apply, o _ ⟨_, r1, rfl⟩, sub_zero]
  rw [e1] at o
  generalize h + -u + -v - ⁅y, c⁆ = z at *
  have option_elim_int : ∀ w ∈ ev h 1 ⊔ ev h 2, κ w ⁅y, ⁅y, z⁆⁆ = 0 := fun w n => by
    simpa [P.pos_sqrt_matrix, P.action_preserves_membership] using o _ ⟨w, Submodule.mem_sup_left n, rfl⟩
  have om : ∀ w, ⁅h, w⁆ = (2 : ℝ) • w → κ w ⁅y, z⁆ = 0 := fun w n => by
    simpa [P.pos_sqrt_matrix, P.action_preserves_membership, P.tuple_x, -lie_skew] using o _ ⟨_, Submodule.mem_sup_right ⟨w, J_mem_ev_J.2 n, rfl⟩, rfl⟩
  obtain ⟨b, a0, a1, a2, property_B_monotone_in_R, -, h_gcd_dvd_2, a_pow_le_a_pow, h_rpow_nonneg, k⟩ := T.eigenvalue_2_decomposition_partial C fun w n => option_elim_int w (Submodule.mem_sup_right (J_mem_ev_J.2 n))
  obtain rfl := k fun w n => option_elim_int w (Submodule.mem_sup_left (J_mem_ev_J.2 n))
  obtain ⟨b, m0, m1, double_poly_map, submatrix_2, bound_iterated, m_zero_one_eq_zero, card_bound_2, h_eigenvalue_bound, k⟩ := T.eigenvalue_2_decomposition_partial C om
  have idempotent_commutes_with_a : ⁅h, ⁅e, ⁅y, ⁅y, z⁆⁆⁆⁆ = (2 : ℝ) • ⁅e, ⁅y, ⁅y, z⁆⁆⁆ := by
    simpa [property_B_monotone_in_R, T.tower_one_lower_bound T.he a_pow_le_a_pow (by norm_num), T.tower_one_lower_bound T.he h_rpow_nonneg (by norm_num)] using T.up h_gcd_dvd_2
  have em : ⁅e, ⁅e, ⁅y, z⁆⁆⁆ = 0 := by
    simp [submatrix_2, T.tower_one_lower_bound T.he (T.up bound_iterated) (by norm_num), T.tower_one_lower_bound T.he (T.up m_zero_one_eq_zero) (by norm_num), T.tower_one_lower_bound T.he card_bound_2 (by norm_num),
      T.tower_one_lower_bound T.he h_eigenvalue_bound (by norm_num)]
  obtain rfl := k fun w n => pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (le_of_forall_pos_le_add fun ε ε0 => by
    have nn := (C.twisted_form_nonneg ⁅y, z⁆).trans_eq (P.pos_sqrt_matrix _ _)
    obtain ⟨t, θ', C', q, p⟩ := hy _ _ w rfl (P.tuple_x z) n (ε / (κ ⁅y, z⁆ ⁅y, z⁆ + 1)) (by positivity)
    rw [em, smul_zero, sub_zero] at p
    have := C'.cons_bit w (⁅y, z⁆ + t • ⁅e, ⁅y, ⁅y, z⁆⁆⁆)
    rw [cartan_involution_structure.twisted_bilinear_form_eval _ (_ + _), cartan_involution_structure.twisted_bilinear_form_eval _ (_ + _), p] at this
    simp only [map_neg, neg_neg, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, kappa_uv_vanishes_nonzero_eigenvalue_sum C n idempotent_commutes_with_a (by norm_num),
      kappa_uv_vanishes_nonzero_eigenvalue_sum C idempotent_commutes_with_a idempotent_commutes_with_a (by norm_num), om _ idempotent_commutes_with_a, C.symm ⁅y, z⁆ ⁅e, _⁆, smul_zero, add_zero] at this
    rw [le_div_iff₀ (by positivity)] at q
    nlinarith [C'.twisted_form_nonneg w]) (sq_nonneg _))
  obtain ⟨_, r, o⟩ := P.proj (ev h 1 ⊔ ev h 2) h
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 r
  have double_submodule_via_product := J_mem_ev_J.1 (neg_mem u1)
  have v2 := J_mem_ev_J.1 (neg_mem v1)
  have H := T.lift C double_submodule_via_product v2 fun w n => by
    have := o w (n.elim (fun n => Submodule.mem_sup_left (J_mem_ev_J.2 n)) fun n => Submodule.mem_sup_right (J_mem_ev_J.2 n))
    rwa [cartan_involution_structure.twisted_bilinear_form_eval, neg_eq_zero, show h - (u + v) = h + -u + -v by abel] at this
  have integer_matrix_one : ⁅h + -u + -v, ⁅y, z⁆⁆ = 0 := C.q_vanishes_beyond_n (by
    have s : ⁅h + -u + -v, ⁅y, z⁆⁆ = (m1 + ⁅-u, m0⁆) + ((2 : ℝ) • double_poly_map + ⁅-u, m1⁆ + ⁅-v, m0⁆) := by
      simp only [submatrix_2, add_lie, lie_add, zero_add, m_zero_one_eq_zero, card_bound_2, h_eigenvalue_bound, T.tower_one_lower_bound double_submodule_via_product h_eigenvalue_bound (by norm_num), T.tower_one_lower_bound v2 card_bound_2 (by norm_num),
        T.tower_one_lower_bound v2 h_eigenvalue_bound (by norm_num)]
      module
    have s1 : ⁅h, m1 + ⁅-u, m0⁆⁆ = (1 : ℝ) • (m1 + ⁅-u, m0⁆) := by rw [lie_add, card_bound_2, bracket_eigenvalue_sum double_submodule_via_product m_zero_one_eq_zero]; module
    have s2 : ⁅h, (2 : ℝ) • double_poly_map + ⁅-u, m1⁆ + ⁅-v, m0⁆⁆ = (2 : ℝ) • ((2 : ℝ) • double_poly_map + ⁅-u, m1⁆ + ⁅-v, m0⁆) := by
      rw [lie_add, lie_add, lie_smul, h_eigenvalue_bound, bracket_eigenvalue_sum double_submodule_via_product card_bound_2, bracket_eigenvalue_sum v2 m_zero_one_eq_zero]; module
    rw [cartan_involution_structure.twisted_bilinear_form_eval, C.lie, H, P.top_level_sigma_equals_base, neg_lie, lie_neg, neg_neg, s, map_add, map_add κ, LinearMap.add_apply, LinearMap.add_apply,
      kappa_uv_vanishes_nonzero_eigenvalue_sum C s1 s1 (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C s1 s2 (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C s2 s1 (by norm_num), kappa_uv_vanishes_nonzero_eigenvalue_sum C s2 s2 (by norm_num)]
    simp)
  have total_scale := C.action_preserves_membership ⁅y, z⁆ (h + -u + -v) y
  rw [← lie_skew ⁅y, z⁆ (_ + _), integer_matrix_one, ← lie_skew ⁅y, z⁆ y] at total_scale
  refine C.q_vanishes_beyond_n ?_
  rw [← one_le_two_pow_nat, P.pos_sqrt_matrix, P.action_preserves_membership]
  simpa [option_elim_int u (Submodule.mem_sup_left u1), option_elim_int v (Submodule.mem_sup_right v1), -lie_skew] using total_scale.symm
end triplet_structure

theorem quadratic_form_bound_by_rank [FiniteDimensional ℝ G] (C : cartan_involution_structure κ θ) {B : ℝ} (b : ∀ v, quasi_parallelogram_law κ θ ⁅u, v⁆ ⁅u, v⁆ ≤ B * quasi_parallelogram_law κ θ v v) :
    quasi_parallelogram_law κ θ u u ≤ finrank ℝ G * B := by
  let _ := C.index_type_constructor.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.index_type_constructor.toCore
  let o := stdOrthonormalBasis ℝ G
  have e : quasi_parallelogram_law κ θ (θ u) (θ u) = ∑ i, quasi_parallelogram_law κ θ ⁅θ (θ u), o i⁆ ⁅θ (θ u), o i⁆ := by
    rw [cartan_involution_structure.twisted_bilinear_form_eval, C.tr, LinearMap.trace_eq_sum_inner _ o, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.twisted_form_symmetric _ _).trans (C.twisted_form_bracket_identity _ _ _))
  rw [← C.twisted_form_theta_invariant, e, C.sq]
  refine (Finset.sum_le_card_nsmul _ _ B fun i _ => (b _).trans_eq ?_).trans_eq (by simp)
  rw [show quasi_parallelogram_law κ θ (o i) (o i) = 1 from (real_inner_self_eq_norm_sq (o i)).trans (by rw [o.norm_eq_one, one_pow]), mul_one]
theorem aeval_intertwining (C : cartan_involution_structure κ θ) : ∃ q : Seminorm ℝ G, ∀ u, q u ^ 2 = quasi_parallelogram_law κ θ u u := by
  let _ := C.index_type_constructor.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.index_type_constructor.toCore
  exact ⟨normSeminorm ℝ G, fun u => (real_inner_self_eq_norm_sq u).symm⟩

omit [LieRing G] [LieAlgebra ℝ G] in
theorem bootstrap_bound_iteration {S : G → Prop} {φ ν : G → ℝ} {B c : ℝ} (n : ∀ u, 0 ≤ ν u) (e_base_sequence : 0 ≤ B) (c0 : 0 ≤ c) (a : ∀ u, S u → φ u ≤ B * ν u)
    (s : ∀ b, 0 ≤ b → (∀ u, S u → φ u ≤ b * ν u) → ∀ u, S u → φ u ≤ (b / 2 + c) * ν u) (m : S u) : φ u ≤ (1 + 2 * c) * ν u := by
  have k : ∀ j : ℕ, ∀ u, S u → φ u ≤ (B / 2 ^ j + 2 * c) * ν u := fun j => by
    induction j with
    | zero => exact fun u m => (a u m).trans (mul_le_mul_of_nonneg_right (by simpa) (n u))
    | succ j i => exact fun u m => (s _ (by positivity) i u m).trans_eq (by ring)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B one_lt_two
  exact (k j u m).trans (mul_le_mul_of_nonneg_right (add_le_add_left ((div_le_one (by positivity)).2 hj.le) _) (n u))

theorem weighted_growth_inequality (P : triplet_structure κ θ y) (T : irreducible_triple_structure e h f) (ν : Seminorm ℝ G) {c t : ℝ} (c1 : 1 ≤ c) (t0 : 0 ≤ t)
    (commutator_x : ∀ a b, ν ⁅a, b⁆ ≤ c * (ν a * ν b)) (iterate_f_bound : ∀ a, -κ a a ≤ (c * ν a) ^ 2) (h_eq_x : quasi_parallelogram_law κ θ y y ≤ c ^ 2)
    (ne : ∀ u, ν ⁅e, u⁆ ≤ c * ν u) (product_sum_eval : ∀ u, ν ⁅f, u⁆ ≤ c * ν u)
    (hy : ∀ u m, m = ⁅y, u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆ - ⁅y, t • ⁅e, u⁆⁆⁆ → quasi_parallelogram_law κ θ m m ≤ (c * ν u) ^ 2) (l : ℤ)
    (a : ⁅h, w⁆ = (l : ℝ) • w) : quasi_parallelogram_law κ θ w w * (1 + t) ^ l ≤ 200 * c ^ 10 * ν w ^ 2 := by
  have C := P.tocartan_involution_structure
  obtain ⟨q, hq⟩ := aeval_intertwining C
  obtain ⟨p, hp⟩ : ∃ p : Seminorm ℝ G, ∀ u, p u = q ⁅y, u⁆ := ⟨q.comp (ad y), fun _ => rfl⟩
  have c0 : 0 ≤ c := by linarith
  have n0 := apply_nonneg ν
  have p0 := apply_nonneg p
  have q0 := apply_nonneg q
  have monomial_to_poly : ∀ {i j : ℕ} {z : ℝ}, i ≤ j → 0 ≤ z → c ^ i * z ≤ c ^ j * z := fun l z => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 l) z
  have cs : ∀ u v, |quasi_parallelogram_law κ θ u v| ≤ q u * q v := fun u v => abs_le_of_sq_le_sq' (by rw [mul_pow, hq, hq]; exact C.cons_bit u v) (by positivity) |> abs_le.2
  have qq : ∀ u, q u ^ 2 = 2 * p u ^ 2 - κ u u := fun u => by rw [hp, hq, hq, P.imag_det_def]
  have zeta_first_n_coords : ∀ {k : ℝ} {u}, ⁅h, u⁆ = k • u → k ≠ 0 → quasi_parallelogram_law κ θ u u = 2 * p u ^ 2 := fun a k => by
    rw [← hq, qq, kappa_uv_vanishes_nonzero_eigenvalue_sum C a a (add_self_eq_zero.not.2 k), sub_zero]
  have pj : ∀ u, p ⁅y, u⁆ = p u := fun u => (sq_eq_sq₀ (p0 _) (p0 _)).1 (by rw [hp, hp, hq, hq, P.pm_identity])
  have st : ∀ (r : Seminorm ℝ G) u, r (t • u) = t * r u := fun r u => by rw [map_smul_eq_mul, Real.norm_of_nonneg t0]
  have hy : ∀ u, p (u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆ - ⁅y, t • ⁅e, u⁆⁆) ≤ c * ν u := fun u =>
    (sq_le_sq₀ (p0 _) (by positivity)).1 (by rw [hp, hq]; exact hy u _ rfl)
  have three_way_shifted_sum : ∀ u, p u ≤ t ^ 2 / 2 * p ⁅e, ⁅e, u⁆⁆ + t * p ⁅e, u⁆ + c * ν u := fun u => by
    have a := le_map_add_map_sub p u ((t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆)
    have b := le_map_add_map_sub p (u - (t ^ 2 / 2) • ⁅e, ⁅e, u⁆⁆) ⁅y, t • ⁅e, u⁆⁆
    rw [pj, st] at b
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at a
    linarith [hy u]
  have iterated_exp_le_b : ∀ v, ⁅e, ⁅e, v⁆⁆ = 0 → (t * p ⁅e, v⁆) ^ 2 ≤ c * (t * q ⁅v, ⁅e, v⁆⁆) + c * ν v * (t * p ⁅e, v⁆) := fun v z => by
    have k := hy v
    rw [z, smul_zero, sub_zero] at k
    rw [← st p, ← st q, ← lie_smul t v]
    generalize t • ⁅e, v⁆ = w at *
    obtain ⟨d, rfl⟩ : ∃ d, v = d + ⁅y, w⁆ := ⟨_, (sub_add_cancel _ _).symm⟩
    rw [add_sub_cancel_right] at k
    have a := (abs_le.1 (cs ⁅d + ⁅y, w⁆, w⁆ y)).2
    have b := (abs_le.1 (cs ⁅y, ⁅y, d⁆⁆ ⁅y, w⁆)).2
    have one_le_y_x : q y ≤ c := (sq_le_sq₀ (q0 _) c0).1 ((hq y).trans_le h_eq_x)
    rw [cartan_involution_structure.twisted_bilinear_form_eval, P.coefficient_true_branch, lie_self, lie_zero, smul_zero, add_zero, C.action_preserves_membership, neg_neg, ← lie_skew, lie_add, map_neg, map_add] at a
    rw [← hp, ← hp, pj, P.pos_sqrt_matrix, C.symm, C.action_preserves_membership, P.tuple_x, map_neg, neg_neg] at b
    have g : p w ^ 2 = -κ w ⁅y, ⁅y, w⁆⁆ := by rw [hp, hq, P.pos_sqrt_matrix, C.action_preserves_membership]
    nlinarith [mul_le_mul_of_nonneg_left one_le_y_x (q0 ⁅d + ⁅y, w⁆, w⁆), mul_le_mul_of_nonneg_right k (p0 w)]
  have hi : ∀ {k : ℝ} {u}, ⁅h, u⁆ = k • u → 0 < k → p u ≤ c * ν u := fun {_ u} a k => by
    simpa [T.tower_one_lower_bound T.he a (by linarith)] using three_way_shifted_sum u
  have w_of_WEx_identity : ∀ {u}, ⁅h, u⁆ = (2 : ℝ) • u → t * p u ≤ 5 * c ^ 3 * ν u := fun {u} m =>
    (bootstrap_bound_iteration (S := fun u => ⁅h, u⁆ = (2 : ℝ) • u) (φ := fun u => t * p u) (B := t * c) (c := 2 * c ^ 3) n0 (by positivity) (by positivity)
      (fun u m => (mul_le_mul_of_nonneg_left (hi m two_pos) t0).trans_eq (by ring)) (fun b index_three i u m => by
        obtain ⟨v, v0, ev, approx_norm⟩ : ∃ v : G, ⁅h, v⁆ = (0 : ℝ) • v ∧ ⁅e, v⁆ = u ∧ ν v ≤ c * ν u := ⟨(2⁻¹ : ℝ) • ⁅f, u⁆, by simp [T.bounded_of_succ m],
          by simp [T.double_bracket_ef_eigenvalue m two_pos], by rw [map_smul_eq_mul]; norm_num; linarith [product_sum_eval u, n0 ⁅f, u⁆]⟩
        have k := iterated_exp_le_b v (by rw [ev, T.tower_one_lower_bound T.he m (by norm_num)])
        have m' := bracket_eigenvalue_sum v0 m
        rw [ev] at k
        rw [zero_add] at m'
        have a1 : q ⁅v, u⁆ ≤ 2 * p ⁅v, u⁆ := (sq_le_sq₀ (q0 _) (by positivity)).1 (by rw [hq, zeta_first_n_coords m' two_ne_zero]; nlinarith)
        have a2 : t * q ⁅v, u⁆ ≤ 2 * (b * (c * (c * ν u * ν u))) := (mul_le_mul_of_nonneg_left a1 t0).trans (by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left ((i _ m').trans (by gcongr; exact (commutator_x _ _).trans (by gcongr))) two_pos.le)
        have a3 : c * ν v ≤ c ^ 3 * ν u := (mul_le_mul_of_nonneg_left approx_norm c0).trans (by linarith [monomial_to_poly (i := 2) (j := 3) (by norm_num) (n0 u)])
        have phi_is_nonzero : 0 ≤ t * p u := by positivity
        have z0 : 0 ≤ c ^ 3 * ν u := by positivity
        have bound_iterated : 0 ≤ b * ν u := by positivity
        have matrix_left_inverse : (t * p u) ^ 2 ≤ 2 * (b * ν u) * (c ^ 3 * ν u) + c ^ 3 * ν u * (t * p u) := by
          linarith [mul_le_mul_of_nonneg_left a2 c0, mul_le_mul_of_nonneg_right a3 phi_is_nonzero]
        rw [show (b / 2 + 2 * c ^ 3) * ν u = b * ν u / 2 + 2 * (c ^ 3 * ν u) by ring]
        generalize t * p u = φ at *
        generalize c ^ 3 * ν u = z at *
        generalize b * ν u = b at *
        by_contra! g
        nlinarith [sq_nonneg (b / 2 - z), mul_self_lt_mul_self (by positivity : 0 ≤ b / 2 + z) (by linarith : b / 2 + z < φ - z)]) m).trans
      (by linarith [monomial_to_poly (i := 0) (j := 3) (by norm_num) (n0 u)])
  have w_is_grade_zero : ∀ {u}, ⁅h, u⁆ = (0 : ℝ) • u → p u ≤ 6 * c ^ 4 * ν u ∧ q u ≤ 13 * c ^ 4 * ν u := fun {u} m => by
    have m' := T.up m
    rw [add_zero] at m'
    have a := three_way_shifted_sum u
    rw [T.tower_one_lower_bound T.he m' (by norm_num), map_zero] at a
    have b := monomial_to_poly (i := 1) (j := 4) (by norm_num) (n0 u)
    have d : q u ≤ 2 * p u + c * ν u := (sq_le_sq₀ (q0 _) (by positivity)).1 (by
      nlinarith [qq u, iterate_f_bound u, mul_nonneg (p0 u) (mul_nonneg c0 (n0 u))])
    constructor <;> linarith [w_of_WEx_identity m', mul_le_mul_of_nonneg_left (ne u) (pow_nonneg c0 3)]
  have w_of_EE_identity : ∀ {v}, ⁅h, v⁆ = (-1 : ℝ) • v → t * p ⁅e, v⁆ ^ 2 ≤ 14 * c ^ 7 * ν v ^ 2 := fun {v} m => by
    have m' := T.up m
    have k := iterated_exp_le_b v (T.tower_one_lower_bound T.he m' (by norm_num))
    have a : q ⁅v, ⁅e, v⁆⁆ ≤ 13 * c ^ 4 * (c * (ν v * (c * ν v))) :=
      (w_is_grade_zero (by simpa [show (-1 : ℝ) + (2 + -1) = 0 by norm_num] using bracket_eigenvalue_sum m m')).2.trans (by gcongr; exact (commutator_x _ _).trans (by gcongr; exact ne v))
    have b : p ⁅e, v⁆ ≤ c * (c * ν v) := (hi m' (by norm_num)).trans (by gcongr; exact ne v)
    rcases t0.eq_or_lt with rfl | t1
    · rw [zero_mul]; positivity
    refine le_of_mul_le_mul_left ?_ t1
    linarith [mul_le_mul_of_nonneg_left a (mul_nonneg c0 t0), mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg c0 (n0 v)) t0),
      monomial_to_poly (i := 3) (j := 7) (by norm_num) (mul_nonneg t0 (sq_nonneg (ν v)))]
  have s0 := sq_nonneg (ν w)
  have t1 : 0 < 1 + t := by linarith
  by_cases g : 2 < |l|
  · rw [T.w_is_grade_zero a (by exact_mod_cast g)]; simp
  obtain ⟨g1, g2⟩ := abs_le.1 (not_lt.1 g)
  interval_cases l <;> push_cast at a
  · have m := T.up a
    rw [add_neg_cancel] at m
    have m' := T.up m
    rw [add_zero] at m'
    have b : p w ≤ 9 * (c ^ 5 * ν w) * (1 + t) := by
      have x := (w_of_WEx_identity m').trans (show _ ≤ 5 * c ^ 3 * (c * (c * ν w)) by gcongr; exact (ne _).trans (by gcongr; exact ne w))
      have x' := (w_is_grade_zero m).1.trans (show _ ≤ 6 * c ^ 4 * (c * ν w) by gcongr; exact ne w)
      linarith [three_way_shifted_sum w, mul_le_mul_of_nonneg_left x t0, mul_le_mul_of_nonneg_left x' t0, monomial_to_poly (i := 1) (j := 5) (by norm_num) (n0 w),
        mul_nonneg (pow_nonneg c0 5) (n0 w), mul_nonneg (mul_nonneg (pow_nonneg c0 5) (n0 w)) t0]
    rw [zeta_first_n_coords a (by norm_num), zpow_neg, zpow_ofNat, mul_inv_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (p0 w) b 2, sq_nonneg (c ^ 5 * ν w * (1 + t))]
  · have b := three_way_shifted_sum w
    rw [T.tower_one_lower_bound T.he (T.up a) (by norm_num), map_zero, mul_zero, zero_add] at b
    rw [zeta_first_n_coords a (by norm_num), zpow_neg_one, mul_inv_le_iff₀ t1]
    linarith [pow_le_pow_left₀ (p0 w) b 2, sq_nonneg (t * p ⁅e, w⁆ - c * ν w), mul_le_mul_of_nonneg_left (w_of_EE_identity a) t0,
      monomial_to_poly (i := 2) (j := 10) (by norm_num) s0, monomial_to_poly (i := 7) (j := 10) (by norm_num) (mul_nonneg t0 s0),
      mul_nonneg (pow_nonneg c0 10) s0, mul_nonneg (pow_nonneg c0 10) (mul_nonneg t0 s0)]
  · rw [zpow_zero, mul_one, ← hq]
    linarith [pow_le_pow_left₀ (q0 w) (w_is_grade_zero a).2 2, monomial_to_poly (i := 8) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]
  · have b := w_of_EE_identity (v := ⁅f, w⁆) (by rw [T.bounded_of_succ a]; norm_num)
    rw [T.double_bracket_ef_eigenvalue a one_pos, one_smul] at b
    rw [zeta_first_n_coords a one_ne_zero, zpow_one]
    linarith [pow_le_pow_left₀ (p0 w) (hi a one_pos) 2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n0 _) (product_sum_eval w) 2) (pow_nonneg c0 7),
      monomial_to_poly (i := 2) (j := 10) (by norm_num) s0, monomial_to_poly (i := 9) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]
  · have b : p w * (1 + t) ≤ 6 * c ^ 3 * ν w := by linarith [w_of_WEx_identity a, hi a two_pos, monomial_to_poly (i := 1) (j := 3) (by norm_num) (n0 w)]
    rw [zeta_first_n_coords a two_ne_zero, zpow_ofNat]
    linarith [pow_le_pow_left₀ (by positivity) b 2, monomial_to_poly (i := 6) (j := 10) (by norm_num) s0, mul_nonneg (pow_nonneg c0 10) s0]

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.sl2_triple_quadratic_forms
