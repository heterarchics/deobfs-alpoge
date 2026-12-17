import Proofs.scaled_factorization_equivariance
import Proofs.theta_function_bounds
import Proofs.polynomial_field_subring
import Proofs.ackermann_valuation_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.scaled_construction_ideal_membership
open almost_complex_lattice_automorphic K
open MvPolynomial hiding funext
open analytic_homogeneous_polynomial_framework (differential_matrix_data)

section
variable {κ μ : Type} {𝒯 : Finset (Finset κ)} {j : ℕ} (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) (p : {p : κ // {p} ∈ 𝒯})
theorem span_inclusion : evaluate_over_D 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • evaluate_over_D 𝒯 j x v := by
  funext ⟨p, c⟩
  rcases c with i | i <;> simp only [evaluate_over_D, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem variable_radius_two : (fun i => (s • evaluate_over_D 𝒯 j x v) (p, .inl i)) = (s * x p ^ j) • x := funext fun _ => (mul_assoc _ _ _).symm
theorem z_in_valuation_subring : (fun a => (s • evaluate_over_D 𝒯 (j + 1) x v) (p, .inr a) * (s • evaluate_over_D 𝒯 (j + 1) x v) (p, .inl p.1) ^ j) =
    (s * x p ^ (j + 1)) ^ (j + 1) • v := funext fun a => by
  simp only [evaluate_over_D, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  ring
end
theorem definable_x {B ι : Type} {Y : Set B} {Z : B → ι → ℂ} {z : ι → ℂ}
    (h : ∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ Y, eval (Z y) P = 0) → eval z P = 0) (G : MvPolynomial ι ℂ)
    (g : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • Z y) G = 0) : eval z G = 0 := by
  simpa only [one_smul] using (main_structure_graded_algebra_evaluation_complex.row_update_single G z).2
    (fun n l => h n _ (homogeneousComponent_isHomogeneous n G) fun y u => (main_structure_graded_algebra_evaluation_complex.row_update_single G _).1 (g y u) n l) 1 one_ne_zero

section
variable {r m b : ℕ} (𝒯 : Finset (Finset (Fin r))) (j : ℕ) (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ) (Y : Set (Fin r → ℂ))
def kl_pair_conditions (z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ) : Prop :=
  ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧ (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ∧ z = c • evaluate_over_D 𝒯 j x v
variable {j Φ Y}
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem construction_in_ideal (B : growth_param_conditions b) (l : r + j + m ≤ b) (d : complex_invariance b (· ∈ Y)) (p : analytic_path_structure b Φ) :
    complex_invariance (A 1 b) fun z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
        ∀ q, (∀ i, z (q, .inl i) = c * (x q.1 ^ j * x i)) ∧ ∀ a, z (q, .inr a) = c * (x q.1 * v a) := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨show r ≤ b by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) j 0 := ⟨show j ≤ b by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) m 0 := ⟨show m ≤ b by omega⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) d).comp
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) p
  exact valuation_bound_implies_coverage B
theorem col_dot_symm (B : growth_param_conditions b) (l : r + j + m ≤ b) (d : complex_invariance b (· ∈ Y)) (p : analytic_path_structure b Φ) : complex_invariance (A 1 b) (kl_pair_conditions 𝒯 j Φ Y) := by
  rintro _ _ _ z e ⟨c, x, v, c0, y, h, rfl⟩
  obtain ⟨c, x, v, c0, y, h, k⟩ := construction_in_ideal 𝒯 B l d p _ _ _ _ e ⟨c, x, v, c0, y, fun w a a' => by
    refine .trans ?_ (h fun a => w (.inr (some a)))
    refine congrArg (eval · Φ) (funext fun c => ?_)
    rcases c with i | _ | i
    exacts [a i, a', rfl], fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  refine ⟨c, x, v, c0, y, fun t => h (Sum.elim x fun o => o.elim (t ⬝ᵥ v) t) (fun _ => rfl) rfl, funext fun ⟨q, i⟩ => ?_⟩
  rcases i with i | i
  exacts [(k q).1 i, (k q).2 i]
variable {𝒯} in
theorem g_S_bound {D : data_bundle_almost_complex_lattice_automorphic} {n : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {u : vec_2 D.n ℝ → Fin m → ℂ} (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting D.X θ 𝒯)
    (scaling_factor_existence : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ t, ev Φ (s • θ y) (t ⬝ᵥ (s ^ (n + 1) • u y)) t = 0)
    {z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ} (p : {p : Fin r // {p} ∈ 𝒯}) (z0 : z (p, .inl p.1) ≠ 0)
    (h : ∀ i (P : MvPolynomial _ ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (evaluate_over_D 𝒯 (n + 1) (θ y) (u y)) P = 0) → eval z P = 0) :
    kl_pair_conditions 𝒯 (n + 1) Φ (differential_matrix_data D.X θ) z := by
  have integer_matrix_one := pow_ne_zero (n + 1) z0
  refine ⟨_, fun i => z (p, .inl i), fun a => z (p, .inr a) * z (p, .inl p.1) ^ n, inv_ne_zero integer_matrix_one, ?_, fun t => ?_, ?_⟩
  · refine monomial_to_poly.image _ (fun e => z0 (congrFun e p)) ⟨_, p.2, by simpa using z0⟩ fun i P hP v => ?_
    have := h i (rename (fun i : Fin r => (p, Sum.inl i)) P) hP.rename_isHomogeneous fun y hy => by
      rw [eval_rename, show evaluate_over_D 𝒯 (n + 1) (θ y) (u y) ∘ (fun i : Fin r => (p, Sum.inl i)) = θ y p ^ (n + 1) • θ y from rfl,
        theta_series_lie_algebra.hom_preserves_smul hP, v y hy, mul_zero]
    rw [eval_rename] at this
    exact this
  · obtain ⟨G, hG⟩ : ∃ G : MvPolynomial ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) ℂ, ∀ w, eval w G = w (p, .inl p.1) *
        ev Φ (fun i => w (p, .inl i)) (t ⬝ᵥ fun a => w (p, .inr a) * w (p, .inl p.1) ^ n) t :=
      ⟨X (p, .inl p.1) * bind₁ (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim
        (∑ a, MvPolynomial.C (t a) * (X (p, .inr a) * X (p, .inl p.1) ^ n)) fun a => MvPolynomial.C (t a)) Φ, fun w => by
          rw [map_mul, eval_X, theta_series_lie_algebra.eval_bind_eval]
          refine congrArg _ (congrArg (eval · Φ) (funext fun c => ?_))
          rcases c with i | _ | a <;> simp [dotProduct]⟩
    refine (mul_eq_zero.1 ((hG z).symm.trans (definable_x h G fun y v s s0 => (hG _).trans ?_))).resolve_left z0
    by_cases n0 : θ y p = 0
    · exact mul_eq_zero_of_left (by simp [evaluate_over_D, n0]) _
    rw [variable_radius_two, z_in_valuation_subring]
    exact mul_eq_zero_of_right _ (scaling_factor_existence y v _ (mul_ne_zero s0 (pow_ne_zero _ n0)) t)
  rw [eq_inv_smul_iff₀ integer_matrix_one]
  funext ⟨q, c⟩
  have := definable_x h (X (p, .inl p.1) ^ (n + 1) * X (q, c) - c.elim (fun i => X (p, .inl q.1) ^ (n + 1) * X (p, .inl i))
    fun a => X (p, .inl q.1) * (X (p, .inr a) * X (p, .inl p.1) ^ n)) fun y _ s _ => by
      rcases c with i | a <;>
        simp only [map_sub, map_mul, map_pow, eval_X, evaluate_over_D, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;> ring
  rcases c with i | a <;> simp only [map_sub, map_mul, map_pow, eval_X, Sum.elim_inl, Sum.elim_inr] at this <;>
    exact sub_eq_zero.1 this
end

theorem t_is_divisible_by_p (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (de : ring_homomorphism_transfer) : separation_structure_from_polynomial_data := by
  rintro D M k r θ 𝒯 M0 - bs wt one j N m u Γ o Φ b ring_int_embedding B l d embed_to_r_vector ⟨⟨units_map_matrix, perm_cond_apply⟩, inj, le, st, tr⟩ ⟨real_to_complex, E, hE⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have lw : ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, θ (multiplicative_action_instance γ y) = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have lifting_with_ring_hom : ∀ γ ∈ D.tag_of M, ∀ q, projector_pair_structure D (k * (n + 1)) u γ o q → ∀ y ∈ D.X, evaluate_over_D 𝒯 (n + 1) (θ (multiplicative_action_instance γ y)) (u (multiplicative_action_instance γ y) o) =
      (D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k) ^ (n + 1 + 1) • evaluate_over_D 𝒯 (n + 1) (θ y) (u y q) := fun γ g q h y v => by
    rw [lw γ g y v, h y v, pow_mul, span_inclusion]
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ y ∈ D.X, ∃ p : {p : Fin r // {p} ∈ 𝒯}, θ y p ≠ 0 := fun y v => by
    obtain ⟨T, a, z⟩ := bs.model.Z_F_family y v
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa using z⟩
  have scaling_factor_existence : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ (n + 1) • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (real_to_complex y v s s0)).1
  have cn : ∀ z, z ∈ differential_matrix_data D.X (fun y => evaluate_over_D 𝒯 (n + 1) (θ y) (u y o)) ↔ kl_pair_conditions 𝒯 (n + 1) Φ (differential_matrix_data D.X θ) z := fun z => by
    constructor
    · rintro ⟨y, v, s, s0, rfl⟩
      exact ⟨s, _, _, s0, ⟨y, v, 1, one_ne_zero, rfl⟩, (scaling_factor_existence y v 1 one_ne_zero _).2 ⟨o, rfl⟩, by rw [one_pow, one_smul, one_smul]⟩
    rintro ⟨c, _, v, c0, ⟨y, hy, s, s0, rfl⟩, h, rfl⟩
    obtain ⟨q, rfl⟩ := (scaling_factor_existence y hy s s0 v).1 h
    obtain ⟨γ, g, e⟩ := tr q
    have w : (D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k) ^ (n + 1 + 1) ≠ 0 := pow_ne_zero _ fun z =>
      bs.model.ne _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv g hy) (by rw [lw γ g y hy, z, zero_smul])
    refine ⟨multiplicative_action_instance γ y, good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv g hy, _, mul_ne_zero (mul_ne_zero c0 (pow_ne_zero (n + 1 + 1) s0)) (inv_ne_zero w), ?_⟩
    beta_reduce
    rw [lifting_with_ring_hom γ g q e y hy, span_inclusion, smul_smul, smul_smul, inv_mul_cancel_right₀ w]
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ (p : {p : Fin r // {p} ∈ 𝒯}) (f : _ → ℂ) (E : ℝ), (∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ (n + 1))) →
      matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D (k * (n + 1 + 1)) f := fun p f E h => by
    have : ∀ i, matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D (k * (n + 1 + 1)) fun y => θ y p * θ y i ^ (n + 1) := fun i =>
      good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.construct_lattice_data lv ch nu M0 bs p.2 (good_tuple_structure_polynomial_representation_and_determinant_solvers.mvpoly_eval_mem_bounded_diff_on bs.jet_implies (X i ^ (n + 1))).2
        (fun γ g y v => by simp only [lw γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun y => by simp
    choose c hc using fun i => good_tuple_structure_polynomial_representation_and_determinant_solvers.matrix_bounded_iff_entrywise.1 (this i)
    refine good_tuple_structure_polynomial_representation_and_determinant_solvers.matrix_bounded_iff_entrywise.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨p⟩
    obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
    refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
    rw [norm_mul, norm_pow]
    ring
  have coefficient_true_branch : ∀ i, (θ · i) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D := fun i => (bs.jet_implies i).1
  have h_gaussian_family : ∀ a, (u · o a) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D := fun a => (units_map_matrix o a).1
  refine ⟨fun c => ⟨?_, fun γ g y v => ?_, ?_⟩, ?_, ⟨Set.range fun p : {p : Fin r // {p} ∈ 𝒯} => (p, .inl p.1),
    fun y v => (max_bound_bounded_arithmetic_instances_3_2 y v).elim fun p n0 => ⟨_, ⟨p, rfl⟩, mul_ne_zero (pow_ne_zero _ n0) n0⟩, ?_⟩,
    fun _ _ _ _ e h => (cn _).2 (col_dot_symm 𝒯 B l d embed_to_r_vector _ _ _ _ e ((cn _).1 h))⟩
  · obtain ⟨p, i | a⟩ := c
    exacts [(mul_mem (pow_mem (coefficient_true_branch p) (n + 1)) (coefficient_true_branch i) :), (mul_mem (coefficient_true_branch p) (h_gaussian_family a) :)]
  · rw [pow_mul]
    exact congrFun (lifting_with_ring_hom γ (le g) o ((st γ (le g)).1 g) y v) c
  · obtain ⟨p, i | a⟩ := c
    · refine extract_witness_from_existential_bounded_field_degree_framework p _ 1 fun y v => show ‖θ y p ^ (n + 1) * θ y i‖ ≤ _ from ?_
      rw [norm_mul, norm_pow, pow_succ', mul_assoc, one_mul, pow_succ ‖θ y‖]
      gcongr <;> exact norm_le_pi_norm _ _
    exact extract_witness_from_existential_bounded_field_degree_framework p _ E fun y v => (norm_mul (θ y p) (u y o a)).trans_le (mul_le_mul_of_nonneg_left
      (((norm_le_pi_norm _ a).trans (norm_le_pi_norm (u y) o)).trans (hE y v)) (norm_nonneg _))
  · rintro x hx y hy ⟨s, s0, e⟩
    obtain ⟨p, n0⟩ := max_bound_bounded_arithmetic_instances_3_2 x hx
    have n1 := pow_ne_zero (n + 1) n0
    have e1 : ∀ i, θ y p ^ (n + 1) * θ y i = s * (θ x p ^ (n + 1) * θ x i) := fun i => congrFun e (p, .inl i)
    have y0_in_domain_X := left_ne_zero_of_mul ((e1 p).trans_ne (mul_ne_zero s0 (mul_ne_zero n1 n0)))
    obtain ⟨β, g, rfl⟩ := (bs.sep x hx y hy).1 ⟨_, mul_ne_zero (inv_ne_zero y0_in_domain_X) (mul_ne_zero s0 n1), funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, ← e1, inv_mul_cancel_left₀ y0_in_domain_X]⟩
    obtain ⟨σ, hσ⟩ := perm_cond_apply β g
    have e2 := (lifting_with_ring_hom β g _ (hσ o) x hx).symm.trans e
    have g_inverse_lipschitz : (D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D β) x ^ k) ^ (n + 1 + 1) = s := mul_right_cancel₀ (mul_ne_zero n1 n0) (congrFun e2 (p, .inl p))
    rw [g_inverse_lipschitz] at e2
    have eventually_property_c_at_top : σ o = o := inj x hx (funext fun a => mul_left_cancel₀ n0 (mul_left_cancel₀ s0 (congrFun e2 (p, .inr a))))
    have := hσ o
    rw [eventually_property_c_at_top] at this
    exact ⟨β, (st β g).2 this, rfl⟩
  rintro z ⟨_, ⟨p, rfl⟩, z0⟩ h
  exact (cn z).2 (g_S_bound (u := (u · o)) bs.model (fun y v s s0 => (scaling_factor_existence y v s s0 _).2 ⟨o, rfl⟩) p z0 h)

end fast_growing_bounds_algebraic.pair_factorization_definitions.scaled_construction_ideal_membership
