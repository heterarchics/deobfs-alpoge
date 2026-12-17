import Proofs.symplectic_block_matrix_3
import Proofs.pauli_lie_algebra_maps

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic.is_compatible_galois_descent_and_valuation_bounds
open Matrix almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open matrix_quadratic_form_bounds (matrix_over fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J omega_is_good toR)
open theta_series_lie_algebra (submodule_of_sub make_tuple six_zero_instance fromBlocks_2 g_inverse_lipschitz is_product_function neighborhood_structure is_block_upper_triangular seminorm_axioms symplectic_embedding_axioms complex_conjugation_axioms low fixes_low_vectors central_element submatrix_top_left_sum_type extended_siegel_domain toC)
variable {g r : ℕ} {c c' t : ℚ} {a a' : matrix_over g ℚ} {v v' u b : is_product_function g r ℚ} {S S' : neighborhood_structure r ℚ}

theorem eq_of_forall_mul_equiv (j : Fin r) (h : ∀ u : is_product_function g r ℚ, a * u = a' * u) : a = a' := by
  ext i k
  simpa using congrFun₂ (h (single k j 1)) i j
theorem Q_to_B (h : ∀ q : is_product_function g r ℚ, (vᵀ * J (Fin g) ℚ * q).trace = (v'ᵀ * J (Fin g) ℚ * q).trace) : v = v' := by
  have := congrArg (· * J (Fin g) ℚ) (ext_iff_trace_mul_right.2 h)
  simpa only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_inj, transpose_inj] using this
theorem swap_limit (h : S.IsSymm) (p q : is_product_function g r ℚ) : (S * make_tuple p q).trace = -2 * ((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
  have e : (S * (qᵀ * J (Fin g) ℚ * p)).trace = -((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
    rw [trace_mul_comm, ← trace_transpose, Matrix.mul_assoc, transpose_mul, transpose_mul qᵀ, J_transpose, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
  rw [make_tuple, Matrix.mul_sub, trace_sub, e, transpose_mul, h.eq]
  simp only [Matrix.mul_assoc]
  ring
theorem linear_combination_of_evaluations (j : Fin r) (α : is_product_function g r ℚ →ₗ[ℚ] is_product_function g r ℚ) (h : ∀ m : neighborhood_structure r ℚ, m.IsSymm → ∀ p, α (p * m) = α p * m) (p : is_product_function g r ℚ) :
    α p = (of fun i k => α (single k j 1) i j : matrix_over g ℚ) * p := by
  have s : ∀ (k : Fin r) (p : is_product_function g r ℚ), α (p * (single j k 1 : neighborhood_structure r ℚ)) = α p * (single j k 1 : neighborhood_structure r ℚ) := fun k p => by
    by_cases e : j = k
    · exact h _ (by simp [IsSymm, e]) p
    · have : (single j k 1 : neighborhood_structure r ℚ) = single j j 1 * (single j k 1 + single k j 1) := by simp [mul_add, e]
      rw [this, ← Matrix.mul_assoc, h _ (by simp [IsSymm, add_comm]), h _ (by simp [IsSymm]),   Matrix.mul_assoc]
  induction p using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q a b => rw [map_add, a, b, Matrix.mul_add]
  | h_std_basis i k x =>
    have : (single i k x : is_product_function g r ℚ) = x • ((single i j 1 : is_product_function g r ℚ) * (single j k 1 : neighborhood_structure r ℚ)) := by simp
    conv_lhs => rw [this, map_smul, s]
    ext a b
    by_cases e : b = k <;> simp [e, mul_comm]
def predicate_from_base_condition : matrix_over (g + r) ℚ →ₗ[ℚ] is_product_function g r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => g_inverse_lipschitz g r (.inl i)) fun j => g_inverse_lipschitz g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def pS : matrix_over (g + r) ℚ →ₗ[ℚ] neighborhood_structure r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => g_inverse_lipschitz g r (.inr (.inl i))) fun j => g_inverse_lipschitz g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem top_left_block_of_embed : predicate_from_base_condition (submodule_of_sub c a v S) = v := by ext; change submodule_of_sub c a v S _ _ = _; simp [submodule_of_sub, fromBlocks_2]
theorem bottom_right_block_of_embed : pS (submodule_of_sub c a v S) = S := by ext; change submodule_of_sub c a v S _ _ = _; simp [submodule_of_sub, fromBlocks_2]
theorem commutator_zero_right : make_tuple v 0 = 0 := by simp [make_tuple]
theorem Q_times_opaque_zero_le_J : anti_commutes_with_J (0 : matrix_over g ℚ) := by simp [anti_commutes_with_J]
structure parabolic_automorphism_structure (φ : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over (g + r) ℚ) : Prop where
  par : ∀ A, is_block_upper_triangular A → is_block_upper_triangular (φ A)
  commutator_x : ∀ A B, is_block_upper_triangular A → is_block_upper_triangular B → φ (A * B - B * A) = φ A * φ B - φ B * φ A
  surjectivity_alpha : ∀ B, is_block_upper_triangular B → ∃ A, is_block_upper_triangular A ∧ φ A = B
  fix : ∀ S : neighborhood_structure r ℚ, S.IsSymm → φ (submodule_of_sub 0 0 0 S) = submodule_of_sub 0 0 0 S
section
variable (M : seminorm_axioms)
include M
theorem inj : submodule_of_sub c a v S = submodule_of_sub c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1
theorem witt_trunc_lift (v v' : is_product_function g r ℚ) : (make_tuple v v').IsSymm := ((M g r).1 ℚ 0 0 0 0 0 v v' 0 0).2.2.2.1
theorem commutator_x (p : anti_commutes_with_J a) (p' : anti_commutes_with_J a') : submodule_of_sub c a v S * submodule_of_sub c' a' v' S' - submodule_of_sub c' a' v' S' * submodule_of_sub c a v S =
    submodule_of_sub 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (make_tuple v v' + (2 * c') • S - (2 * c) • S') :=
  ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p'
theorem bound_iterated (p : anti_commutes_with_J a) : submodule_of_sub t a v S * submodule_of_sub 0 0 u S' - submodule_of_sub 0 0 u S' * submodule_of_sub t a v S = submodule_of_sub 0 0 (a * u - t • u) (make_tuple v u - (2 * t) • S') := by
  rw [commutator_x M p Q_times_opaque_zero_le_J]; simp
theorem k_leq_R_bound (p : anti_commutes_with_J a) : submodule_of_sub t a v S * submodule_of_sub 1 0 b S' - submodule_of_sub 1 0 b S' * submodule_of_sub t a v S =
    submodule_of_sub 0 0 (a * b + v - t • b) (make_tuple v b + (2 : ℚ) • S - (2 * t) • S') := by
  rw [commutator_x M p Q_times_opaque_zero_le_J]; simp
theorem add : submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 ℚ c c' 1 a a' v v' S S').1
theorem smul : t • submodule_of_sub c a v S = submodule_of_sub (t * c) (t • a) (t • v) (t • S) := by
  have z : submodule_of_sub (0 : ℚ) (0 : matrix_over g ℚ) (0 : is_product_function g r ℚ) 0 = 0 := by simpa using ((M g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simpa [z] using ((M g r).1 ℚ 0 c t 0 a 0 v 0 S).1
theorem theta_proportionality {A : matrix_over (g + r) ℚ} : is_block_upper_triangular A ↔ ∃ c a v S, anti_commutes_with_J a ∧ S.IsSymm ∧ A = submodule_of_sub c a v S :=
  ⟨fun ⟨p, c, q⟩ => ⟨-c, ((M g r).2.1 ℚ A (-c)).1 ⟨p, by simpa using q⟩⟩,
    fun ⟨c, q⟩ => let ⟨p, q⟩ := ((M g r).2.1 ℚ A c).2 q; ⟨p, _, q⟩⟩
theorem P (c : ℚ) (v : is_product_function g r ℚ) (p : anti_commutes_with_J a) (q : S.IsSymm) : is_block_upper_triangular (submodule_of_sub c a v S) := (theta_proportionality M).2 ⟨c, a, v, S, p, q, rfl⟩
def linear_map_zero_parabolic_symplectic_integer_matrix : is_product_function g r ℚ →ₗ[ℚ] matrix_over (g + r) ℚ :=
  ⟨⟨fun v => submodule_of_sub 0 0 v 0, fun v w => by rw [add M]; simp⟩, fun t v => by rw [smul M]; simp⟩
variable (j : Fin r) {φ : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} (h : parabolic_automorphism_structure φ)
include j h
theorem E (c : ℚ) (v : is_product_function g r ℚ) (p : anti_commutes_with_J a) (q : S.IsSymm) : ∃ a' v' S', anti_commutes_with_J a' ∧ S'.IsSymm ∧ φ (submodule_of_sub c a v S) = submodule_of_sub c a' v' S' := by
  obtain ⟨c', a', v', S', p', q', e⟩ := (theta_proportionality M).1 (h.par _ (P M c v p q))
  have := h.commutator_x _ _ (P M c v p q) (P M 0 0 Q_times_opaque_zero_le_J isSymm_one)
  rw [e, h.fix _ isSymm_one, bound_iterated M p, bound_iterated M p'] at this
  simp only [Matrix.mul_zero, smul_zero, sub_zero, commutator_zero_right, zero_sub] at this
  rw [h.fix _ (isSymm_one.smul _).neg, inj M] at this
  obtain rfl : c = c' := by simpa using congrFun₂ this.2.2.2 j j
  exact ⟨a', v', S', p', q', e⟩
theorem triangular_action_conditions (v : is_product_function g r ℚ) : ∃ v' S', φ (submodule_of_sub 0 0 v 0) = submodule_of_sub 0 0 v' S' := by
  obtain ⟨a, v', S', p, q, e⟩ := E M j h 0 v Q_times_opaque_zero_le_J isSymm_zero
  have D : ∀ b (u : is_product_function g r ℚ), anti_commutes_with_J b → (b * a - a * b) * a - a * (b * a - a * b) = 0 ∧
      (b * a - a * b) * v' - a * (b * v' - a * u) = 0 := fun b u pb => by
    obtain ⟨y, one_point_to_pair_snd, eval_mv_poly_map⟩ := h.surjectivity_alpha _ (P M 0 u pb isSymm_zero)
    obtain ⟨t, a₀, v₀, S₀, p₀, q₀, rfl⟩ := (theta_proportionality M).1 one_point_to_pair_snd
    have matrix_right_inverse := h.commutator_x _ _ one_point_to_pair_snd (P M 0 v Q_times_opaque_zero_le_J isSymm_zero)
    rw [bound_iterated M p₀, smul_zero, sub_zero] at matrix_right_inverse
    have matrix_left_inverse := h.commutator_x _ _ (P M 0 (a₀ * v - t • v) Q_times_opaque_zero_le_J (witt_trunc_lift M v₀ v)) (P M 0 v Q_times_opaque_zero_le_J isSymm_zero)
    rw [bound_iterated M Q_times_opaque_zero_le_J, matrix_right_inverse, eval_mv_poly_map, e, commutator_x M pb p, commutator_x M (commutator_of_antisymmetric pb p) p] at matrix_left_inverse
    simp only [Matrix.zero_mul, zero_smul, sub_zero, add_zero, mul_zero, smul_zero] at matrix_left_inverse
    rw [h.fix _ (witt_trunc_lift M _ _), inj M] at matrix_left_inverse
    exact ⟨matrix_left_inverse.2.1.symm, matrix_left_inverse.2.2.1.symm⟩
  have a2 : a * a = 0 := eq_of_forall_mul_equiv j fun u => by
    rw [Matrix.mul_assoc, Matrix.zero_mul]
    simpa using (D 0 u Q_times_opaque_zero_le_J).2
  obtain rfl : a = 0 := fin4_to_finsupp fun u => by
    have k : a * (a * def_family_of_subgroups.e_is_idempotent u u - def_family_of_subgroups.e_is_idempotent u u * a) - (a * def_family_of_subgroups.e_is_idempotent u u - def_family_of_subgroups.e_is_idempotent u u * a) * a = 0 := by
      rw [← (D _ 0 (antisym_outer_product_is_antisymmetric u u)).1]; noncomm_ring
    have z : def_family_of_subgroups.e_is_idempotent 0 u = 0 := by simp [def_family_of_subgroups.e_is_idempotent]
    rw [antisym_outer_product_commutator p, mul_add, add_mul, add_sub_add_comm, antisym_outer_product_commutator p, antisym_outer_product_commutator p, mulVec_mulVec, a2, zero_mulVec, antisym_outer_product_symm u, z] at k
    rw [zero_mulVec]
    exact by_contra fun n => n (pairing_left_cancel n (by linear_combination (norm := module) (2 : ℚ)⁻¹ • k))
  exact ⟨v', S', e⟩
theorem height_bound_implications : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ σ : is_product_function g r ℚ → neighborhood_structure r ℚ, ∀ v S, S.IsSymm →
    φ (submodule_of_sub 0 0 v S) = submodule_of_sub 0 0 (γ * v) (σ v + S) := by
  obtain ⟨α, hα⟩ : ∃ α : is_product_function g r ℚ →ₗ[ℚ] is_product_function g r ℚ, ∀ v, ∃ S', φ (submodule_of_sub 0 0 v 0) = submodule_of_sub 0 0 (α v) S' :=
    ⟨predicate_from_base_condition ∘ₗ φ ∘ₗ linear_map_zero_parabolic_symplectic_integer_matrix M, fun v => by
      obtain ⟨v', S', e⟩ := triangular_action_conditions M j h v
      exact ⟨S', by rw [show (predicate_from_base_condition ∘ₗ φ ∘ₗ linear_map_zero_parabolic_symplectic_integer_matrix M) v = v' from (congrArg predicate_from_base_condition e).trans top_left_block_of_embed]; exact e⟩⟩
  choose σ hα using hα
  have saturation_set : ∀ m : neighborhood_structure r ℚ, m.IsSymm → ∀ p q, ((α p * m)ᵀ * J (Fin g) ℚ * α q).trace = ((p * m)ᵀ * J (Fin g) ℚ * q).trace :=
    fun m hm p q => by
      have k := h.commutator_x _ _ (P M 0 p Q_times_opaque_zero_le_J isSymm_zero) (P M 0 q Q_times_opaque_zero_le_J isSymm_zero)
      rw [hα, hα, bound_iterated M Q_times_opaque_zero_le_J, bound_iterated M Q_times_opaque_zero_le_J] at k
      simp only [Matrix.zero_mul, zero_smul, sub_zero, mul_zero] at k
      rw [h.fix _ (witt_trunc_lift M _ _), inj M] at k
      have := swap_limit hm (α p) (α q)
      rw [← k.2.2.2, swap_limit hm] at this
      linarith
  have is_special_vector_id := saturation_set 1 isSymm_one
  simp only [Matrix.mul_one] at is_special_vector_id
  have trace_zero_sl2_subalgebra : Function.Surjective α := LinearMap.surjective_of_injective fun p p' e => Q_to_B fun q => by rw [← is_special_vector_id, e, is_special_vector_id]
  obtain ⟨γ, e⟩ : ∃ γ : matrix_over g ℚ, ∀ p, α p = γ * p :=
    ⟨_, linear_combination_of_evaluations j α fun m hm p => Q_to_B fun q => by obtain ⟨q, rfl⟩ := trace_zero_sl2_subalgebra q; rw [is_special_vector_id, saturation_set m hm]⟩
  refine ⟨γ, SymplecticGroup.mem_iff'.2 (transpose_injective (eq_of_forall_mul_equiv j fun p => transpose_injective ?_)), σ, fun v S q => ?_⟩
  · rw [transpose_mul, transpose_transpose, transpose_mul _ p, transpose_transpose]
    exact ext_iff_trace_mul_right.2 fun q => by simpa only [e, transpose_mul, Matrix.mul_assoc] using is_special_vector_id p q
  · rw [show submodule_of_sub 0 0 v S = submodule_of_sub 0 0 v 0 + submodule_of_sub 0 0 0 S by rw [add M]; simp, map_add, hα, h.fix S q, add M]
    simp [e]
theorem tower_one_lower_bound (M2 : symplectic_embedding_axioms) : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ b S₀, S₀.IsSymm ∧ φ (central_element g r) = submodule_of_sub 1 0 b S₀ ∧
    (∀ v, predicate_from_base_condition (φ (submodule_of_sub 0 0 v 0)) = γ * v) ∧ ∀ A, is_block_upper_triangular A → φ A * six_zero_instance γ b ((2 : ℚ)⁻¹ • S₀) = six_zero_instance γ b ((2 : ℚ)⁻¹ • S₀) * A := by
  obtain ⟨γ, s, σ, N⟩ := height_bound_implications M j h
  have A1 : ∀ {t a v S a' v' S'}, anti_commutes_with_J a → S.IsSymm → anti_commutes_with_J a' → φ (submodule_of_sub t a v S) = submodule_of_sub t a' v' S' → a' = γ * a * γ⁻¹ :=
    fun {t a v S a' v' S'} p q p' e => by
      have : a' * γ = γ * a := eq_of_forall_mul_equiv j fun u => by
        have := h.commutator_x _ _ (P M t v p q) (P M 0 u Q_times_opaque_zero_le_J isSymm_zero)
        rw [e, N _ _ isSymm_zero, bound_iterated M p, bound_iterated M p', smul_zero, sub_zero, N _ _ (witt_trunc_lift M _ _), inj M] at this
        have := this.2.2.1
        rw [Matrix.mul_sub, Matrix.mul_smul, sub_left_inj] at this
        rw [Matrix.mul_assoc, Matrix.mul_assoc, this]
      rw [← this, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  obtain ⟨a₀, b, S₀, p₀, q₀, e₀⟩ := E M j h 1 0 Q_times_opaque_zero_le_J isSymm_zero
  obtain rfl : a₀ = 0 := by simpa using A1 Q_times_opaque_zero_le_J isSymm_zero p₀ e₀
  have A2 : ∀ {t a v S a' v' S'}, anti_commutes_with_J a → S.IsSymm → anti_commutes_with_J a' → φ (submodule_of_sub t a v S) = submodule_of_sub t a' v' S' →
      γ * v = a' * b + v' - t • b ∧ σ v + (2 : ℚ) • S = make_tuple v' b + (2 : ℚ) • S' - (2 * t) • S₀ :=
    fun {t a v S a' v' S'} p q p' e => by
      have := h.commutator_x _ _ (P M t v p q) (P M 1 0 Q_times_opaque_zero_le_J isSymm_zero)
      rw [e, e₀, k_leq_R_bound M p, k_leq_R_bound M p'] at this
      simp only [Matrix.mul_zero, smul_zero, sub_zero, zero_add, commutator_zero_right] at this
      rw [N _ _ (q.smul _), inj M] at this
      exact this.2.2
  refine ⟨γ, s, b, S₀, q₀, e₀, fun v => by rw [N _ _ isSymm_zero, top_left_block_of_embed], fun A iterate_bound_by_next_a => ?_⟩
  obtain ⟨t, a, v, S, p, q, rfl⟩ := (theta_proportionality M).1 iterate_bound_by_next_a
  obtain ⟨a', v', S', p', -, e⟩ := E M j h t v p q
  have kappa_injective := (A2 Q_times_opaque_zero_le_J isSymm_zero Q_times_opaque_zero_le_J (N v 0 isSymm_zero)).2
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := A2 p q p' e
  rw [e, (((M2 g r).1 ℚ).2.2 γ s b _).2.2 t a v S p, ← A1 p q p' e]
  generalize γ * v = x at kappa_injective matrix_right_inverse matrix_left_inverse ⊢
  generalize a' * b = z at matrix_right_inverse ⊢
  obtain rfl : v' = x - z + t • b := by rw [matrix_right_inverse]; abel
  congr 2
  simp only [make_tuple, transpose_add, transpose_sub, transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul] at kappa_injective matrix_left_inverse ⊢
  linear_combination (norm := module) (-(2 : ℚ)⁻¹) • matrix_left_inverse + (-(2 : ℚ)⁻¹) • kappa_injective
end
end automorphic_transfer_framework.analytic_matrix_symplectic.is_compatible_galois_descent_and_valuation_bounds
