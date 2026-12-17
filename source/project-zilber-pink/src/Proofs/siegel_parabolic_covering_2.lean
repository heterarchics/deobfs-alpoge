import Proofs.zero_set_separation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure derivation_basis_structure : Prop where
  choice_q_H_pi_bound : symplectic_action_axiom
  a2 : differential_order
  m1 : seminorm_axioms
  double_poly_map : symplectic_embedding_axioms
  ad_J_is_idempotent_cubed : orbit_decomposition_axioms
  galois_division_valuation : complex_conjugation_axioms

theorem action_via_norm {G : ℕ} (γ : matrix_over G ℤ) (T : triplet_structure G) : multiplicative_action_instance γ T = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ) T := by
  have : (omega_is_good γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by ext i j; simp [omega_is_good]
  rw [mobius_transform_matrix_quadratic_form_bounds, this]; rfl
theorem cross_block_lower_left {R : Type} [Field R] (γ : matrix_over g R) (b : is_product_function g r R) (c : neighborhood_structure r R) (i : fin_g_coproduct g) (j : Fin r) :
    six_zero_instance γ b c (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j))) = b i j := by simp [six_zero_instance, fromBlocks_2]
theorem block_lower_right_entry {R : Type} [Field R] (γ : matrix_over g R) (b : is_product_function g r R) (c : neighborhood_structure r R) (i j : Fin r) :
    six_zero_instance γ b c (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j))) = (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) i j := by
  simp [six_zero_instance, fromBlocks_2]
theorem fixes_low_vectors.mul {γ δ : multiplicative_submultiplicative (g + r)} (a : fixes_low_vectors γ) (b : fixes_low_vectors δ) : fixes_low_vectors (γ * δ) := fun j => by
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, ← Matrix.mulVec_mulVec, b j, a j]
theorem fixes_low_vectors.action_preserves_membership {γ : multiplicative_submultiplicative (g + r)} (a : fixes_low_vectors γ) : fixes_low_vectors γ⁻¹ := fun j => by
  conv_lhs => rw [← a j, Matrix.mulVec_mulVec, poly_q.unit_inv_mul, Matrix.one_mulVec]
theorem fixes_low_vectors.one_2 : fixes_low_vectors (1 : multiplicative_submultiplicative (g + r)) := fun _ => Matrix.one_mulVec _
def nat_matrix_to_int {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℚ := A.map Int.cast
structure structure_block_decomposition (γ : multiplicative_submultiplicative (g + r)) (γ₀ : multiplicative_submultiplicative g) (b : is_product_function g r ℤ) (c : neighborhood_structure r ℚ) : Prop where
  h_fixes_low_vectors : fixes_low_vectors γ
  witt_trunc_lift : c.IsSymm
  eq : omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) (nat_matrix_to_int b) c
def coprimality_of_Z_up (γ₀ : matrix_over g ℚ) (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ) (v : is_product_function g r ℝ) : neighborhood_structure r ℝ := map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ₀ * v)
theorem preserves_symmetry_siegel_parabolic_covering {S : neighborhood_structure r ℝ} (h : S.IsSymm) : (real_cast_bound_at_level S).IsSymm := h.map _
theorem imaginary_part_zero_siegel_parabolic_covering {m n : Type} (S : Matrix m n ℝ) : (real_cast_bound_at_level S).map im = 0 := by ext i j; simp [real_cast_bound_at_level]
theorem structure_block_decomposition.hb {γ : multiplicative_submultiplicative (g + r)} {γ₀ b c} (d : structure_block_decomposition γ γ₀ b c) (i j) :
    b i j = γ.1 (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j))) :=
  Int.cast_injective (α := ℚ) ((cross_block_lower_left _ (nat_matrix_to_int b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm)
theorem structure_block_decomposition.adjoin_matrix {γ : multiplicative_submultiplicative (g + r)} {γ₀ b c} (d : structure_block_decomposition γ γ₀ b c) (i j) :
    (c - (2 : ℚ)⁻¹ • ((nat_matrix_to_int b)ᵀ * J (Fin g) ℚ * nat_matrix_to_int b)) i j = γ.1 (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j))) :=
  (block_lower_right_entry _ (nat_matrix_to_int b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm

namespace derivation_basis_structure
variable (H : derivation_basis_structure)
include H
theorem seminorm_structure_existence (γ : multiplicative_submultiplicative g) : omega_is_good γ.1 ∈ symplecticGroup (Fin g) ℚ := ((H.choice_q_H_pi_bound g).2.1 γ).1
theorem top_left_block_equals_original {γ : multiplicative_submultiplicative (g + r)} {γ₀ b c} (d : structure_block_decomposition γ γ₀ b c) : submatrix_top_left_sum_type γ.1 = γ₀.1 :=
  poly_q.intEmbed_injective ((congrArg submatrix_top_left_sum_type d.eq).trans (((H.double_poly_map g r).1 ℚ).2.2 _ (H.seminorm_structure_existence γ₀) _ _).1)
theorem c_vertex_element {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) : ∃ γ₀ b c, structure_block_decomposition γ γ₀ b c := by
  obtain ⟨of_symm_c, γ₀, b, c, -, e⟩ := (H.double_poly_map g r).2.2.1 γ h
  obtain ⟨γ', -, b', c', witt_trunc_lift, e'⟩ := (((H.double_poly_map g r).1 ℚ).1 _).1 of_symm_c
  have k := e.symm.trans e'
  have prime_bound : b.map (Int.cast : ℤ → ℚ) = b' := by
    ext i j; exact (cross_block_lower_left _ _ _ i j).symm.trans ((congrFun (congrFun k _) _).trans (cross_block_lower_left _ _ _ i j))
  have e_map_i_idempotent : (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c' := sub_left_injective (b := (2 : ℚ)⁻¹ • (b'ᵀ * J (Fin g) ℚ * b')) (by
    ext i j; simp only []; rw [← block_lower_right_entry γ' b' c', ← k, block_lower_right_entry, prime_bound])
  exact ⟨γ₀, b, c', h, witt_trunc_lift, e_map_i_idempotent ▸ e⟩
theorem existence_of_theta (γ₀ : multiplicative_submultiplicative g) (b : is_product_function g r ℤ) {c : neighborhood_structure r ℚ} (witt_trunc_lift : c.IsSymm)
    (h : ∀ i j, ∃ n : ℤ, (c - (2 : ℚ)⁻¹ • ((nat_matrix_to_int b)ᵀ * J (Fin g) ℚ * nat_matrix_to_int b)) i j = n) : ∃ γ, structure_block_decomposition γ γ₀ b c := by
  obtain ⟨γ, p, c', e, extract_witness_from_existential_bounded_field_degree_framework⟩ := (H.double_poly_map g r).2.2.2 γ₀ b (-map_to_real_x c) (Matrix.IsSymm.neg (witt_trunc_lift.map _))
  refine ⟨γ, p, witt_trunc_lift, e.trans (congrArg _ (Matrix.ext fun i j => ?_))⟩
  obtain ⟨n, hn⟩ := h i j
  have a : (c' - (2 : ℚ)⁻¹ • ((nat_matrix_to_int b)ᵀ * J (Fin g) ℚ * nat_matrix_to_int b)) i j = ((γ.1 _ _ : ℤ) : ℚ) :=
    (block_lower_right_entry _ (nat_matrix_to_int b) c' i j).symm.trans (congrFun (congrFun e _) _).symm
  generalize γ.1 _ _ = n' at a
  rw [Matrix.sub_apply] at a hn
  have e1 : c' i j = c i j + ((n' - n : ℤ) : ℚ) := by push_cast; linarith
  have := extract_witness_from_existential_bounded_field_degree_framework i j
  simp only [map_to_real_x, Matrix.neg_apply, Matrix.map_apply, e1, Rat.cast_add, neg_add_cancel_left, Rat.cast_intCast] at this
  have z : n' - n = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n' - n : ℤ) : ℝ)| < 1 := this.trans_lt (by norm_num)
    exact_mod_cast this)
  rw [e1, z, Int.cast_zero, add_zero]
theorem quadratic_form_symmetry_parabolic_decomposition (γ₀ : matrix_over g ℚ) (b : is_product_function g r ℚ) {c : neighborhood_structure r ℚ} (witt_trunc_lift : c.IsSymm) (v : is_product_function g r ℝ) : (coprimality_of_Z_up γ₀ b c v).IsSymm :=
  Matrix.IsSymm.add (witt_trunc_lift.map _) ((((H.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1).smul _)
theorem rep {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : ∃ τ ∈ symm_implies g, ∃ (v : is_product_function g r ℝ) (s : triplet_structure r), s.IsSymm ∧ T = scaled_y0 τ v s :=
  ⟨_, h.2, _, _, ((H.ad_J_is_idempotent_cubed g r).1 T h).2.1, ((H.ad_J_is_idempotent_cubed g r).1 T h).1.symm⟩
section
variable {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : is_product_function g r ℝ) {s : triplet_structure r} (hs : s.IsSymm)
include hτ hs
theorem lift_zero_mem : scaled_y0 τ v s ∈ extended_siegel_domain g r := ((H.ad_J_is_idempotent_cubed g r).2.1 τ hτ v s hs).1
theorem proj_left_inverse : delta_i (scaled_y0 τ v s) = τ := ((H.ad_J_is_idempotent_cubed g r).2.1 τ hτ v s hs).2.1
theorem representative_v_projection : abs_ev (scaled_y0 τ v s) = v := ((H.ad_J_is_idempotent_cubed g r).2.1 τ hτ v s hs).2.2.1
theorem representative_s_projection : at_5 (scaled_y0 τ v s) = s := ((H.ad_J_is_idempotent_cubed g r).2.1 τ hτ v s hs).2.2.2.1
theorem additive_in_weights (S : triplet_structure r) : scaled_y0 τ v (s + S) = scaled_y0 τ v s + corner_pair g S := by
  rw [((H.ad_J_is_idempotent_cubed g r).1 _ (H.lift_zero_mem hτ v hs)).2.2.2 S, H.proj_left_inverse hτ v hs, H.representative_v_projection hτ v hs, H.representative_s_projection hτ v hs]
theorem action_preserves_structure {γ : multiplicative_submultiplicative (g + r)} {γ₀ b c} (d : structure_block_decomposition γ γ₀ b c) : multiplicative_action_instance γ.1 (scaled_y0 τ v s) =
    scaled_y0 (multiplicative_action_instance γ₀.1 τ) (toR (omega_is_good γ₀.1) * v + map_to_real_x (nat_matrix_to_int b)) (s + real_cast_bound_at_level (coprimality_of_Z_up (omega_is_good γ₀.1) (nat_matrix_to_int b) c v)) := by
  rw [action_via_norm, action_via_norm, d.eq]; exact ((H.ad_J_is_idempotent_cubed g r).2.1 τ hτ v s hs).2.2.2.2 _ (H.seminorm_structure_existence γ₀) _ _ d.witt_trunc_lift
end
variable {γ δ : multiplicative_submultiplicative (g + r)} {T : triplet_structure (g + r)}
theorem action_preserves_parabolic (h : fixes_low_vectors γ) (hT : T ∈ extended_siegel_domain g r) : multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r := by
  rw [action_via_norm]; exact ((H.galois_division_valuation g r T hT).2.2.2 _ ((H.double_poly_map g r).2.2.1 γ h).1).1
theorem bounded_mul_F (h : fixes_low_vectors γ) (h' : fixes_low_vectors δ) (hT : T ∈ extended_siegel_domain g r) : multiplicative_action_instance (δ * γ).1 T = multiplicative_action_instance δ.1 (multiplicative_action_instance γ.1 T) := by
  simp only [action_via_norm]
  rw [show omega_is_good (δ * γ).1 = omega_is_good δ.1 * omega_is_good γ.1 from poly_q.int_to_rat_mul _ _]
  exact ((H.galois_division_valuation g r T hT).2.2.2 _ ((H.double_poly_map g r).2.2.1 γ h).1).2.2 _ ((H.double_poly_map g r).2.2.1 δ h').1
theorem tau_projection_commutes_with_action {γ₀ b c} (d : structure_block_decomposition γ γ₀ b c) (hT : T ∈ extended_siegel_domain g r) : delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance γ₀.1 (delta_i T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.action_preserves_structure hτ v hs d, H.proj_left_inverse hτ v hs,
    H.proj_left_inverse (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ) _ (hs.add (preserves_symmetry_siegel_parabolic_covering (H.quadratic_form_symmetry_parabolic_decomposition _ _ d.witt_trunc_lift v)))]
theorem denominator_determinant_invariant {γ₀ b c} (d : structure_block_decomposition γ γ₀ b c) (T : triplet_structure (g + r)) : (den γ.1 T).det = (den γ₀.1 (delta_i T)).det := by
  rw [(H.ad_J_is_idempotent_cubed g r).2.2.1 γ d.h_fixes_low_vectors, H.top_left_block_equals_original d]
theorem det_nonzero_one_point (h : fixes_low_vectors γ) (hT : T ∈ extended_siegel_domain g r) : (den γ.1 T).det ≠ 0 := by
  obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element h
  rw [H.denominator_determinant_invariant d]; exact (((H.choice_q_H_pi_bound g).2.1 γ₀).2 _ hT.2).1
theorem block_mul_decomposition (h : fixes_low_vectors γ) (h' : fixes_low_vectors δ) : submatrix_top_left_sum_type (δ * γ).1 = submatrix_top_left_sum_type δ.1 * submatrix_top_left_sum_type γ.1 := by
  obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element h
  obtain ⟨δ₀, b', c', d'⟩ := H.c_vertex_element h'
  refine poly_q.intEmbed_injective ?_
  change submatrix_top_left_sum_type (omega_is_good (δ.1 * γ.1)) = _
  rw [H.top_left_block_equals_original d, H.top_left_block_equals_original d', poly_q.int_to_rat_mul, poly_q.int_to_rat_mul, d.eq, d'.eq, (((H.double_poly_map g r).1 ℚ).2.2 _ (H.seminorm_structure_existence δ₀) _ _).2.1]
  exact (((H.double_poly_map g r).1 ℚ).2.2 _ (mul_mem (H.seminorm_structure_existence δ₀) (H.seminorm_structure_existence γ₀)) _ _).1
theorem den_det_multiplicative (h : fixes_low_vectors γ) (h' : fixes_low_vectors δ) (hT : T ∈ extended_siegel_domain g r) :
    (den (δ * γ).1 T).det = (den δ.1 (multiplicative_action_instance γ.1 T)).det * (den γ.1 T).det := by
  obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element h
  obtain ⟨δ₀, b', c', d'⟩ := H.c_vertex_element h'
  rw [(H.ad_J_is_idempotent_cubed g r).2.2.1 _ (fixes_low_vectors.mul h' h), H.block_mul_decomposition h h', H.top_left_block_equals_original d, H.top_left_block_equals_original d', H.denominator_determinant_invariant d, H.denominator_determinant_invariant d',
    H.tau_projection_commutes_with_action d hT, ← Matrix.det_mul]
  exact congrArg _ ((((H.choice_q_H_pi_bound g).2.1 γ₀).2 _ hT.2).2 δ₀)
theorem norm_ratio_identity_parabolic_decomposition {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (l : filtration_pair g M 𝒯) (h : fixes_low_vectors γ) (hT : T ∈ extended_siegel_domain g r) (k : ℕ) :
    ‖rational_theta_series M (delta_i (multiplicative_action_instance γ.1 T))‖ ^ (2 * k) = ‖(den γ.1 T).det‖ ^ k * ‖rational_theta_series M (delta_i T)‖ ^ (2 * k) := by
  obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element h
  rw [H.tau_projection_commutes_with_action d hT, H.denominator_determinant_invariant d, pow_mul, pow_mul, (H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ₀ (delta_i T) hT.2, mul_pow]
theorem imaginary_part_map_invariance (h : fixes_low_vectors γ) (hT : T ∈ extended_siegel_domain g r) : (at_5 (multiplicative_action_instance γ.1 T)).map im = (at_5 T).map im := by
  obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element h
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.action_preserves_structure hτ v hs d, H.representative_s_projection hτ v hs,
    H.representative_s_projection (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ) _ (hs.add (preserves_symmetry_siegel_parabolic_covering (H.quadratic_form_symmetry_parabolic_decomposition _ _ d.witt_trunc_lift v)))]
  ext i j; simp [real_cast_bound_at_level]
theorem matrix_block_embedding (hT : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm) : T + corner_pair g S ∈ extended_siegel_domain g r ∧
    delta_i (T + corner_pair g S) = delta_i T ∧ at_5 (T + corner_pair g S) = at_5 T + S ∧
    ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → multiplicative_action_instance γ.1 (T + corner_pair g S) = multiplicative_action_instance γ.1 T + corner_pair g S ∧
      (den γ.1 (T + corner_pair g S)).det = (den γ.1 T).det := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.additive_in_weights hτ v hs]
  have e : delta_i (scaled_y0 τ v (s + S)) = delta_i (scaled_y0 τ v s) := by rw [H.proj_left_inverse hτ v hs, H.proj_left_inverse hτ v (hs.add hS)]
  refine ⟨H.lift_zero_mem hτ v (hs.add hS), e, by rw [H.representative_s_projection hτ v hs, H.representative_s_projection hτ v (hs.add hS)], fun γ h => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element h
  rw [H.denominator_determinant_invariant d, H.denominator_determinant_invariant d, e, H.action_preserves_structure hτ v hs d, H.action_preserves_structure hτ v (hs.add hS) d, add_right_comm,
    H.additive_in_weights (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ) _ (hs.add (preserves_symmetry_siegel_parabolic_covering (H.quadratic_form_symmetry_parabolic_decomposition _ _ d.witt_trunc_lift v)))]
  exact ⟨rfl, rfl⟩
end derivation_basis_structure

theorem finite_transversal (N : ℕ) (hN : 0 < N) (P : multiplicative_submultiplicative (g + r) → Prop) : ∃ G : Set (multiplicative_submultiplicative (g + r)), G.Finite ∧
    ∀ γ, P γ → ∃ γ' ∈ G, P γ' ∧ approx_mod_integer N (γ'⁻¹ * γ).1 1 ∧ approx_mod_integer N (γ * γ'⁻¹).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have : ∀ x : matrix_over (g + r) (ZMod N), ∃ γ' : multiplicative_submultiplicative (g + r), ∀ γ, P γ → poly_q.gamma_existence_2 N γ.1 = x → P γ' ∧ poly_q.gamma_existence_2 N γ'.1 = x := fun x => by
    by_cases h : ∃ γ, P γ ∧ poly_q.gamma_existence_2 N γ.1 = x
    · exact h.imp fun _ a _ _ _ => a
    · exact ⟨1, fun γ a b => absurd ⟨γ, a, b⟩ h⟩
  choose f hf using this
  refine ⟨_, Set.finite_range f, fun γ h => ⟨_, ⟨_, rfl⟩, (hf _ γ h rfl).1, ?_, ?_⟩⟩
  · have := poly_q.matrix_congruence_mul_transitivity (poly_q.mod_equiv_refl N (f (poly_q.gamma_existence_2 N γ.1))⁻¹.1) (poly_q.equiv_mod_iff_map_eq.2 (hf _ γ h rfl).2.symm)
    rwa [poly_q.unit_inv_mul] at this
  · have := poly_q.matrix_congruence_mul_transitivity (poly_q.equiv_mod_iff_map_eq.2 (hf _ γ h rfl).2.symm) (poly_q.mod_equiv_refl N (f (poly_q.gamma_existence_2 N γ.1))⁻¹.1)
    rwa [poly_q.unit_mul_inv] at this

section
variable {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {s : Set E}
theorem det_differentiable_on_siegel_parabolic_covering {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s) :
    DifferentiableOn ℂ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  have p : ∀ (σ : n → n) (u : Finset n), DifferentiableOn ℂ (fun x => ∏ i ∈ u, A x (σ i) i) s := fun σ u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp only [Finset.prod_insert ha]; exact (h _ _).mul ih
  exact DifferentiableOn.fun_sum fun σ _ => (p σ _).const_mul _
theorem matrix_inverse_differentiable_on_siegel_parabolic_covering {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s)
    (h0 : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) : DifferentiableOn ℂ (fun x => (A x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_differentiable_on_siegel_parabolic_covering h).inv h0).mul (det_differentiable_on_siegel_parabolic_covering fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [differentiableOn_const _, h a b]
end
theorem affine_matrix_differentiable_siegel_parabolic_covering {G : ℕ} (P Q : triplet_structure G) (s : Set (Fin G → Fin G → ℂ)) (i j : Fin G) :
    DifferentiableOn ℂ (fun T : Fin G → Fin G → ℂ => (P * Matrix.of T + Q) i j) s := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem entry_differentiable {G : ℕ} (γ : matrix_over G ℤ) {s : Set (Fin G → Fin G → ℂ)} (h : ∀ T ∈ s, (den γ (Matrix.of T)).det ≠ 0) :
    DifferentiableOn ℂ (fun (T : Fin G → Fin G → ℂ) i j => multiplicative_action_instance γ (Matrix.of T) i j) s := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
  simp only [multiplicative_action_instance, Matrix.mul_apply (N := (den γ _)⁻¹)]
  exact DifferentiableOn.fun_sum fun k _ => (affine_matrix_differentiable_siegel_parabolic_covering _ _ s i k).mul (matrix_inverse_differentiable_on_siegel_parabolic_covering (affine_matrix_differentiable_siegel_parabolic_covering _ _ s) h k j)

end theta_series_lie_algebra.siegel_parabolic_covering
