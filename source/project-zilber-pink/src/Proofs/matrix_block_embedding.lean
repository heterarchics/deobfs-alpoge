import Proofs.block_matrix_sum_equiv_2
import Proofs.symmetry_nilpotent_identities
import Proofs.rep_symplectic_bounds
import Proofs.diophantine_bounded_span
import Proofs.polynomial_bounded_families
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def (shift_indicator_def general_block_matrix twist_bound_statement)
variable {g r : ℕ}

def up (lam : ℝ) (T : triplet_structure (g + r)) : triplet_structure (g + r) := T + corner_pair g (((lam : ℂ) * I) • (1 : triplet_structure r))
@[simp] theorem up_shift_vanishes_on_first_block (S : triplet_structure r) (i : Fin g) (b : Fin (g + r)) : corner_pair g S (Fin.castAdd r i) b = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [corner_pair]
@[simp] theorem embed_zero_upper_left (S : triplet_structure r) (i : Fin g) (b : Fin (g + r)) : corner_pair g S b (Fin.castAdd r i) = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [corner_pair]
@[simp] theorem embed_bottom_right_block (S : triplet_structure r) (i j : Fin r) : corner_pair g S (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by simp [corner_pair]
theorem matrix_eq_of_blocks {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h1 : ∀ i b, A (Fin.castAdd r i) b = B (Fin.castAdd r i) b) (h2 : ∀ i b, A b (Fin.castAdd r i) = B b (Fin.castAdd r i))
    (h3 : ∀ i j, A (Fin.natAdd g i) (Fin.natAdd g j) = B (Fin.natAdd g i) (Fin.natAdd g j)) : A = B := by
  ext a b
  refine Fin.addCases (fun i => h1 i b) (fun i => ?_) a
  exact Fin.addCases (fun j => h2 j _) (fun j => h3 i j) b
theorem embed_additive_height_bounds_and_theta_series_approximation (S S' : triplet_structure r) : corner_pair g S + corner_pair g S' = corner_pair g (S + S') := matrix_eq_of_blocks (by simp) (by simp) (by simp)
theorem embed_zero_height_bounds_and_theta_series_approximation : corner_pair g (0 : triplet_structure r) = 0 := matrix_eq_of_blocks (by simp) (by simp) (by simp)
theorem embed_preserves_symmetry {S : triplet_structure r} (h : S.IsSymm) : (corner_pair g S).IsSymm :=
  matrix_eq_of_blocks (by simp) (by simp) fun i j => by simp [h.apply]
theorem embed_identity_symmetric (c : ℂ) : (c • (1 : triplet_structure r)).IsSymm := isSymm_one.smul c
theorem proj_invariant_under_embed (T : triplet_structure (g + r)) (S : triplet_structure r) : delta_i (T + corner_pair g S) = delta_i T := by ext i j; simp [delta_i]
theorem add_embed_stays_in_set {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm) : T + corner_pair g S ∈ extended_siegel_domain g r :=
  ⟨h.1.add (embed_preserves_symmetry hS), by have := proj_invariant_under_embed T S; unfold delta_i at this; rw [this]; exact h.2⟩
theorem submatrix_preserves_property_height_bounds_and_theta_series_approximation {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {τ : triplet_structure G} (h : τ ∈ symm_implies G) :
    τ.submatrix ι ι ∈ symm_implies G' := ⟨h.1.submatrix ι, h.2.submatrix hι⟩
theorem implies_height_bounds_and_theta_series_approximation {T : triplet_structure (g + r)} (h : T ∈ symm_implies (g + r)) : T ∈ extended_siegel_domain g r :=
  ⟨h.1, submatrix_preserves_property_height_bounds_and_theta_series_approximation (Fin.castAdd_injective _ _) h⟩
theorem up_preserves_height_bounds_and_theta_series_approximation {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) (lam : ℝ) : up lam T ∈ extended_siegel_domain g r := add_embed_stays_in_set h (embed_identity_symmetric _)
theorem lcomap_domain_left_inverse (lam : ℝ) (T : triplet_structure (g + r)) : up lam T + corner_pair g (-((lam : ℂ) * I) • (1 : triplet_structure r)) = T := by
  rw [up, add_assoc, embed_additive_height_bounds_and_theta_series_approximation, neg_smul, add_neg_cancel, embed_zero_height_bounds_and_theta_series_approximation, add_zero]

theorem galois_action_on (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r ∧ delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance (submatrix_top_left_sum_type γ.1) (delta_i T) ∧
      ∀ S : triplet_structure r, S.IsSymm → multiplicative_action_instance γ.1 (T + corner_pair g S) = multiplicative_action_instance γ.1 T + corner_pair g S := by
  obtain ⟨γ₀, h0, b, c, hc, e⟩ := (((double_poly_map g r).1 ℚ).1 _).1 ((double_poly_map g r).2.2.1 γ hγ).1
  have e0 : omega_is_good (submatrix_top_left_sum_type γ.1) = γ₀ := (congrArg submatrix_top_left_sum_type e).trans (((double_poly_map g r).1 ℚ).2.2 γ₀ h0 b c).1
  obtain ⟨t1, t2, -, opaque_implication_3⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  have h_intro_56 : mobius_transform_matrix_quadratic_form_bounds γ₀ (delta_i T) ∈ symm_implies g := (((choice_q_H_pi_bound g).2.2.2 γ₀ h0).2 _ hT.2).1
  have s0 : (real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ₀ * abs_ev T))).IsSymm := by
    refine IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul ?_ _)) _
    simp only [IsSymm, make_tuple, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have key : ∀ s : triplet_structure r, s.IsSymm → multiplicative_action_instance γ.1 (scaled_y0 (delta_i T) (abs_ev T) s) = scaled_y0 (mobius_transform_matrix_quadratic_form_bounds γ₀ (delta_i T)) (toR γ₀ * abs_ev T + map_to_real_x b)
      (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ₀ * abs_ev T))) := fun s hs => by
    rw [(choice_q_H_pi_bound _).1, e]; exact ((ad_J_is_idempotent_cubed g r).2.1 _ hT.2 _ s hs).2.2.2.2 γ₀ h0 b c hc
  have matrix_right_inverse := key _ t2
  rw [t1] at matrix_right_inverse
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ h_intro_56 (toR γ₀ * abs_ev T + map_to_real_x b) _ (t2.add s0)
  rw [← matrix_right_inverse] at u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero u4
  refine ⟨u1, by rw [double_submodule_via_product, (choice_q_H_pi_bound g).1, e0], fun S hS => ?_⟩
  rw [opaque_implication_3, key _ (t2.add hS), ((ad_J_is_idempotent_cubed g r).1 _ u1).2.2.2, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, add_right_comm]

theorem lift_representation_to_g (double_poly_map : symplectic_embedding_axioms) {Γ : Type} [Group Γ] (ρ : Γ →* multiplicative_submultiplicative (g + r)) (h : ∀ γ, fixes_low_vectors (ρ γ)) :
    ∃ π : Γ →* multiplicative_submultiplicative g, ∀ γ, (π γ).1 = submatrix_top_left_sum_type (ρ γ).1 := by
  choose π b c h1 h2 using fun γ => ((double_poly_map g r).2.2.1 _ (h γ)).2
  have tm : ∀ {G : ℕ} (A B : matrix_over G ℤ), omega_is_good (A * B) = omega_is_good A * omega_is_good B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have sp : ∀ δ : multiplicative_submultiplicative g, omega_is_good δ.1 ∈ symplecticGroup (Fin g) ℚ := fun δ => SymplecticGroup.map_mem δ.2 (Int.castRingHom ℚ)
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_), h1⟩
  have e1 : omega_is_good (ρ (γ * δ)).1 = omega_is_good (ρ γ).1 * omega_is_good (ρ δ).1 := by rw [map_mul]; exact tm _ _
  rw [h2, h2, h2, (((double_poly_map g r).1 ℚ).2.2 _ (sp _) _ _).2.1] at e1
  have e2 := congrArg submatrix_top_left_sum_type e1
  rw [(((double_poly_map g r).1 ℚ).2.2 _ (sp _) _ _).1, (((double_poly_map g r).1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1, ← tm] at e2
  exact e2

theorem up_positive_definite_criterion (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (lam : ℝ) :
    up lam T ∈ symm_implies (g + r) ↔ ((at_5 T).map im + lam • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨-, t2, -, opaque_implication_3⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  rw [((ad_J_is_idempotent_cubed g r).1 _ (up_preserves_height_bounds_and_theta_series_approximation hT lam)).2.2.1, up, opaque_implication_3, ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 _ _ (t2.add (embed_identity_symmetric _))).2.2.2.1]
  congr! 1
  ext i j
  by_cases e : i = j <;> simp [e]

theorem sq_le_B_times_quadratic_form (l1 : inverse_sq_list) {τ : triplet_structure g} (h : τ ∈ symm_implies g) {B : ℝ} (hB : shift_le_out B (cast_to_complex τ)) (x : Fin g → ℝ) (a : Fin g) :
    x a ^ 2 ≤ B * (x ⬝ᵥ τ.map im *ᵥ x) := by
  have := (cauchy_schwarz_like_inequality_number_theoretic_transfer l1 τ h B hB (Sum.elim (τ.map re *ᵥ x) x) (.inr a)).2
  rwa [symm_quadratic_form_decomposition τ h.1, sub_self, zero_dotProduct, zero_add] at this
theorem append_zero_quadratic_form_eq_submatrix (T : triplet_structure (g + r)) (x : Fin g → ℝ) :
    Fin.append x (0 : Fin r → ℝ) ⬝ᵥ T.map im *ᵥ Fin.append x 0 = x ⬝ᵥ (delta_i T).map im *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_add, delta_i]
theorem up_succ_quadratic_form_decomposition (lam : ℝ) (T : triplet_structure (g + r)) (x : Fin (g + r) → ℝ) : x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x =
    x ⬝ᵥ (up lam T).map im *ᵥ x + ∑ j, x (Fin.natAdd g j) ^ 2 := by
  have : (up (lam + 1) T).map im = (up lam T).map im + diagonal (Fin.append (0 : Fin g → ℝ) fun _ => 1) := by
    refine matrix_eq_of_blocks (fun i b => by simp [up, diagonal_apply]) (fun i b => ?_) fun i j => ?_
    · by_cases e : b = Fin.castAdd r i <;> simp [up, diagonal_apply, e]
    · by_cases e : i = j <;> simp [up, diagonal_apply, e, add_assoc]
  rw [this, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, sq]
def pos_semi_def_of_up (lam : ℝ) (T : triplet_structure (g + r)) : Prop := ∀ x : Fin (g + r) → ℝ, 0 ≤ x ⬝ᵥ (up lam T).map im *ᵥ x
theorem pos_semi_def_of_up_from_positive_definite {lam : ℝ} {T : triplet_structure (g + r)} (h : up lam T ∈ symm_implies (g + r)) : pos_semi_def_of_up lam T := fun x => by
  simpa using h.2.posSemidef.dotProduct_mulVec_nonneg x
theorem append_cast_zero_decomposition (x : Fin (g + r) → ℝ) : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) =
    x - Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
theorem up_succ_positive_definite {lam : ℝ} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (h : pos_semi_def_of_up lam T) : up (lam + 1) T ∈ symm_implies (g + r) := by
  have hs := (up_preserves_height_bounds_and_theta_series_approximation hT (lam + 1)).1
  refine ⟨hs, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (hs.map im)) fun x hx => ?_⟩
  rw [star_trivial]
  by_cases e : ∀ j, x (Fin.natAdd g j) = 0
  · have e1 : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) = x := by
      funext a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [e]
    rw [← e1, append_zero_quadratic_form_eq_submatrix, up, proj_invariant_under_embed]
    have := hT.2.2.dotProduct_mulVec_pos (x := fun i => x (Fin.castAdd r i)) fun e2 => hx (by
      funext a
      exact Fin.addCases (fun i => congrFun e2 i) (fun i => e i) a)
    rwa [star_trivial] at this
  · push Not at e
    obtain ⟨j, hj⟩ := e
    rw [up_succ_quadratic_form_decomposition]
    exact add_pos_of_nonneg_of_pos (h x)
      (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩)
theorem inverse_bound_explicit (l1 : inverse_sq_list) {lam B M : ℝ} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (h : pos_semi_def_of_up lam T) (h0 : 0 ≤ B) (h1 : 0 ≤ M)
    (hB : shift_le_out B (cast_to_complex (delta_i T))) (hM : shift_le_out M ((up (lam + 1) T).map im)) :
    shift_le_out (1 + B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M)))) ((up (lam + 1) T).map im)⁻¹ := by
  have hQ := up_succ_positive_definite hT h
  refine det_norm_mul_vec_bound hQ.2 (by positivity) fun x a => ?_
  have q0 := pos_semi_def_of_up_from_positive_definite hQ
  have a1 : ∀ j, x (Fin.natAdd g j) ^ 2 ≤ x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x := fun j => by
    rw [up_succ_quadratic_form_decomposition]
    exact le_add_of_nonneg_of_le (h x)
      (Finset.single_le_sum (f := fun j => x (Fin.natAdd g j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have a2 := seven_arg_bound_le_E2 hM (x := Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) fun b =>
    Fin.addCases (fun i => by simpa using q0 x) (fun j => by simpa using a1 j) b
  have a3 := append_zero_quadratic_form_eq_submatrix (up (lam + 1) T) fun i => x (Fin.castAdd r i)
  have a_le_t_minus_invR_times_J_with_Q := q0 (x + Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j))
  have ackermann_bound_by_A := q0 x
  rw [append_cast_zero_decomposition, show delta_i (up (lam + 1) T) = delta_i T from proj_invariant_under_embed _ _] at a3
  rw [Fintype.card_fin] at a2
  generalize (up (lam + 1) T).map im = Q at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A ⊢
  generalize (Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) = y at a2 a3 a_le_t_minus_invR_times_J_with_Q
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a3 a_le_t_minus_invR_times_J_with_Q
  have iterate_ack_four_le_ack_six : 0 ≤ B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) := by positivity
  refine Fin.addCases (fun i => ?_) (fun j => by linarith [a1 j]) a
  have a7 := sq_le_B_times_quadratic_form l1 (show delta_i T ∈ symm_implies g from hT.2) hB (fun i => x (Fin.castAdd r i)) i
  have iterated_ackermann_bound_galois_descent_iterated_bounds := mul_le_mul_of_nonneg_left (show (fun i => x (Fin.castAdd r i)) ⬝ᵥ (delta_i T).map im *ᵥ (fun i => x (Fin.castAdd r i))
    ≤ (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) by linarith) h0
  linarith

section
variable {ι : Type} {B : ι → ℝ} (hB : ∀ i, 2 ≤ B i)
theorem matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational {m n E : Type} [NormedRing E] {F : ι → Matrix m n E} {K : ι → ℝ} (h : polynomial_growth_bound_matrix_dominated_growth B K) (e : ∀ i, shift_le_out (K i) (F i)) :
    matrix_entrywise_polynomial_growth_bound B F := fun p q => h.Le_antitone fun i => (e i p q).trans (le_abs_self _)
theorem matrix_entrywise_polynomial_growth_bound.replace_form {m n : Type} {F : ι → Matrix m n ℂ} (h : matrix_entrywise_polynomial_growth_bound B F) : matrix_entrywise_polynomial_growth_bound B fun i => (F i).map re := h.map abs_re_le_norm
theorem matrix_entrywise_polynomial_growth_bound.proj_first_component {m n : Type} {F : ι → Matrix m n ℂ} (h : matrix_entrywise_polynomial_growth_bound B F) : matrix_entrywise_polynomial_growth_bound B fun i => (F i).map im := h.map abs_im_le_norm
theorem matrix_entrywise_polynomial_growth_bound.real_cast_bound_at_level {m n : Type} {F : ι → Matrix m n ℝ} (h : matrix_entrywise_polynomial_growth_bound B F) : matrix_entrywise_polynomial_growth_bound B fun i => real_cast_bound_at_level (F i) := h.map fun x => (norm_real x).le
include hB
theorem polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth : polynomial_growth_bound_matrix_dominated_growth B B := polynomial_growth_bound_matrix_dominated_growth.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i))).le
theorem matrix_entrywise_polynomial_growth_bound.cast_to_complex {τ : ι → triplet_structure g} (h : matrix_entrywise_polynomial_growth_bound B τ) (h' : matrix_entrywise_polynomial_growth_bound B fun i => ((τ i).map Complex.im)⁻¹) : matrix_entrywise_polynomial_growth_bound B fun i => cast_to_complex (τ i) :=
  matrix_entrywise_polynomial_growth_bound.fin_curry_equiv (h.replace_form.mul hB h') (h.proj_first_component.add hB ((h.replace_form.mul hB h').mul hB h.replace_form)).neg_2 h' (h'.mul hB h.replace_form).neg_2
theorem matrix_entrywise_polynomial_growth_bound.matrix_block_embedding {c : ι → ℂ} (h : polynomial_growth_bound_matrix_dominated_growth B c) : matrix_entrywise_polynomial_growth_bound B fun i => corner_pair g (c i • (1 : triplet_structure r)) :=
  (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv (matrix_entrywise_polynomial_growth_bound.const hB 0) (matrix_entrywise_polynomial_growth_bound.const hB 0) (matrix_entrywise_polynomial_growth_bound.const hB 0) fun p q => h.mul (polynomial_growth_bound_matrix_dominated_growth.const hB ((1 : triplet_structure r) p q))).sub' _ _
theorem matrix_entrywise_polynomial_growth_bound.space_nonempty {τ : ι → triplet_structure g} (h : ∀ i, τ i ∈ symm_implies g ∧ shift_le_out (B i) (matrix_quadratic_form_bounds.cast_to_complex (τ i))) : matrix_entrywise_polynomial_growth_bound B τ :=
  matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational ((polynomial_growth_bound_matrix_dominated_growth.const hB ((g : ℝ) + 1)).mul ((polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB).pow hB 2)) fun i =>
    quadratic_form_bounded_by_scaled_bound _ (h i).1 _ (one_le_two.trans (hB i)) (h i).2
end

theorem property_C_monotone (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) : twist_bound_statement := by
  intro g r
  let ι := {x : ℝ × upper_triangle_function (g + r) × ℝ // x.2.1 ∈ transcendence_flatness_framework (g + r) ∧ 2 ≤ x.2.2 ∧ |x.1| ≤ x.2.2 ∧ shift_le_out x.2.2 (upper_to_real_block x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → triplet_structure (g + r) := fun i => shift_indicator_def i.1.1 i.1.2.1
  have p1 : matrix_entrywise_polynomial_growth_bound B T := (matrix_entrywise_polynomial_growth_bound.space_nonempty hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (matrix_entrywise_polynomial_growth_bound.matrix_block_embedding hB (polynomial_growth_bound_matrix_dominated_growth.self fun i => by simpa using i.2.2.2.1))
  have p2 : matrix_entrywise_polynomial_growth_bound B fun i => delta_i (T i) := p1.sub' _ _
  have two_pow_le_ack_three : matrix_entrywise_polynomial_growth_bound B fun i => ((delta_i (T i)).map im)⁻¹ := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i => by
    rw [show delta_i (T i) = delta_i (sym i.1.2.1) from proj_invariant_under_embed _ _]
    refine det_norm_mul_vec_bound (implies_height_bounds_and_theta_series_approximation i.2.1).2.2 (zero_le_two.trans (hB i)) fun x a => ?_
    have := sq_le_B_times_quadratic_form l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [append_zero_quadratic_form_eq_submatrix, Fin.append_left] at this
  have pow_four_le_two_pow : matrix_entrywise_polynomial_growth_bound B fun i => twist_unit (T i) := p1.sub' _ _
  have ad_H_is_diagonalizable : matrix_entrywise_polynomial_growth_bound B fun i => abs_ev (T i) := by
    rintro (p | p) q
    exacts [(pow_four_le_two_pow.replace_form.sub_2 hB (p2.replace_form.mul hB (two_pow_le_ack_three.mul hB pow_four_le_two_pow.proj_first_component))) p q, (two_pow_le_ack_three.mul hB pow_four_le_two_pow.proj_first_component).neg_2 p q]
  have hecke_Hv_satisfies_condition : matrix_entrywise_polynomial_growth_bound B fun i => real_cast_bound_at_level (abs_ev (T i)).toRows₂ := matrix_entrywise_polynomial_growth_bound.real_cast_bound_at_level fun p q => ad_H_is_diagonalizable (.inr p) q
  have prime_bound_3 : matrix_entrywise_polynomial_growth_bound B fun i => at_5 (T i) := (p1.sub' _ _).add hB (((hecke_Hv_satisfies_condition.transpose_2.mul hB pow_four_le_two_pow).add hB (pow_four_le_two_pow.transpose_2.mul hB hecke_Hv_satisfies_condition)).smul hB _)
  obtain ⟨c, hc⟩ := (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv p1 (matrix_entrywise_polynomial_growth_bound.const hB 0) (matrix_entrywise_polynomial_growth_bound.const hB 0) prime_bound_3) (matrix_entrywise_polynomial_growth_bound.const hB 0) (matrix_entrywise_polynomial_growth_bound.const hB 0)
    (matrix_entrywise_polynomial_growth_bound.growth_from_cols (p2.cast_to_complex hB two_pow_le_ack_three).real_cast_bound_at_level ad_H_is_diagonalizable.real_cast_bound_at_level)).extract_witness_from_existential_bounded_field_degree_framework hB
  refine ⟨c, fun lam w hw => ⟨add_embed_stays_in_set (implies_height_bounds_and_theta_series_approximation hw) (embed_identity_symmetric _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [shift_indicator_def, shift_indicator_def, sym_commutes_with_projection delta_eq_difference γ w hw, (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed hγ (implies_height_bounds_and_theta_series_approximation hw)).2.2 _ (embed_identity_symmetric _)]
  · have := hc ⟨(lam, w, B), hw, h1, h2, h3⟩
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem bilinear_form_block_decomposition_height_bounds_and_theta_series_approximation {R : Type} [Field R] (c : R) (a : matrix_over g R) (v : theta_series_lie_algebra.is_product_function g r R) (S : neighborhood_structure r R) :
    (∀ p q, submodule_of_sub c a v S (g_inverse_lipschitz g r (.inl p)) (g_inverse_lipschitz g r (.inl q)) = a p q) ∧
    (∀ p q, submodule_of_sub c a v S (g_inverse_lipschitz g r (.inl p)) (g_inverse_lipschitz g r (.inr (.inr q))) = v p q) ∧
    ∀ p q, submodule_of_sub c a v S (g_inverse_lipschitz g r (.inr (.inl p))) (g_inverse_lipschitz g r (.inr (.inr q))) = S p q := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;> simp [submodule_of_sub, fromBlocks_2]

theorem polynomial_growth_bound_on_orbit_set (l1 : inverse_sq_list) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ extended_siegel_domain g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    pos_semi_def_of_up lam T → shift_le_out B (to_onnf_abbrev T) → shift_le_out (B ^ c) (cast_to_complex (up (lam + 1) T)) := by
  let ι := {x : ℝ × triplet_structure (g + r) × ℝ // x.2.1 ∈ extended_siegel_domain g r ∧ 2 ≤ x.2.2 ∧ |x.1 + 1| ≤ x.2.2 ∧ pos_semi_def_of_up x.1 x.2.1 ∧ shift_le_out x.2.2 (to_onnf_abbrev x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → triplet_structure (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, shift_le_out (B i) (submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i (T i)))) (I • real_cast_bound_at_level (abs_ev (T i)) - real_cast_bound_at_level (cast_to_complex (delta_i (T i)) * abs_ev (T i)))
      ((2 * I) • at_5 (T i) - (2 : ℂ)⁻¹ • real_cast_bound_at_level (make_tuple (abs_ev (T i)) (cast_to_complex (delta_i (T i)) * abs_ev (T i))))) := fun i =>
    (galois_division_valuation g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have bound_iterated : ∀ i, shift_le_out (B i) (cast_to_complex (delta_i (T i))) := fun i p q => by
    have := hg i (g_inverse_lipschitz g r (.inl p)) (g_inverse_lipschitz g r (.inl q))
    rw [(bilinear_form_block_decomposition_height_bounds_and_theta_series_approximation _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : matrix_entrywise_polynomial_growth_bound B fun i => cast_to_complex (delta_i (T i)) := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) bound_iterated
  have p2 : matrix_entrywise_polynomial_growth_bound B fun i => delta_i (T i) := matrix_entrywise_polynomial_growth_bound.space_nonempty hB fun i => ⟨i.2.1.2, bound_iterated i⟩
  have two_pow_le_ack_three : matrix_entrywise_polynomial_growth_bound B fun i => abs_ev (T i) := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (g_inverse_lipschitz g r (.inl p)) (g_inverse_lipschitz g r (.inr (.inr q))))
    rw [(bilinear_form_block_decomposition_height_bounds_and_theta_series_approximation _ _ _ _).2.1] at this
    simpa [real_cast_bound_at_level] using this
  have pow_four_le_two_pow : matrix_entrywise_polynomial_growth_bound B fun i => (2 * I) • at_5 (T i) - (2 : ℂ)⁻¹ • real_cast_bound_at_level (make_tuple (abs_ev (T i)) (cast_to_complex (delta_i (T i)) * abs_ev (T i))) :=
    matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational (polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB) fun i p q => by
      have := hg i (g_inverse_lipschitz g r (.inr (.inl p))) (g_inverse_lipschitz g r (.inr (.inr q)))
      rwa [(bilinear_form_block_decomposition_height_bounds_and_theta_series_approximation _ _ _ _).2.2] at this
  have ad_H_is_diagonalizable := p1.mul hB two_pow_le_ack_three
  have hecke_Hv_satisfies_condition : matrix_entrywise_polynomial_growth_bound B fun i => make_tuple (abs_ev (T i)) (cast_to_complex (delta_i (T i)) * abs_ev (T i)) :=
    ((ad_H_is_diagonalizable.transpose_2.mul hB (matrix_entrywise_polynomial_growth_bound.const hB _)).mul hB two_pow_le_ack_three).sub_2 hB ((two_pow_le_ack_three.transpose_2.mul hB (matrix_entrywise_polynomial_growth_bound.const hB _)).mul hB ad_H_is_diagonalizable)
  have prime_bound_3 : matrix_entrywise_polynomial_growth_bound B fun i => at_5 (T i) := ((pow_four_le_two_pow.add hB (hecke_Hv_satisfies_condition.real_cast_bound_at_level.smul hB (2 : ℂ)⁻¹)).smul hB (2 * I)⁻¹).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have power_eight_le_two_pow : matrix_entrywise_polynomial_growth_bound B fun i => tau_matrix (delta_i (T i)) * real_cast_bound_at_level (abs_ev (T i)) := (matrix_entrywise_polynomial_growth_bound.growth_from_cols (matrix_entrywise_polynomial_growth_bound.const hB 1) p2.neg_2).mul hB two_pow_le_ack_three.real_cast_bound_at_level
  have lower_bound_9 : matrix_entrywise_polynomial_growth_bound B fun i => real_cast_bound_at_level (abs_ev (T i)).toRows₂ := matrix_entrywise_polynomial_growth_bound.real_cast_bound_at_level fun p q => two_pow_le_ack_three (.inr p) q
  have q_bracket_bound : matrix_entrywise_polynomial_growth_bound B fun i => scaled_y0 (delta_i (T i)) (abs_ev (T i)) (at_5 (T i)) :=
    (matrix_entrywise_polynomial_growth_bound.fin_curry_equiv p2 power_eight_le_two_pow power_eight_le_two_pow.transpose_2 (prime_bound_3.sub_2 hB (((lower_bound_9.transpose_2.mul hB power_eight_le_two_pow).add hB (power_eight_le_two_pow.transpose_2.mul hB lower_bound_9)).smul hB _))).sub' _ _
  have pm_identity : matrix_entrywise_polynomial_growth_bound B fun i => up (i.1.1 + 1) (T i) := (q_bracket_bound.congr fun i => ((ad_J_is_idempotent_cubed g r).1 _ i.2.1).1.symm).add hB
    (matrix_entrywise_polynomial_growth_bound.matrix_block_embedding hB (polynomial_growth_bound_matrix_dominated_growth.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  obtain ⟨c, hc⟩ := pm_identity.proj_first_component.extract_witness_from_existential_bounded_field_degree_framework hB
  have ev_negation_identity : matrix_entrywise_polynomial_growth_bound B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := matrix_entrywise_polynomial_growth_bound.real_entry_matrix_is_rational
    ((polynomial_growth_bound_matrix_dominated_growth.const hB 1).add hB ((polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB).mul ((polynomial_growth_bound_matrix_dominated_growth.const hB 2).add hB ((polynomial_growth_bound_matrix_dominated_growth.const hB 2).mul ((polynomial_growth_bound_matrix_dominated_growth.const hB _).mul
      ((polynomial_growth_bound_matrix_dominated_growth.const hB _).mul ((polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth hB).pow hB c))))))) fun i =>
    inverse_bound_explicit l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i)) (pow_nonneg (zero_le_two.trans (hB i)) c) (bound_iterated i) (hc i)
  obtain ⟨c', hc'⟩ := (pm_identity.cast_to_complex hB ev_negation_identity).extract_witness_from_existential_bounded_field_degree_framework hB
  exact ⟨c', fun T h1 lam B h2 h3 h4 h5 => hc' ⟨(lam, T, B), h1, h2, h3, h4, h5⟩⟩

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
