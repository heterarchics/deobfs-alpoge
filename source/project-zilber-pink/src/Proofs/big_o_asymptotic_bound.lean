import Proofs.analytic_chart_group_action
import Proofs.matrix_entry_bounds_3
import Proofs.matrix_span_traces
import Proofs.trace_valuation_compat

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties Filter
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec)
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real mul_closed_in entrywise_bound_add_group_action_estimates entrywise_bound_neg_group_action_estimates entrywise_bound_transpose_group_action_estimates entrywise_bound_int_cast_iff exists_nat_ceil_dominates_power bounded_matrix_trace_bound posSemidef_implies_symm zero_from_trace_condition trace_product_symm reindex_family_via_equiv_structure_transfer_via_reindexing commuting_element_trace_bound det_divisible_right_mul
  det_divisible_left_mul)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic}

section
variable {X R : Type} [NormedField R] (w : X → ℝ → Prop) (m : X → ℝ)
def eventual_bound_exists (A : X → sq_matrix n R) : Prop := ∃ c : ℕ, ∀ x B, 2 ≤ B → w x B → shift_le_out (B ^ c * |m x|) (A x)
variable {w m} {A A' : X → sq_matrix n R}
theorem eventual_bound_exists.of_exists_and_bound (K : ℝ) (c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → shift_le_out (K * B ^ c * |m x|) (A x)) : eventual_bound_exists w m A :=
  (exists_nat_ceil_dominates_power K c).imp fun _ k x B b p => bound_mono_real (h x B b p) (mul_le_mul_of_nonneg_right (k B b) (abs_nonneg _))
theorem eventual_bound_exists.ev : eventual_bound_exists w m A → ∀ᶠ c : ℕ in atTop, ∀ x B, 2 ≤ B → w x B → shift_le_out (B ^ c * |m x|) (A x) := fun ⟨c, h⟩ =>
  (eventually_ge_atTop c).mono fun _ l x B b p => bound_mono_real (h x B b p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem eventual_bound_exists.b_matrix_equality_from_gamma : eventual_bound_exists w 1 A → eventual_bound_exists w m A' → eventual_bound_exists w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .of_exists_and_bound (Fintype.card (Fin n)) (c + c') fun x B b p => bound_mono_real (mul_closed_in (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem eventual_bound_exists.r : eventual_bound_exists w m A → eventual_bound_exists w 1 A' → eventual_bound_exists w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .of_exists_and_bound (Fintype.card (Fin n)) (c + c') fun x B b p => bound_mono_real (mul_closed_in (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem eventual_bound_exists.add (h : eventual_bound_exists w m A) (k : eventual_bound_exists w m A') : eventual_bound_exists w m fun x => A x + A' x := (h.ev.and k.ev).exists.elim fun c e =>
  .of_exists_and_bound 2 c fun x B b p => bound_mono_real (entrywise_bound_add_group_action_estimates (e.1 x B b p) (e.2 x B b p)) (le_of_eq (by ring))
theorem eventual_bound_exists.neg_2 (h : eventual_bound_exists w m A) : eventual_bound_exists w m fun x => -A x := h.imp fun _ e x B b p => entrywise_bound_neg_group_action_estimates (e x B b p)
theorem eventual_bound_exists.transpose_2 (h : eventual_bound_exists w m A) : eventual_bound_exists w m fun x => (A x)ᵀ := h.imp fun _ e x B b p => entrywise_bound_transpose_group_action_estimates (e x B b p)
theorem eventual_bound_exists.sub_2 (h : eventual_bound_exists w m A) (k : eventual_bound_exists w m A') : eventual_bound_exists w m fun x => A x - A' x := by
  simpa only [sub_eq_add_neg] using h.add k.neg_2
theorem eventual_bound_exists.smul (r : R) : eventual_bound_exists w m A → eventual_bound_exists w m fun x => r • A x := fun ⟨c, h⟩ => .of_exists_and_bound ‖r‖ c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul_of_nonneg_left (h x B b p i j) (norm_nonneg r)).trans_eq (mul_assoc _ _ _).symm)
theorem eventual_bound_exists.const (C : sq_matrix n R) : eventual_bound_exists w 1 fun _ => C := (Finite.exists_le fun p : Fin n × Fin n => ‖C p.1 p.2‖).elim fun K h =>
  .of_exists_and_bound K 0 fun _ _ _ _ i j => (h (i, j)).trans_eq (by simp)
theorem eventual_bound_exists.projection_2 (h : ∀ x B, w x B → shift_le_out B (A x)) : eventual_bound_exists w 1 A := ⟨1, fun x B _ p => bound_mono_real (h x B p) (by simp)⟩
theorem eventual_bound_exists.wt (h : ∀ x B, w x B → shift_le_out (m x) (A x)) : eventual_bound_exists w m A :=
  ⟨0, fun x B _ p => bound_mono_real (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)⟩
theorem eventual_bound_exists.val_adjugate {v : X → vec_2 D.n R} (K : ℝ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ K * B) : eventual_bound_exists w 1 fun x => ad D.L R (v x) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => ‖(D.L.c p.1 p.2.1 p.2.2 : R)‖
  refine .of_exists_and_bound (D.n * (K * C)) 1 fun x B b p i j => ?_
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * B * C) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC (l, i, j)) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  ring
end

theorem cast_mul_2 (a b : sq_matrix n ℤ) : int_to_real_matrix (a * b) = int_to_real_matrix a * int_to_real_matrix b := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem cast_sub_2 (a b : sq_matrix n ℤ) : int_to_real_matrix (a - b) = int_to_real_matrix a - int_to_real_matrix b := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem cast_one_2 : int_to_real_matrix (1 : sq_matrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem cast_mem_image {Λ : Set (sq_matrix n ℤ)} {y : sq_matrix n ℤ} (h : y ∈ Λ) : int_to_real_matrix y ∈ span_of_integer_set Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem cast_image_submodule_extension {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (sq_matrix n ℤ)} (f : sq_matrix n ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (int_to_real_matrix y) ∈ U) : ∀ y ∈ span_of_integer_set Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem conjugation_preserves_span {Λ : Set (sq_matrix n ℤ)} {P Q : sq_matrix n ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ) : ∀ y ∈ span_of_integer_set Λ, int_to_real_matrix P * y * int_to_real_matrix Q ∈ span_of_integer_set Λ :=
  cast_image_submodule_extension (LinearMap.mulRight ℝ (int_to_real_matrix Q) ∘ₗ LinearMap.mulLeft ℝ (int_to_real_matrix P)) _ fun y hy => by
    have := cast_mem_image (h y hy)
    rwa [cast_mul_2, cast_mul_2] at this
theorem closure_of_range_is_span {ι : Type} (x : ι → sq_matrix n ℤ) : span_of_integer_set (Set.range x) = Submodule.span ℝ (Set.range fun i => int_to_real_matrix (x i)) := by
  rw [span_of_integer_set, ← Set.range_comp]; rfl
theorem bracket_expand (a b : vec_2 D.n ℝ) (z : sq_matrix D.n ℝ) : diophantine_approx_class a b z = ad D.L ℝ a * z - z * ad D.L ℝ b := rfl
theorem bracket_sub_bilinear (a b a' b' : vec_2 D.n ℝ) (z : sq_matrix D.n ℝ) : diophantine_approx_class (a - a') (b - b') z + diophantine_approx_class a' b' z = diophantine_approx_class a b z := by
  simp only [bracket_expand, ad_subtractive_simultaneous_diagonalization_lie]; noncomm_ring

variable {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} {N : ℕ} {v : sq_matrix D.n ℤ} {γ : gl_int D.n}
theorem metric_det_is_unit : IsUnit (transpose_relation D.L ℝ).det := (M_nonsingular D.mem).isUnit
theorem inverse_of_conjugation_element (h : y ∈ D.X) : (D.real_quadratic_operator y)⁻¹ = -(left_mult_conjugation D.L y * (transpose_relation D.L ℝ)⁻¹) := inv_eq_right_inv (by
  change -(transpose_relation D.L ℝ * left_mult_conjugation D.L y) * _ = 1
  rw [neg_mul_neg, mul_assoc, ← mul_assoc (left_mult_conjugation D.L y), left_mult_involution (bounded_lattice_approximation.mem_limit_set_implies_in_domain h).1, one_mul, mul_nonsing_inv _ metric_det_is_unit])
theorem of_symm_c (p : D.projection_structure_step_filtration_projection U N v) (o : D.compatible_tau_lie U y) : int_matrix_to_real_matrix_quadratic_form_bounds v * int_matrix_to_real_matrix_quadratic_form_bounds v = (N : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds v := Matrix.ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, two_pow_le_ack_three p o (poly_q_is p _), smul_mulVec]
theorem bilinear_form_vanishes_iff_adjoint_stability (p : D.projection_structure_step_filtration_projection U N v) (o : D.compatible_tau_lie U y) (x : vec_2 D.n ℝ) :
    diophantine_approx_class x x (int_to_real_matrix v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ int_to_rat_coe a ∈ real_span_lie U := by
  rw [bracket_expand, sub_eq_zero]
  change _ * int_matrix_to_real_matrix_quadratic_form_bounds v = int_matrix_to_real_matrix_quadratic_form_bounds v * _ ↔ _
  refine ⟨fun e a m => ((real_span_lie U).smul_mem_iff (zeta_eval_pair p).ne').1 ?_, fun h => ((isUnit_iff_isUnit_det _).2 metric_det_is_unit).mul_left_cancel
    (matrix_bilinear_form_injective fun u w => mul_left_cancel₀ (zeta_eval_pair p).ne' ?_)⟩
  · rw [← mulVec_smul, ← two_pow_le_ack_three p o (coe_mem_real_span m), mulVec_mulVec, e, ← mulVec_mulVec]
    exact poly_q_is p _
  · have s := fun w => ad_real_span_closure h _ (poly_q_is p w)
    simp only [← mulVec_mulVec]
    rw [← p_ne_two_jet_integral_uniqueness p u (s w), ← p_ne_two_jet_integral_uniqueness p u (poly_q_is p _), dot_product_symmetry _ (int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ ad D.L ℝ x *ᵥ w), p_ne_two_jet_integral_uniqueness p _ (poly_q_is p u), ad_skew_orthogonality x w, mul_neg,
      ← p_ne_two_jet_integral_uniqueness p w (s u), ← ad_skew_orthogonality, dot_product_symmetry]
theorem predicate_preserved_under_conjugation (h : preserves_structure D.L D.y₀ γ) (p : D.projection_structure_step_filtration_projection U N v) : D.projection_structure_step_filtration_projection (U.map (int_vec_to_rat γ).mulVecLin) N (γ.1 * v * γ⁻¹.1) := by
  refine ⟨p.1, fun a => ?_⟩
  obtain ⟨hb, o⟩ := p.2 (γ⁻¹.1 *ᵥ a)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  generalize v *ᵥ γ⁻¹.1 *ᵥ a = b at hb o ⊢
  refine ⟨⟨_, hb, (embedding_mul_vec _ _).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have e : (N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat (γ.1 *ᵥ b) = gl_int_to_matrix_R ℚ γ *ᵥ ((N : ℚ) • cast_vec_int_to_rat (γ⁻¹.1 *ᵥ a) - cast_vec_int_to_rat b) := by
    rw [mulVec_sub, mulVec_smul, embedding_mul_vec, embedding_mul_vec, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]
  rw [e, ← o u hu, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ gl_int_to_matrix_R ℚ γ *ᵥ u = _
  rw [mulVec_mulVec, mulVec_mulVec, M_invariant_under_int_symplectic h]

theorem existence_of_commuting_projection (lv : F.theta_abelian_variety_heights) : algebraic_structure_statement := fun D => by
  have a : eventual_bound_exists (fun (y : vec_2 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => ad D.L ℝ y := .val_adjugate 1 fun _ _ _ h => by rwa [one_mul]
  have t : eventual_bound_exists (fun (y : vec_2 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => left_mult_conjugation D.L y := by
    simp only [left_mult_conjugation, pow_two]
    exact (eventual_bound_exists.const 1).add ((a.b_matrix_equality_from_gamma a).smul 2)
  obtain ⟨c, h, h'⟩ := (((eventual_bound_exists.const (transpose_relation D.L ℝ)).b_matrix_equality_from_gamma t).neg_2.ev.and (t.b_matrix_equality_from_gamma (.const (transpose_relation D.L ℝ)⁻¹)).neg_2.ev).exists
  obtain ⟨k, hk⟩ := exists_nat_ceil_dominates_power (Fintype.card (Fin D.n)) (c * 2)
  refine ⟨k, fun U y N v o p => ⟨fun B b q => ?_, bilinear_form_vanishes_iff_adjoint_stability p o, fun γ m => predicate_preserved_under_conjugation (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine bound_mono_real (entrywise_bound_int_cast_iff.1 ((commuting_element_trace_bound (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1) (zeta_eval_pair p) (pow_four_le_two_pow p o) (of_symm_c p o)).2 _ (h y B b q)
    (by rw [inverse_of_conjugation_element o.1]; exact h' y B b q))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (zeta_eval_pair p).le))
  rw [Pi.one_apply, abs_one]
  ring

theorem commuting_elements_commutator_vanishes {l : ℕ} {a b : sq_matrix n ℤ} (h : Commute (H.gamma_existence_2 l a) (H.gamma_existence_2 l b)) : p_adic_valuation_bound_spectral_decomposition_core l (a * b - b * a) := fun i j =>
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun₂ (show (Int.castRingHom (ZMod l)).mapMatrix (a * b - b * a) = 0 by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 h) i j)
theorem four_point_cayley_matrix {W : sq_matrix D.n ℝ} {δ : ℝ} (e : W * transpose_relation D.L ℝ = δ • 1) (h : y ∈ D.X) (u w : sq_matrix D.n ℝ) :
    reindex_family_via_equiv_structure_transfer_via_reindexing W (transpose_relation D.L ℝ) u (left_mult_conjugation D.L y * w * left_mult_conjugation D.L y) = δ * (u * (D.real_quadratic_operator y)⁻¹ * wᵀ * D.real_quadratic_operator y).trace := by
  have s1 : (left_mult_conjugation D.L y)ᵀ * transpose_relation D.L ℝ = -D.real_quadratic_operator y := by
    rw [← witt_trunc_lift h]
    change _ = -(-(transpose_relation D.L ℝ * left_mult_conjugation D.L y))ᵀ
    rw [transpose_neg, neg_neg, transpose_mul, ad_trace_form_symmetric]
  have s2 : W * (left_mult_conjugation D.L y)ᵀ = -(δ • (D.real_quadratic_operator y)⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right _ (left_mult_conjugation D.L y)ᵀ metric_det_is_unit, s1, inverse_of_conjugation_element h, smul_neg, neg_neg]
    change _ * (-(-(transpose_relation D.L ℝ * left_mult_conjugation D.L y)) * _) = _
    rw [neg_neg, ← mul_assoc, ← mul_assoc, e, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [matrix_quadratic_form_bounds.number_theoretic_transfer.G.block_matrix_ring_equiv_apply, show u * W * (left_mult_conjugation D.L y * w * left_mult_conjugation D.L y)ᵀ * transpose_relation D.L ℝ =
    u * (W * (left_mult_conjugation D.L y)ᵀ) * wᵀ * ((left_mult_conjugation D.L y)ᵀ * transpose_relation D.L ℝ) by simp only [transpose_mul, mul_assoc], s1, s2]
  simp only [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
theorem stabilizer_preserves_closure_membership {Λ : Set (sq_matrix D.n ℤ)} (h : y ∈ D.X) (st : Stab (diophantine_approx_class y y) Λ) {z : sq_matrix D.n ℝ} (m : z ∈ span_of_integer_set Λ) :
    left_mult_conjugation D.L y * z * left_mult_conjugation D.L y ∈ span_of_integer_set Λ := by
  have k := (bounded_lattice_approximation.mem_limit_set_implies_in_domain h).1
  have a := st _ (st _ m)
  refine ((span_of_integer_set Λ).smul_mem_iff (show ((3 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert add_mem (nsmul_mem m 3) (nsmul_mem (add_mem (st _ (st _ a)) (nsmul_mem a 4)) 2) using 1
  simp only [bracket_expand, left_mult_conjugation, two_smul ℝ]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) 8 * k * z * A + 8 * A * z * k - 2 * A * k * z - 2 * z * A * k

theorem group_property_a_holds : linear_independent_divisibility := fun D => by
  let W := (transpose_relation D.L ℤ).det • (transpose_relation D.L ℤ).adjugate
  obtain ⟨e, he⟩ := (((eventual_bound_exists.projection_2 (w := fun (p : sq_matrix D.n ℝ × sq_matrix D.n ℝ) B => shift_le_out B p.1 ∧ shift_le_out B p.2) fun _ _ => And.left).b_matrix_equality_from_gamma
    (.const (int_to_real_matrix W))).b_matrix_equality_from_gamma (eventual_bound_exists.projection_2 fun _ _ => And.right).transpose_2).b_matrix_equality_from_gamma (.const (transpose_relation D.L ℝ))
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((transpose_relation D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (M_nonsingular (R := ℝ) D.mem))
  have h_finset_exists : int_to_real_matrix W * transpose_relation D.L ℝ = ((transpose_relation D.L ℤ).det : ℝ) ^ 2 • 1 := (cast_mul_2 W (transpose_relation D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← cast_one_2]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have quarter_min : ∀ a b, ((a * W * bᵀ * transpose_relation D.L ℤ).trace : ℤ) = reindex_family_via_equiv_structure_transfer_via_reindexing (int_to_real_matrix W) (transpose_relation D.L ℝ) (int_to_real_matrix a) (int_to_real_matrix b) := fun a b => by
    rw [← trace_int_cast_commutes]
    change (int_to_real_matrix _).trace = _
    rw [cast_mul_2, cast_mul_2, cast_mul_2]
    rfl
  refine ⟨c, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1
  have q_bracket_bound := four_point_cayley_matrix h_finset_exists o.1
  have c0 : Commute (ad D.L ℝ y) (int_to_real_matrix v) := sub_eq_zero.1 ((bilinear_form_vanishes_iff_adjoint_stability p o y).2 o.2.2)
  have c1 : left_mult_conjugation D.L y * int_to_real_matrix v = int_to_real_matrix v * left_mult_conjugation D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (sq_matrix D.n ℝ) := LinearMap.mulRight ℝ (int_to_real_matrix v) - LinearMap.mulLeft ℝ (int_to_real_matrix v)
  have hφ : ∀ z, φ (int_to_real_matrix z) = int_to_real_matrix (z * v - v * z) := fun z => by rw [cast_sub_2, cast_mul_2, cast_mul_2]; rfl
  let good_rank_condition : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * transpose_relation D.L ℤ).trace
  let block_count_matrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * transpose_relation D.L ℤ).trace
  have := matrix_quadratic_form_bounds.number_theoretic_transfer.gamma_component_divisibility _ (reindex_family_via_equiv_structure_transfer_via_reindexing (int_to_real_matrix W) (transpose_relation D.L ℝ)) (LinearMap.mulRight ℝ (left_mult_conjugation D.L y) ∘ₗ LinearMap.mulLeft ℝ (left_mult_conjugation D.L y)) φ n
    (fun i => int_to_real_matrix (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix good_rank_condition) ((Int.castRingHom ℝ).mapMatrix block_count_matrix)
    (fun u w => (q_bracket_bound u w).trans ((congrArg _ (trace_product_symm (posSemidef_implies_symm hH.inv.posSemidef) (witt_trunc_lift o.1) _ _)).trans (q_bracket_bound w u).symm))
    (fun u hu => (mul_pos δ0 (zero_from_trace_condition hH.inv hH hu)).trans_eq (q_bracket_bound u u).symm)
    (LinearMap.ext fun z => by
      change left_mult_conjugation D.L y * (z * int_to_real_matrix v - int_to_real_matrix v * z) * left_mult_conjugation D.L y =
        left_mult_conjugation D.L y * z * left_mult_conjugation D.L y * int_to_real_matrix v - int_to_real_matrix v * (left_mult_conjugation D.L y * z * left_mult_conjugation D.L y)
      linear_combination (norm := noncomm_ring) -(left_mult_conjugation D.L y * z * c1) - c1 * z * left_mult_conjugation D.L y)
    (fun u => (q_bracket_bound _ _).trans_le ((mul_le_mul_of_nonneg_left ((commuting_element_trace_bound hH (zeta_eval_pair p) (pow_four_le_two_pow p o) (of_symm_c p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (q_bracket_bound u u).symm)))) li
    (fun i => closure_of_range_is_span x ▸ stabilizer_preserves_closure_membership o.1 st (cast_mem_image ⟨i, rfl⟩)) (fun i j => ⟨quarter_min _ _, by rw [hφ, hφ]; exact quarter_min _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (cast_image_submodule_extension φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix good_rank_condition).adjugate * (Int.castRingHom ℝ).mapMatrix block_count_matrix).trace =
      ((good_rank_condition.adjugate * block_count_matrix).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(good_rank_condition.adjugate * block_count_matrix).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have bound_iterated : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix good_rank_condition i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := bounded_matrix_trace_bound (he (int_to_real_matrix (x i), int_to_real_matrix (x j)) B hB ⟨entrywise_bound_int_cast_iff.2 (hx i), entrywise_bound_int_cast_iff.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (quarter_min (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) bound_iterated
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : sq_matrix m ℤ}, p_adic_valuation_bound_spectral_decomposition_core l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (det_divisible_right_mul _ fun i j =>
      t (det_divisible_left_mul (det_divisible_left_mul (det_divisible_left_mul (commuting_elements_commutator_vanishes (hl i)) W) (x j * v - v * x j)ᵀ) (transpose_relation D.L ℤ))))

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
