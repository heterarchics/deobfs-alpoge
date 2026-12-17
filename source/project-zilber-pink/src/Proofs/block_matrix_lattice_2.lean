import Proofs.theta_series_torus_lattice
import Proofs.gaussian_sum_frame_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D hermitian_complex_structure Std commutant_of_J)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] in
theorem matrix_mul_column_commutes {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (j : κ) :
    (fun i => (extract_witness_from_existential_bounded_field_degree_framework κ A *ᵥ x) (i, j)) = A *ᵥ fun i => x (i, j) := by
  ext i
  simp [extract_witness_from_existential_bounded_field_degree_framework, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [DecidableEq ι] in
theorem block_matrix_bilinear_form_decomp (E : Matrix ι ι ℤ) (x y : ι × κ → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework κ E) x y = ∑ j, alternating_bilinear_form_siegel_parabolic_covering E (fun i => x (i, j)) fun i => y (i, j) := by
  have : (extract_witness_from_existential_bounded_field_degree_framework κ E).map (Int.cast : ℤ → ℝ) = extract_witness_from_existential_bounded_field_degree_framework κ (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [alternating_bilinear_form_siegel_parabolic_covering, this, ← matrix_mul_column_commutes, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem block_matrix_square_neg_one {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : extract_witness_from_existential_bounded_field_degree_framework κ A * extract_witness_from_existential_bounded_field_degree_framework κ A = -1 := by
  rw [extract_witness_from_existential_bounded_field_degree_framework, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)
theorem block_matrix_preserves_relation {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : hermitian_complex_structure E J) : hermitian_complex_structure (extract_witness_from_existential_bounded_field_degree_framework κ E) (extract_witness_from_existential_bounded_field_degree_framework κ J) where
  ad_L_anticommutes_with := by
    rw [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.ad_L_anticommutes_with)
  teichm_ller_lift := by
    rw [extract_witness_from_existential_bounded_field_degree_framework, det_blockDiagonal, Finset.prod_const]
    exact h.teichm_ller_lift.pow _
  sq := block_matrix_square_neg_one h.sq
  sym x y := by simp only [block_matrix_bilinear_form_decomp, matrix_mul_column_commutes, h.sym fun i => x (i, _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    simp only [norm_sq_of_bounded_degree, block_matrix_bilinear_form_decomp, matrix_mul_column_commutes]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (fun i => x (i, l)) 0
    exacts [by simp [e, alternating_bilinear_form_siegel_parabolic_covering], (h.pos _ e).le]
theorem block_matrix_preserves_std {E : Matrix ι ι ℤ} (h : Std E) : Std (extract_witness_from_existential_bounded_field_degree_framework κ E) := ⟨block_matrix_square_neg_one h.1, fun p q => by
  rw [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply]
  split_ifs
  exacts [h.2 _ _, by simp]⟩
end

theorem extension_rational_is_identity {K m n : Type} [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ}
    (h : x.map (Rat.cast : ℚ → K) ∈ extend_scalars_submodule_theta_series_lie_algebra K U) : x ∈ U := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have e : ∀ (f : K →ₗ[ℚ] ℚ) (x : Matrix m n ℚ), (x.map (Rat.cast : ℚ → K)).map f = f 1 • x := fun f x =>
    Matrix.ext fun i j => by rw [map_apply, map_apply, ← Rat.smul_one_eq_cast, map_smul]; exact mul_comm _ _
  have : ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra K U, ∀ f : K →ₗ[ℚ] ℚ, y.map f ∈ U := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact fun f => e f x ▸ U.smul_mem _ hx
    | zero => exact fun f => Matrix.map_zero f (map_zero f) ▸ U.zero_mem
    | add a b _ _ p q => exact fun f => Matrix.map_add f (map_add f) a b ▸ U.add_mem (p f) (q f)
    | smul c a _ p => exact fun f => p (f ∘ₗ LinearMap.mulLeft ℚ c)
  simpa only [e, hf, one_smul] using this _ h f

theorem map_mem_extension (K : Type) {m n : Type} [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ extend_scalars_submodule_theta_series_lie_algebra K U := Submodule.subset_span ⟨x, h, rfl⟩

variable {g r : ℕ}
theorem rat_det_mul {l m n : Type} [Fintype m] (x : Matrix l m ℚ) (y : Matrix m n ℚ) : map_to_real_x (x * y) = map_to_real_x x * map_to_real_x y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem complex_matrix_map_commutes_with_star (choice_cp_log_q_bound : analytic_coordinate_subalgebra) {τ : triplet_structure g} (h : τ ∈ symm_implies g) {U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)}
    (st : ∀ a ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, ∀ w ∈ U, a * w ∈ U) : ∀ w ∈ U, cast_to_complex τ * map_to_real_x w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := fun w hw =>
  (Submodule.span_le (p := (extend_scalars_submodule_theta_series_lie_algebra ℝ U).comap (mulRightLinearMap _ ℝ (map_to_real_x w)))).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change map_to_real_x a * map_to_real_x w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U
    rw [← rat_det_mul]
    exact map_mem_extension ℝ (st a ha w hw)) ((choice_cp_log_q_bound g).2.2.2.2 τ h).1.2.2

theorem submodule_containment_from_galois_action (f : Frame) {τ : triplet_structure g} (h : τ ∈ symm_implies g) {v} {v₀ v₁ : theta_series_lie_algebra.is_product_function g r ℚ} {U U₁ : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} (m : stable_subspace_condition τ v v₀ U)
    (st : ∀ a ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, ∀ w ∈ U₁, a * w ∈ U₁) (boolean_component_weight : v + map_to_real_x v₁ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U₁) : U ≤ U₁ := by
  have d := period_domain_gaussian_sum_triple_product f.complexification_tensor_lift_2 f.base_exists_all_c (D1_lt_d f.complexification_tensor_lift_2) g
  let c : theta_series_lie_algebra.is_product_function g r ℝ →ₗ[ℝ] fin_g_coproduct g × Fin r → ℝ := ⟨⟨fun x p => x p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ := Finite.exists_le fun p : _ × _ => |extract_witness_from_existential_bounded_field_degree_framework (Fin r) (-cast_to_complex τ) p.1 p.2|
  obtain ⟨P, p1, p2, -, pow_four_le_two_pow, -⟩ := (bilinear_form_shift_operator.single_index _).choose_spec _ _ ((extend_scalars_submodule_theta_series_lie_algebra ℝ U₁).map c) X (block_matrix_preserves_relation (d.2 τ h).1.to_mvpolynomial) (block_matrix_preserves_std d.1)
    (fun i j => hX (i, j)) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, z, e0, hz⟩ := bilinear_form_shift_operator.rational_finite_set_common_denominator (of fun p _ : fin_g_coproduct g × Fin r => y p.1 p.2)
      refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
        ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (map_mem_extension ℝ hy)), fun p => z p p, funext fun p => ?_⟩)
      change (e : ℝ) * (y p.1 p.2 : ℝ) = (z p p : ℝ)
      exact_mod_cast (Matrix.ext_iff.2 hz p p : (e : ℚ) * y p.1 p.2 = z p p)))) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨-cast_to_complex τ * x, ?_, funext fun p => (congrFun (matrix_mul_column_commutes (-cast_to_complex τ) (c x) p.2) p.1).symm⟩
      refine (Submodule.span_le (p := (extend_scalars_submodule_theta_series_lie_algebra ℝ U₁).comap (mulLeftLinearMap _ ℝ (-cast_to_complex τ)))).2 ?_ hx
      rintro _ ⟨w, hw, rfl⟩
      change -cast_to_complex τ * map_to_real_x w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U₁
      rw [Matrix.neg_mul]
      exact neg_mem (complex_matrix_map_commutes_with_star f.analytic_coord_subalg h st w hw))
  have k : ∀ x, bilinear_form_shift_operator.map_to_real_x (1 - P) *ᵥ x = x - bilinear_form_shift_operator.map_to_real_x P *ᵥ x := fun x => by
    rw [show bilinear_form_shift_operator.map_to_real_x (1 - P) = 1 - bilinear_form_shift_operator.map_to_real_x P from (map_sub bilinear_form_shift_operator.rat_matrix_to_real_matrix _ _).trans (by rw [map_one]; rfl), sub_mulVec, one_mulVec]
  have cm : (1 - P) ∈ commutant_of_J (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (-cast_to_complex τ)) := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show _ * bilinear_form_shift_operator.map_to_real_x P = _ from pow_four_le_two_pow]
  have z := (k _).trans (sub_eq_zero.2 (p2 _ (Submodule.mem_map_of_mem boolean_component_weight)).symm)
  generalize 1 - P = Q at k cm z
  intro w hw
  obtain ⟨y, hy, e⟩ := p1 (c (map_to_real_x w))
  suffices H : bilinear_form_shift_operator.map_to_real_x Q *ᵥ c (map_to_real_x w) = 0 by
    obtain rfl : y = map_to_real_x w := Matrix.ext fun i j => congrFun (e.trans (sub_eq_zero.1 ((k _).symm.trans H)).symm) (i, j)
    exact extension_rational_is_identity (K := ℝ) hy
  clear hy e p1 p2 pow_four_le_two_pow k hX d f h st boolean_component_weight
  ext ⟨a, b⟩
  have := congrFun (m.2.2 (fun j => of fun i' i => Q (i', b) (i, j)) (fun j => Matrix.ext fun i' i => by
    simpa [extract_witness_from_existential_bounded_field_degree_framework, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, bilinear_form_shift_operator.map_to_real_x, -Fintype.sum_sum_type] using
      Matrix.ext_iff.2 cm (i', b) (i, j)) ⟨fun i => -∑ p, Q (i, b) p * v₁ p.1 p.2, funext fun i => by
    have := congrFun z (i, b)
    simp only [mulVec, dotProduct, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_eq_zero_iff_eq_neg,
      Pi.zero_apply] at this
    rw [Fintype.sum_prod_type_right] at this
    rw [Finset.sum_apply]
    push_cast
    exact this⟩ w hw) a
  rw [Finset.sum_apply] at this
  change ∑ p, (Q (a, b) p : ℝ) * (w p.1 p.2 : ℝ) = 0
  rw [Fintype.sum_prod_type_right]
  exact_mod_cast this

theorem real_to_complex_span_preservation_lie_algebra_height_and_submodule {L : Sub r} {x : neighborhood_structure r ℝ} (h : x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L) : real_cast_bound_at_level x ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L :=
  (Submodule.span_le (p := ((extend_scalars_submodule_theta_series_lie_algebra ℂ L).restrictScalars ℝ).comap ofRealCLM.toLinearMap.mapMatrix)).2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact map_mem_extension ℂ hy) h

theorem determinant_pair_in_span {U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} {L : Sub r} {v} (h : ∀ w ∈ U, make_tuple v w ∈ L) {x} (hx : x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) :
    make_tuple (map_to_real_x v) x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have j : J (Fin g) ℝ = map_to_real_x (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [map_to_real_x, J, one_apply] <;> split_ifs <;> simp
    convert map_mem_extension ℝ (h w hw)
    rw [make_tuple, make_tuple, Matrix.map_sub _ Rat.cast_sub, j]
    change _ = map_to_real_x _ - map_to_real_x _
    rw [rat_det_mul, rat_det_mul, rat_det_mul, rat_det_mul]
    rfl
  | zero => simp [make_tuple]
  | add a b _ _ p q =>
    convert add_mem p q using 1
    simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  | smul c a _ p =>
    convert Submodule.smul_mem _ c p using 1
    simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem submodule_containment_from_symmetric_pairing {s : triplet_structure r} {U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} {s₀ L} (m : lattice_symmetry_condition s U s₀ L) {s₁ : neighborhood_structure r ℚ} {L₁ : Sub r}
    (witt_trunc_lift : ∀ S ∈ L₁, S.IsSymm) (b : ∀ w ∈ U, ∀ w' ∈ U, make_tuple w w' ∈ L₁) (hs : s + real_cast_bound_at_level (map_to_real_x s₁) ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L₁) : L ≤ L₁ := by
  refine fun S hS => (bilinear_form_shift_operator.closure_of_submodule_is_idempotent L₁).le fun y hy => ?_
  obtain ⟨e, z, e0, hz⟩ := bilinear_form_shift_operator.rational_finite_set_common_denominator y
  have t : ∀ Y : neighborhood_structure r ℚ, Y.IsSymm → ((z + zᵀ).map Int.cast * Y).trace = (2 * e) * (y * Y).trace := fun Y h => by
    change (bilinear_form_shift_operator.map_int_to_rat _ * Y).trace = _
    rw [bilinear_form_shift_operator.map_add_compat, add_mul, trace_add, ← trace_transpose (bilinear_form_shift_operator.map_int_to_rat zᵀ * Y), transpose_mul, h.eq, trace_mul_comm Y,
      show (bilinear_form_shift_operator.map_int_to_rat zᵀ)ᵀ = bilinear_form_shift_operator.map_int_to_rat z from rfl, ← hz, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have o : ∀ Y ∈ L₁, ((z + zᵀ).map Int.cast * Y).trace = 0 := fun Y h => by rw [t Y (witt_trunc_lift Y h), hy Y h, mul_zero]
  have c : ∀ Y : neighborhood_structure r ℚ, ((z + zᵀ).map (Int.cast : ℤ → ℂ) * real_cast_bound_at_level (map_to_real_x Y)).trace = (((z + zᵀ).map Int.cast * Y).trace : ℚ) :=
    fun Y => by simp [Matrix.trace, mul_apply, real_cast_bound_at_level, map_to_real_x]
  have := m.2.2.2.2 (z + zᵀ) ⟨isSymm_add_transpose_self z, fun w hw w' hw' => o _ (b w hw w' hw')⟩ ⟨-_, by
    rw [Rat.cast_neg, ← c s₁, ← add_eq_zero_iff_eq_neg, ← trace_add, ← mul_add]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ _))).2 ?_ hs
    rintro _ ⟨Y, hY, rfl⟩
    exact (c Y).trans (by rw [o Y hY, Rat.cast_zero])⟩ S hS
  rw [t S (m.2.1 S hS), trace_mul_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end theta_series_lie_algebra.lie_algebra_height_and_submodule
