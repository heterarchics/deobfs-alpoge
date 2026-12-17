import Proofs.period_domain_seminorm_axioms
import Proofs.matrix_eigenvalue_bound
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K : Type} [Field K] [CharZero K] {m n k : Type} [Fintype n]
def left_mul_end (A : Matrix m n K) : Matrix n k K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => A * Y, Matrix.mul_add A⟩, fun c Y => Matrix.mul_smul A c Y⟩
def right_mul_end (B : Matrix n k K) : Matrix m n K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => Y * B, fun X Y => Matrix.add_mul X Y B⟩, fun c Y => Matrix.smul_mul c Y B⟩
theorem span_mul_closure {U : Submodule ℚ (Matrix m n ℚ)} {V : Submodule ℚ (Matrix n k ℚ)} {W : Submodule ℚ (Matrix m k ℚ)}
    (h : ∀ A ∈ U, ∀ b ∈ V, A * b ∈ W) : ∀ Y ∈ extend_scalars_submodule_theta_series_lie_algebra K U, ∀ z ∈ extend_scalars_submodule_theta_series_lie_algebra K V, Y * z ∈ extend_scalars_submodule_theta_series_lie_algebra K W := fun Y hY z hz =>
  linear_map_preserves_extension (right_mul_end z) _ (fun A hA => linear_map_preserves_extension (left_mul_end (matrix_map_K_to_C K A)) _ (fun b hb => by
    have := map_mem_extension (K := K) (h A hA b hb)
    rwa [matrix_cast_mul] at this) z hz) Y hY
theorem trace_commutes_with_base_change (A : Matrix n n ℚ) : (matrix_map_K_to_C K A).trace = (A.trace : ℚ) := by simp [trace]
omit [Fintype n] in
theorem linear_map_span_extension_lie_subalgebra_constructions_and_rational_maps {W : Type} [AddCommGroup W] [Module K W] {s : Set (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ s, f (matrix_map_K_to_C K A) ∈ V) : ∀ A ∈ Submodule.span ℚ s, f (matrix_map_K_to_C K A) ∈ V := fun A hA => by
  induction hA using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero_matrix, map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add_matrix, map_add]; exact add_mem a b
  | smul c x _ a => rw [map_smul_matrix, map_smul]; exact V.smul_mem _ a
theorem posdef_trace_zero_implies_zero_lie_subalgebra_constructions_and_rational_maps [Fintype k] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : Matrix n k ℝ} (h : (xᵀ * Q * x).trace = 0) : x = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same x).trace_eq_zero_iff.1 h
  ext i j
  by_contra h0
  have p := hQ.dotProduct_mulVec_pos (x := fun i => x i j) fun e => h0 (congrFun e i)
  rw [Matrix.mul_assoc] at this
  exact p.ne' (congrFun (congrFun this j) j)
end
theorem lie_bracket_span_closure {U V W : Lie g} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ real_span_lie U, ∀ Z ∈ real_span_lie V, Y * Z - Z * Y ∈ real_span_lie W :=
  commutator_preserves_extension (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
section
variable (l1 : inverse_sq_list) {τ : triplet_structure g} {κ : Type} [Fintype κ]
include l1
theorem Q_to_B (hτ : τ ∈ symm_implies g) {W : Submodule ℚ (Matrix (fin_g_coproduct g) κ ℚ)} (hW : ∀ w ∈ W, cast_to_complex τ * matrix_map_K_to_C ℝ w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ W) {x}
    (hx : x ∈ W) (h : ∀ w ∈ W, (xᵀ * J (Fin g) ℚ * w).trace = 0) : x = 0 := by
  have : ((matrix_map_K_to_C ℝ x)ᵀ * J (Fin g) ℝ * (cast_to_complex τ * matrix_map_K_to_C ℝ x)).trace = 0 :=
    linear_map_preserves_extension (traceLinearMap κ ℝ ℝ ∘ₗ left_mul_end ((matrix_map_K_to_C ℝ x)ᵀ * J (Fin g) ℝ)) ⊥ (fun w hw => by
      have := trace_commutes_with_base_change (K := ℝ) (xᵀ * J (Fin g) ℚ * w)
      rw [h w hw, matrix_cast_mul, matrix_cast_mul, map_all_ones_matrix, Rat.cast_zero] at this
      exact this) _ (hW x hx)
  refine map_injective_matrix (K := ℝ) ((posdef_trace_zero_implies_zero_lie_subalgebra_constructions_and_rational_maps ((l1 g).1 τ hτ).2.2.1 ?_).trans map_zero_matrix.symm)
  rw [neg_j_times_tau, Matrix.mul_neg, Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
theorem c_vertex_element {𝒰 : Lie g} (hn : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 τ) {B : Submodule ℚ (Matrix (fin_g_coproduct g) κ ℚ)} (h1 : ∀ x ∈ 𝒰, ∀ b ∈ B, x * b ∈ B)
    (h2 : ∀ w ∈ B, cast_to_complex τ * matrix_map_K_to_C ℝ w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) : ∀ b ∈ B, ∃ b₁ ∈ Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w},
      ∀ x ∈ 𝒰, x * (b - b₁) = 0 := fun b hb => by
  set W := Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w}
  have le : W ≤ B := Submodule.span_le.2 (by rintro _ ⟨x, hx, w, hw, rfl⟩; exact h1 x hx w hw)
  have m := span_mul_closure (K := ℝ) (U := 𝒰.toSubmodule) (V := B) (W := W) fun x hx w hw => Submodule.subset_span ⟨x, hx, w, hw, rfl⟩
  have hW : ∀ w ∈ W, cast_to_complex τ * matrix_map_K_to_C ℝ w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ W := linear_map_span_extension_lie_subalgebra_constructions_and_rational_maps (left_mul_end (cast_to_complex τ)) _ (by
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have := add_mem (m _ (hn.2.2 x hx) _ (map_mem_extension hw)) (m _ (map_mem_extension hx) _ (h2 w hw))
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc] at this
    change cast_to_complex τ * (matrix_map_K_to_C ℝ x * matrix_map_K_to_C ℝ w) - matrix_map_K_to_C ℝ x * (cast_to_complex τ * matrix_map_K_to_C ℝ w) + matrix_map_K_to_C ℝ x * (cast_to_complex τ * matrix_map_K_to_C ℝ w) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ W at this
    rw [sub_add_cancel] at this
    rw [matrix_cast_mul]; exact this)
  let class_preserves_equivalence : LinearMap.BilinForm ℚ (Matrix (fin_g_coproduct g) κ ℚ) := LinearMap.mk₂ ℚ (fun b b' => (bᵀ * J (Fin g) ℚ * b').trace)
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add])
    fun _ _ _ => by simp
  have zeta_norm_bounds : class_preserves_equivalence.IsRefl := fun x y h => by
    change (yᵀ * J (Fin g) ℚ * x).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
      trace_neg, neg_eq_zero, ← Matrix.mul_assoc]
    exact h
  have co := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := W) zeta_norm_bounds).2 (Submodule.disjoint_def.2 fun x hx ho =>
    Q_to_B l1 hn.1 hW hx fun w hw => zeta_norm_bounds _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 ho w hw))
  obtain ⟨b₁, matrix_right_inverse, b₂, matrix_left_inverse, rfl⟩ := Submodule.mem_sup.1 (co.sup_eq_top ▸ Submodule.mem_top (x := b))
  refine ⟨b₁, matrix_right_inverse, fun x hx => Q_to_B l1 hn.1 h2 (h1 x hx _ (sub_mem hb (le matrix_right_inverse))) fun w hw => ?_⟩
  have : (b₂ᵀ * J (Fin g) ℚ * (x * w)).trace = 0 :=
    zeta_norm_bounds _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 matrix_left_inverse _ (Submodule.subset_span ⟨x, hx, w, hw, rfl⟩))
  rw [add_sub_cancel_left, transpose_mul, Matrix.mul_assoc b₂ᵀ, eq_neg_of_add_eq_zero_left (hn.2.1 x hx), Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
end
structure central_idempotent_structure (𝒰 : Lie g) (ε : matrix_over g ℚ) : Prop where
  idem : ε * ε = ε
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  unit : ∀ y ∈ real_span_lie 𝒰, matrix_map_K_to_C ℝ ε * y = y
  kill : ∀ (κ : Type) (b : Matrix (fin_g_coproduct g) κ ℝ), (∀ x ∈ 𝒰, matrix_map_K_to_C ℝ x * b = 0) → matrix_map_K_to_C ℝ ε * b = 0
  comm : ∀ A : matrix_over g ℚ, (∀ y ∈ real_span_lie 𝒰, matrix_map_K_to_C ℝ A * y - y * matrix_map_K_to_C ℝ A ∈ real_span_lie 𝒰) → A * ε = ε * A
theorem unit_sum_mod_p (l1 : inverse_sq_list) {τ : triplet_structure g} {𝒰 : Lie g} (hn : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 τ) : ∃ ε, central_idempotent_structure 𝒰 ε := by
  obtain ⟨ε, e1, e2⟩ := c_vertex_element l1 hn (κ := fin_g_coproduct g) (B := ⊤) (fun _ _ _ _ => trivial) (fun _ _ => mem_extension_iff_map.2 fun _ => trivial) 1 trivial
  have nat_abs_le_sup : ∀ (κ : Type) (Y : Matrix κ (fin_g_coproduct g) ℝ), (∀ x ∈ 𝒰, Y * matrix_map_K_to_C ℝ x = 0) → Y * matrix_map_K_to_C ℝ ε = 0 := fun κ Y h =>
    linear_map_span_extension_lie_subalgebra_constructions_and_rational_maps (left_mul_end Y) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change Y * matrix_map_K_to_C ℝ (x * w) = 0
      rw [matrix_cast_mul, ← Matrix.mul_assoc, h x hx, Matrix.zero_mul]) ε e1
  have left_kernel_of_one_minus_eps := J_squared (Fin g) ℚ
  have a1 : ∀ x ∈ 𝒰, (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * x = 0 := fun x hx => by
    have := congrArg transpose (e2 x hx)
    have s := hn.2.1 x hx
    rw [transpose_mul, transpose_sub, transpose_one, transpose_zero] at this
    unfold anti_commutes_with_J at s
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ - (1 - εᵀ) * s
  have a2 : (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * ε = 0 := map_injective_matrix (K := ℝ) (by
    rw [matrix_cast_mul, map_zero_matrix]; exact nat_abs_le_sup _ _ fun x hx => by rw [← matrix_cast_mul, a1 x hx, map_zero_matrix])
  have adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε := by
    have := congrArg transpose a2
    rw [transpose_mul, transpose_sub, transpose_mul, transpose_transpose, J_transpose, transpose_zero] at this
    linear_combination (norm := noncomm_ring) a2 + this
  have u1 : ∀ y ∈ real_span_lie 𝒰, (1 - matrix_map_K_to_C ℝ ε) * y = 0 := linear_map_preserves_generated_submodule (LinearMap.mulLeft ℝ _) ⊥ fun x hx => by
    change _ * matrix_map_K_to_C ℝ x = 0
    rw [← map_one_matrix_lie_subalgebra_constructions_and_rational_maps, ← map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, ← matrix_cast_mul, ← map_zero_matrix]; congr 1
    linear_combination (norm := noncomm_ring) J (Fin g) ℚ * a1 x hx - J (Fin g) ℚ * adj * x + left_kernel_of_one_minus_eps * (1 - ε) * x
  have double_submodule_via_product : ∀ y ∈ real_span_lie 𝒰, y * (1 - matrix_map_K_to_C ℝ ε) = 0 := linear_map_preserves_generated_submodule (LinearMap.mulRight ℝ _) ⊥ fun x hx => by
    change matrix_map_K_to_C ℝ x * _ = 0
    rw [← map_one_matrix_lie_subalgebra_constructions_and_rational_maps, ← map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, ← matrix_cast_mul, e2 x hx, map_zero_matrix]
  have lqlam_eq_j : ∀ (κ : Type) (b : Matrix (fin_g_coproduct g) κ ℝ), (∀ x ∈ 𝒰, matrix_map_K_to_C ℝ x * b = 0) → matrix_map_K_to_C ℝ ε * b = 0 := fun κ b h => by
    have := nat_abs_le_sup κ (bᵀ * J (Fin g) ℝ) fun x hx => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (rational_property_preserved_under_complexification (K := ℝ) (hn.2.1 x hx)), Matrix.mul_neg, ← Matrix.mul_assoc,
        ← transpose_mul, h x hx]; simp
    rw [Matrix.mul_assoc, ← map_all_ones_matrix, ← matrix_cast_mul, ← adj, matrix_cast_mul, map_all_ones_matrix, ← Matrix.mul_assoc] at this
    have k := congrArg (· * J (Fin g) ℝ) this
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at k
    rw [← transpose_eq_zero, transpose_mul]; exact k
  refine ⟨ε, ?_, adj, fun y hy => ?_, lqlam_eq_j, fun A h => map_injective_matrix (K := ℝ) ?_⟩
  · linear_combination (norm := noncomm_ring) J (Fin g) ℚ * adj * ε - J (Fin g) ℚ * a2 + left_kernel_of_one_minus_eps * (ε * ε - ε)
  · linear_combination (norm := noncomm_ring) -u1 y hy
  · have bound_iterated := nat_abs_le_sup _ ((1 - matrix_map_K_to_C ℝ ε) * matrix_map_K_to_C ℝ A) fun x hx => by
      have m : matrix_map_K_to_C ℝ x ∈ real_span_lie 𝒰 := toR_maps_lie_into_integral_form hx
      linear_combination (norm := noncomm_ring) u1 _ (h _ m) + u1 _ m * matrix_map_K_to_C ℝ A
    have k_leq_R_bound := lqlam_eq_j _ (matrix_map_K_to_C ℝ A * (1 - matrix_map_K_to_C ℝ ε)) fun x hx => by
      have m : matrix_map_K_to_C ℝ x ∈ real_span_lie 𝒰 := toR_maps_lie_into_integral_form hx
      linear_combination (norm := noncomm_ring) matrix_map_K_to_C ℝ A * double_submodule_via_product _ m - double_submodule_via_product _ (h _ m)
    rw [matrix_cast_mul, matrix_cast_mul]
    linear_combination (norm := noncomm_ring) bound_iterated - k_leq_R_bound

theorem trace_inequality_for_commuting_element (l1 : inverse_sq_list) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {z : matrix_over g ℝ} (h : z * cast_to_complex τ = cast_to_complex τ * z) :
    (zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace ≤ 0 ∧ ((zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace = 0 → z = 0) := by
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := zero_from_trace_condition a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have left_kernel_of_one_minus_eps := J_squared (Fin g) ℝ
  rw [Matrix.inv_eq_right_inv (B := -(cast_to_complex τ * J (Fin g) ℝ)) (by
    unfold neg_j_times_tau; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - left_kernel_of_one_minus_eps), transpose_transpose,
    show zᵀ * neg_j_times_tau τ * z * -(cast_to_complex τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold neg_j_times_tau
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * cast_to_complex τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this
  exact ⟨by linarith, fun e => by linarith⟩
theorem trace_conjugation_by_J (x : matrix_over g ℝ) : (J (Fin g) ℝ * x * J (Fin g) ℝ).trace = -x.trace := by
  rw [trace_mul_comm, ← mul_assoc, J_squared]; simp
theorem M_of (l1 : inverse_sq_list) (le_H_plus_one_times_pi : gram_matrix_determinant) {𝔩 : Lie g} {τ : triplet_structure g} (hn : matrix_quadratic_form_bounds.compatible_tau_lie 𝔩 τ) {X : matrix_over g ℝ}
    (h : ∀ Y ∈ real_span_lie 𝔩, X * Y - Y * X ∈ real_span_lie 𝔩) : ∃ z, X - z ∈ real_span_lie 𝔩 ∧ (∀ Y ∈ real_span_lie 𝔩, z * Y = Y * z ∧ (z * Y).trace = 0) ∧
      (cast_to_complex τ * X + X * cast_to_complex τ = 0 → cast_to_complex τ * z + z * cast_to_complex τ = 0) := by
  obtain ⟨-, a2, ⟨N, a3⟩, a_le_t_minus_invR_times_J_with_Q, -, iterate_ack_four_le_ack_six⟩ := le_H_plus_one_times_pi g 𝔩 τ hn
  obtain ⟨v, hp⟩ := (a_le_t_minus_invR_times_J_with_Q N).1 a3
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := iterate_ack_four_le_ack_six N v hp
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  generalize primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) = e at *
  have m := (real_span_lie 𝔩).smul_mem (N : ℝ)⁻¹ (bound_iterated X)
  have commutator_x := lie_bracket_span_closure (U := 𝔩) fun _ a _ b => ad_real_span_closure a b
  have o : ∀ Y ∈ real_span_lie 𝔩, ((X - (N : ℝ)⁻¹ • e X) * Y).trace = 0 := fun Y hY => by
    rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, card_le_two_pow_T, k_leq_R_bound Y hY, mul_smul_comm, trace_smul, smul_smul,
      inv_mul_cancel₀ hN, one_smul, sub_self]
  refine ⟨X - (N : ℝ)⁻¹ • e X, by rwa [sub_sub_cancel], fun Y hY => ⟨sub_eq_zero.1 (a2 _ ?_ fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_), o Y hY⟩,
    fun k => ?_⟩
  · convert sub_mem (h Y hY) (commutator_x _ m Y hY) using 1
    generalize (N : ℝ)⁻¹ • e X = X'
    noncomm_ring
  · rw [← o _ (commutator_x Y hY Z one_point_weighted_sum_probabilistic_independence_bounds)]
    generalize X - (N : ℝ)⁻¹ • e X = z
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm Y, mul_assoc]
  · have s := ((l1 g).1 τ hn.1).1
    have e1 : cast_to_complex τ * ((2⁻¹ : ℝ) • (X * cast_to_complex τ)) - (2⁻¹ : ℝ) • (X * cast_to_complex τ) * cast_to_complex τ = X := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, show cast_to_complex τ * (X * cast_to_complex τ) - X * cast_to_complex τ * cast_to_complex τ = X + X by
        linear_combination (norm := noncomm_ring) k * cast_to_complex τ - 2 * X * s]
      module
    have e2 := block_matrix_assembly ((2⁻¹ : ℝ) • (X * cast_to_complex τ))
    rw [e1] at e2
    have g_inverse_lipschitz : cast_to_complex τ * e X + e X * cast_to_complex τ = 0 := by
      rw [e2]
      generalize e ((2⁻¹ : ℝ) • (X * cast_to_complex τ)) = y
      linear_combination (norm := noncomm_ring) s * y - y * s
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_add_sub_comm, ← smul_add, k, g_inverse_lipschitz]; simp
theorem membership_gives_decomposition {𝔪 : Lie g} {τ : triplet_structure g} (h : matrix_quadratic_form_bounds.good_sequence_properties 𝔪 τ) : matrix_quadratic_form_bounds.compatible_tau_lie 𝔪 τ :=
  ⟨h.1, h.2.1, fun _ hA => lie_bracket_span_closure (fun _ a _ b => ad_real_span_closure a b) _ h.2.2 _ (toR_maps_lie_into_integral_form hA)⟩
theorem ad_nilpotent_has_preimage (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) {𝔪 : Lie g} {τ : triplet_structure g} (h : matrix_quadratic_form_bounds.good_sequence_properties 𝔪 τ) {x : matrix_over g ℚ} (x1 : anti_commutes_with_J x)
    (c0_prime_bound : x * x = 0) (n0_times_c0_cubed_bound : x ∈ 𝔪.normalizer) : x ∈ 𝔪 := by
  obtain ⟨z, integer_matrix_one, total_scale, -⟩ := M_of l1 le_H_plus_one_times_pi (membership_gives_decomposition h) (lie_bracket_span_closure (fun _ a => normalizer_iff_bracket_in_subalgebra.1 a) (matrix_map_K_to_C ℝ x) (toR_maps_lie_into_integral_form n0_times_c0_cubed_bound))
  have s := sub_preserves_isotropic (rational_property_preserved_under_complexification (K := ℝ) x1) (element_is_positive choice_cp_log_q_bound h.2.1 integer_matrix_one)
  rw [sub_sub_cancel] at s
  have delta_le_v0_times_two_pow_T : matrix_map_K_to_C ℝ x * matrix_map_K_to_C ℝ x = 0 := by rw [← matrix_cast_mul, c0_prime_bound, map_zero_matrix]
  obtain ⟨c1, c2⟩ := total_scale _ integer_matrix_one
  have t : (z * matrix_map_K_to_C ℝ x).trace = 0 := (isNilpotent_trace_of_isNilpotent ⟨2, by
    linear_combination (norm := noncomm_ring) z * z * delta_le_v0_times_two_pow_T - z * c1 * matrix_map_K_to_C ℝ x⟩).eq_zero
  rw [mul_sub, trace_sub, t, zero_sub] at c2
  have := (trace_inequality_for_commuting_element l1 h.1 (total_scale _ h.2.2).1).2 (by
    rw [eq_neg_of_add_eq_zero_left s, neg_mul, neg_mul, trace_neg, mul_assoc (J (Fin g) ℝ) z z, trace_conjugation_by_J, c2, neg_zero])
  rw [this, sub_zero] at integer_matrix_one
  exact mem_extension_implies_mem (U := 𝔪.toSubmodule) integer_matrix_one
theorem p_adic_norm_formula (choice_cp_log_q_bound : analytic_coordinate_subalgebra) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {A : matrix_over g ℚ} (h : matrix_map_K_to_C ℝ A * cast_to_complex τ - cast_to_complex τ * matrix_map_K_to_C ℝ A ∈ real_span_lie (matrix_quadratic_form_bounds.minimal_sub_object τ)) :
    A ∈ (matrix_quadratic_form_bounds.minimal_sub_object τ).normalizer := normalizer_iff_bracket_in_subalgebra.2 fun _ hb =>
  (((choice_cp_log_q_bound g).2.2.2.2 τ hτ).2 (approx_star A (matrix_quadratic_form_bounds.minimal_sub_object τ)) (star_mem_x ((choice_cp_log_q_bound g).2.2.2.2 τ hτ).1.2.2 h) hb).2
theorem anticommuting_element_in_lie {𝔪 : Lie g} {j Y : matrix_over g ℝ} (s : j * j = -1) (hj : j ∈ real_span_lie 𝔪) (a : j * Y + Y * j = 0)
    (h : Y * j - j * Y ∈ real_span_lie 𝔪) : Y ∈ real_span_lie 𝔪 := by
  refine ((real_span_lie 𝔪).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert lie_bracket_span_closure (fun _ a _ b => ad_real_span_closure a b) _ hj _ h using 1
  linear_combination (norm := noncomm_ring) s * Y + 3 * Y * s - 2 * a * j
theorem self_inverse_implies_zero {A : matrix_over g ℝ} (h : A + A = 0) : A = 0 := by
  rw [← two_smul ℝ] at h; simpa using h
theorem semitriviality_mod_p (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) {𝒰 : Lie g} {τ : triplet_structure g} (hn : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 τ) {Y x : matrix_over g ℝ}
    (a : cast_to_complex τ * Y + Y * cast_to_complex τ = 0) (c : ∀ y ∈ real_span_lie 𝒰, Y * y = y * Y) (hx : x ∈ real_span_lie 𝒰) (c0_prime_bound : x * x = 0) : x * Y = 0 := by
  obtain ⟨s, -, a3, -⟩ := (l1 g).1 τ hn.1
  have m := (le_H_plus_one_times_pi g 𝒰 τ hn).1 x hx
  have c1 := c _ hx
  have c2 := c _ (add_mem hx m)
  have abs_le_one_cases := c _ (ad_L_bracket_in_submodule hn.2.2 x hx)
  have global_lift_condition := element_is_positive choice_cp_log_q_bound hn.2.1 (sub_mem hx m)
  unfold anti_commutes_with_J at global_lift_condition
  have p0 : (x + cast_to_complex τ * x * cast_to_complex τ) * Y = 0 := self_inverse_implies_zero (by
    generalize cast_to_complex τ = j at *
    linear_combination (norm := noncomm_ring) j * abs_le_one_cases - c2 + s * x * Y - a * (j * x - x * j) + Y * s * x)
  have mul_decompose_succ : (x - cast_to_complex τ * x * cast_to_complex τ) * cast_to_complex τ = cast_to_complex τ * (x - cast_to_complex τ * x * cast_to_complex τ) := by
    linear_combination (norm := noncomm_ring) s * x * cast_to_complex τ - cast_to_complex τ * x * s
  have ceil_t_pow : (x - cast_to_complex τ * x * cast_to_complex τ) * (x - cast_to_complex τ * x * cast_to_complex τ) * Y = 0 := by
    generalize cast_to_complex τ * x * cast_to_complex τ = u at *
    linear_combination (norm := noncomm_ring) 4 * c0_prime_bound * Y - (x - u) * p0 - 2 * p0 * x + 2 * (x + u) * c1
  have kappa_injective : (x - cast_to_complex τ * x * cast_to_complex τ) * Y = 0 := posdef_trace_zero_implies_zero_lie_subalgebra_constructions_and_rational_maps a3 (by
    generalize x - cast_to_complex τ * x * cast_to_complex τ = k at *
    rw [← trace_zero (fin_g_coproduct g) ℝ, transpose_mul, neg_j_times_tau]; congr 1
    linear_combination (norm := noncomm_ring) Yᵀ * J (Fin g) ℝ * mul_decompose_succ * k * Y + Yᵀ * J (Fin g) ℝ * cast_to_complex τ * ceil_t_pow
      - Yᵀ * global_lift_condition * cast_to_complex τ * k * Y)
  exact self_inverse_implies_zero (by linear_combination (norm := noncomm_ring) p0 + kappa_injective)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
