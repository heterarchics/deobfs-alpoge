import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma toR_mem_span {𝔩 : Lie g} {A : matrix_over g ℚ} (h : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma J_map_rat_cast : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
  unfold Matrix.J
  rw [Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]

private lemma is_pos_def_to_real_preserved {A : matrix_over g ℚ} (h : anti_commutes_with_J A) : anti_commutes_with_J (toR A) := by
  have e := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at e
  unfold anti_commutes_with_J toR
  rw [← J_map_rat_cast]
  exact e

private lemma lie_elements_are_pos_def {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) : ∀ Y ∈ real_span_lie 𝔩, anti_commutes_with_J Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact is_pos_def_to_real_preserved (h A hA)
  | zero => simp [anti_commutes_with_J]
  | add x y _ _ hx hy =>
    unfold anti_commutes_with_J at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold anti_commutes_with_J at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma commutator_with_tau_stays_in_lie {𝔩 : Lie g} {τ : triplet_structure g} (h : compatible_tau_lie 𝔩 τ) :
    ∀ Y ∈ real_span_lie 𝔩, cast_to_complex τ * Y - Y * cast_to_complex τ ∈ real_span_lie 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

private lemma conjugation_by_tau_stays_in_lie {𝔩 : Lie g} {τ : triplet_structure g} (h : compatible_tau_lie 𝔩 τ) :
    ∀ Y ∈ real_span_lie 𝔩, cast_to_complex τ * Y * cast_to_complex τ ∈ real_span_lie 𝔩 := by
  intro Y hY
  have left_kernel_of_one_minus_eps : cast_to_complex τ * cast_to_complex τ = -1 := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h.1).1
  have e : cast_to_complex τ * Y * cast_to_complex τ = -Y - (1 / 2 : ℝ) •
      (cast_to_complex τ * (cast_to_complex τ * Y - Y * cast_to_complex τ) - (cast_to_complex τ * Y - Y * cast_to_complex τ) * cast_to_complex τ) := by
    have e1 : cast_to_complex τ * (cast_to_complex τ * Y - Y * cast_to_complex τ) - (cast_to_complex τ * Y - Y * cast_to_complex τ) * cast_to_complex τ =
        (cast_to_complex τ * cast_to_complex τ) * Y - (2 : ℝ) • (cast_to_complex τ * Y * cast_to_complex τ) + Y * (cast_to_complex τ * cast_to_complex τ) := by
      simp only [mul_sub, sub_mul, mul_assoc, two_smul]
      abel
    rw [e1, left_kernel_of_one_minus_eps, neg_one_mul, mul_neg_one]
    module
  rw [e]
  exact sub_mem (neg_mem hY) (Submodule.smul_mem _ _ (commutator_with_tau_stays_in_lie h _ (commutator_with_tau_stays_in_lie h Y hY)))

private lemma trace_pos_def_product_positive {n : Type} [Fintype n] [DecidableEq n]
    {P Q Y : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hY : Y ≠ 0) :
    0 < (Y * P * Yᵀ * Q).trace := by
  obtain ⟨C, hC, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.isStrictlyPositive
  have hX : B * Y * star C ≠ 0 := by
    intro h0
    rw [hC.star.mul_left_eq_zero, hB.mul_right_eq_zero] at h0
    exact hY h0
  have e : (Y * (star C * C) * Yᵀ * (star B * B)).trace =
      ((B * Y * star C) * (B * Y * star C)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, star_eq_conjTranspose Y,
      conjTranspose_eq_transpose_of_trivial]
    rw [show Y * (star C * C) * Yᵀ * (star B * B) = (Y * star C * C * Yᵀ * star B) * B by
      simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  exact lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg
    (Ne.symm fun h0 => hX (trace_mul_conjTranspose_self_eq_zero_iff.mp h0))

private lemma trace_tau_conjugation_positive {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {Y : matrix_over g ℝ} (hY : anti_commutes_with_J Y)
    (h0 : Y ≠ 0) : 0 < (Y * (cast_to_complex τ * Y * cast_to_complex τ)).trace := by
  obtain ⟨h_period_domain_exists, -, hq, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ
  have j_squared_eq_neg_one : J (Fin g) ℝ * J (Fin g) ℝ = -1 := J_squared _ _
  have hsym : J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ) = Y := by
    rw [eq_neg_of_add_eq_zero_left hY, mul_neg, ← mul_assoc, j_squared_eq_neg_one]
    simp
  have neg_j_tau_product : neg_j_times_tau τ * (-(cast_to_complex τ * J (Fin g) ℝ)) = 1 := by
    rw [neg_j_times_tau, neg_mul_neg, mul_assoc, ← mul_assoc (cast_to_complex τ), h_period_domain_exists, neg_one_mul, mul_neg, j_squared_eq_neg_one, neg_neg]
  have hP : (neg_j_times_tau τ)⁻¹ = -(cast_to_complex τ * J (Fin g) ℝ) := inv_eq_right_inv neg_j_tau_product
  have hq_inv := hq.inv
  rw [hP] at hq_inv
  have e : Y * (-(cast_to_complex τ * J (Fin g) ℝ)) * Yᵀ * neg_j_times_tau τ =
      Y * (cast_to_complex τ * (J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ)) * cast_to_complex τ) := by
    simp only [neg_j_times_tau, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [hsym] at e
  rw [← e]
  exact trace_pos_def_product_positive hq_inv hq h0

private lemma trace_pairing_nondegenerate_on_lie {𝔩 : Lie g} {τ : triplet_structure g} (h : compatible_tau_lie 𝔩 τ) :
    ∀ Y ∈ real_span_lie 𝔩, (∀ Z ∈ real_span_lie 𝔩, (Y * Z).trace = 0) → Y = 0 := by
  intro Y hY one_point_weighted_sum_probabilistic_independence_bounds
  by_contra h0
  have hpos := trace_tau_conjugation_positive h.1 (lie_elements_are_pos_def h.2.1 Y hY) h0
  rw [one_point_weighted_sum_probabilistic_independence_bounds _ (conjugation_by_tau_stays_in_lie h Y hY)] at hpos
  exact lt_irrefl _ hpos

private lemma trace_commutes_with_to_real (M : matrix_over g ℚ) : (toR M).trace = (M.trace : ℝ) := by
  simp [toR, trace, Rat.cast_sum]

private lemma trace_pairing_nondegenerate_on_lie_full {𝔩 : Lie g} {τ : triplet_structure g} (h : compatible_tau_lie 𝔩 τ) :
    ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0 := by
  intro A hA hB
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ Z ∈ real_span_lie 𝔩, (toR A * Z).trace = 0 := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    induction one_point_weighted_sum_probabilistic_independence_bounds using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB', rfl⟩ := hx
      have e : toR A * toR B = toR (A * B) := (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      show (toR A * toR B).trace = 0
      rw [e, trace_commutes_with_to_real, hB B hB', Rat.cast_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  have h0 := trace_pairing_nondegenerate_on_lie h _ (toR_mem_span hA) one_point_weighted_sum_probabilistic_independence_bounds
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private def trace_dual_map (𝔩 : Lie g) : 𝔩.toSubmodule →ₗ[ℚ] Module.Dual ℚ 𝔩.toSubmodule :=
  LinearMap.mk₂ ℚ (fun A B : 𝔩.toSubmodule => ((A : matrix_over g ℚ) * B).trace)
    (fun A A' B => by simp [add_mul, trace_add]) (fun c A B => by simp [trace_smul])
    (fun A B B' => by simp [mul_add, trace_add]) (fun c A B => by simp [trace_smul])

private lemma exists_projection_orthogonal_complement {𝔩 : Lie g} (hnd : ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0)
    (X : matrix_over g ℚ) : ∃ P ∈ 𝔩, ∀ Y ∈ 𝔩, ((X - P) * Y).trace = 0 := by
  have hinj : Function.Injective (trace_dual_map 𝔩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    exact Subtype.ext (hnd A A.2 fun B hB => by
      simpa [trace_dual_map] using LinearMap.congr_fun hA ⟨B, hB⟩)
  have hsurj : Function.Surjective (trace_dual_map 𝔩) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  let f : Module.Dual ℚ 𝔩.toSubmodule :=
    { toFun := fun B => (X * B).trace
      map_add' := fun B B' => by simp [mul_add, trace_add]
      map_smul' := fun c B => by simp [trace_smul] }
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, P.2, fun Y hY => ?_⟩
  have h := LinearMap.congr_fun hP ⟨Y, hY⟩
  simp only [trace_dual_map, LinearMap.mk₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [sub_mul, trace_sub, h, sub_self]

private lemma exists_common_denominator_matrix_quadratic_form_bounds {ι : Type} [Fintype ι] (P : ι → matrix_over g ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ B : matrix_over g ℤ, omega_is_good B = (N : ℚ) • P k := by
  classical
  refine ⟨∏ k, ∏ i, ∏ j, (P k i j).den,
    Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (P k i j).den_pos, fun k => ?_⟩
  set N := ∏ k, ∏ i, ∏ j, (P k i j).den
  have hd : ∀ i j, (P k i j).den ∣ N := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (P k i j).den) (Finset.mem_univ j)).trans
      ((Finset.dvd_prod_of_mem (fun i => ∏ j, (P k i j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ i, ∏ j, (P k i j).den) (Finset.mem_univ k)))
  refine ⟨Matrix.of fun i j => ((N / (P k i j).den : ℕ) : ℤ) * (P k i j).num, ?_⟩
  ext i j
  simp only [omega_is_good, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  rw [Nat.cast_div (hd i j) (by exact_mod_cast (P k i j).den_nz)]
  conv_rhs => rw [← Rat.num_div_den (P k i j)]
  ring

private lemma integral_basis_construction {𝔩 : Lie g} {N : ℕ} (hN : 0 < N) (B : fin_g_coproduct g × fin_g_coproduct g → matrix_over g ℤ)
    (hB : ∀ q, omega_is_good (B q) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩,
      (((N : ℚ) • omega_is_good (single q.1 q.2 1) - omega_is_good (B q)) * Y).trace = 0) :
    projection_structure_step_filtration_projection 𝔩 N (fun p q => B q p.1 p.2) := by
  classical
  refine ⟨hN, fun A => ?_⟩
  have happ : omega_is_good (primrec_fst_of_tuple (fun p q => B q p.1 p.2) A) = ∑ q : fin_g_coproduct g × fin_g_coproduct g, (A q.1 q.2 : ℚ) • omega_is_good (B q) := by
    ext i j
    simp [primrec_fst_of_tuple, omega_is_good, Matrix.sum_apply, mul_comm]
  have hA : omega_is_good A = ∑ q : fin_g_coproduct g × fin_g_coproduct g, (A q.1 q.2 : ℚ) • omega_is_good (single q.1 q.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [omega_is_good]
    · rintro q - hq
      have kernel_nonzero : ¬(q.1 = i ∧ q.2 = j) := fun h => hq (Prod.ext h.1 h.2)
      simp [omega_is_good, kernel_nonzero]
    · simp
  refine ⟨happ ▸ sum_mem fun q _ => 𝔩.smul_mem _ (hB q).1, fun Y hY => ?_⟩
  have e : (N : ℚ) • omega_is_good A - omega_is_good (primrec_fst_of_tuple (fun p q => B q p.1 p.2) A) =
      ∑ q : fin_g_coproduct g × fin_g_coproduct g, (A q.1 q.2 : ℚ) • ((N : ℚ) • omega_is_good (single q.1 q.2 1) - omega_is_good (B q)) := by
    rw [happ, hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, smul_comm]
  rw [e, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [smul_mul_assoc, trace_smul, (hB q).2 Y hY, smul_zero]

private lemma linear_map_expansion_in_basis {R : Type} [CommRing R] (w : indexed_function g R) (Y : matrix_over g R) :
    primrec_fst_of_tuple w Y = ∑ q : fin_g_coproduct g × fin_g_coproduct g, Y q.1 q.2 • Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp [primrec_fst_of_tuple, Matrix.sum_apply, mul_comm]

private lemma linear_map_on_single_entry {R : Type} [CommRing R] (w : indexed_function g R) (q : fin_g_coproduct g × fin_g_coproduct g) :
    primrec_fst_of_tuple w (single q.1 q.2 1) = Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp only [primrec_fst_of_tuple, of_apply, single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
  · simp

private lemma matrix_decomposition_into_single_entries {R : Type} [CommRing R] (Y : matrix_over g R) :
    Y = ∑ q : fin_g_coproduct g × fin_g_coproduct g, Y q.1 q.2 • single q.1 q.2 (1 : R) := by
  ext i j
  simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]

private lemma toR_map_int_cast (M : matrix_over g ℤ) : toR (omega_is_good M) = M.map (Int.cast : ℤ → ℝ) := by
  ext
  simp [toR, omega_is_good]

private lemma toR_preserves_matrix_mul (M M' : matrix_over g ℚ) : toR (M * M') = toR M * toR M' :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma mapped_vector_in_subspace {𝔩 : Lie g} {N : ℕ} {v : indexed_function g ℤ} (boolean_component_weight : projection_structure_step_filtration_projection 𝔩 N v) (Y : matrix_over g ℝ) :
    primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) Y ∈ real_span_lie 𝔩 := by
  rw [linear_map_expansion_in_basis]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  have h := toR_mem_span (boolean_component_weight.2 (single q.1 q.2 1)).1
  rw [toR_map_int_cast, linear_map_on_single_entry] at h
  convert h using 1
  ext i j
  simp

private lemma trace_orthogonality_condition {𝔩 : Lie g} {N : ℕ} {v : indexed_function g ℤ} (boolean_component_weight : projection_structure_step_filtration_projection 𝔩 N v) (Y : matrix_over g ℝ) :
    ∀ Z ∈ real_span_lie 𝔩, (((N : ℝ) • Y - primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) Y) * Z).trace = 0 := by
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  induction one_point_weighted_sum_probabilistic_independence_bounds using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    show (((N : ℝ) • Y - primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) Y) * toR B).trace = 0
    have coproduct_pair_prop : ∀ q : fin_g_coproduct g × fin_g_coproduct g,
        toR ((N : ℚ) • omega_is_good (single q.1 q.2 1) - omega_is_good (primrec_fst_of_tuple v (single q.1 q.2 1))) =
          (N : ℝ) • single q.1 q.2 1 - Matrix.of fun i j => (v.map (Int.cast : ℤ → ℝ)) (i, j) q := by
      intro q
      rw [linear_map_on_single_entry]
      ext i j
      simp only [toR, omega_is_good, map_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, of_apply]
      split_ifs <;> simp
    have key : (N : ℝ) • Y - primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) Y = ∑ q : fin_g_coproduct g × fin_g_coproduct g, Y q.1 q.2 •
        toR ((N : ℚ) • omega_is_good (single q.1 q.2 1) - omega_is_good (primrec_fst_of_tuple v (single q.1 q.2 1))) := by
      rw [linear_map_expansion_in_basis]
      conv_lhs => arg 1; arg 2; rw [matrix_decomposition_into_single_entries Y]
      simp only [coproduct_pair_prop, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_comm]
    rw [key, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_mul_assoc, trace_smul, ← toR_preserves_matrix_mul, trace_commutes_with_to_real, (boolean_component_weight.2 (single q.1 q.2 1)).2 B hB]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

private lemma commutator_trace_cyclic_alt (A B C : matrix_over g ℝ) :
    ((A * B - B * A) * C).trace = -(B * (A * C - C * A)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B C A]
  ring

private lemma commutator_trace_cyclic (A B C : matrix_over g ℝ) :
    ((A * B - B * A) * C).trace = (A * (B * C - C * B)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle A C B]

section Abstract
variable {R : Submodule ℝ (matrix_over g ℝ)} (hnd : ∀ Y ∈ R, (∀ Z ∈ R, (Y * Z).trace = 0) → Y = 0)
  {N : ℝ} {e : matrix_over g ℝ → matrix_over g ℝ} (hmem : ∀ Y, e Y ∈ R)
  (h_trace_zero : ∀ Y, ∀ Z ∈ R, ((N • Y - e Y) * Z).trace = 0)
include hnd hmem h_trace_zero

private lemma e_act_on_R_is_scalar (Y : matrix_over g ℝ) (hY : Y ∈ R) : e Y = N • Y :=
  (sub_eq_zero.mp (hnd _ (R.sub_mem (R.smul_mem N hY) (hmem Y)) (h_trace_zero Y))).symm

omit hnd in
private lemma e_trace_symmetry (hN : N ≠ 0) (Y Z : matrix_over g ℝ) : (e Y * Z).trace = (Y * e Z).trace := by
  have h1 := h_trace_zero Z (e Y) (hmem Y)
  have h2 := h_trace_zero Y (e Z) (hmem Z)
  rw [trace_mul_comm] at h1 h2
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  apply mul_left_cancel₀ hN
  rw [h1, trace_mul_comm Y, h2, trace_mul_comm]

private lemma e_commutator_identity {J : matrix_over g ℝ} (left_kernel_of_one_minus_eps : ∀ Y ∈ R, J * Y - Y * J ∈ R) (Y : matrix_over g ℝ) :
    e (J * Y - Y * J) = J * e Y - e Y * J := by
  have hD : e (J * Y - Y * J) - (J * e Y - e Y * J) ∈ R := R.sub_mem (hmem _) (left_kernel_of_one_minus_eps _ (hmem Y))
  refine sub_eq_zero.mp (hnd _ hD fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_)
  have a1 := h_trace_zero (J * Y - Y * J) Z one_point_weighted_sum_probabilistic_independence_bounds
  have a2 := h_trace_zero Y _ (left_kernel_of_one_minus_eps Z one_point_weighted_sum_probabilistic_independence_bounds)
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, smul_eq_mul, sub_eq_zero] at a1 a2
  rw [sub_mul, trace_sub, ← a1, commutator_trace_cyclic_alt J Y Z, commutator_trace_cyclic_alt J (e Y) Z, ← a2]
  ring

private lemma center_adjustment_commutes_and_trace_zero (hN : N ≠ 0) (commutator_in_r : ∀ Y ∈ R, ∀ Z ∈ R, Y * Z - Z * Y ∈ R)
    {J : matrix_over g ℝ} (left_kernel_of_one_minus_eps : ∀ Y ∈ R, J * Y - Y * J ∈ R) :
    ∀ Y ∈ R, (J - N⁻¹ • e J) * Y = Y * (J - N⁻¹ • e J) ∧ ((J - N⁻¹ • e J) * Y).trace = 0 := by
  have hW : J - N⁻¹ • e J = N⁻¹ • (N • J - e J) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have h_trace_zero_2 : ∀ Z ∈ R, ((J - N⁻¹ • e J) * Z).trace = 0 := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    rw [hW, smul_mul_assoc, trace_smul, h_trace_zero J Z one_point_weighted_sum_probabilistic_independence_bounds, smul_zero]
  have hA : N⁻¹ • e J ∈ R := R.smul_mem _ (hmem J)
  intro Y hY
  refine ⟨sub_eq_zero.mp (hnd _ ?_ fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_), h_trace_zero_2 Y hY⟩
  · have : (J - N⁻¹ • e J) * Y - Y * (J - N⁻¹ • e J) =
        (J * Y - Y * J) - (N⁻¹ • e J * Y - Y * (N⁻¹ • e J)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [this]
    exact R.sub_mem (left_kernel_of_one_minus_eps Y hY) (commutator_in_r _ hA Y hY)
  · rw [commutator_trace_cyclic]
    exact h_trace_zero_2 _ (commutator_in_r Y hY Z one_point_weighted_sum_probabilistic_independence_bounds)

end Abstract

theorem lie_algebra_invariant_properties_main : gram_matrix_determinant := by
  intro g 𝔩 τ h
  have hnd := trace_pairing_nondegenerate_on_lie h
  have commutator_in_r : ∀ Y ∈ real_span_lie 𝔩, ∀ Z ∈ real_span_lie 𝔩, Y * Z - Z * Y ∈ real_span_lie 𝔩 := ((real_lie_algebra_axiom_main g).2.2 𝔩).2.2.1
  have hiff : ∀ N, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N ↔ ∃ v, projection_structure_step_filtration_projection 𝔩 N v := by
    intro N
    constructor
    · rintro ⟨hN, hD⟩
      choose B hB using fun q : fin_g_coproduct g × fin_g_coproduct g => hD (single q.1 q.2 1)
      exact ⟨_, integral_basis_construction hN B fun q => ⟨(hB q).1, (hB q).2⟩⟩
    · rintro ⟨v, hN, boolean_component_weight⟩
      exact ⟨hN, fun A => ⟨primrec_fst_of_tuple v A, boolean_component_weight A⟩⟩
  have hex : ∃ N, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N := by
    choose P hP h_proj_orth using fun q : fin_g_coproduct g × fin_g_coproduct g => exists_projection_orthogonal_complement (trace_pairing_nondegenerate_on_lie_full h) (single q.1 q.2 1)
    obtain ⟨N, hN, hB⟩ := exists_common_denominator_matrix_quadratic_form_bounds P
    choose B hB using hB
    refine ⟨N, (hiff N).2 ⟨_, integral_basis_construction hN B fun q => ⟨?_, fun Y hY => ?_⟩⟩⟩
    · rw [hB q]
      exact Submodule.smul_mem _ _ (hP q)
    · have e1 : omega_is_good (single q.1 q.2 (1 : ℤ)) = single q.1 q.2 1 := by
        ext i j
        simp only [omega_is_good, map_apply, single_apply]
        split_ifs <;> simp
      rw [hB q, e1, ← smul_sub, smul_mul_assoc, trace_smul, h_proj_orth q Y hY, smul_zero]
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨v₀, hv₀⟩ := (hiff N₀).1 hN₀
  have h_n0_ne_zero_2 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀.1.ne'
  refine ⟨conjugation_by_tau_stays_in_lie h, hnd, ⟨N₀, hN₀⟩, hiff,
    ⟨(N₀ : ℝ)⁻¹ • primrec_fst_of_tuple (v₀.map (Int.cast : ℤ → ℝ)) (cast_to_complex τ),
      Submodule.smul_mem _ _ (mapped_vector_in_subspace hv₀ _),
      center_adjustment_commutes_and_trace_zero hnd (mapped_vector_in_subspace hv₀) (trace_orthogonality_condition hv₀) h_n0_ne_zero_2 commutator_in_r (commutator_with_tau_stays_in_lie h)⟩, ?_⟩
  intro N v boolean_component_weight
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast boolean_component_weight.1.ne'
  exact ⟨mapped_vector_in_subspace boolean_component_weight, e_act_on_R_is_scalar hnd (mapped_vector_in_subspace boolean_component_weight) (trace_orthogonality_condition boolean_component_weight),
    e_trace_symmetry (mapped_vector_in_subspace boolean_component_weight) (trace_orthogonality_condition boolean_component_weight) hN,
    e_commutator_identity hnd (mapped_vector_in_subspace boolean_component_weight) (trace_orthogonality_condition boolean_component_weight) (commutator_with_tau_stays_in_lie h)⟩

end matrix_quadratic_form_bounds
