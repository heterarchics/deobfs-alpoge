import Proofs.period_matrix_transforms
import Proofs.analytic_matrix_cocycle
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.saturation_subalgebra
open Matrix Complex matrix_quadratic_form_bounds
open scoped Kronecker ComplexOrder
variable {g G : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {x : V}
theorem unit_factor_two (h : x + x ∈ U) : x ∈ U := (U.smul_mem_iff two_ne_zero).1 ((two_smul ℂ x).symm ▸ h)
theorem self_add_zero_implies_zero (h : x + x = 0) : x = 0 := unit_factor_two (U := ⊥) h
theorem injective_linear_map_preserves_set_membership [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (hf : ∀ y, f y = 0 → y = 0) (hU : ∀ y ∈ U, f y ∈ U) (h : f x ∈ U) :
    x ∈ U := by
  have i := (injective_iff_map_eq_zero f).2 hf
  obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := f.restrict hU) (fun a b e => Subtype.ext (i (congrArg Subtype.val e))) ⟨_, h⟩
  exact i (congrArg Subtype.val e) ▸ y.2
end
section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem matrix_right_inverse_implies_left_inverse {u v : Matrix n n ℂ} (h : u * v = 1 + 1) : v * u = 1 + 1 := by
  have := mul_eq_one_comm.1 (show ((2 : ℂ)⁻¹ • u) * v = 1 by rw [smul_mul_assoc, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero])
  rwa [mul_smul_comm, inv_smul_eq_iff₀ two_ne_zero, two_smul] at this
theorem valuation_instance_valuation_matrix_order {a h : Matrix n n ℂ} {b k : Matrix m m ℂ} {ζ : Matrix m n ℂ} (h1 : h.PosDef) (h2 : (a * h).PosDef) (matrix_right_inverse : k.PosDef)
    (matrix_left_inverse : (b * k).PosDef) (e : ζ * a + b * ζ = 0) : ζ = 0 := by
  obtain ⟨ζ, rfl⟩ : ∃ y, ζ = k * y := ⟨_, (mul_nonsing_inv_cancel_left _ _ matrix_right_inverse.det_pos.ne'.isUnit).symm⟩
  have := mulVec_injective_iff_isUnit.2 ((h2.transpose.kronecker matrix_right_inverse).add (h1.transpose.kronecker matrix_left_inverse)).isUnit
    (a₁ := ζ.vec) (a₂ := 0) (by
      rw [add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose, transpose_transpose, ← vec_add,
        ← Matrix.mul_assoc, Matrix.mul_assoc b, ← Matrix.add_mul, e, Matrix.zero_mul, mulVec_zero, vec_zero])
  rw [vec_eq_zero_iff.1 this, Matrix.mul_zero]
theorem generalized_sylvester_positive_definite_trivial {E : Matrix m n ℂ} {X ζ : Matrix m m ℂ} {c h : Matrix n n ℂ} (h1 : h.PosDef)
    (h2 : ((1 - c * (Eᵀ * X * E)) * h).PosDef) (h3 : ((1 - Eᵀ * X * E * c) * h).PosDef)
    (e : ζ * (1 - E * c * Eᵀ * X) + (1 - X * (E * c * Eᵀ)) * ζ = 0) : ζ = 0 := by
  have o : ((1 : Matrix m m ℂ) * 1).PosDef := (mul_one (1 : Matrix m m ℂ)).symm ▸ PosDef.one
  have a : Eᵀ * (ζ * E) = 0 := valuation_instance_valuation_matrix_order h1 h2 h1 h3 (by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * · * E) e)
  have b : ζ * E = 0 := valuation_instance_valuation_matrix_order h1 h2 .one o (by
    simpa [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a] using congrArg (· * E) e)
  rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b] at e
  have d : Eᵀ * ζ = 0 := valuation_instance_valuation_matrix_order .one o h1 h3 (by
    simpa [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * ·) e)
  exact self_add_zero_implies_zero (by simpa [sub_mul, Matrix.mul_assoc, d] using e)
end

abbrev quotient_ker_one_minus_sigma_mod_range : matrix_over G ℂ := fromBlocks 1 0 0 (-1)
def lo (G : ℕ) : triplet_structure G →ₗ[ℂ] matrix_over G ℂ := ⟨⟨fun X => fromBlocks 0 0 X 0, by simp [fromBlocks_add]⟩, by simp [fromBlocks_smul]⟩
section
variable {W : Submodule ℂ (matrix_over G ℂ)} (commutator_x : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) (fiber_norm_scaling : ∀ A ∈ W, quotient_ker_one_minus_sigma_mod_range * A - A * quotient_ker_one_minus_sigma_mod_range ∈ W)
  {a b c d X C : triplet_structure G}
include fiber_norm_scaling
theorem rho_decomposition_unique (h : fromBlocks a b c d ∈ W) : lo G c ∈ W ∧ fromBlocks 0 b 0 0 ∈ W := by
  have s : ∀ {a b c d : triplet_structure G}, fromBlocks a b c d ∈ W → fromBlocks 0 b (-c) 0 ∈ W := fun h => unit_factor_two (by
    simpa [fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using fiber_norm_scaling _ h)
  exact ⟨unit_factor_two (by simpa [lo, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using sub_mem (s (s h)) (s h)),
    unit_factor_two (by simpa [fromBlocks_add] using add_mem (s (s h)) (s h))⟩
include commutator_x
theorem block_conjugation_by_X (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : fromBlocks (b * X) 0 (d * X - X * a) (-(X * b)) ∈ W := by
  simpa [lo, fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using commutator_x _ h _ hX
theorem move (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : lo G (c + d * X - X * (a + b * X)) ∈ W := by
  have u := block_conjugation_by_X commutator_x fiber_norm_scaling h hX
  have v := add_mem (rho_decomposition_unique fiber_norm_scaling h).1 (rho_decomposition_unique fiber_norm_scaling u).1
  refine unit_factor_two (Eq.subst (motive := (· ∈ W)) ?_ (add_mem (add_mem v v) (rho_decomposition_unique fiber_norm_scaling (block_conjugation_by_X commutator_x fiber_norm_scaling u hX)).1))
  simp only [← map_add]
  congr 1; noncomm_ring
theorem equiv_conjugation_iff {H : matrix_over G ℂ} (e : H * fromBlocks 1 C X 1 = fromBlocks 1 C X 1 * quotient_ker_one_minus_sigma_mod_range)
    (witt_trunc_lift : ∀ ζ, ζ * (1 - C * X) + (1 - X * C) * ζ = 0 → ζ = 0) (up : lo G X ∈ W → fromBlocks 0 C 0 0 ∈ W) :
    H - quotient_ker_one_minus_sigma_mod_range ∈ W ↔ lo G X ∈ W := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, H = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  have e' := e
  simp only [fromBlocks_multiply, fromBlocks_inj, mul_one, mul_zero, add_zero, zero_add, mul_neg] at e'
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := e'
  have u : (a + 1) * (1 - C * X) = 1 + 1 := by linear_combination (norm := noncomm_ring) e1 - e2 * X
  have v : (1 - d) * (1 - X * C) = 1 + 1 := by linear_combination (norm := noncomm_ring) g_inverse_lipschitz * C - eventually_property_c_at_top
  have u' := matrix_right_inverse_implies_left_inverse u
  have v' := matrix_right_inverse_implies_left_inverse v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h : fromBlocks (a - 1) b c (d + 1) ∈ W := by simpa [fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using h
    refine injective_linear_map_preserves_set_membership (U := W.comap (lo G)) (LinearMap.mulLeft ℂ (1 - d) + LinearMap.mulRight ℂ (a + 1)) (fun y z => witt_trunc_lift y (self_add_zero_implies_zero ?_))
      (fun y z => ?_) ?_
    · replace z : (1 - d) * y + y * (a + 1) = 0 := z
      linear_combination (norm := noncomm_ring) (1 - X * C) * z * (1 - C * X) - v' * y * (1 - C * X) - (1 - X * C) * y * u
    · have := sub_mem (add_mem (add_mem z z) (add_mem z z)) (show _ ∈ W.comap (lo G) from (rho_decomposition_unique fiber_norm_scaling (block_conjugation_by_X commutator_x fiber_norm_scaling h z)).1)
      exact Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * y + y * (a + 1) = _ by noncomm_ring) this
    · have : c ∈ W.comap (lo G) := (rho_decomposition_unique fiber_norm_scaling h).1
      refine Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * X + X * (a + 1) = _ from sub_eq_zero.1 (self_add_zero_implies_zero ?_))
        (add_mem this this)
      linear_combination (norm := noncomm_ring) (1 - d) * X * u' - v * X * (a + 1) - g_inverse_lipschitz - g_inverse_lipschitz - g_inverse_lipschitz - g_inverse_lipschitz
  · obtain ⟨Y, hY⟩ : ∃ Y : matrix_over G ℂ, Y = fromBlocks 0 C X 0 := ⟨_, rfl⟩
    have y0_in_domain_X : Y ∈ W := by simpa [hY, lo, fromBlocks_add] using add_mem h (up h)
    have one_le_y_x : Y * quotient_ker_one_minus_sigma_mod_range = -(quotient_ker_one_minus_sigma_mod_range * Y) := by simp [hY, fromBlocks_multiply, fromBlocks_neg]
    have y2 : (1 - Y * Y) * fromBlocks (a + 1) 0 0 (1 - d) = 1 + 1 := by
      rw [hY, ← fromBlocks_one, sub_eq_add_neg]
      simp [fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, ← sub_eq_add_neg, u', v', -fromBlocks_one]
    rw [show fromBlocks 1 C X 1 = 1 + Y by rw [hY, ← fromBlocks_one, fromBlocks_add]; simp] at e
    generalize fromBlocks a b c d = H, fromBlocks (a + 1) 0 0 (1 - d) = R at *
    refine (injective_linear_map_preserves_set_membership (U := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y + LinearMap.mulRight ℂ Y)) (LinearMap.mulRight ℂ (1 + Y))
      (fun y (z : y * (1 + Y) = 0) => self_add_zero_implies_zero ?_) (fun y ⟨z, (w : Y * y + y * Y = 0)⟩ => ⟨unit_factor_two ?_, ?_⟩) ⟨?_, ?_⟩).1
    · linear_combination (norm := noncomm_ring) z * (1 - Y) * R - y * y2
    · exact Set.mem_of_eq_of_mem (s := W) (show y * (1 + Y) + y * (1 + Y) = _ by linear_combination (norm := noncomm_ring) w)
        (add_mem (add_mem z z) (commutator_x _ z _ y0_in_domain_X))
    · show Y * (y * (1 + Y)) + y * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) w * (1 + Y)
    · exact Set.mem_of_eq_of_mem (s := W) (show (H - quotient_ker_one_minus_sigma_mod_range) * (1 + Y) = _ by linear_combination (norm := noncomm_ring) e)
        (neg_mem (fiber_norm_scaling _ y0_in_domain_X))
    · show Y * ((H - quotient_ker_one_minus_sigma_mod_range) * (1 + Y)) + (H - quotient_ker_one_minus_sigma_mod_range) * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) Y * e + e * Y + Y * one_le_y_x - one_le_y_x * Y
end

abbrev monotone_sub {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix
theorem conj_transpose_involutive (A : triplet_structure G) : monotone_sub (monotone_sub A) = A := by ext; simp
theorem conj_transpose_fromBlocks (a b c d : triplet_structure G) : monotone_sub (fromBlocks a b c d) = fromBlocks (monotone_sub a) (monotone_sub b) (monotone_sub c) (monotone_sub d) := fromBlocks_map _ _ _ _ _
def apply_group_element_at_index (e T : triplet_structure G) : matrix_over G ℂ := fromBlocks T (monotone_sub T * e + (1 - e)) 1 e
def ev (T : triplet_structure G) : matrix_over G ℂ →ₗ[ℂ] triplet_structure G :=
  ⟨⟨fun A => tau_matrix T * A * extract_row_from_torus T, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def matrix_conjugate (F : matrix_over G ℂ) : matrix_over G ℂ →ₗ[ℂ] matrix_over G ℂ := LinearMap.mulRight ℂ F⁻¹ ∘ₗ LinearMap.mulLeft ℂ F
theorem conjugation_map_apply {F A B : matrix_over G ℂ} (u : IsUnit F.det) (h : B * F = F * A) : matrix_conjugate F A = B :=
  (congrArg (· * F⁻¹) h.symm).trans (mul_nonsing_inv_cancel_right _ _ u)
theorem conj_map_sylvester {F : matrix_over G ℂ} (u : IsUnit F.det) (A : matrix_over G ℂ) : matrix_conjugate F A * F = F * A := nonsing_inv_mul_cancel_right _ _ u
theorem conj_map_commutator {F : matrix_over G ℂ} (u : IsUnit F.det) (A B : matrix_over G ℂ) : matrix_conjugate F (A * B - B * A) = matrix_conjugate F A * matrix_conjugate F B - matrix_conjugate F B * matrix_conjugate F A :=
  conjugation_map_apply u (by simp only [sub_mul, mul_sub, mul_assoc, conj_map_sylvester u]; simp only [← mul_assoc, conj_map_sylvester u])
theorem conj_map_surjective {F : matrix_over G ℂ} (u : IsUnit F.det) (B : matrix_over G ℂ) : ∃ a b c d, matrix_conjugate F (fromBlocks a b c d) = B :=
  ⟨_, _, _, _, (congrArg _ (fromBlocks_toBlocks (F⁻¹ * (B * F)))).trans (conjugation_map_apply u (mul_nonsing_inv_cancel_left _ _ u).symm)⟩
section
variable {e T T' X : triplet_structure G} (u : IsUnit (apply_group_element_at_index e T).det) (rel : (T' - T) * (1 + e * X) = (1 - e - (T - monotone_sub T) * e) * X)
include u rel
omit u in
theorem factorization_identity_matrix_conjugation_and_sylvester : extract_row_from_torus T' * (1 + e * X) = apply_group_element_at_index e T * fromRows (1 : triplet_structure G) X := by
  rw [extract_row_from_torus, apply_group_element_at_index, fromRows_mul, fromBlocks_mul_fromRows, mul_one, one_mul, one_mul]
  congr 1; linear_combination (norm := noncomm_ring) rel
theorem ev_conj_map_identity (a b c d : triplet_structure G) : ev T' (matrix_conjugate (apply_group_element_at_index e T) (fromBlocks a b c d)) * (1 + e * X) =
    (1 - e - (T' - monotone_sub T) * e) * (c + d * X - X * (a + b * X)) := by
  change tau_matrix T' * matrix_conjugate (apply_group_element_at_index e T) (fromBlocks a b c d) * extract_row_from_torus T' * (1 + e * X) = _
  rw [Matrix.mul_assoc, factorization_identity_matrix_conjugation_and_sylvester rel, Matrix.mul_assoc, ← Matrix.mul_assoc _ (apply_group_element_at_index e T), conj_map_sylvester u, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    apply_group_element_at_index, fromBlocks_mul_fromRows, tau_matrix, fromCols_mul_fromRows]
  linear_combination (norm := noncomm_ring) -rel * (a + b * X)
variable {W : Submodule ℂ (matrix_over G ℂ)} (commutator_x : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) {H H' : matrix_over G ℂ}
  (hH : H * apply_group_element_at_index e T = apply_group_element_at_index e T * quotient_ker_one_minus_sigma_mod_range) (fiber_norm_scaling : ∀ A ∈ W, H * A - A * H ∈ W)
include commutator_x hH fiber_norm_scaling
theorem eigenvalue_iff_charpoly_root (hX : matrix_conjugate (apply_group_element_at_index e T) (lo G X) ∈ W) (k : IsUnit (1 + e * X)) (Z : triplet_structure G) : Z ∈ W.map (ev T') ↔
    ∃ ζ, matrix_conjugate (apply_group_element_at_index e T) (lo G ζ) ∈ W ∧ Z * (1 + e * X) = (1 - e - (T' - monotone_sub T) * e) * ζ := by
  refine ⟨?_, fun ⟨ζ, a, b⟩ => ⟨_, a, k.mul_left_injective ((ev_conj_map_identity u rel 0 0 ζ 0).trans (by simpa using b.symm))⟩⟩
  rintro ⟨A, hA, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := conj_map_surjective u A
  exact ⟨_, move (W := W.comap (matrix_conjugate _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (conj_map_commutator u A B) (commutator_x _ p _ q))
    (fun A p => Set.mem_of_eq_of_mem (s := W) (conj_map_commutator u _ A) ((conjugation_map_apply u hH).symm ▸ fiber_norm_scaling _ p)) hA hX, ev_conj_map_identity u rel a b c d⟩
theorem linear_combination_of_evaluations (exp_decay_factor : e * e = e) (ce : monotone_sub e = e) (W_divisibility_four : ∀ A ∈ W, monotone_sub A ∈ W) (h_apply_11 : H' * apply_group_element_at_index e T' = apply_group_element_at_index e T' * quotient_ker_one_minus_sigma_mod_range)
    (witt_trunc_lift : ∀ ζ, ζ * (1 - e * monotone_sub X * e * X) + (1 - X * (e * monotone_sub X * e)) * ζ = 0 → ζ = 0) :
    H' - H ∈ W ↔ matrix_conjugate (apply_group_element_at_index e T) (lo G X) ∈ W := by
  have r := congrArg monotone_sub rel
  simp only [map_mul, map_sub, map_add, map_one, ce, conj_transpose_involutive] at r
  have f : apply_group_element_at_index e T * fromBlocks 1 (e * monotone_sub X * e) X 1 =
      apply_group_element_at_index e T' * fromBlocks (1 + e * X) 0 0 (1 + e * monotone_sub X * e - (1 - e) * monotone_sub X * e) := by
    simp only [apply_group_element_at_index, fromBlocks_multiply, fromBlocks_inj]
    exact ⟨by linear_combination (norm := noncomm_ring) -rel,
      by linear_combination (norm := noncomm_ring) -r * e + (1 - monotone_sub T') * exp_decay_factor * monotone_sub X * e + (1 - monotone_sub T') * exp_decay_factor * monotone_sub X * e,
      by noncomm_ring, by linear_combination (norm := noncomm_ring) -exp_decay_factor * monotone_sub X * e - exp_decay_factor * monotone_sub X * e⟩
  have i := ((isUnit_iff_isUnit_det _).2 u).mul_right_injective
  have n' : ∀ A ∈ W.comap (matrix_conjugate (apply_group_element_at_index e T)), quotient_ker_one_minus_sigma_mod_range * A - A * quotient_ker_one_minus_sigma_mod_range ∈ W.comap (matrix_conjugate (apply_group_element_at_index e T)) :=
    fun A p => Set.mem_of_eq_of_mem (s := W) (conj_map_commutator u _ A) ((conjugation_map_apply u hH).symm ▸ fiber_norm_scaling _ p)
  obtain ⟨a, b, c, d, rfl⟩ := conj_map_surjective u H'
  rw [← conjugation_map_apply u hH, ← map_sub]
  refine equiv_conjugation_iff (W := W.comap (matrix_conjugate _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (conj_map_commutator u A B) (commutator_x _ p _ q)) n' (i ?_) witt_trunc_lift
    fun h => ?_
  · beta_reduce
    rw [← mul_assoc, ← conj_map_sylvester u, mul_assoc, f, ← mul_assoc, h_apply_11, ← mul_assoc, f, mul_assoc (apply_group_element_at_index e T'), mul_assoc (apply_group_element_at_index e T')]
    simp [fromBlocks_multiply]
  · obtain ⟨p, q, s, t, w⟩ := conj_map_surjective u (monotone_sub (matrix_conjugate (apply_group_element_at_index e T) (lo G X)))
    have z : fromBlocks p q s t * fromBlocks 0 0 0 1 = fromBlocks 0 (e * monotone_sub X * e) 0 ((1 - e) * monotone_sub X * e) := i (by
      have : apply_group_element_at_index e T * fromBlocks 0 0 0 1 = monotone_sub (apply_group_element_at_index e T) * fromBlocks 0 e 0 (1 - e) := by
        simp only [apply_group_element_at_index, conj_transpose_fromBlocks, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add, map_one, ce, conj_transpose_involutive]
        exact ⟨by simp, by linear_combination (norm := noncomm_ring) (T - 1) * exp_decay_factor, by simp,
          by linear_combination (norm := noncomm_ring) exp_decay_factor⟩
      beta_reduce
      rw [← mul_assoc, ← conj_map_sylvester u, w, mul_assoc, this, ← mul_assoc, ← map_mul, conj_map_sylvester u]
      simp only [apply_group_element_at_index, lo, LinearMap.coe_mk, AddHom.coe_mk, conj_transpose_fromBlocks, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add,
        map_one, map_zero, ce, conj_transpose_involutive]
      exact ⟨by simp, by linear_combination (norm := noncomm_ring) (monotone_sub T - 1) * exp_decay_factor * monotone_sub X * e, by simp,
        by linear_combination (norm := noncomm_ring) exp_decay_factor * monotone_sub X * e⟩)
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_zero, zero_add, mul_one] at z
    exact z.2.1 ▸ (rho_decomposition_unique n' (show matrix_conjugate _ (fromBlocks p q s t) ∈ W from w.symm ▸ W_divisibility_four _ h)).2
end

end theta_series_lie_algebra.saturation_subalgebra
