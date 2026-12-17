import Proofs.rational_matrix_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix Finset
variable {n : ℕ} {Z R : Type} [CommRing Z] [Algebra ℚ Z] {ψ a x y : M n ℚ} {X Y : M n Z}
variable (ψ) in
def digit_weighted_with_piecewise_gamma : M n Z →ₗ[Z] M n Z := LinearMap.mulLeftRight Z (up Z ψ⁻¹, up Z ψ) ∘ₗ (transposeLinearEquiv _ _ Z Z).toLinearMap
theorem as_sup (X : M n Z) : digit_weighted_with_piecewise_gamma ψ X = up Z ψ⁻¹ * Xᵀ * up Z ψ := rfl
theorem matrix_map_compat {Z' : Type} [CommRing Z'] [Algebra ℚ Z'] (f : Z →+* Z') (X : M n Z) : f.mapMatrix (digit_weighted_with_piecewise_gamma ψ X) = digit_weighted_with_piecewise_gamma ψ (f.mapMatrix X) := by
  rw [as_sup, map_mul, map_mul, up_map_a_eq_up, up_map_a_eq_up]; rfl
theorem twisted_transpose_commutes_with_rational_up (x : M n ℚ) : digit_weighted_with_piecewise_gamma ψ (up Z x) = up Z (digit_weighted_with_piecewise_gamma ψ x) := (matrix_map_compat (algebraMap ℚ Z) x).symm
def is_symplectic_form (ψ : M n ℚ) : Prop := ψᵀ = -ψ ∧ ψ.det ≠ 0
section
variable (h : is_symplectic_form ψ)
include h
theorem is_symplectic_form.i : up Z ψ * up Z ψ⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ h.2.isUnit, map_one]
theorem is_symplectic_form.i' : up Z ψ⁻¹ * up Z ψ = 1 := mul_eq_one_comm.1 h.i
theorem is_symplectic_form.iff : digit_weighted_with_piecewise_gamma ψ X = Y ↔ Xᵀ * up Z ψ = up Z ψ * Y :=
  ⟨fun e => by rw [← e, as_sup, ← mul_assoc, ← mul_assoc, h.i, one_mul], fun e => by rw [as_sup, mul_assoc, e, ← mul_assoc, h.i', one_mul]⟩
theorem is_symplectic_form.one_2 : digit_weighted_with_piecewise_gamma ψ (1 : M n Z) = 1 := h.iff.2 (by simp)
theorem is_symplectic_form.mul (X Y : M n Z) : digit_weighted_with_piecewise_gamma ψ (X * Y) = digit_weighted_with_piecewise_gamma ψ Y * digit_weighted_with_piecewise_gamma ψ X :=
  h.iff.2 (by rw [transpose_mul, mul_assoc, h.iff.1 rfl, ← mul_assoc, h.iff.1 rfl, mul_assoc])
theorem is_symplectic_form.indicator_vec (X : M n Z) : digit_weighted_with_piecewise_gamma ψ (digit_weighted_with_piecewise_gamma ψ X) = X := h.iff.2 (neg_injective (by
  simpa only [transpose_mul, transpose_transpose, ← up_transpose_centralizer_adjoin_approximation, h.1, map_neg, neg_mul, mul_neg] using
    congrArg transpose (h.iff.1 (rfl : digit_weighted_with_piecewise_gamma ψ X = _)).symm))
theorem is_symplectic_form.transpose_2 (X : M n Z) : (digit_weighted_with_piecewise_gamma ψ X).trace = X.trace := by rw [as_sup, trace_mul_cycle, h.i, one_mul, trace_transpose]
theorem is_symplectic_form.det (X : M n Z) : (digit_weighted_with_piecewise_gamma ψ X).det = X.det := by rw [as_sup, det_mul_comm, ← mul_assoc, h.i, one_mul, det_transpose]
theorem is_symplectic_form.teichm_ller_lift : Xᵀ * up Z ψ * X = up Z ψ ↔ digit_weighted_with_piecewise_gamma ψ X * X = 1 := by
  rw [h.iff.1 rfl, mul_assoc, (IsUnit.of_mul_eq_one _ h.i).mul_eq_left]
theorem is_symplectic_form.mapped_G_satisfies_condition (s : digit_weighted_with_piecewise_gamma ψ Y = -Y) (c : Commute Y X) : Commute Y (digit_weighted_with_piecewise_gamma ψ X) := neg_injective (by
  simpa only [h.mul, s, neg_mul, mul_neg] using congrArg (digit_weighted_with_piecewise_gamma ψ) c.symm.eq)
end
def B (a : M n ℚ) : Subalgebra ℚ (M n ℚ) := (Subalgebra.centralizer ℚ {a}).copy {x | Commute a x} (Set.ext fun x => by
  simp [Set.mem_centralizer_iff, Commute, SemiconjBy])
structure symplectic_structure (ψ a : M n ℚ) : Prop where
  sk : is_symplectic_form ψ
  as : digit_weighted_with_piecewise_gamma ψ a = -a
  a0 : a ≠ 0
  pair_action_identity : ∀ c, (∀ x ∈ B a, Commute x c) → c ∈ Algebra.adjoin ℚ {a} ∧ (c ≠ 0 → IsUnit c)
  nd : state_type_bounded_approximation_arrays (B a).toSubmodule
theorem left_right_mul (m : x ∈ B a) : ∀ y ∈ (B a).toSubmodule, x * y ∈ (B a).toSubmodule ∧ y * x ∈ (B a).toSubmodule :=
  fun _ k => ⟨(B a).mul_mem m k, (B a).mul_mem k m⟩
theorem symplectic_structure.action_preserves_membership (f : symplectic_structure ψ a) (c : ∀ x ∈ B a, Commute x y) (z : y ≠ 0) : ∃ y', y * y' = 1 ∧ ∀ x ∈ B a, Commute x y' := by
  obtain ⟨u, rfl⟩ := (f.pair_action_identity y c).2 z
  exact ⟨_, u.mul_inv, fun x m => (c x m).units_inv_right⟩
theorem symplectic_structure.nonunit_iff_valuation_lt_one (f : symplectic_structure ψ a) : ∃ (k : ℕ) (b b' : Fin k → M n ℚ) (ν : M n ℚ), algebraic_element (B a).toSubmodule b b' ∧
    (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ ∀ x ∈ B a, Commute x ν := by
  obtain ⟨k, b, b', h, o⟩ := pos_semidef_offdiag_bound f.nd
  obtain ⟨t, ht⟩ : ∃ t : M n ℚ →ₗ[ℚ] M n ℚ, ∀ y, ∑ i, b i * y * b' i = t y :=
    ⟨∑ i, LinearMap.mulLeftRight ℚ (b i, b' i), fun y => by simp⟩
  have c : ∀ y, ∀ x ∈ B a, Commute x (t y) := fun y x m => ht y ▸ h.mapped_G_satisfies_condition (left_right_mul m) y
  have n0 : (1 : M n ℚ) ≠ 0 := fun e => f.a0 (by rw [← mul_one a, e, mul_zero])
  obtain ⟨r, r1, r2⟩ := f.action_preserves_membership (c 1) fun e => n0 (by
    have := congrArg trace ((ht 1).trans e)
    simp only [mul_one, trace_sum, trace_mul_comm (b _), o, trace_zero, sum_const, card_fin, nsmul_eq_mul, Nat.cast_eq_zero] at this
    subst this
    exact (h.e 1 (B a).one_mem).symm)
  refine (f.action_preserves_membership (y := ∑ k, t (b k) * b' k) (fun x m => ?_) fun e => n0 ?_).elim fun ν k => ⟨_, b, b', ν, h, by simpa only [ht] using k.1, k.2⟩
  · have u : ∀ y, t (x * y) = t (y * x) := fun y => by
      simpa only [← ht, mul_assoc, LinearMap.compl₂_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply] using
        h.dual_basis_trace_sum_right ((LinearMap.mul ℚ _).compl₂ (LinearMap.mulLeft ℚ y)) (left_right_mul m)
    have v := h.double_ad_action_sum (LinearMap.mul ℚ _ ∘ₗ t) (left_right_mul m)
    simp only [u, h.dual_basis_trace_sum_right (LinearMap.mul ℚ _ ∘ₗ t) (left_right_mul m), LinearMap.comp_apply] at v
    have w := h.dual_basis_trace_sum_right (LinearMap.mul ℚ _ ∘ₗ t) (left_right_mul m)
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', ← mul_assoc, ← (c _ x m).eq] at v w
    simpa only [Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc] using w.symm.trans v
  let F : M n ℚ →ₗ[ℚ] M n ℚ := ∑ i, (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (b' i)).smulRight (t (b i) * r)
  have solve_linear_system : ∀ y, F y = t (∑ i, (b' i * y).trace • b i) * r := fun y => by simp [F, sum_mul]
  have zmod_two : ∀ y, (∀ x ∈ B a, Commute x y) → F y = y := fun y u => by
    rw [solve_linear_system, h.e y (u a (Commute.refl a)), ← ht, sum_congr rfl fun i _ => by rw [(u _ (h.m i)).eq, ← mul_one (b i), mul_assoc],
      ← mul_sum, ht, mul_assoc, r1, mul_one]
  rw [← zmod_two 1 fun x _ => .one_right x, (LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := F) (LinearMap.ext fun y =>
    zmod_two _ fun x m => solve_linear_system y ▸ (c _ x m).mul_right (r2 x m))).1 ?_, LinearMap.zero_apply]
  simpa [F, LinearMap.trace_smulRight, mul_sum, trace_mul_comm (b' _), trace_mul_comm r, mul_assoc, (r2 _ (h.m' _)).eq]
    using congrArg (fun y => (r * y).trace) e

variable [StarRing Z] [Ring R] [Algebra ℚ R] [StarRing R] [Algebra Z R] [IsScalarTower ℚ Z R] [StarModule Z R]
abbrev conjugate_tau : M n Z →+* M n Z := (starRingEnd Z).mapMatrix
theorem map_finsupp_smul (z : Z) (X : M n Z) : conjugate_tau (z • X) = star z • conjugate_tau X := Matrix.ext fun _ _ => star_mul' _ _
theorem conjugate_involution (X : M n Z) : conjugate_tau (conjugate_tau X) = X := Matrix.ext fun _ _ => star_star _
variable (ψ a) in
structure multiplier_structure (κ : M n ℚ →ₗ[ℚ] R) : Prop where
  one : κ 1 = 1
  mul : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y
  st : ∀ {x}, x ∈ B a → κ (digit_weighted_with_piecewise_gamma ψ x) = star (κ x)
  surjectivity_alpha : ∀ x, (∀ y ∈ B a, Commute (κ y) x) → ∀ y, Commute y x
variable (ψ a) in
structure section_retraction_structure (κ : M n ℚ →ₗ[ℚ] R) (s : R →ₗ[Z] M n Z) (π : M n Z →ₗ[Z] R) : Prop where
  submatrix_2 : ∀ x y, s (x * y) = s x * s y
  sl : ∀ {y}, y ∈ B a → ∀ x, s (κ y * x) = up Z y * s x ∧ s (x * κ y) = s x * up Z y
  embed_to_r_vector : ∀ x, π (s x) = x
  pm : ∀ {X}, Commute (up Z a) X → ∀ Y, π (X * Y) = π X * π Y
  pu : ∀ {y}, y ∈ B a → π (up Z y) = κ y
  commute_star_relation : ∀ {X}, Commute (up Z a) X → π (digit_weighted_with_piecewise_gamma ψ (conjugate_tau X)) = star (π X)
  h_star_relation : ∀ x, s (star x) = digit_weighted_with_piecewise_gamma ψ (conjugate_tau (s x))
theorem coefficient_true_branch {ι : Type} [Fintype ι] {b b' : ι → M n ℚ} {ν : M n ℚ} (f : symplectic_structure ψ a) (h : algebraic_element (B a).toSubmodule b b')
    (n1 : (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1) (shift_two : ∀ x ∈ B a, Commute x ν) {κ : M n ℚ →ₗ[ℚ] R} (k : multiplier_structure ψ a κ)
    (inj : Function.Injective (algebraMap Z R)) (surjectivity_alpha : ∀ x, (∀ y, Commute y x) → ∃ z, algebraMap Z R z = x) :
    ∃ s π, section_retraction_structure (Z := Z) ψ a κ s π ∧ ∀ x, algebraMap Z R (s x).trace = ∑ i, κ (b i) * x * κ (b' i * ν) := by
  have exponential_growth_bounds_4 : ν ∈ B a := shift_two a (Commute.refl a)
  have m : ∀ i, b i ∈ B a := h.m
  have m' : ∀ i, b' i ∈ B a := h.m'
  let β := fun x : R => ((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeftRight ℚ (x, κ ν))).compl₁₂ κ κ
  have hβ : ∀ x u v, β x u v = κ u * (x * κ v * κ ν) := fun _ _ _ => rfl
  have zc : ∀ c ∈ B a, (∀ x ∈ B a, Commute x c) → ∀ y, Commute y (κ c) := fun c p q =>
    k.surjectivity_alpha _ fun y r => (k.mul r p).symm.trans ((congrArg κ (q y r)).trans (k.mul p r))
  choose spec_condition_a hT using fun x => surjectivity_alpha (∑ i, κ (b i) * (x * κ (b' i) * κ ν)) (k.surjectivity_alpha _ fun y p => by
    simpa only [hβ, Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc, k.mul p (m _), k.mul (m' _) p, (zc ν exponential_growth_bounds_4 shift_two (κ y)).eq]
      using h.double_ad_action_sum (β x) (left_right_mul p))
  obtain ⟨T, rfl⟩ : ∃ T : R →ₗ[Z] Z, T = spec_condition_a := ⟨⟨⟨spec_condition_a, fun x y => inj (by simp only [map_add, hT, mul_add, add_mul, sum_add_distrib])⟩,
    fun z x => inj (by simp only [RingHom.id_apply, smul_eq_mul, map_mul, hT, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_sum])⟩, rfl⟩
  have solve_linear_system : ∀ y ∈ B a, ∀ x, T (κ y * x) = T (x * κ y) := fun y p x => inj (by
    simpa only [hβ, hT, mul_assoc, k.mul p (m' _), k.mul (m _) p] using h.dual_basis_trace_sum_right (β x) (left_right_mul p))
  obtain ⟨s, hs⟩ : ∃ s : R →ₗ[Z] M n Z, ∀ x, s x = ∑ i, T (κ (b' i) * x) • up Z (b i) :=
    ⟨∑ i, (T ∘ₗ LinearMap.mulLeft Z (κ (b' i))).smulRight (up Z (b i)), fun x => by simp⟩
  obtain ⟨π, hπ⟩ : ∃ π : M n Z →ₗ[Z] R, ∀ X, π X = ∑ i, (up Z (b' i) * X).trace • κ (b i) :=
    ⟨∑ i, (traceLinearMap _ Z Z ∘ₗ LinearMap.mulLeft Z (up Z (b' i))).smulRight (κ (b i)), fun x => by simp⟩
  let γ := fun x : R => LinearMap.mk₂ ℚ (fun u v : M n ℚ => T (κ v * x) • up Z u) (by simp) (by simp [smul_comm (T _)]) (by simp [add_mul, add_smul])
    (by simp)
  have sl : ∀ {y}, y ∈ B a → ∀ x, s (κ y * x) = up Z y * s x ∧ s (x * κ y) = s x * up Z y := fun p x => ⟨by
    simpa only [γ, LinearMap.mk₂_apply, hs, map_mul, mul_sum, mul_smul_comm, k.mul (m' _) p, mul_assoc] using (h.double_ad_action_sum (γ x) (left_right_mul p)).symm, by
    simpa only [γ, LinearMap.mk₂_apply, hs, map_mul, sum_mul, smul_mul_assoc, k.mul p (m' _), mul_assoc, solve_linear_system _ p] using
      (h.dual_basis_trace_sum_right (γ x) (left_right_mul p)).symm⟩
  have pl : ∀ {y}, y ∈ B a → ∀ X, π (up Z y * X) = κ y * π X := fun {y} p X => by
    have : ∑ i, (up Z (b' i) * X).trace • κ (y * b i) = ∑ i, (up Z (b' i * y) * X).trace • κ (b i) := h.double_ad_action_sum (LinearMap.mk₂ ℚ
      (fun u v : M n ℚ => (up Z v * X).trace • κ u) (by simp) (by simp [smul_comm (trace _)]) (by simp [add_mul, add_smul]) (by simp)) (left_right_mul p)
    simpa only [hπ, map_mul, mul_sum, mul_smul_comm, k.mul p (m _), mul_assoc] using this.symm
  have pu : ∀ {y}, y ∈ B a → π (up Z y) = κ y := fun p => by
    simpa only [hπ, ← map_mul, up_trace_eq_algebraMap, algebraMap_smul, map_sum, map_smul] using congrArg κ (h.e _ p)
  have sp : ∀ {X}, Commute (up Z a) X → ∃ z : ι → Z, ∑ i, z i • up Z (b i) = X := fun c => ⟨_, h.dual_basis_reconstruct_subalgebra fun y p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (by simpa [← AlgHom.map_adjoin_singleton] using ⟨y, (f.pair_action_identity y p).1, rfl⟩ :
      up Z y ∈ Algebra.adjoin ℚ {up Z a}) c.symm⟩
  have embed_to_r_vector : ∀ x, π (s x) = x := fun x => by
    have e : ∀ j, ∑ i, κ (b i) * (κ (b j) * (κ (b' i) * x * κ (b' j) * κ ν)) = x * κ ((∑ i, b i * b j * b' i) * b' j * ν) := fun j => by
      have c := fun x p => h.mapped_G_satisfies_condition (left_right_mul (x := x) p) (b j)
      rw [k.mul (mul_mem (c a (Commute.refl a)) (m' j)) exponential_growth_bounds_4, k.mul (c a (Commute.refl a)) (m' j), ← mul_assoc, ← mul_assoc,
        (zc _ (c a (Commute.refl a)) c x).eq]
      simp only [map_sum, k.mul (mul_mem (m _) (m _)) (m' _), k.mul (m _) (m _), sum_mul, ← mul_assoc]
    simp only [hs, map_sum, map_smul, pu (m _)]
    simp only [Algebra.smul_def, Algebra.commutes]
    simp only [hT, mul_sum]
    rw [sum_comm, sum_congr rfl fun j _ => e j, ← mul_sum, ← map_sum, ← sum_mul, n1, k.one, mul_one]
  have s1 : ∀ {X}, Commute (up Z a) X → ∀ x, s (π X * x) = X * s x ∧ s (x * π X) = s x * X := fun c x => by
    obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, sl (m _), and_self]
  have property_B_monotone_in_R : ∀ x, Commute (up Z a) (s x) := fun x => (sl (Commute.refl a) x).1.symm.trans
    ((congrArg s (zc a (Commute.refl a) (fun _ p => Commute.symm p) x).symm).trans (sl (Commute.refl a) x).2)
  have commute_star_relation : ∀ {X}, Commute (up Z a) X → π (digit_weighted_with_piecewise_gamma ψ (conjugate_tau X)) = star (π X) := fun c => by
    obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), map_finsupp_smul, up_map_a_eq_up, twisted_transpose_commutes_with_rational_up, pu (f.sk.mapped_G_satisfies_condition f.as (m _)), k.st (m _), star_sum, star_smul]
  have sa' : ∀ x, Commute (up Z a) (digit_weighted_with_piecewise_gamma ψ (conjugate_tau (s x))) := fun x =>
    f.sk.mapped_G_satisfies_condition (by rw [twisted_transpose_commutes_with_rational_up, f.as, map_neg]) (by simpa only [up_map_a_eq_up] using (property_B_monotone_in_R x).map conjugate_tau)
  have submatrix_2 : ∀ x y, s (x * y) = s x * s y := fun x y => by rw [← (s1 (property_B_monotone_in_R x) y).1, embed_to_r_vector]
  have e0 := (s1 (sa' 1) 1).2
  rw [commute_star_relation (property_B_monotone_in_R 1), embed_to_r_vector, star_one, mul_one] at e0
  have e1 : digit_weighted_with_piecewise_gamma ψ (conjugate_tau (s 1)) = s 1 := by rw [e0, map_mul, f.sk.mul, matrix_map_compat, conjugate_involution, f.sk.indicator_vec]
  refine ⟨s, π, ⟨submatrix_2, sl, embed_to_r_vector, fun c Y => ?_, pu, commute_star_relation, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), sum_mul, smul_mul_assoc, pl (m _)]
  · have := (s1 (sa' x) 1).1
    rwa [commute_star_relation (property_B_monotone_in_R x), embed_to_r_vector, mul_one, ← e1, ← f.sk.mul, ← map_mul, ← submatrix_2, one_mul] at this
  have := congrArg (fun y => T (κ y * x)) (h.e' 1 (B a).one_mem)
  simp only [map_sum, map_smul, sum_mul, smul_mul_assoc, mul_one, k.one, one_mul, LinearMap.map_smul_of_tower] at this
  simp only [hs, trace_sum, trace_smul, up_trace_eq_algebraMap, smul_eq_mul, mul_comm (T _), ← Algebra.smul_def, this, hT, k.mul (m' _) exponential_growth_bounds_4, mul_assoc]

end almost_complex_lattice_automorphic.centralizer_adjoin_approximation
