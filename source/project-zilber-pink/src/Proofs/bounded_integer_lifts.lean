import Proofs.polynomial_growth_closure
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open scoped Kronecker
variable {k m n : Type}

abbrev conditional_vector_map (K : Type) [Ring K] (B : Matrix m n ℤ) : Matrix m n K := B.map (Int.cast : ℤ → K)
def bounded_rational_matrix_lie_algebra_height_and_submodule (X : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem determinant_mul_bounded_integer_lifts_and_rational_submodules (K : Type) [Ring K] [Fintype m] (A : Matrix k m ℤ) (B : Matrix m n ℤ) :
    conditional_vector_map K (A * B) = conditional_vector_map K A * conditional_vector_map K B := Matrix.map_mul (f := Int.castRingHom K)
def int_matrix_to_ring_linear_map (K : Type) [Ring K] : Matrix m n ℤ →ₗ[ℤ] Matrix m n K := (Int.castAddHom K).toIntLinearMap.mapMatrix
theorem determinant_rat_cast_compat (K : Type) [Field K] (B : Matrix m n ℤ) : (conditional_vector_map ℚ B).map (Rat.cast : ℚ → K) = conditional_vector_map K B := by
  ext i j
  exact Rat.cast_intCast _
theorem bounded_integer_lift_iff_entrywise {X : ℕ} {A : Matrix m n ℚ} : bounded_rational_matrix_lie_algebra_height_and_submodule X A ↔ ∀ i j, ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = A i j := by
  refine ⟨fun ⟨B, h1, h2⟩ i j => ⟨B i j, h1 i j, congrFun (congrFun h2 i) j⟩, fun h => ?_⟩
  choose z h1 h2 using h
  exact ⟨of z, h1, Matrix.ext h2⟩
section
variable {X Y : ℕ} {A B : Matrix m n ℚ}
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.mono (h : bounded_rational_matrix_lie_algebra_height_and_submodule X A) (hX : X ≤ Y) : bounded_rational_matrix_lie_algebra_height_and_submodule Y A :=
  h.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast hX), h.2⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.add : bounded_rational_matrix_lie_algebra_height_and_submodule X A → bounded_rational_matrix_lie_algebra_height_and_submodule Y B → bounded_rational_matrix_lie_algebra_height_and_submodule (X + Y) (A + B) := by
  rintro ⟨A, h, rfl⟩ ⟨B, h', rfl⟩
  exact ⟨A + B, fun i j => (abs_add_le _ _).trans (by push_cast; exact add_le_add (h i j) (h' i j)), (int_matrix_to_ring_linear_map ℚ).map_add _ _⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.neg_2 : bounded_rational_matrix_lie_algebra_height_and_submodule X A → bounded_rational_matrix_lie_algebra_height_and_submodule X (-A) := by
  rintro ⟨A, h, rfl⟩
  exact ⟨-A, fun i j => (abs_neg _).trans_le (h i j), (int_matrix_to_ring_linear_map ℚ).map_neg _⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.sub_2 (h : bounded_rational_matrix_lie_algebra_height_and_submodule X A) (h' : bounded_rational_matrix_lie_algebra_height_and_submodule Y B) : bounded_rational_matrix_lie_algebra_height_and_submodule (X + Y) (A - B) := sub_eq_add_neg A B ▸ h.add h'.neg_2
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.transpose_2 : bounded_rational_matrix_lie_algebra_height_and_submodule X A → bounded_rational_matrix_lie_algebra_height_and_submodule X Aᵀ := by
  rintro ⟨A, h, rfl⟩
  exact ⟨Aᵀ, fun i j => h j i, rfl⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.sub' {m' n' : Type} (e : m' → m) (f : n' → n) : bounded_rational_matrix_lie_algebra_height_and_submodule X A → bounded_rational_matrix_lie_algebra_height_and_submodule X (A.submatrix e f) := by
  rintro ⟨A, h, rfl⟩
  exact ⟨A.submatrix e f, fun i j => h _ _, rfl⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.mul [Fintype m] {A : Matrix k m ℚ} : bounded_rational_matrix_lie_algebra_height_and_submodule X A → bounded_rational_matrix_lie_algebra_height_and_submodule Y B → bounded_rational_matrix_lie_algebra_height_and_submodule (Fintype.card m * (X * Y)) (A * B) := by
  rintro ⟨A, h, rfl⟩ ⟨B, h', rfl⟩
  exact ⟨A * B, fun i j => dot_product_bound_derivation_property_equivalence (h i) fun l => h' l j, determinant_mul_bounded_integer_lifts_and_rational_submodules ℚ A B⟩
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.smul (q : ℕ) : bounded_rational_matrix_lie_algebra_height_and_submodule X A → bounded_rational_matrix_lie_algebra_height_and_submodule (q * X) ((q : ℚ) • A) := by
  rintro ⟨A, h, rfl⟩
  refine ⟨(q : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (Nat.cast_nonneg _)
theorem bounded_integer_lift_zero : bounded_rational_matrix_lie_algebra_height_and_submodule X (0 : Matrix m n ℚ) := bounded_integer_lift_iff_entrywise.2 fun _ _ => ⟨0, by simp, by simp⟩
theorem bounded_integer_lift_one [DecidableEq n] : bounded_rational_matrix_lie_algebra_height_and_submodule 1 (1 : Matrix n n ℚ) := bounded_integer_lift_iff_entrywise.2 fun i j =>
  ⟨if i = j then 1 else 0, by split_ifs <;> simp, by simp [one_apply]⟩
theorem bounded_integer_lift_single [DecidableEq m] [DecidableEq n] (a : m) (b : n) : bounded_rational_matrix_lie_algebra_height_and_submodule 1 (single a b (1 : ℚ)) := bounded_integer_lift_iff_entrywise.2 fun i j =>
  ⟨if a = i ∧ b = j then 1 else 0, by split_ifs <;> simp, by simp [single]⟩
theorem bound_matrix_monotone {U : Submodule ℚ (Matrix m n ℚ)} (h : bounded_rational_submodule U X) (hX : X ≤ Y) : bounded_rational_submodule U Y :=
  h.trans (Submodule.span_mono fun _ hA => ⟨hA.1, bounded_rational_matrix_lie_algebra_height_and_submodule.mono hA.2 hX⟩)
end
theorem extension_rational_is_identity (U : Submodule ℚ (Matrix m n ℚ)) : extend_scalars_submodule_theta_series_lie_algebra ℚ U = U := by
  rw [extend_scalars_submodule_theta_series_lie_algebra, show (fun A : Matrix m n ℚ => A.map (Rat.cast : ℚ → ℚ)) = id from rfl, Set.image_id, Submodule.span_eq]
theorem scalar_extend_span (K : Type) [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {s : Set (Matrix m n ℚ)}
    (h : U ≤ Submodule.span ℚ s) (N : Submodule K (Matrix m n K)) (hs : ∀ x ∈ s, x.map (Rat.cast : ℚ → K) ∈ N) :
    extend_scalars_submodule_theta_series_lie_algebra K U ≤ N := Submodule.span_le.2 (Set.image_subset_iff.2 fun _ hx =>
  Submodule.span_le (p := (N.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix) |>.2 hs (h hx))
def matrix_linear_equiv_pi (K : Type) [CommRing K] : Matrix m n K ≃ₗ[K] (m × n → K) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem integer_span_preserves_membership {U : Submodule ℚ (Matrix m n ℚ)} {ι : Type} {A : ι → Matrix m n ℤ} (h : ∀ i, conditional_vector_map ℚ (A i) ∈ U)
    {z : m × n → ℤ} (hz : z ∈ Submodule.span ℤ (Set.range fun i => matrix_linear_equiv_pi ℤ (A i))) : conditional_vector_map ℚ ((matrix_linear_equiv_pi ℤ).symm z) ∈ U :=
  Submodule.span_le (p := (U.restrictScalars ℤ).comap (int_matrix_to_ring_linear_map ℚ ∘ₗ (matrix_linear_equiv_pi ℤ).symm.toLinearMap)) |>.2
    (Set.range_subset_iff.2 h) hz

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U W : Submodule ℚ (Matrix m n ℚ)} {N X : ℕ}
theorem dual_rep (hU : bounded_rational_submodule U N) : ∃ (h l : m × n → Matrix m n ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ k i j, |h k i j| ≤ bound_composed (m × n) N ∧ |l k i j| ≤ bound_composed (m × n) N) ∧ (∀ k, conditional_vector_map ℚ (h k) ∈ U) ∧
    ∀ (K : Type) [Field K] [CharZero K] (Y : Matrix m n K), (Y ∈ extend_scalars_submodule_theta_series_lie_algebra K U → ∀ k, matrix_linear_equiv_pi K (conditional_vector_map K (l k)) ⬝ᵥ matrix_linear_equiv_pi K Y = 0) ∧
      ((∀ k, matrix_linear_equiv_pi K (conditional_vector_map K (l k)) ⬝ᵥ matrix_linear_equiv_pi K Y = 0) → (D : K) • Y = ∑ k, Y k.1 k.2 • conditional_vector_map K (h k)) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5⟩ := equiv_extension_pointwise_iff (fun i : {B : Matrix m n ℤ // (∀ i j, |B i j| ≤ N) ∧ conditional_vector_map ℚ B ∈ U} =>
    matrix_linear_equiv_pi ℤ i.1) N fun i k => i.2.1 _ _
  refine ⟨fun k => (matrix_linear_equiv_pi ℤ).symm (H k), fun k => (matrix_linear_equiv_pi ℤ).symm ((D • 1 - H : Matrix (m × n) (m × n) ℤ) k), D, h1,
    fun k i j => h2 k (i, j), fun k => integer_span_preserves_membership (fun i => i.2.2) (h5 k), fun K _ _ Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · refine fun k => congrFun (LinearMap.mem_ker.1
      (scalar_extend_span K hU (LinearMap.ker ((conditional_vector_map K (D • 1 - H : Matrix (m × n) (m × n) ℤ)).mulVecLin ∘ₗ (matrix_linear_equiv_pi K).toLinearMap)) ?_ hY)) k
    rintro _ ⟨hx, B, hB, rfl⟩
    rw [determinant_rat_cast_compat]
    refine (int_to_ring_cast_mul_vec K _ (matrix_linear_equiv_pi ℤ B)).symm.trans ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, h4 ⟨B, hB, hx⟩, sub_self]
    exact funext fun _ => Int.cast_zero
  · ext i j
    have reduction_coordinate_height_dichotomy : ∑ k, (((D • 1 - H : Matrix (m × n) (m × n) ℤ) (i, j) k : ℤ) : K) * Y k.1 k.2 = 0 := hY (i, j)
    have h7 : ∀ k, H k (i, j) = H (i, j) k := fun k => congrFun (congrFun h3 (i, j)) k
    rw [Matrix.sum_apply]
    show (D : K) * Y i j = ∑ k, Y k.1 k.2 * ((H k (i, j) : ℤ) : K)
    simpa [Matrix.intCast_apply, sub_mul, sub_eq_zero, h7, mul_comm (Y _ _)] using reduction_coordinate_height_dichotomy

theorem quantize_step (hU : bounded_rational_submodule U N) {y : Matrix m n ℝ} (hy : y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) : ∃ z : Matrix m n ℤ, conditional_vector_map ℚ z ∈ U ∧
    ∀ i j, |y i j - z i j| ≤ (Fintype.card (m × n) * bound_composed (m × n) N : ℕ) := by
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := dual_rep hU
  have h5 := (h4 ℝ y).2 ((h4 ℝ y).1 hy)
  refine ⟨∑ k, ⌊y k.1 k.2 / D⌋ • h k, ?_, fun i j => ?_⟩
  · show int_matrix_to_ring_linear_map ℚ _ ∈ U
    rw [map_sum]
    exact U.sum_mem fun k _ => map_smul (int_matrix_to_ring_linear_map ℚ) _ (h k) ▸ U.smul_of_tower_mem _ (h3 k)
  · have reduction_coordinate_height_dichotomy : y i j = ∑ k, y k.1 k.2 / D * h k i j := by
      have := congrFun (congrFun h5 i) j
      rw [Matrix.sum_apply] at this
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_div_iff (Int.cast_ne_zero.2 h1), mul_comm]
      exact this
    rw [reduction_coordinate_height_dichotomy, Matrix.sum_apply, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (bound_composed (m × n) N : ℝ)
      fun k _ => ?_).trans_eq (by simp))
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ← sub_mul, abs_mul, Int.self_sub_floor,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast (h2 k i j).1)

def derivation_frame_existence (X : ℕ) (l : Matrix m n ℚ →ₗ[ℚ] ℚ) : Prop := bounded_rational_matrix_lie_algebra_height_and_submodule X (of fun i j => l (single i j 1))
def bezout_coprime_data (U : Submodule ℚ (Matrix m n ℚ)) (X : ℕ) : Prop :=
  ∃ Λ : Set (Matrix m n ℚ →ₗ[ℚ] ℚ), (∀ l ∈ Λ, derivation_frame_existence X l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ Λ, l x = 0
theorem linear_form_dot_product_formula {K : Type} [Field K] (l : Matrix m n K →ₗ[K] K) (x : Matrix m n K) :
    l x = matrix_linear_equiv_pi K (of fun i j => l (single i j 1)) ⬝ᵥ matrix_linear_equiv_pi K x := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show _ = l (single i j 1) * x i j
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem derivation_frame_existence.val {l : Matrix m n ℚ →ₗ[ℚ] ℚ} {A : Matrix m n ℚ} : derivation_frame_existence X l → bounded_rational_matrix_lie_algebra_height_and_submodule N A →
    ∃ z : ℤ, |z| ≤ (Fintype.card (m × n) * (X * N) : ℕ) ∧ (z : ℚ) = l A := by
  rintro ⟨B, h, e⟩ ⟨A, h', rfl⟩
  refine ⟨matrix_linear_equiv_pi ℤ B ⬝ᵥ matrix_linear_equiv_pi ℤ A, dot_product_bound_derivation_property_equivalence (fun k => h _ _) fun k => h' _ _, ?_⟩
  rw [linear_form_dot_product_formula, ← e]
  exact RingHom.map_dotProduct (Int.castRingHom ℚ) _ _
theorem rational_submodule_has_bounded_dual (hU : bounded_rational_submodule U N) : bezout_coprime_data U (bound_composed (m × n) N) := by
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := dual_rep hU
  refine ⟨Set.range fun k => dotProductBilin ℚ ℚ (matrix_linear_equiv_pi ℚ (conditional_vector_map ℚ (l k))) ∘ₗ (matrix_linear_equiv_pi ℚ).toLinearMap, ?_, fun x => ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨l k, fun i j => (h2 k i j).2, Matrix.ext fun i j => ?_⟩
    have : matrix_linear_equiv_pi ℚ (single i j 1) = Pi.single (i, j) 1 := funext fun p => by
      show single i j (1 : ℚ) p.1 p.2 = _
      simp [single, Pi.single_apply, Prod.ext_iff, eq_comm]
    show _ = _ ⬝ᵥ matrix_linear_equiv_pi ℚ (single i j 1)
    rw [this, dotProduct_single, mul_one]
    rfl
  · rw [Set.forall_mem_range]
    refine ⟨fun hx => (h4 ℚ x).1 ((extension_rational_is_identity U).symm ▸ hx), fun hx => ?_⟩
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), (h4 ℚ x).2 hx]
    exact U.sum_mem fun k _ => U.smul_mem _ (h3 k)
theorem bounded_dual_implies_rational_submodule : bezout_coprime_data U X → bounded_rational_submodule U (bound_composed (m × n) X) := by
  rintro ⟨Λ, h1, h2⟩ x hx
  choose B hB hB' using fun l : Λ => h1 l.1 l.2
  obtain ⟨P, D, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := unique_solution_bound (fun l => matrix_linear_equiv_pi ℤ (B l)) X fun l k => hB l _ _
  have e : ∀ (l : Λ) y, l.1 y = int_to_complex_vec ℚ (matrix_linear_equiv_pi ℤ (B l)) ⬝ᵥ matrix_linear_equiv_pi ℚ y := fun l y => by rw [linear_form_dot_product_formula, ← hB' l]; rfl
  have h3 := congrArg (matrix_linear_equiv_pi ℚ).symm (pow_four_le_two_pow ℚ (matrix_linear_equiv_pi ℚ x) fun l => (e l x).symm.trans ((h2 x).1 hx l.1 l.2))
  rw [map_smul, LinearEquiv.symm_apply_apply, map_sum] at h3
  rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 p1), h3]
  refine Submodule.sum_mem _ fun k _ => map_smul (matrix_linear_equiv_pi ℚ).symm _ (int_to_complex_vec ℚ (P k)) ▸ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(h2 _).2 fun l hl => ?_, (matrix_linear_equiv_pi ℤ).symm (P k), fun i j => p2 _ _, rfl⟩)
  refine (e ⟨l, hl⟩ _).trans ((RingHom.map_dotProduct (Int.castRingHom ℚ) _ (P k)).symm.trans ?_)
  rw [two_pow_le_ack_three, map_zero]
omit [Fintype m] [Fintype n] in
theorem bezout_coprime_data.good_map_inter : bezout_coprime_data U N → bezout_coprime_data W X → bezout_coprime_data (U ⊓ W) (N + X) := fun ⟨Λ, h1, h2⟩ ⟨Λ', h_coeff_eq_15, h2'⟩ =>
  ⟨Λ ∪ Λ', fun l hl => hl.elim (fun h => bounded_rational_matrix_lie_algebra_height_and_submodule.mono (h1 l h) (by omega)) fun h => bounded_rational_matrix_lie_algebra_height_and_submodule.mono (h_coeff_eq_15 l h) (by omega), fun x => by
    rw [Submodule.mem_inf, h2, h2', Set.forall_mem_union]⟩
omit [DecidableEq m] [DecidableEq n] in
theorem every_rational_submodule_satisfies (U : Submodule ℚ (Matrix m n ℚ)) : ∃ N, bounded_rational_submodule U N := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian U
  obtain ⟨⟨q, hq⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : s × m × n => p.1.1 p.2.1 p.2.2
  choose z hz using h1
  obtain ⟨N, hN⟩ := (Set.finite_range fun p => (z p).natAbs).bddAbove
  refine ⟨N, hs.ge.trans (Submodule.span_le.2 fun x hx => ?_)⟩
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 (nonZeroDivisors.ne_zero hq))]
  refine Submodule.subset_span ⟨U.smul_mem _ (hs ▸ Submodule.subset_span hx), bounded_integer_lift_iff_entrywise.2 fun i j =>
    ⟨z (⟨x, hx⟩, i, j), ?_, by simpa using hz (⟨x, hx⟩, i, j)⟩⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast hN ⟨_, rfl⟩
theorem uniform_bound_for_intersection (W : Submodule ℚ (Matrix m n ℚ)) : ∃ f, Poly f ∧ ∀ U N, bezout_coprime_data U N → bounded_rational_submodule (U ⊓ W) (f N) :=
  let ⟨_, h⟩ := every_rational_submodule_satisfies W
  ⟨_, (bound_composed_is_poly _).comp (Poly.identity_is_polynomial_growth.add (.const _)), fun _ _ hU => bounded_dual_implies_rational_submodule (hU.good_map_inter (rational_submodule_has_bounded_dual h))⟩
theorem exists_polynomial_normalizer_bound (n : Type) [Fintype n] [DecidableEq n] : ∃ f, Poly f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    bounded_rational_submodule 𝔪.toSubmodule N → bezout_coprime_data 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, (Poly.const (Fintype.card (n × n))).mul ((bound_composed_is_poly (n × n)).mul
    (((Poly.const (Fintype.card n)).mul ((Poly.const 1).mul .identity_is_polynomial_growth)).add
      ((Poly.const (Fintype.card n)).mul (Poly.identity_is_polynomial_growth.mul (.const 1))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := rational_submodule_has_bounded_dual h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, bounded_rational_matrix_lie_algebra_height_and_submodule N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact bounded_integer_lift_iff_entrywise.2 fun i j => (h1 l hl).val (((bounded_integer_lift_single i j).mul hy).sub_2 (hy.mul (bounded_integer_lift_single i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)

omit [DecidableEq m] [DecidableEq n] in
theorem vec_kronecker_mul_transpose_identity {K : Type} [CommRing K] (A : Matrix m m K) (B : Matrix n n K) (x : Matrix m n K) :
    (A ⊗ₖ Bᵀ) *ᵥ matrix_linear_equiv_pi K x = matrix_linear_equiv_pi K (A * x * B) := by
  funext p
  show ∑ q : m × n, A p.1 q.1 * B q.2 p.2 * x q.1 q.2 = ∑ j, (∑ i, A p.1 i * x i j) * B j p.2
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
omit [DecidableEq m] [DecidableEq n] in
theorem transpose_kronecker_product {K : Type} [CommRing K] (x y : Matrix m n K) : matrix_linear_equiv_pi K x ⬝ᵥ matrix_linear_equiv_pi K y = (xᵀ * y).trace :=
  Fintype.sum_prod_type_right _

theorem truncated_composition_in_kernel (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : ring_hom_row_transfer) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), p_adic_condition c Q χ → p_adic_condition c Q' χ' →
      (∀ x ∈ 𝒢, conditional_vector_map ℚ x ∈ U) → U ≤ Submodule.span ℚ (conditional_vector_map ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U, Q * map_to_real_x x * Q' = conditional_vector_map ℝ E * z * conditional_vector_map ℝ E') → bounded_rational_submodule U (f X) := by
  obtain ⟨C, hC⟩ := iterated_ack_right_bound (m × n) (c ^ 2) (by positivity)
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, (Poly.const ⌈C⌉₊).mul ((((bound_factorial_power_is_poly (m × n)).pow 2).mul (.const (Fintype.card (m × n)))).add (.const 1)),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result => ?_⟩
  have hw := ((cancellation_mod_three m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrix_linear_equiv_pi ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := analytic_zeta_polynomial_dependence_result _ (g1 x.1 x.2)
      refine ⟨matrix_linear_equiv_pi ℝ z, scalar_extend_span ℝ g2 ((Submodule.span ℝ _).comap (matrix_linear_equiv_pi ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [determinant_rat_cast_compat]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [map_to_real_x, determinant_rat_cast_compat] at e
        rw [← w'.1.eq, show int_matrix_to_real_matrix_quadratic_form_bounds (E ⊗ₖ E'ᵀ) = conditional_vector_map ℝ E ⊗ₖ (conditional_vector_map ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          vec_kronecker_mul_transpose_identity, ← e]
        exact vec_kronecker_mul_transpose_identity Q Q' (conditional_vector_map ℝ x.1))
    fun x y => by rw [vec_kronecker_mul_transpose_identity, transpose_kronecker_product]; exact eta2_over_eta3_cubed _ x.2 _ y.2
  have z_sub_x_ne_zero := hC _ _ ((extract_witness_from_existential_bounded_field_degree_framework (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, int_matrix_to_real_matrix_quadratic_form_bounds, ← determinant_mul_bounded_integer_lifts_and_rational_submodules]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h_sub_ne_zero : (D : ℚ) • conditional_vector_map ℚ x = ∑ k, (x k.1 k.2 : ℚ) • conditional_vector_map ℚ ((matrix_linear_equiv_pi ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h_sub_ne_zero]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨integer_span_preserves_membership (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (z_sub_x_ne_zero (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this

end theta_series_lie_algebra.pade_approximation_main
