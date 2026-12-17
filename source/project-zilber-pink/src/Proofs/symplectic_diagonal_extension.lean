import Proofs.siegel_parabolic_block_matrix

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def digit_weighted_with_piecewise_gamma {R : Type} [Field R] (a : R) (w : Fin n → R) : neighborhood_structure (n + 1) R := diagonal (Fin.cons a fun j => 2 * w j)
section
variable {R : Type} [Field R]
theorem is_symm_symplectic_diagonal_extension (a : R) (w : Fin n → R) : (digit_weighted_with_piecewise_gamma a w).IsSymm := isSymm_diagonal _
theorem additive_zmod_telemetry_and_teichmuller_units (a a' : R) (w w' : Fin n → R) : digit_weighted_with_piecewise_gamma a w + digit_weighted_with_piecewise_gamma a' w' = digit_weighted_with_piecewise_gamma (a + a') (w + w') := by
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, diagonal_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
theorem scaling_commutes_with_operator (t a : R) (w : Fin n → R) : t • digit_weighted_with_piecewise_gamma a w = digit_weighted_with_piecewise_gamma (t * a) (t • w) := by
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, ← diagonal_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
theorem single_zero_one_eq (t : R) : t • (single 0 0 1 : neighborhood_structure (n + 1) R) = digit_weighted_with_piecewise_gamma t 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [digit_weighted_with_piecewise_gamma, diagonal_apply, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem matrix_map_compat {S : Type} [Field S] (f : R →+* S) (a : R) (w : Fin n → R) :
    (digit_weighted_with_piecewise_gamma a w).map f = digit_weighted_with_piecewise_gamma (f a) fun j => f (w j) := by
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, diagonal_map (map_zero f)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [map_ofNat]
theorem offdiag_zero (a : R) (w : Fin n → R) {i j} (h : i ≠ j) : digit_weighted_with_piecewise_gamma a w i j = 0 := diagonal_apply_ne _ h
theorem diagonal_symm_decomposition [CharZero R] {s : neighborhood_structure (n + 1) R} (h : ∀ i j, i ≠ j → s i j = 0) :
    s = digit_weighted_with_piecewise_gamma (s 0 0) fun j => s j.succ j.succ / 2 := by
  ext i j
  by_cases e : i = j
  · subst e
    rw [digit_weighted_with_piecewise_gamma, diagonal_apply_eq]
    refine Fin.cases rfl (fun i => ?_) i
    rw [Fin.cons_succ, mul_div_cancel₀ _ two_ne_zero]
  · rw [h i j e, offdiag_zero _ _ e]
theorem matrix_last_col_zero_eq {ι : Type} {v : Matrix ι (Fin (n + 1)) R} (h : ∀ i (j : Fin n), v i j.succ = 0) : v = matrix_map_subtype n fun i => v i 0 := by
  ext i j
  exact Fin.cases rfl (fun j => h i j) j
theorem mul_is (p q : fin_g_coproduct g → R) : ∃ t, make_tuple (matrix_map_subtype n p) (matrix_map_subtype n q) = digit_weighted_with_piecewise_gamma t 0 :=
  ⟨q ⬝ᵥ J (Fin g) R *ᵥ p - p ⬝ᵥ J (Fin g) R *ᵥ q, by
    rw [make_tuple, Matrix.mul_assoc, Matrix.mul_assoc, hankel_matrix_mul_vector (J (Fin g) R) p, hankel_matrix_mul_vector (J (Fin g) R) q, transposed_hankel_product_is_scalar, transposed_hankel_product_is_scalar, ← sub_smul,
      single_zero_one_eq]⟩
variable (R) in
def linear_map_symplectic_diagonal_extension (ι : Type) (n : ℕ) : (ι → R) →ₗ[R] Matrix ι (Fin (n + 1)) R where
  toFun := matrix_map_subtype n
  map_add' := hankel_matrix_additive
  map_smul' t p := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [matrix_map_subtype]
variable (R) in
def zero_linear_map (n : ℕ) : (Fin n → R) →ₗ[R] neighborhood_structure (n + 1) R where
  toFun := digit_weighted_with_piecewise_gamma 0
  map_add' w w' := by rw [additive_zmod_telemetry_and_teichmuller_units, add_zero]
  map_smul' t w := by rw [scaling_commutes_with_operator, mul_zero]; rfl
theorem span_single_join_map_iff {L : Submodule R (Fin n → R)} {s : neighborhood_structure (n + 1) R} :
    s ∈ Submodule.span R {(single 0 0 1 : neighborhood_structure (n + 1) R)} ⊔ L.map (zero_linear_map R n) ↔ ∃ w ∈ L, ∃ a, s = digit_weighted_with_piecewise_gamma a w := by
  have k : ∀ (a : R) (w : Fin n → R), a • (single 0 0 1 : neighborhood_structure (n + 1) R) + zero_linear_map R n w = digit_weighted_with_piecewise_gamma a w := fun a w => by
    rw [single_zero_one_eq]
    exact (additive_zmod_telemetry_and_teichmuller_units a 0 0 w).trans (by rw [add_zero, zero_add])
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, h, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨w, hw, a, k a w⟩
  · rintro ⟨w, hw, a, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, k a w⟩
variable [CharZero R] {μ ν : Type}
theorem scalar_extend_span (s : Set (Matrix μ ν ℚ)) :
    extend_scalars_submodule_theta_series_lie_algebra R (Submodule.span ℚ s) = Submodule.span R ((fun A => A.map (Rat.cast : ℚ → R)) '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨A, hA, rfl⟩
  show A.map (Rat.cast : ℚ → R) ∈ Submodule.span R _
  induction hA using Submodule.span_induction with
  | mem A h => exact Submodule.subset_span ⟨A, h, rfl⟩
  | zero => rw [Matrix.map_zero _ Rat.cast_zero]; exact zero_mem _
  | add A B _ _ a b => rw [Matrix.map_add _ Rat.cast_add]; exact add_mem a b
  | smul q A _ a =>
    rw [show (q • A).map (Rat.cast : ℚ → R) = (q : R) • A.map (Rat.cast : ℚ → R) by ext i j; simp]
    exact Submodule.smul_mem _ _ a
theorem scalar_extend_sup (U V : Submodule ℚ (Matrix μ ν ℚ)) : extend_scalars_submodule_theta_series_lie_algebra R (U ⊔ V) = extend_scalars_submodule_theta_series_lie_algebra R U ⊔ extend_scalars_submodule_theta_series_lie_algebra R V := by
  rw [show U ⊔ V = Submodule.span ℚ ((U : Set _) ∪ V) by rw [Submodule.span_union, U.span_eq, V.span_eq], scalar_extend_span,
    Set.image_union, Submodule.span_union]
  rfl
omit [CharZero R] in
theorem scalar_extend_map_linear {ι : Type} (f : (ι → ℚ) →ₗ[ℚ] Matrix μ ν ℚ) (f' : (ι → R) →ₗ[R] Matrix μ ν R)
    (h : ∀ b, (f b).map (Rat.cast : ℚ → R) = f' fun i => (b i : R)) (B : Submodule ℚ (ι → ℚ)) :
    extend_scalars_submodule_theta_series_lie_algebra R (B.map f) = (span_rational_set R (B : Set (ι → ℚ))).map f' := by
  rw [extend_scalars_submodule_theta_series_lie_algebra, span_rational_set, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun b _ => h b)
theorem scalar_extend_eq_span_single : extend_scalars_submodule_theta_series_lie_algebra R (sub_zero_one n) = Submodule.span R {(single 0 0 1 : neighborhood_structure (n + 1) R)} := by
  rw [sub_zero_one, scalar_extend_span, Set.image_singleton]
  congr 2
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp
omit [CharZero R] in
theorem span_bounded_elements {ι : Type} [Fintype ι] (x : ι → R) : x ∈ span_rational_set R ((⊤ : Submodule ℚ (ι → ℚ)) : Set (ι → ℚ)) := by
  classical
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, trivial, funext fun j => ?_⟩)
  by_cases e : i = j <;> simp [e]
end
def bounded_valuation_data (L : Submodule ℚ (Fin n → ℚ)) : Sub (n + 1) := sub_zero_one n ⊔ L.map (zero_linear_map ℚ n)
theorem mem_extend_submodule_iff {L : Submodule ℚ (Fin n → ℚ)} {s} : s ∈ bounded_valuation_data L ↔ ∃ w ∈ L, ∃ a, s = digit_weighted_with_piecewise_gamma a w := span_single_join_map_iff
theorem mem_complex_extend_submodule_iff {L : Submodule ℚ (Fin n → ℚ)} {s} :
    s ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (bounded_valuation_data L) ↔ ∃ w ∈ span_rational_set ℂ (L : Set (Fin n → ℚ)), ∃ a, s = digit_weighted_with_piecewise_gamma a w := by
  rw [bounded_valuation_data, scalar_extend_sup, scalar_extend_eq_span_single, scalar_extend_map_linear (zero_linear_map ℚ n) (zero_linear_map ℂ n) fun b =>
    (matrix_map_compat (Rat.castHom ℂ) 0 b).trans (congrArg (fun a => digit_weighted_with_piecewise_gamma a fun j => (b j : ℂ)) Rat.cast_zero)]
  exact span_single_join_map_iff
theorem mem_real_image_iff {B : Submodule ℚ (fin_g_coproduct g → ℚ)} {v} :
    v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (B.map (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n)) ↔ ∃ x ∈ span_rational_set ℝ (B : Set (fin_g_coproduct g → ℚ)), matrix_map_subtype n x = v := by
  rw [scalar_extend_map_linear (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n) (linear_map_symplectic_diagonal_extension ℝ (fin_g_coproduct g) n) fun b => hankel_matrix_map_commutes _ Rat.cast_zero b]
  rfl
theorem three_way_shifted_sum {𝔥 : Lie g} (h : anti_commuting_with_J 𝔥) {B : Submodule ℚ (fin_g_coproduct g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B)
    (L : Submodule ℚ (Fin n → ℚ)) : principal_element_conditions 𝔥 (B.map (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n)) (bounded_valuation_data L) := by
  refine ⟨h, fun S hS => ?_, ?_, ?_⟩
  · obtain ⟨w, -, a, rfl⟩ := mem_extend_submodule_iff.1 hS
    exact is_symm_symplectic_diagonal_extension a w
  · rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨_, hB a ha b hb, (hankel_matrix_mul_vector a b).symm⟩
  · rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩
    exact mem_extend_submodule_iff.2 ⟨0, zero_mem L, mul_is b b'⟩
theorem finrank_realified_top_eq_2g : Module.finrank ℚ ((⊤ : Submodule ℚ (fin_g_coproduct g → ℚ)).map (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n)) = g + g := by
  rw [Submodule.map_top, LinearMap.finrank_range_of_inj (f := linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n)
    fun p q e => funext fun i => congrFun (congrFun e i) 0]
  simp
theorem finrank_extend_top_eq_n_plus_1 : Module.finrank ℚ (bounded_valuation_data (⊤ : Submodule ℚ (Fin n → ℚ))) = n + 1 := by
  have : bounded_valuation_data (⊤ : Submodule ℚ (Fin n → ℚ)) = LinearMap.range (diagonalLinearMap (Fin (n + 1)) ℚ ℚ) := by
    ext s
    rw [mem_extend_submodule_iff]
    constructor
    · rintro ⟨w, -, a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, trivial, _, diagonal_symm_decomposition fun i j e => diagonal_apply_ne d e⟩
  rw [this, LinearMap.finrank_range_of_inj (f := diagonalLinearMap (Fin (n + 1)) ℚ ℚ) fun _ _ e => diagonal_injective e]
  simp
theorem integer_shift_decomposition (u : Fin n → ℂ) : ∃ k : Fin n → ℤ, theta_log_map (fun j => exp_decay_factor (u j)) = digit_weighted_with_piecewise_gamma 0 u + digit_weighted_with_piecewise_gamma 0 fun j => (k j : ℂ) := by
  choose k hk using fun j => Complex.exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (2 * Real.pi * I * u j)))
  refine ⟨k, ?_⟩
  rw [additive_zmod_telemetry_and_teichmuller_units, add_zero, theta_log_map, digit_weighted_with_piecewise_gamma]
  congr 2
  funext j
  have : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [exp_decay_factor, hk j, div_eq_iff this, Pi.add_apply]
  ring
theorem exp_int_one (o : Option {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) (s : triplet_structure (n + 1)) (k : Fin n → ℤ) :
    ex ((fun j => (fin_enum_to_poly_ring o j : ℂ)) ⬝ᵥ (s + digit_weighted_with_piecewise_gamma 0 fun j => (k j : ℂ)) *ᵥ (fun j => (fin_enum_to_poly_ring o j : ℂ)) / 2) =
      ex ((fun j => (fin_enum_to_poly_ring o j : ℂ)) ⬝ᵥ s *ᵥ (fun j => (fin_enum_to_poly_ring o j : ℂ)) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → ℤ, (fun j => (fin_enum_to_poly_ring o j : ℂ)) = fun j => (m j : ℂ) := by
    cases o with
    | none => exact ⟨0, funext fun j => by simp [fin_enum_to_poly_ring]⟩
    | some p =>
      refine ⟨fun j => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, funext fun j => ?_⟩
      by_cases e : j = p.1.1 ∨ j = p.1.2 <;> simp [fin_enum_to_poly_ring, e]
  rw [hm]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ j, m j.succ * k j * m j.succ, ?_⟩
  have : (fun j => (m j : ℂ)) ⬝ᵥ (digit_weighted_with_piecewise_gamma 0 fun j => (k j : ℂ)) *ᵥ (fun j => (m j : ℂ)) =
      2 * ((∑ j, m j.succ * k j * m j.succ : ℤ) : ℂ) := by
    simp only [digit_weighted_with_piecewise_gamma, dotProduct, mulVec_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [add_mulVec, dotProduct_add, this]
  ring
end U
end theta_series_lie_algebra.siegel_parabolic_covering
