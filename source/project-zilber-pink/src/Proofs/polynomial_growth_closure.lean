import Proofs.symplectic_block_matrix_3
import Proofs.quadratic_form_bounds_7
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def Poly (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ N, f N ≤ (N + 2) ^ e
theorem Poly.const (c : ℕ) : Poly fun _ => c :=
  ⟨c, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem Poly.identity_is_polynomial_growth : Poly fun N => N := ⟨1, fun N => by simp⟩
theorem Poly.mul {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f N * h N :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem Poly.add {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f N + h N :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem Poly.pow {f : ℕ → ℕ} (k : ℕ) : Poly f → Poly fun N => f N ^ k :=
  fun ⟨a, ha⟩ => ⟨a * k, fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem Poly.comp {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f (h N) := fun ⟨a, ha⟩ hh =>
  ((hh.add (.const 2)).pow a).imp fun _ hb N => (ha _).trans (hb N)

variable {κ ι : Type} [Fintype κ] [DecidableEq κ]
def int_to_complex_vec (K : Type) [Ring K] (x : κ → ℤ) : κ → K := fun k => x k
omit [DecidableEq κ] in
theorem int_to_ring_cast_mul_vec (K : Type) [Ring K] {κ' : Type} (H : Matrix κ' κ ℤ) (x : κ → ℤ) :
    int_to_complex_vec K (H *ᵥ x) = H.map (Int.cast : ℤ → K) *ᵥ int_to_complex_vec K x := funext fun i => RingHom.map_mulVec (Int.castRingHom K) H x i
def extract_witness_from_existential_bounded_field_degree_framework (κ : Type) [Fintype κ] (X : ℕ) : ℕ := (Fintype.card κ).factorial * (X + 1) ^ Fintype.card κ
theorem bound_factorial_power_is_poly (κ : Type) [Fintype κ] : Poly (extract_witness_from_existential_bounded_field_degree_framework κ) := (Poly.const _).mul ((Poly.identity_is_polynomial_growth.add (.const 1)).pow _)

theorem proj (A : ι → κ → ℤ) (Q : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (X : ℕ) (hQ : Q.PosDef)
    (hE : ∀ i, ∃ y ∈ Submodule.span ℝ (Set.range fun i => int_to_complex_vec ℝ (A i)), Q *ᵥ int_to_complex_vec ℝ (A i) = int_matrix_to_real_matrix_quadratic_form_bounds E *ᵥ y)
    (hX : ∀ i j, |(E *ᵥ A i) ⬝ᵥ A j| ≤ X) : ∃ (H : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧ |D| ≤ extract_witness_from_existential_bounded_field_degree_framework κ X ∧
      (∀ i, H *ᵥ A i = D • A i) ∧ (∀ k, Hᵀ k ∈ Submodule.span ℤ (Set.range A)) ∧ (int_matrix_to_real_matrix_quadratic_form_bounds H)ᵀ * Q = Q * int_matrix_to_real_matrix_quadratic_form_bounds H ∧
      H * H = D • H ∧ (H * H).trace ≤ D ^ 2 * Fintype.card κ := by
  classical
  obtain ⟨σ, a, -, exists_integer_valued_element_sharing_kernel, hli⟩ := exists_linearIndependent' ℝ fun i => int_to_complex_vec ℝ (A i)
  have : Finite σ := hli.finite
  have : Fintype σ := Fintype.ofFinite σ
  have hc : Fintype.card σ ≤ Fintype.card κ := by simpa using hli.fintype_card_le_finrank
  let C : Matrix κ σ ℤ := of fun k j => A (a j) k
  let φ := Int.castRingHom ℝ
  have aeval_eq_scaled : ∀ y ∈ Submodule.span ℝ (Set.range fun i => int_to_complex_vec ℝ (A i)), ∃ t, C.map φ *ᵥ t = y := fun y hy => by
    have : y ∈ LinearMap.range (C.map φ).mulVecLin := by
      rw [range_mulVecLin]
      exact exists_integer_valued_element_sharing_kernel.symm.le hy
    exact this
  choose y hy hy' using hE
  choose t ht using fun j => aeval_eq_scaled _ (hy (a j))
  have h1 : Q * C.map φ = (E * C).map φ * (of t)ᵀ := by
    rw [Matrix.map_mul, Matrix.mul_assoc]
    ext k j
    have := congrFun (hy' (a j)) k
    rw [← ht j] at this
    exact this
  have hQs : Qᵀ = Q := hQ.1.eq
  have hM : ((C.map φ)ᵀ * Q * C.map φ).PosDef := hQ.conjTranspose_mul_mul_same (mulVec_injective_iff.2 hli)
  obtain ⟨F, hF⟩ : ∃ F, F = E * C := ⟨_, rfl⟩
  rw [← hF] at h1
  obtain ⟨G, hG⟩ : ∃ G, G = Fᵀ * C := ⟨_, rfl⟩
  have h2 : (C.map φ)ᵀ * Q = of t * (F.map φ)ᵀ := by
    rw [← hQs, ← transpose_mul, h1, transpose_mul, transpose_transpose]
  have h3 : (C.map φ)ᵀ * Q * C.map φ = of t * G.map φ := by
    rw [h2, hG, Matrix.map_mul, Matrix.mul_assoc]
    rfl
  have hD : G.det ≠ 0 := fun h0 => by
    have := hM.det_pos.ne'
    rw [h3, det_mul, show (G.map φ).det = φ G.det from (φ.map_det G).symm, h0, map_zero, mul_zero] at this
    exact this rfl
  have h4 : C * G.adjugate * Fᵀ * C = G.det • C := by
    rw [Matrix.mul_assoc, ← hG, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have h5 : C * G.adjugate * Fᵀ * (C * G.adjugate * Fᵀ) = G.det • (C * G.adjugate * Fᵀ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.smul_mul]
  have P_holds_for_algebra_map : ∀ {m n : Type} (Z : Matrix m n ℤ), (G.det • Z).map φ = (G.det : ℝ) • Z.map φ := fun Z => by
    ext i j
    simp [φ]
  refine ⟨C * G.adjugate * Fᵀ, G.det, hD, ?_, fun i => ?_, fun k => ?_, ?_, h5, ?_⟩
  · refine (Matrix.det_le (abv := AbsoluteValue.abs) (x := (X : ℤ) + 1) fun j j' => ?_).trans ?_
    · rw [hG, hF]
      exact (hX (a j) (a j')).trans (by linarith)
    · rw [nsmul_eq_mul, extract_witness_from_existential_bounded_field_degree_framework]
      push_cast
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hc) (pow_le_pow_right₀ (by linarith [X.cast_nonneg (α := ℤ)]) hc)
        (by positivity) (by positivity)
  · obtain ⟨s, hs⟩ := aeval_eq_scaled (int_to_complex_vec ℝ (A i)) (Submodule.subset_span ⟨i, rfl⟩)
    have reduction_coordinate_height_dichotomy : int_to_complex_vec ℝ ((C * G.adjugate * Fᵀ) *ᵥ A i) = (G.det : ℝ) • int_to_complex_vec ℝ (A i) := by
      rw [int_to_ring_cast_mul_vec, ← hs, mulVec_mulVec, ← smul_mulVec, ← P_holds_for_algebra_map, ← h4, Matrix.map_mul (M := C)]
      rfl
    funext k
    have := congrFun reduction_coordinate_height_dichotomy k
    simp only [int_to_complex_vec, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact_mod_cast this
  · have : (C * G.adjugate * Fᵀ)ᵀ k ∈ LinearMap.range C.mulVecLin :=
      ⟨fun j => (G.adjugate * Fᵀ) j k, by rw [Matrix.mul_assoc]; rfl⟩
    rw [range_mulVecLin] at this
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨a j, rfl⟩) this
  · have reduction_coordinate_height_dichotomy : G.map φ * G.adjugate.map φ = (G.det : ℝ) • 1 := by
      rw [← Matrix.map_mul, mul_adjugate, P_holds_for_algebra_map, Matrix.map_one _ (map_zero φ) (map_one φ)]
    have h7 : G.adjugate.map φ * (F.map φ)ᵀ = (G.det : ℝ) • (((C.map φ)ᵀ * Q * C.map φ)⁻¹ * ((C.map φ)ᵀ * Q)) := by
      rw [← nonsing_inv_mul_cancel_left _ (G.adjugate.map φ * (F.map φ)ᵀ) hM.det_pos.ne'.isUnit, ← Matrix.mul_smul]
      congr 1
      rw [h3, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (G.map φ), reduction_coordinate_height_dichotomy, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    have z_sub_x_ne_zero : int_matrix_to_real_matrix_quadratic_form_bounds (C * G.adjugate * Fᵀ) = C.map φ * (G.adjugate.map φ * (F.map φ)ᵀ) := by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul]
      exact Matrix.map_mul (f := φ)
    have h_sub_ne_zero : (((C.map φ)ᵀ * Q * C.map φ)⁻¹)ᵀ = _ := hM.inv.1.eq
    rw [z_sub_x_ne_zero, h7]
    generalize ((C.map φ)ᵀ * Q * C.map φ)⁻¹ = W at h_sub_ne_zero
    simp only [transpose_mul, transpose_smul, transpose_transpose, hQs, h_sub_ne_zero, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  · rw [h5, trace_smul, trace_mul_cycle, ← hG, mul_adjugate, trace_smul, trace_one, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (sq_nonneg _)

def bound_composed (κ : Type) [Fintype κ] (N : ℕ) : ℕ := extract_witness_from_existential_bounded_field_degree_framework κ (Fintype.card κ * (N * N))
theorem bound_composed_is_poly (κ : Type) [Fintype κ] : Poly (bound_composed κ) := (bound_factorial_power_is_poly κ).comp ((Poly.const _).mul (Poly.identity_is_polynomial_growth.mul .identity_is_polynomial_growth))
omit [DecidableEq κ] in
theorem dot_product_bound_derivation_property_equivalence {x y : κ → ℤ} {X Y : ℕ} (hx : ∀ k, |x k| ≤ X) (hy : ∀ k, |y k| ≤ Y) :
    |x ⬝ᵥ y| ≤ (Fintype.card κ * (X * Y) : ℕ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => ?_).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (hx k) (hy k) (abs_nonneg _) (Nat.cast_nonneg _)
  · simp

theorem equiv_extension_pointwise_iff (A : ι → κ → ℤ) (N : ℕ) (hA : ∀ i k, |A i k| ≤ N) : ∃ (H : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ i j, |H i j| ≤ bound_composed κ N ∧ |(D • 1 - H : Matrix κ κ ℤ) i j| ≤ bound_composed κ N) ∧ Hᵀ = H ∧ (∀ i, H *ᵥ A i = D • A i) ∧
      ∀ k, H k ∈ Submodule.span ℤ (Set.range A) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, -⟩ := proj A 1 1 _ .one
    (fun i => ⟨_, Submodule.subset_span ⟨i, rfl⟩, by rw [int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.map_one _ Int.cast_zero Int.cast_one]⟩)
    fun i j => by rw [one_mulVec]; exact dot_product_bound_derivation_property_equivalence (hA i) (hA j)
  have h7 : Hᵀ = H := by
    rw [Matrix.mul_one, Matrix.one_mul] at h5
    ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h5 i) j)
  have key : ∀ P : Matrix κ κ ℤ, Pᵀ = P → P * P = D • P → ∀ i j, |P i j| ≤ bound_composed κ N := fun P p1 p2 i j => by
    have a1 : ∀ j, P i j * P i j ≤ D * P i i := fun j => by
      have := congrFun (congrFun p2 i) i
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
      rw [← this]
      have two_pow_le_ack_three : ∀ k, P k i = P i k := fun k => congrFun (congrFun p1 i) k
      simp only [two_pow_le_ack_three]
      exact Finset.single_le_sum (f := fun k => P i k * P i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    exact (sq_le_sq.1 (by nlinarith [a1 i, a1 j, sq_nonneg (D - P i i)])).trans h2
  refine ⟨H, D, h1, fun i j => ⟨key H h7 reduction_coordinate_height_dichotomy i j, key _ (by rw [transpose_sub, transpose_smul, transpose_one, h7])
    (by simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, reduction_coordinate_height_dichotomy, smul_sub, sub_self, sub_zero])
    i j⟩, h7, h3, fun k => h7 ▸ h4 k⟩

theorem unique_solution_bound (A : ι → κ → ℤ) (N : ℕ) (hA : ∀ i k, |A i k| ≤ N) : ∃ (P : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ i j, |P i j| ≤ bound_composed κ N) ∧ (∀ i k, A i ⬝ᵥ P k = 0) ∧ ∀ (K : Type) [Field K] (x : κ → K),
      (∀ i, int_to_complex_vec K (A i) ⬝ᵥ x = 0) → (D : K) • x = ∑ k, x k • int_to_complex_vec K (P k) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5⟩ := equiv_extension_pointwise_iff A N hA
  refine ⟨D • 1 - H, D, h1, fun i j => (h2 i j).2, fun i k => ?_, fun K _ x hx => funext fun j => ?_⟩
  · rw [dotProduct_comm]
    show ((D • 1 - H : Matrix κ κ ℤ) *ᵥ A i) k = 0
    rw [sub_mulVec, smul_mulVec, one_mulVec, h4, sub_self]
    rfl
  · have reduction_coordinate_height_dichotomy : ∀ z ∈ Submodule.span ℤ (Set.range A), int_to_complex_vec K z ⬝ᵥ x = 0 := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hx i
      | zero => simp [int_to_complex_vec, dotProduct]
      | add a b _ _ ha hb => rw [show int_to_complex_vec K (a + b) = int_to_complex_vec K a + int_to_complex_vec K b from funext fun k => Int.cast_add _ _,
          add_dotProduct, ha, hb, add_zero]
      | smul c a _ ha => rw [show int_to_complex_vec K (c • a) = (c : K) • int_to_complex_vec K a from funext fun k => Int.cast_mul _ _,
          smul_dotProduct, ha, smul_zero]
    have h7 := reduction_coordinate_height_dichotomy _ (h5 j)
    simp only [int_to_complex_vec, dotProduct, mul_comm _ (x _)] at h7
    have z_sub_x_ne_zero : ∀ k, H k j = H j k := fun k => congrFun (congrFun h3 j) k
    simp [int_to_complex_vec, Matrix.intCast_apply, mul_sub, z_sub_x_ne_zero, h7, mul_comm]

theorem bounded_integer_linear_systems_result : bounded_integer_linear_systems := by
  intro κ _
  classical
  obtain ⟨e, he⟩ := (bound_composed_is_poly κ).add (bound_composed_is_poly (Option κ))
  refine ⟨e, fun ι N A b h => ?_⟩
  have h0 : (bound_composed κ N : ℤ) + bound_composed (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := unique_solution_bound A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := unique_solution_bound (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [int_to_complex_vec, dotProduct, hx]) none
      simp [int_to_complex_vec, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring

end theta_series_lie_algebra.pade_approximation_main
