module
public import Proofs.det_bilinear_upper_half
public import Proofs.modular_form_coefficients
public import Proofs.rational_approximation_fiber_bound

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace modular_forms_core.weighted_finsupp_sum_def
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def one_point_coords (S : mat2_zmod_p p → Prop) (m : ℕ) : ℕ × mat2_zmod_p p →₀ ℚ :=
  ∑ X, if S X ∧ (m : ZMod p) = X.det then Finsupp.single (m, X) 1 else 0

theorem det_indicator_finsupp_apply (S : mat2_zmod_p p → Prop) (k m : ℕ) (X : mat2_zmod_p p) :
    one_point_coords S k (m, X) = if k = m ∧ S X ∧ (m : ZMod p) = X.det then 1 else 0 := by
  rw [one_point_coords, Finsupp.finsetSum_apply, Finset.sum_eq_single X]
  · by_cases h : k = m
    · subst h
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · intro Y _ hY
    split_ifs <;> simp [hY]
  · simp

theorem linear_map_det_sum_identity {lam : (ℕ × mat2_zmod_p p →₀ ℚ) →ₗ[ℚ] ℚ}
    (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) (S : mat2_zmod_p p → Prop) (m : ℕ) :
    (∑ X, if S X then linear_map_coefficient_extraction lam m X else 0) = ((lam (one_point_coords S m) : ℝ) : ℂ) := by
  rw [one_point_coords, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : (m : ZMod p) = X.det
  · by_cases h' : S X <;> simp [h, h', linear_map_coefficient_extraction]
  · have := is_homogeneous_2 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    simp [h, linear_map_coefficient_extraction, this]

def mk_word (U : Sub p) (j : ℕ) : ℕ × mat2_zmod_p p →₀ ℚ :=
  if j % 2 = 0 then one_point_coords (· ∈ U) (j / 2 + 1) else one_point_coords (is_orthogonal_family U) (j / 2 + 1)
def scalar_parity_sequence (p i y j : ℕ) : ℝ := if j % 2 = 0 then q_coeff_base y (j / 2 + 1) else q_coeff_weighted p i y (j / 2 + 1)

theorem subspace_parity_finsupp_even (U : Sub p) (k : ℕ) : mk_word U (2 * k) = one_point_coords (· ∈ U) (k + 1) := by simp [mk_word]
theorem subspace_parity_finsupp_odd (U : Sub p) (k : ℕ) : mk_word U (2 * k + 1) = one_point_coords (is_orthogonal_family U) (k + 1) := by
  rw [mk_word, ite_eq_right (by omega)]; congr 1; omega
theorem scalar_parity_even (p i y k : ℕ) : scalar_parity_sequence p i y (2 * k) = q_coeff_base y (k + 1) := by simp [scalar_parity_sequence]
theorem scalar_parity_odd (p i y k : ℕ) : scalar_parity_sequence p i y (2 * k + 1) = q_coeff_weighted p i y (k + 1) := by
  rw [scalar_parity_sequence, ite_eq_right (by omega)]; congr 1; omega

theorem has_sum_parity_series {lam : (ℕ × mat2_zmod_p p →₀ ℚ) →ₗ[ℚ] ℚ}
    (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) {G : mat2_zmod_p p → ℍ → ℂ}
    (hG : eigenform_coefficient_property_def G (linear_map_coefficient_extraction lam)) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    HasSum (fun j => scalar_parity_sequence p i y j * (lam (mk_word U j) : ℝ))
      (-(lam (one_point_coords (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • one_point_coords (is_orthogonal_family U) 0) : ℝ)) := by
  obtain ⟨s, h1, h2⟩ := constraint_vector hG hi hy hU
  simp only [linear_map_det_sum_identity is_homogeneous_2] at h1 h2
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  rw [← Complex.hasSum_ofReal]
  have h := HasSum.even_add_odd (f := fun j => ((scalar_parity_sequence p i y j * (lam (mk_word U j) : ℝ) : ℝ) : ℂ))
    (by simpa only [subspace_parity_finsupp_even, scalar_parity_even, Complex.ofReal_mul] using h1)
    (by simpa only [subspace_parity_finsupp_odd, scalar_parity_odd, Complex.ofReal_mul] using h2)
  convert h using 1
  simp [q_coeff_base, q_coeff_weighted]
  ring

theorem sum_range_pair_split {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem decomposition_via_indicator_shift (hL : fourier_analytic_identities) (hT : rational_approximation_with_rational_weights) [FiniteDimensional ℚ (quotient_space p)]
    (h_matrix_identity_2 : ∀ lam : (ℕ × mat2_zmod_p p →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) →
      ∃ G, eigenform_coefficient_property_def G (linear_map_coefficient_extraction lam)) {i y : ℕ} (hi : i ≤ 4) (hy : 1 ≤ y) :
    ∃ (M : ℕ) (a b : ℕ → ℚ), p ^ 2 ≤ M ∧ a 0 = 1 ∧ b 0 = y / p ^ (4 - i) ∧ (∀ m, M < m → a m = 0 ∧ b m = 0) ∧
      (∀ m, 0 < m → m ≤ M → (q_coeff_base y m / 2 ≤ a m ∧ a m ≤ 2 * q_coeff_base y m) ∧
        q_coeff_weighted p i y m / 2 ≤ b m ∧ b m ≤ 2 * q_coeff_weighted p i y m) ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, rational_weak_modular_form F ∧ negative_index_coefficient_relation F P ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det →
          P (m, X) = (if X ∈ U then a m else 0) + if is_orthogonal_family U X then b m else 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  let I := {U : Sub p // finrank (ZMod p) U = i}
  have : Fintype I := Fintype.ofFinite _
  let mk := (weak_form_relation_submodule p ⊔ determinant_relation_submodule p).mkQ
  have hpos : ∀ j, 0 < scalar_parity_sequence p i y j := fun j => by
    unfold scalar_parity_sequence q_coeff_base q_coeff_weighted
    split_ifs <;> positivity
  obtain ⟨m₀, hm₀, ⟨M, hM⟩, w, hw, hrel⟩ := hT (I → quotient_space p)
    (fun U => mk (one_point_coords (· ∈ U.1) 0 + (y / p ^ (4 - i) : ℚ) • one_point_coords (is_orthogonal_family U.1) 0)) (fun j U => mk (mk_word U.1 j))
    (scalar_parity_sequence p i y) hpos (fun f => by
      have e : ∀ v : I → quotient_space p, (f v : ℝ) = ∑ U, (f (Pi.single U (v U)) : ℝ) := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        push_cast; rfl
      rw [e, ← Finset.sum_neg_distrib]
      conv => enter [1, j]; rw [e, Finset.mul_sum]
      refine hasSum_sum fun U _ => ?_
      have is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p,
          (f ∘ₗ LinearMap.single ℚ (fun _ : I => quotient_space p) U ∘ₗ mk) P = 0 := fun P hP => by
        have : mk P = 0 := (Submodule.Quotient.mk_eq_zero _).2 hP
        simp [this]
      obtain ⟨G, hG⟩ := h_matrix_identity_2 _ is_homogeneous_2
      exact has_sum_parity_series is_homogeneous_2 hG hi hy U.2) (2 * p ^ 2) 2 (by norm_num)
  refine ⟨M, fun m => if m = 0 then 1 else if m ≤ M then w (2 * (m - 1)) else 0,
    fun m => if m = 0 then y / p ^ (4 - i) else if m ≤ M then w (2 * (m - 1) + 1) else 0, ?_, by simp, by simp,
    fun m hm => ?_, fun m hm hmM => ?_, fun U hU => ?_⟩
  · generalize p ^ 2 = x at hm₀ ⊢
    omega
  · have h1 : m ≠ 0 := by omega
    have h2 : ¬ m ≤ M := by omega
    simp [h1, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hw (2 * k) (by omega)
    have h2 := hw (2 * k + 1) (by omega)
    have h3 := hpos (2 * k)
    have h4 := hpos (2 * k + 1)
    rw [scalar_parity_even] at h1 h3
    rw [scalar_parity_odd] at h2 h4
    simp only [Nat.succ_ne_zero, hmM, ite_true, ite_false, Nat.add_sub_cancel]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · set P : ℕ × mat2_zmod_p p →₀ ℚ := one_point_coords (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • one_point_coords (is_orthogonal_family U) 0 +
      ∑ k ∈ Finset.range M, (w (2 * k) • one_point_coords (· ∈ U) (k + 1) + w (2 * k + 1) • one_point_coords (is_orthogonal_family U) (k + 1)) with hP
    have hmem : P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p := by
      have h := congrFun hrel ⟨U, hU⟩
      rw [hM, sum_range_pair_split] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, subspace_parity_finsupp_even, subspace_parity_finsupp_odd, Pi.zero_apply] at h
      rw [← Submodule.Quotient.mk_eq_zero]
      change mk P = 0
      rw [← h, hP, map_add mk _ (Finset.sum _ _), map_sum]
      simp only [map_add, map_smul]
    have det_bound_divisibility : ∀ X : mat2_zmod_p p, (-X).det = X.det := fun X => by simp [Matrix.det_neg]
    obtain ⟨F, hF, abs_fp_eq_fp⟩ := decompose_even_coefficients_as_modular_form hL (P := P) (fun m X => by
        simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, det_indicator_finsupp_apply, det_bound_divisibility,
          sub_neg_iff, neg_mem_iff])
      (fun m X kernel_nonzero => by
        by_contra hc
        apply kernel_nonzero
        simp [hP, det_indicator_finsupp_apply, hc]) hmem
    refine ⟨F, P, hF, abs_fp_eq_fp, fun m X hX => ?_⟩
    simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, det_indicator_finsupp_apply, hX, and_true,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases m with _ | k
    · simp
    · by_cases h1 : X ∈ U <;> by_cases h2 : is_orthogonal_family U X <;> by_cases h3 : k < M <;>
        simp [h1, h2, h3, Finset.sum_add_distrib]

end
end modular_forms_core.weighted_finsupp_sum_def
