import Proofs.adelic_height_approximation
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module lattice_reduction_core
open scoped NNReal Classical

namespace frame_region_valuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem mem_radius_iff_le_one (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (n : ℤ) (D : divisor_data Ω F) (q : F) :
    q ∈ X.R n D ↔ ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P.upper_tail_sup (-(n * X.K P) - D P) q := by
  unfold Frame.R
  rw [hC.valuation_ring_membership Ω F]
  refine forall_congr' fun P => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [neg_add, sub_eq_add_neg]

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem valuation_index_congruence {P : valuation_subring_data_reduced_basis_valuation Ω F} {a a' : ℤ} {q : F} (h : a = a') : P.upper_tail_sup a q ↔ P.upper_tail_sup a' q := by
  rw [h]

theorem frame_region_single_update (hC : conjecture_bundle_reduced_basis_valuation) (h_cond_3 : has_valuation_axioms) (X : Frame Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F) (n : ℤ)
    (E : divisor_data Ω F) (q : F) :
    q ∈ X.R n (-(E + Finsupp.single x 1)) ↔ q ∈ X.R n (-E) ∧ dual_coefficient_map X n x.frame_K_of_other_place x (E x) q = 0 := by
  have hz := x.valuation_uniformizer_val hC.h_val_surjective
  obtain ⟨-, -, -, -, h5, -, -, -, h_sub_ne_zero, -⟩ := h_cond_3 Ω F X x x.frame_K_of_other_place hz
  have hx : x.upper_tail_sup (-(n * X.K x) - (-(E + Finsupp.single x 1) : divisor_data Ω F) x) q ↔
      x.upper_tail_sup (E x) (q / X.D x.frame_K_of_other_place ^ n) ∧ dual_coefficient_map X n x.frame_K_of_other_place x (E x) q = 0 := by
    rw [valuation_index_congruence (a' := (E x + 1) - n * X.K x) (by simp; ring), h_sub_ne_zero, h5, h5]
    unfold dual_coefficient_map
    constructor
    · intro h
      exact ⟨fun l hl => h l (by omega), h (E x) (by omega)⟩
    · rintro ⟨h, h'⟩ l hl
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
      · exact h l hl
      · exact h'
  rw [mem_radius_iff_le_one hC, mem_radius_iff_le_one hC]
  constructor
  · intro h
    refine ⟨fun P => ?_, (hx.mp (h x)).2⟩
    by_cases hP : P = x
    · subst hP
      rw [valuation_index_congruence (a' := E P - n * X.K P) (by simp; ring), h_sub_ne_zero]
      exact (hx.mp (h P)).1
    · have := h P
      rwa [valuation_index_congruence (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])] at this
  · rintro ⟨h, h'⟩ P
    by_cases hP : P = x
    · subst hP
      refine hx.mpr ⟨?_, h'⟩
      have := h P
      rwa [valuation_index_congruence (a' := E P - n * X.K P) (by simp; ring), h_sub_ne_zero] at this
    · have := h P
      rwa [valuation_index_congruence (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])]

theorem frame_region_monotonicity (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (n : ℤ) {E : divisor_data Ω F} (hE : 0 ≤ E) :
    X.R n (-E) ≤ X.R n 0 := by
  intro q hq
  rw [mem_radius_iff_le_one hC] at hq ⊢
  intro P
  have h1 := Finsupp.le_def.mp hE P
  exact P.val_mono_valuation_algebraic_properties_3 (by simp at h1 ⊢; omega) (hq P)

theorem linear_map_existence_for_valuation (hC : conjecture_bundle_reduced_basis_valuation) (h_cond_3 : has_valuation_axioms) (X : Frame Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F) (n i : ℤ) :
    ∃ l : F →ₗ[Ω] Ω, ∀ q, l q = dual_coefficient_map X n x.frame_K_of_other_place x i q := by
  obtain ⟨h1, h2, -⟩ := h_cond_3 Ω F X x x.frame_K_of_other_place (x.valuation_uniformizer_val hC.h_val_surjective)
  refine ⟨{ toFun := fun q => dual_coefficient_map X n x.frame_K_of_other_place x i q, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a a'
    simp only [dual_coefficient_map, add_div]
    exact h1 _ _ _
  · intro c a
    simp only [dual_coefficient_map, smul_div_assoc, RingHom.id_apply]
    exact h2 _ _ _

theorem nonvanishing_element_in_frame_region (hC : conjecture_bundle_reduced_basis_valuation) (h_cond_3 : has_valuation_axioms) (X : Frame Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F) (n : ℤ)
    (E : divisor_data Ω F) (total_coeff_degree : 2 * (genus_2 Ω F : ℤ) ≤ (n • X.K + -E).degree_2) :
    ∃ u ∈ X.R n (-E), dual_coefficient_map X n x.frame_K_of_other_place x (E x) u ≠ 0 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hnb := hC.rank_decrease Ω F (n • X.K + -E) x total_coeff_degree
  have heq : X.R n (-(E + Finsupp.single x 1)) = X.R n (-E) := by
    apply le_antisymm
    · intro q hq
      exact ((frame_region_single_update hC h_cond_3 X x n E q).mp hq).1
    · intro q hq
      exact (frame_region_single_update hC h_cond_3 X x n E q).mpr ⟨hq, kernel_nonzero q hq⟩
  have hd : n • X.K + -E - Finsupp.single x 1 = n • X.K + -(E + Finsupp.single x 1) := by
    rw [neg_add, ← add_assoc, sub_eq_add_neg]
  unfold Frame.R at heq
  rw [hd, heq] at hnb
  omega

theorem product_valuation_multiplicativity (hC : conjecture_bundle_reduced_basis_valuation) (h_cond_3 : has_valuation_axioms) (X : Frame Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F) {m : ℤ}
    {E : divisor_data Ω F} {u s : F} (hu : u ∈ X.R m (-E)) (hs : s ∈ X.R 3 0) :
    u * s ∈ X.R (m + 3) (-E) ∧
      dual_coefficient_map X (m + 3) x.frame_K_of_other_place x (E x) (u * s) = dual_coefficient_map X m x.frame_K_of_other_place x (E x) u * dual_coefficient_map X 3 x.frame_K_of_other_place x 0 s := by
  have hz := x.valuation_uniformizer_val hC.h_val_surjective
  obtain ⟨-, -, -, -, -, -, -, z_sub_x_ne_zero, h_sub_ne_zero, -⟩ := h_cond_3 Ω F X x x.frame_K_of_other_place hz
  have hD := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value x hz
  rw [mem_radius_iff_le_one hC] at hu hs
  refine ⟨?_, ?_⟩
  · rw [mem_radius_iff_le_one hC]
    intro P
    have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (hu P) (hs P)
    exact (valuation_index_congruence (by simp; ring)).mp this
  · have hu' : x.upper_tail_sup (E x) (u / X.D x.frame_K_of_other_place ^ m) :=
      (h_sub_ne_zero m (E x) u).mp ((valuation_index_congruence (by simp; ring)).mp (hu x))
    have hs' : x.upper_tail_sup 0 (s / X.D x.frame_K_of_other_place ^ (3 : ℤ)) :=
      (h_sub_ne_zero 3 0 s).mp ((valuation_index_congruence (by simp)).mp (hs x))
    have := z_sub_x_ne_zero (E x) 0 _ _ hu' hs'
    rw [add_zero, div_mul_div_comm, ← zpow_add₀ hD] at this
    exact this

theorem power_product_valuation_bound (hC : conjecture_bundle_reduced_basis_valuation) (h_cond_3 : has_valuation_axioms) (X : Frame Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F) (ν : ℤ → F → ℝ≥0)
    (hν : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, ∀ q' ∈ X.R 3 0, ν (n + 3) (q * q') ≤ ν n q * ν 3 q')
    {m : ℤ} (hm : 2 ≤ m) {E : divisor_data Ω F} (hE : 0 ≤ E) {u s : F} (hu : u ∈ X.R m (-E))
    (hs : s ∈ X.R 3 0) (j : ℕ) :
    u * s ^ j ∈ X.R (m + 3 * j) (-E) ∧
      dual_coefficient_map X (m + 3 * j) x.frame_K_of_other_place x (E x) (u * s ^ j) = dual_coefficient_map X m x.frame_K_of_other_place x (E x) u * dual_coefficient_map X 3 x.frame_K_of_other_place x 0 s ^ j ∧
      ν (m + 3 * j) (u * s ^ j) ≤ ν m u * ν 3 s ^ j := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := product_valuation_multiplicativity hC h_cond_3 X x h1 hs
    have e1 : m + 3 * ((j + 1 : ℕ) : ℤ) = m + 3 * j + 3 := by push_cast; ring
    rw [e1, pow_succ, ← mul_assoc]
    refine ⟨ceiling_quotient_formula, by rw [degree_formula_local_embedding_approximation, h2, pow_succ, mul_assoc], ?_⟩
    calc ν (m + 3 * j + 3) (u * s ^ j * s) ≤ ν (m + 3 * j) (u * s ^ j) * ν 3 s :=
          hν _ (by omega) _ (frame_region_monotonicity hC X _ hE h1) _ hs
      _ ≤ ν m u * ν 3 s ^ j * ν 3 s := mul_le_mul_of_nonneg_right h3 zero_le
      _ = ν m u * ν 3 s ^ (j + 1) := by rw [pow_succ, mul_assoc]

end frame_region_valuation

end bounded_height_framework.reduced_basis_valuation.Height
