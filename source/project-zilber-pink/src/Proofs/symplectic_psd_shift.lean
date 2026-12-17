import Proofs.lie_algebra_trace_bounds
import Proofs.matrix_action_entry_bounds
import Proofs.rational_to_real_matrix

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {t : matrix_over g ℝ} {τ τ' : triplet_structure g}

def differential_matrix_data (ε : ℝ) (t : matrix_over g ℝ) : Prop := 0 < ε ∧ (-(J (Fin g) ℝ * t) - ε • 1).PosSemidef
def commuting_pair_with_t (t : matrix_over g ℝ) (τ : triplet_structure g) : Prop := τ ∈ symm_implies g ∧ cast_to_complex τ * t = t * cast_to_complex τ

theorem top_level_sigma_equals_base {A B : matrix_over g ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (Y : matrix_over g ℝ) :
    0 ≤ (Yᵀ * A * Y * B).trace ∧ (A.PosDef → (Yᵀ * A * Y * B).trace = 0 → Y = 0) := by
  obtain ⟨R, rfl⟩ := rational_to_real_matrix_lie_algebra.posdef_matrix_cholesky B hB
  rw [show (Yᵀ * A * Y * (Rᵀ * R)).trace = ((Y * Rᵀ)ᵀ * A * (Y * Rᵀ)).trace by
    rw [← mul_assoc, trace_mul_comm, transpose_mul, transpose_transpose]; simp only [mul_assoc]]
  exact ⟨(hA.conjTranspose_mul_mul_same (Y * Rᵀ)).trace_nonneg, fun h e => hB.isUnit.mul_right_cancel (by
    rw [← mul_assoc, trace_zero_implies_zero_for_posdef h e, zero_mul, zero_mul])⟩

theorem swap_parity_below_bound (A : matrix_over g ℝ) (ε : ℝ) : (J (Fin g) ℝ)ᴴ * (-(J (Fin g) ℝ * A) - ε • 1) * J (Fin g) ℝ = -(A * J (Fin g) ℝ) - ε • 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, J_transpose]
  simp [mul_sub, add_mul, ← mul_assoc, J_squared, sub_eq_add_neg, mul_add]

theorem posdef_swap_J_sides {A : matrix_over g ℝ} (h : (-(J (Fin g) ℝ * A)).PosDef) : (-(A * J (Fin g) ℝ)).PosDef := by
  have := swap_parity_below_bound A 0
  simp only [zero_smul, sub_zero] at this
  exact this ▸ h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)))

theorem differential_matrix_data.to_nat_primrec {ε : ℝ} (h : differential_matrix_data ε t) : (-(J (Fin g) ℝ * t)).PosDef := by
  simpa using PosDef.posSemidef_add h.2 (PosDef.one.smul h.1)

theorem differential_matrix_data.closure_transfer_across_spans {ε : ℝ} (h : differential_matrix_data ε t) : anti_commutes_with_J t := by
  have := h.to_nat_primrec.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg] at this
  rw [anti_commutes_with_J, this, neg_add_cancel]

theorem affine_set {A : matrix_over g ℝ} (hs : Aᵀ = A) {a ε : ℝ} (h : ∀ i j, |A i j| ≤ a) (hε : Fintype.card (fin_g_coproduct g) * a ≤ ε) :
    (A + ε • 1).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [IsHermitian, hs], fun x => ?_⟩
  have h1 : ∑ i, ∑ j, -(a / 2 * (x i * x i) + a / 2 * (x j * x j)) ≤ x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (mul_self_nonneg (x i + x j)),
      mul_nonneg (sub_nonneg.2 this.2) (mul_self_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show x ⬝ᵥ x = ∑ i, x i * x i from rfl]
  linarith [mul_le_mul_of_nonneg_right hε h2]

theorem j_filtration_decreasing {A : matrix_over g ℝ} {a : ℝ} (h : ∀ i j, |A i j| ≤ a) (i j) : |(J (Fin g) ℝ * A) i j| ≤ a ∧ |(A * J (Fin g) ℝ) i j| ≤ a := by
  constructor
  · rcases i with i | i <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _
  · rcases j with j | j <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _

theorem differential_matrix_data.add {ε δ a : ℝ} (h : differential_matrix_data (ε + δ) t) (h0 : 0 < ε) {u : matrix_over g ℝ} (hu : anti_commutes_with_J u) (ha : ∀ i j, |u i j| ≤ a)
    (hδ : Fintype.card (fin_g_coproduct g) * a ≤ δ) : differential_matrix_data ε (t + u) := by
  refine ⟨h0, ?_⟩
  convert h.2.add (affine_set (A := -(J (Fin g) ℝ * u)) (by
    rw [transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg, eq_neg_of_add_eq_zero_left hu])
    (fun i j => (abs_neg _).trans_le (j_filtration_decreasing ha i j).1) hδ) using 1
  rw [mul_add]
  module

theorem differential_matrix_data.conv {ε δ a b : ℝ} {u : matrix_over g ℝ} (h : differential_matrix_data ε t) (h' : differential_matrix_data δ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < a + b) :
    differential_matrix_data (a * ε + b * δ) (a • t + b • u) := by
  refine ⟨by nlinarith [h.1, h'.1, mul_nonneg ha h.1.le, mul_nonneg hb h'.1.le, mul_pos e (mul_pos h.1 h'.1),
    mul_nonneg ha (mul_self_nonneg ε), mul_nonneg hb (mul_self_nonneg δ)], ?_⟩
  convert (h.2.smul ha).add (h'.2.smul hb) using 1
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  module

theorem phi_galois_inverse {α : Type} [TopologicalSpace α] {a b : α → Matrix (Fin g) (Fin g) ℝ} (ha : Continuous a)
    (hb : Continuous b) {x : α} (u : IsUnit (b x).det) :
    ContinuousAt (fun x => (a x * (b x)⁻¹).map ofReal + I • (b x)⁻¹.map ofReal) x := by
  have c1 : ContinuousAt (fun x => (b x)⁻¹) x :=
    (continuousAt_matrix_inv (b x) (NormedRing.inverse_continuousAt u.unit)).comp hb.continuousAt
  have c2 : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map ofReal := continuous_id.matrix_map continuous_ofReal
  exact (c2.continuousAt.comp (ha.continuousAt.mul c1)).add ((c2.continuousAt.comp c1).const_smul I)

variable (h1 : inverse_sq_list)
include h1

theorem tau_matrix_satisfies_shift (h : τ ∈ symm_implies g) {a c : ℝ} (ha : ∀ i j, |cast_to_complex τ i j| ≤ a) (c0 : 0 < c)
    (hc : Fintype.card (fin_g_coproduct g) * a ≤ c) : differential_matrix_data c⁻¹ (cast_to_complex τ) := by
  obtain ⟨delta_x_expansion_sum, -, h_main_implication, -⟩ := (h1 g).1 τ h
  have p := posdef_swap_J_sides h_main_implication
  have s : (cast_to_complex τ * J (Fin g) ℝ)ᵀ = cast_to_complex τ * J (Fin g) ℝ := neg_injective p.1.eq
  have e : neg_j_times_tau τ * (cast_to_complex τ * J (Fin g) ℝ) = -1 := by
    rw [neg_j_times_tau]; linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ - J (Fin g) ℝ * delta_x_expansion_sum * J (Fin g) ℝ
  have e' : cast_to_complex τ * J (Fin g) ℝ * neg_j_times_tau τ = -1 := by rw [mul_assoc, jacobian_mul_eq, delta_x_expansion_sum]
  refine ⟨inv_pos.2 c0, ?_⟩
  convert ((p.posSemidef.conjTranspose_mul_mul_same (neg_j_times_tau τ - c⁻¹ • 1)).add
    ((affine_set s (fun i j => (j_filtration_decreasing ha i j).2) hc).smul (mul_self_nonneg c⁻¹))) using 1
  rw [conjTranspose_sub, h_main_implication.1.eq, conjTranspose_smul, conjTranspose_one, star_trivial, ← neg_j_times_tau]
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, e, e', smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul, inv_mul_cancel_right₀ c0.ne']
  module

theorem commutation_extends_to_A {ε : ℝ} (h : differential_matrix_data ε t) (f : commuting_pair_with_t t τ) {A : matrix_over g ℝ} (hA : A * t = t * A) : cast_to_complex τ * A = A * cast_to_complex τ := by
  obtain ⟨delta_x_expansion_sum, -, h_main_implication, -⟩ := (h1 g).1 τ f.1
  have a := top_level_sigma_equals_base h.to_nat_primrec.posSemidef (posdef_swap_J_sides h_main_implication) (cast_to_complex τ * A - A * cast_to_complex τ)
  have b := top_level_sigma_equals_base h_main_implication.posSemidef (posdef_swap_J_sides h.to_nat_primrec) (cast_to_complex τ * A - A * cast_to_complex τ)
  refine sub_eq_zero.1 (a.2 h.to_nat_primrec (le_antisymm (le_of_le_of_eq (le_add_of_nonneg_right b.1) ?_) a.1))
  rw [← trace_add, neg_j_times_tau, ← trace_zero (fin_g_coproduct g) ℝ]
  generalize (cast_to_complex τ * A - A * cast_to_complex τ)ᵀ = Z
  congr 1
  linear_combination (norm := noncomm_ring) Z * J (Fin g) ℝ * (delta_x_expansion_sum * A * t - t * A * delta_x_expansion_sum - hA - f.2 * A * cast_to_complex τ -
    cast_to_complex τ * hA * cast_to_complex τ - cast_to_complex τ * A * f.2) * J (Fin g) ℝ

theorem tau_uniqueness_by_commutation (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g) (k : cast_to_complex τ * cast_to_complex τ' = cast_to_complex τ' * cast_to_complex τ) : τ' = τ := by
  obtain ⟨delta_x_expansion_sum, -, delta_eq_difference, -⟩ := (h1 g).1 τ h
  obtain ⟨h_main_implication, -, commutator_prop_imp, -⟩ := (h1 g).1 τ' h'
  refine (h1 g).2.1 h' h ((delta_eq_difference.add commutator_prop_imp).isUnit.mul_left_cancel ?_)
  rw [neg_j_times_tau, neg_j_times_tau]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (delta_x_expansion_sum - h_main_implication - k)

theorem iterate_subset_prev (ht : anti_commutes_with_J t) (f : commuting_pair_with_t t τ) : 2 * |(cast_to_complex τ * t).trace| ≤ Fintype.card (fin_g_coproduct g) - (t * t).trace := by
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication, -⟩ := (h1 g).1 τ f.1
  have k : ∀ u : matrix_over g ℝ, anti_commutes_with_J u → cast_to_complex τ * u = u * cast_to_complex τ → 2 * (cast_to_complex τ * u).trace ≤ Fintype.card (fin_g_coproduct g) - (u * u).trace :=
    fun u (hu : _ = _) e => by
      have := (top_level_sigma_equals_base h_main_implication.posSemidef (posdef_swap_J_sides h_main_implication) (cast_to_complex τ + u)).1
      rw [anti_commutes_with_J] at delta_eq_difference
      rw [show (cast_to_complex τ + u)ᵀ * neg_j_times_tau τ * (cast_to_complex τ + u) * -(cast_to_complex τ * J (Fin g) ℝ) = J (Fin g) ℝ * (cast_to_complex τ * u + cast_to_complex τ * u - 1 + u * u) * J (Fin g) ℝ by
        rw [neg_j_times_tau, transpose_add]
        linear_combination (norm := noncomm_ring) (delta_eq_difference + hu) * cast_to_complex τ * (cast_to_complex τ + u) * cast_to_complex τ * J (Fin g) ℝ +
          J (Fin g) ℝ * (delta_x_expansion_sum - e - (cast_to_complex τ + u) * (delta_x_expansion_sum * cast_to_complex τ + e * cast_to_complex τ + u * delta_x_expansion_sum)) * J (Fin g) ℝ,
        trace_mul_comm, ← mul_assoc, J_squared] at this
      simp only [neg_mul, one_mul, trace_neg, trace_add, trace_sub, trace_one] at this
      linarith
  have a := k t ht f.2
  have b := k (-t) (by rw [anti_commutes_with_J, transpose_neg, neg_mul, mul_neg, ← neg_add, show _ = _ from ht, neg_zero]) (by simp [f.2])
  simp only [mul_neg, neg_mul, neg_neg, trace_neg] at b
  cases abs_cases (cast_to_complex τ * t).trace <;> linarith

theorem differential_matrix_data.transpose_2 {ε : ℝ} (h : differential_matrix_data ε t) (f : τ ∈ symm_implies g) : ε * (neg_j_times_tau τ).trace ≤ (-(t * cast_to_complex τ)).trace := by
  have := (top_level_sigma_equals_base (swap_parity_below_bound t ε ▸ h.2.conjTranspose_mul_mul_same _) ((h1 g).1 τ f).2.2.1 1).1
  rwa [transpose_one, one_mul, mul_one, sub_mul, neg_mul, mul_assoc, jacobian_mul_eq, smul_mul_assoc, one_mul, trace_sub,
    trace_smul, sub_nonneg] at this

theorem differential_matrix_data.extract_witness_from_existential_bounded_field_degree_framework {ε : ℝ} (h : differential_matrix_data ε t) (f : commuting_pair_with_t t τ) :
    2 * (ε * (neg_j_times_tau τ).trace) ≤ Fintype.card (fin_g_coproduct g) - (t * t).trace := by
  have := h.transpose_2 h1 f.1
  rw [← f.2, trace_neg] at this
  linarith [iterate_subset_prev h1 h.closure_transfer_across_spans f, neg_abs_le (cast_to_complex τ * t).trace]

theorem annihilator_is_zero (b : ℝ) : IsCompact {τ ∈ symm_implies g | (neg_j_times_tau τ).trace ≤ b} := by
  let K : Set (matrix_over g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧ J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ Q.trace ≤ b}
  have hK : IsCompact K := (isCompact_Icc (a := -b) (b := b)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const)))
    fun Q hQ i j => abs_le.1 ((trace_bound_entries (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2)
  have k : ∀ Q ∈ K, ∃ τ ∈ symm_implies g, neg_j_times_tau τ = Q := fun Q hQ =>
    (exists_tau_matching_JQ (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1).imp fun τ h =>
      ⟨h.1, by simp [neg_j_times_tau, h.2, ← mul_assoc, J_squared]⟩
  let y : matrix_over g ℝ → Matrix (Fin g) (Fin g) ℝ := fun Q => (J (Fin g) ℝ * Q).toBlocks₂₁⁻¹
  let φ : matrix_over g ℝ × Matrix (Fin g) (Fin g) ℝ → triplet_structure g := fun p =>
    ((J (Fin g) ℝ * p.1).toBlocks₁₁ * p.2).map ofReal + I • p.2.map ofReal
  have u : ∀ τ ∈ symm_implies g, IsUnit (τ.map im).det := fun τ h => (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have e : ∀ τ ∈ symm_implies g, φ (neg_j_times_tau τ, y (neg_j_times_tau τ)) = τ := fun τ h => by
    simp only [φ, y, jacobian_mul_eq, cast_to_complex, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ (u τ h),
      nonsing_inv_mul_cancel_right _ _ (u τ h)]
    ext i j
    simp [mul_comm I]
  have c : ∀ a b : Fin g → fin_g_coproduct g, Continuous fun Q : matrix_over g ℝ => (J (Fin g) ℝ * Q).submatrix a b := fun a b => by fun_prop
  convert hK.image_of_continuousOn (f := fun Q => φ (Q, y Q)) fun Q hQ => ContinuousAt.continuousWithinAt ?_
  · ext τ
    refine ⟨fun h => ⟨_, ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ h.1).2.2.1.posSemidef,
      by rw [jacobian_mul_eq, ((h1 g).1 τ h.1).1], h.2⟩, e τ h.1⟩, ?_⟩
    rintro ⟨Q, hQ, rfl⟩
    obtain ⟨τ, h, rfl⟩ := k Q hQ
    simp only [e τ h]
    exact ⟨h, hQ.2.2⟩
  · obtain ⟨τ, h, rfl⟩ := k Q hQ
    have c1 : Continuous fun Q : matrix_over g ℝ => (J (Fin g) ℝ * Q).toBlocks₁₁ := c .inl .inl
    have c2 : Continuous fun Q : matrix_over g ℝ => (J (Fin g) ℝ * Q).toBlocks₂₁ := c .inr .inl
    refine phi_galois_inverse c1 c2 ?_
    rw [jacobian_mul_eq, cast_to_complex, toBlocks_fromBlocks₂₁]
    exact isUnit_nonsing_inv_det _ (u τ h)

theorem membership_iff_equation (h : τ ∈ symm_implies g) : commuting_pair_with_t t τ ↔ tau_matrix τ * t.map ofReal * extract_row_from_torus τ = 0 := by
  obtain ⟨-, delta_eq_difference, -, -, h_exponential_bound⟩ := (h1 g).1 τ h
  have a : (cast_to_complex τ).map ofReal * extract_row_from_torus τ = I • extract_row_from_torus τ := (h_exponential_bound _).2 rfl
  have mm : ∀ A B : matrix_over g ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal := fun A B =>
    Matrix.map_mul (f := ofRealHom)
  refine ⟨fun f => ?_, fun e => ⟨h, ?_⟩⟩
  · have b : tau_matrix τ = (extract_row_from_torus τ)ᵀ * (J (Fin g) ℝ).map ofReal := by
      rw [show (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ from Matrix.map_J _ ofRealHom]
      simp [tau_matrix, extract_row_from_torus, J, transpose_fromRows, h.1.eq, fromCols_mul_fromBlocks]
    have c : tau_matrix τ * (cast_to_complex τ).map ofReal = -I • tau_matrix τ := by
      rw [b, Matrix.mul_assoc, ← mm, eq_neg_of_add_eq_zero_right delta_eq_difference, Matrix.map_neg _ ofReal_neg, mm, Matrix.mul_neg,
        ← Matrix.mul_assoc, transpose_map, ← transpose_mul, a, transpose_smul, Matrix.smul_mul, neg_smul]
    have := congrArg (fun A : matrix_over g ℝ => tau_matrix τ * A.map ofReal * extract_row_from_torus τ) f.2
    simp only [mm, ← Matrix.mul_assoc, c] at this
    rw [Matrix.mul_assoc _ ((cast_to_complex τ).map ofReal), a, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, neg_smul,
      neg_eq_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
    exact this.resolve_left (by simp)
  · rw [Matrix.mul_assoc, ← fromRows_toRows (_ * extract_row_from_torus τ), tau_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at e
    have b : t.map ofReal * extract_row_from_torus τ = extract_row_from_torus τ * (t.map ofReal * extract_row_from_torus τ).toRows₂ := by
      nth_rw 2 [extract_row_from_torus]
      rw [fromRows_mul, ← e, Matrix.one_mul, fromRows_toRows]
    refine sub_eq_zero.1 (add_eq_left.1 ((h_exponential_bound _).1 (show _ * extract_row_from_torus τ = I • extract_row_from_torus τ from ?_)))
    rw [Matrix.map_add _ ofReal_add, Matrix.map_sub _ ofReal_sub, mm, mm, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, a, Matrix.mul_smul, b, ← Matrix.mul_assoc, a, Matrix.smul_mul, sub_self,
      add_zero]

theorem trace_nonneg_under_anticommutation (reduction_coordinate_height_dichotomy : block_matrix_decomposition_2) (h7 : transfer_data_structure_lie_adjugation_intertwining) (z_sub_x_ne_zero : saturation_subalgebra) {𝔫 : Lie g} {τ : triplet_structure g} (h : compatible_tau_lie 𝔫 τ)
    (hm : ∀ τ' ∈ shifted_set 𝔫 τ, (-(t * cast_to_complex τ)).trace ≤ (-(t * cast_to_complex τ')).trace) {Y : matrix_over g ℝ} (hY : Y ∈ real_span_lie 𝔫)
    (ha : cast_to_complex τ * Y + Y * cast_to_complex τ = 0) : 0 ≤ (t * (cast_to_complex τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, a_le_t_minus_invR_times_J_with_Q⟩ := reduction_coordinate_height_dichotomy g τ h.1
  obtain ⟨-, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := bound_iterated Y ha (h_element_is_nilpotent h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ p_adic_norm_bound τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp a_le_t_minus_invR_times_J_with_Q fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have abs_le_one_cases := ge_of_tendsto (((by fun_prop : Continuous fun A : matrix_over g ℝ =>
    (t * (cast_to_complex τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr height_zero_real
    have d1 := hm _ ((z_sub_x_ne_zero g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((card_le_two_pow_T 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (k_leq_R_bound _ hr).1
    rw [show real_part_scaled_conjugate τ ((r : ℂ) • s) = r • Y by
      rw [← s2, real_part_scaled_conjugate, real_part_scaled_conjugate, evaluated_family_in_kernel, evaluated_family_in_kernel, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [Function.comp_apply] at d1 ⊢
    generalize cast_to_complex (inverse_cayley_shift τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = cast_to_complex τ - r • (cast_to_complex τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) height_zero_real)
  rw [mul_add, trace_add] at abs_le_one_cases
  linarith

theorem existence_of_satisfying_element (h5 : gram_matrix_determinant) (reduction_coordinate_height_dichotomy : block_matrix_decomposition_2) (h7 : transfer_data_structure_lie_adjugation_intertwining) (z_sub_x_ne_zero : saturation_subalgebra) (h_sub_ne_zero : galois_gl_finite_fiber) {𝔫 : Lie g} (h : compatible_tau_lie 𝔫 τ) {ε : ℝ}
    (c : differential_matrix_data ε t) (ht : t ∈ real_span_lie 𝔫) : ∃ τ₁ ∈ shifted_set 𝔫 τ, commuting_pair_with_t t τ₁ := by
  have K := annihilator_is_zero (g := g) h1 ((-(t * cast_to_complex τ)).trace / ε)
  have cc := (h1 g).2.2.1.mono (Set.sep_subset _ fun τ' => (neg_j_times_tau τ').trace ≤ (-(t * cast_to_complex τ)).trace / ε)
  have hm : ∀ τ' ∈ symm_implies g, (-(t * cast_to_complex τ')).trace ≤ (-(t * cast_to_complex τ)).trace → (neg_j_times_tau τ').trace ≤ _ := fun τ' a b =>
    (le_div_iff₀' c.1).2 ((c.transpose_2 h1 a).trans b)
  obtain ⟨τ₁, m1, m0⟩ := (K.of_isClosed_subset (cc.preimage_isClosed_of_isClosed K.isClosed
    ((real_span_lie 𝔫).closed_of_finiteDimensional.preimage (continuous_sub_right (cast_to_complex τ)))) Set.inter_subset_left).exists_isMinOn
    ⟨τ, ⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩ (f := fun τ => (-(t * cast_to_complex τ)).trace)
    ((by fun_prop : Continuous fun A : matrix_over g ℝ => (-(t * A)).trace).comp_continuousOn (cc.mono Set.inter_subset_left))
  have double_poly_map : ∀ τ' ∈ shifted_set 𝔫 τ, (-(t * cast_to_complex τ₁)).trace ≤ (-(t * cast_to_complex τ')).trace := fun τ' h' => (le_total _ _).elim
    (fun a => m0 ⟨⟨h'.1, hm τ' h'.1 a⟩, h'.2⟩) (le_trans (m0 ⟨⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩))
  obtain ⟨n1, e, -⟩ := (h_sub_ne_zero g 𝔫 τ h).2.1 τ₁ ⟨m1.1.1, m1.2⟩
  rw [← e] at double_poly_map
  obtain ⟨delta_x_expansion_sum, -⟩ := (h1 g).1 τ₁ n1.1
  have analytic : ∀ B, cast_to_complex τ₁ * (cast_to_complex τ₁ * B - B * cast_to_complex τ₁) + (cast_to_complex τ₁ * B - B * cast_to_complex τ₁) * cast_to_complex τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) delta_x_expansion_sum * B - B * delta_x_expansion_sum
  have matrix_left_inverse : ∀ Y ∈ real_span_lie 𝔫, cast_to_complex τ₁ * Y + Y * cast_to_complex τ₁ = 0 → (t * Y).trace = 0 := fun Y hY ha => by
    have e : cast_to_complex τ₁ * (cast_to_complex τ₁ * Y - Y * cast_to_complex τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) delta_x_expansion_sum * (Y + Y) - cast_to_complex τ₁ * ha
    have c1 := trace_nonneg_under_anticommutation h1 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero n1 double_poly_map (commutator_in_span_toR n1 hY) (analytic Y)
    have c2 := trace_nonneg_under_anticommutation h1 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero n1 double_poly_map (neg_mem (commutator_in_span_toR n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, analytic, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith

  exact ⟨τ₁, ⟨m1.1.1, m1.2⟩, n1.1, (sub_eq_zero.1 ((h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (commutator_in_span_toR n1 ht))
    fun Z one_point_weighted_sum_probabilistic_independence_bounds => by rw [trace_jacobi_identity, matrix_left_inverse _ (commutator_in_span_toR n1 one_point_weighted_sum_probabilistic_independence_bounds) (analytic Z)])).symm⟩

end matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
