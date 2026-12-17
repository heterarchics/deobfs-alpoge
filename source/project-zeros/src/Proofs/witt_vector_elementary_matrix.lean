module

public import Proofs.witt_vector_scalar_property
public import Proofs.elementary_row_addition_det
public import Proofs.unit_det_padic_equality
public import Proofs.teichmuller_diagonal_witt
public import Proofs.teichmuller_diagonal_matrix
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.probabilistic_independence
public import Proofs.independent_family_props

@[expose] public section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (corner_distance_structure units_to_order_iso_sub filtration_pair)

namespace elementary_matrix_witt_vector

variable {p : ℕ} [Fact p.Prime]

open elementary_row_addition

theorem elementary_matrix_zero_power_is_one {σ : Type} [DecidableEq σ] (α γ : σ) : elementary_row_addition_matrix α γ (0 : witt_vector_over_Zp p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_row_addition_matrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [elementary_row_addition_matrix, Matrix.updateRow_ne hk]

theorem elementary_matrix_commute_teichmuller {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) *
        elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [elementary_row_addition_matrix, h, mul_comm]
    · simp [elementary_row_addition_matrix, Pi.single_apply, hl, h]
  · simp [elementary_row_addition_matrix, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem elementary_matrix_int_cast_compat {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (elementary_row_addition_matrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → witt_vector_over_Zp p) = elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_row_addition_matrix, Pi.single_apply]
  · simp [elementary_row_addition_matrix, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem elementary_matrix_update_zmod {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → product_finite_type → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((elementary_row_addition_matrix α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [elementary_row_addition_matrix, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [elementary_row_addition_matrix, Matrix.one_apply, hk]

theorem update_preserves_linear_independence_elementary_matrix_witt_vector {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → product_finite_type → ZMod q}
    (hE : uniform_random_variable fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    uniform_random_variable fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (probabilistic_independence_bounds.equiv_is_valid f)

end elementary_matrix_witt_vector

open elementary_matrix_witt_vector elementary_row_addition in
theorem witt_vector_main_theorem_witt_vector_teichmuller_main_properties : elementary_matrix_witt_vector := by
  intro lim h_intro_14 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t kernel_nonzero_2 hE h_pos_zero_two
  show ξ E (elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : witt_vector_over_Zp p, matrix_linear_independent (elementary_row_addition_matrix α γ c) := fun c =>
    unit_det_p_adic_equality.unit_det_implies _ (by rw [elementary_row_addition_det_eq_one kernel_nonzero_2]; exact isUnit_one)
  have hU := update_preserves_linear_independence_elementary_matrix_witt_vector hE kernel_nonzero_2 ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := elementary_matrix_update_zmod (p := p) kernel_nonzero_2 i E
  have int : ξ E (elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → product_finite_type → ZMod (p ^ n) => uniform_random_variable fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (elementary_row_addition_matrix α γ ((p : ℤ) ^ i)) 1 a hE hU' (unit_det_p_adic_equality.unit_det_implies 1 (by simp))
    have e : 1 * (elementary_row_addition_matrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → witt_vector_over_Zp p) = elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i) := by
      rw [Matrix.one_mul, elementary_matrix_int_cast_compat]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.rel_update E a α γ i 1 kernel_nonzero_2 hE h_pos_zero_two)
  by_cases ht : t = 0
  · subst ht
    have e : elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, elementary_matrix_zero_power_is_one]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ := Units.mk0 t ht
  have unit_type_decidable : WittVector.teichmuller p t = WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := rfl
  have diag : ∀ E' : σ → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))) a = ζ E' a := by
    intro E' h_k_exists_2
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) γ u) h_k_exists_2
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) γ u k : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := h_intro_14 lim p W n ζ ξ κ hn hp hex hR hT _ a (preserves_diagonal_teichmuller.teichmuller_diagonal_det_is_unit γ u) diag E _ hE
    (frame ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) *
      elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i * WittVector.teichmuller p (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) =
      teichmuller_column_update_algebraic_number_theory_minkowski_2 γ u (elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i)) := by
    rw [← elementary_matrix_commute_teichmuller kernel_nonzero_2 i u, preserves_diagonal_teichmuller.matrix_mul_diagonal_teichmuller_eq_update]
  obtain ⟨N, keep, tor⟩ := hR.normalized_transfer_map E γ hE
  have h := tor (elementary_row_addition_matrix α γ ((p : witt_vector_over_Zp p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [unit_type_decidable]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| teichmuller_diagonal_matrix.teichmuller_torsion_fixed_point lim N (keep a) _ h

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
