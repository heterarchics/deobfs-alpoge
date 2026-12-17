import Proofs.height_bound_nullstellensatz
import Proofs.height_log_height_bound
set_option autoImplicit false

attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

namespace parametrization_bound_main_framework.diophantine_log_height_bounds
end parametrization_bound_main_framework.diophantine_log_height_bounds
namespace effective_nullstellensatz_2.diophantine_log_height_bounds
open parametrization_bound_main_framework parametrization_bound_main_framework.diophantine_log_height_bounds
variable [height_bound_class]
open MvPolynomial Height Matrix
open E291425 (dual_algebraic_closure_Q)
noncomputable section

theorem linear_map_preserves_reduction : effective_nullstellensatz_2.M.matrix_extension_degree_bound := by
  intro α ι V _ _ _ v φ u U hU ratio_le_sum_cross hu hφ
  classical
  have h_bound_54 : (0 : ℝ) ≤ U := by linarith
  let b := Module.Basis.ofVectorSpace carrier_type dual_algebraic_closure_Q
  let composed_polynomial_evaluation : Module.Basis.ofVectorSpaceIndex carrier_type dual_algebraic_closure_Q → ι → carrier_type := fun j l => b.repr (u l) j
  let s := Finset.univ.biUnion fun l => (b.repr (u l)).support
  have hsub : ∀ l, (b.repr (u l)).support ⊆ s := fun l j hj => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hj⟩
  have h_frobenius_defect_eq : u = ∑ j ∈ s, b j • (fun l => ((composed_polynomial_evaluation j l : carrier_type) : dual_algebraic_closure_Q)) := by
    funext l
    rw [Finset.sum_apply]
    refine (b.linearCombination_repr (u l)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (hsub l) (fun i a => a • b i) (fun j _ => zero_smul carrier_type (b j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (smul_eq_mul_cast _ _).trans (mul_comm _ _)
  obtain ⟨j, hj⟩ : ∃ j, φ (fun l => ((composed_polynomial_evaluation j l : carrier_type) : dual_algebraic_closure_Q)) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    rw [h_frobenius_defect_eq, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h j, smul_zero]
  have hwe : ∀ a, ∑ l, composed_polynomial_evaluation j l * v a l = 0 := fun a => by
    have := congrArg (fun x => b.repr x j) (hu a)
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [show u l * ((v a l : carrier_type) : dual_algebraic_closure_Q) = v a l • u l by rw [smul_eq_mul_cast, mul_comm],
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [composed_polynomial_evaluation]
    ring
  have hws : ∀ l, u l = 0 → composed_polynomial_evaluation j l = 0 := fun l hl => by
    simp only [composed_polynomial_evaluation, hl, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hsplit : ∀ f : ι → carrier_type, (∀ l, u l = 0 → f l = 0) → ∑ l : {l // u l ≠ 0}, f l.1 = ∑ l, f l :=
    fun f hf => by
      have h0 : ∑ l : {x // ¬ u x ≠ 0}, f l.1 = 0 := Finset.sum_eq_zero fun l _ => hf l.1 (not_not.1 l.2)
      have := Fintype.sum_subtype_add_sum_subtype (fun l => u l ≠ 0) f
      rw [h0, add_zero] at this
      exact this
  let N : Submodule carrier_type (ι → dual_algebraic_closure_Q) := (LinearMap.ker φ).restrictScalars carrier_type
  let E : ({l // u l ≠ 0} → carrier_type) →ₗ[carrier_type] (ι → dual_algebraic_closure_Q) :=
    { toFun := fun x l => if h : u l ≠ 0 then ((x ⟨l, h⟩ : carrier_type) : dual_algebraic_closure_Q) else 0
      map_add' := fun x y => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h]
      map_smul' := fun c x => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h, smul_eq_mul_cast] }
  let φ' := N.mkQ ∘ₗ E
  have hφ' : ∀ x, φ' x ≠ 0 ↔ φ (E x) ≠ 0 := fun x => by
    simp only [φ', N, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, ne_eq,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, LinearMap.mem_ker]
  let R : α → {l // u l ≠ 0} → carrier_type := fun a l => v a l.1
  have hR : ∀ a, height_chain_conjectures.log_house (R a) ≤ (Fintype.card ι : ℝ) * U := fun a => by
    refine (div_le_div_of_nonneg_right (logHeight_le_sum_logHeight1 _) empty_columns_is_zero.le).trans ?_
    rw [Finset.sum_div]
    calc ∑ l, logHeight₁ (R a l) / Module.finrank ℚ carrier_type ≤ ∑ _l : {l // u l ≠ 0}, U :=
          Finset.sum_le_sum fun l _ => by rw [← log_height_pair_eq_logHeight1]; exact ratio_le_sum_cross a l.1
      _ = Fintype.card {l // u l ≠ 0} * U := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι * U := mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _) h_bound_54
  have hE : E (fun l => composed_polynomial_evaluation j l.1) = fun l => ((composed_polynomial_evaluation j l : carrier_type) : dual_algebraic_closure_Q) := by
    funext l
    change (if h : u l ≠ 0 then ((composed_polynomial_evaluation j l : carrier_type) : dual_algebraic_closure_Q) else 0) = _
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), hws l h, ZeroMemClass.coe_zero]
    · rw [dif_pos h]
  obtain ⟨y, hy0, hy1, hy2⟩ := height_chain_conjectures.small R (mul_nonneg (Nat.cast_nonneg _) h_bound_54) hR φ'
    ⟨fun l => composed_polynomial_evaluation j l.1, by rw [hφ', hE]; exact hj, fun a => by
      simp only [dotProduct, R]
      have hs := hsplit (fun l => v a l * composed_polynomial_evaluation j l) (fun l hl => by simp [hws l hl])
      try simp only at hs
      rw [hs, ← hwe a]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _⟩
  have y_ne_zero : y ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  obtain ⟨m, hm⟩ := Function.ne_iff.1 y_ne_zero
  replace hm : y m ≠ 0 := by simpa using hm
  have hcs : (Fintype.card {l // u l ≠ 0} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le _
  have hT : ((2 * Fintype.card ι * Fintype.card ι : ℕ) : ℝ) ≤ (hilbert_function_degree_bounds.T 10 (Fintype.card ι) : ℕ) := by
    exact_mod_cast double_n_squared_le_T10 _
  push_cast at hT
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : height_chain_conjectures.log_house y ≤ (hilbert_function_degree_bounds.T 10 (Fintype.card ι) : ℕ) * U := by
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have decomp_vanishing : (0 : ℝ) ≤ Fintype.card {l // u l ≠ 0} := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcs (mul_nonneg quadratic_form_real_part_nonnegativity h_bound_54)
    have e2 : (Fintype.card {l // u l ≠ 0} : ℝ) ^ 2 ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    have phi_preserves_sum_condition : (Fintype.card ι : ℝ) * Fintype.card ι ≤ Fintype.card ι * Fintype.card ι * U :=
      le_mul_of_one_le_right (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity) hU
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right hT h_bound_54
    nlinarith
  refine ⟨fun l => if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0, ?_, fun a => ?_, ?_, fun l hl => ?_⟩
  · intro l
    dsimp only
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), log_height_pair_eq_logHeight1, logHeight₁_zero, zero_div]
      exact mul_nonneg (Nat.cast_nonneg _) h_bound_54
    · rw [dif_pos h]
      exact (log_height_division_bound y _ _).trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  · have hs := hsplit (fun l => (if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0) * v a l)
      (fun l hl => by simp [hl])
    try simp only at hs
    dsimp only
    rw [← hs]
    have h1 := hy1 a
    simp only [dotProduct, R] at h1
    calc ∑ l : {l // u l ≠ 0}, (if h : u l.1 ≠ 0 then y ⟨l.1, h⟩ / y m else 0) * v a l.1
          = ∑ l : {l // u l ≠ 0}, (v a l.1 * y l) / y m :=
            Finset.sum_congr rfl fun l _ => by rw [dif_pos l.2, Subtype.coe_eta]; ring
      _ = (∑ l : {l // u l ≠ 0}, v a l.1 * y l) / y m := (Finset.sum_div _ _ _).symm
      _ = 0 := by rw [h1, zero_div]
  · have h_k_exists_2 : (fun l => (((if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0 : carrier_type)) : dual_algebraic_closure_Q)) =
        ((y m : carrier_type) : dual_algebraic_closure_Q)⁻¹ • E y := by
      funext l
      rcases eq_or_ne (u l) 0 with h | h
      · change _ = ((y m : carrier_type) : dual_algebraic_closure_Q)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : carrier_type) : dual_algebraic_closure_Q) else 0)
        rw [dif_neg (not_not.2 h), dif_neg (not_not.2 h), ZeroMemClass.coe_zero, mul_zero]
      · change _ = ((y m : carrier_type) : dual_algebraic_closure_Q)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : carrier_type) : dual_algebraic_closure_Q) else 0)
        rw [dif_pos h, dif_pos h, division_cast_commutes, div_eq_inv_mul]
    rw [h_k_exists_2, map_smul]
    exact smul_ne_zero (inv_ne_zero (cast_ne_zero_2 hm)) ((hφ' y).1 hy0)
  · simp [hl]

end
end effective_nullstellensatz_2.diophantine_log_height_bounds

