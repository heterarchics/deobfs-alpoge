module
public import Proofs.dual_height_implication
import Proofs.valuation_comap_dual_place

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal

variable {F Ω : Type} [Field F] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Ω] {g : ℕ}

namespace determinant_valuation_transfer

theorem determinant_scales_by_scalar {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    eval_2 L ψ T = ψ • eval_2 L 1 T := by
  simp [eval_2, smul_smul]

theorem determinant_negation {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    eval_2 L (-ψ) T = -eval_2 L ψ T := by
  simp [eval_2, neg_smul]

theorem strong_implies_weak {s : ultrametric_data} {w : Valuation Ω ℝ≥0} (h : dual_place_compatibility s w) : valuation_extends_value_group s w := by
  classical
  refine ⟨h.const, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨K, π, h₁, -, -, -, h₅⟩ := h.level {y}
  obtain ⟨n, hn⟩ := h₅ y (h₁ (by simp)) hy
  exact ⟨π ^ n, by rw [hn, map_zpow₀]⟩

theorem witness_nonzero (hB : dual_kaehler_jacobian_transcendence) {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ} {ψ : K} {T : Fin n → K}
    (hT : AlgebraicIndependent dual_algebraic_closure_Q T) (hψ : ψ ≠ 0) : eval_2 dual_algebraic_closure_Q ψ T ≠ 0 := by
  rw [determinant_scales_by_scalar]
  exact smul_ne_zero hψ ((hB dual_algebraic_closure_Q K n T).2.1.1 hT)

theorem valuation_independence_from_determinant_equality (hB : dual_kaehler_jacobian_transcendence) {n : ℕ} {w : Valuation Ω ℝ≥0} {U V : Fin n → Ω} (hU : matrix_submodule_retraction w U)
    (hV : ∀ i, w (V i) ≤ 1) {α β : Ω} (h : eval_2 dual_algebraic_closure_Q α V = eval_2 dual_algebraic_closure_Q β U ∨ eval_2 dual_algebraic_closure_Q α V = -eval_2 dual_algebraic_closure_Q β U)
    (hβ : β ≠ 0) (hw : w α = w β) : matrix_submodule_retraction w V := by
  classical
  choose M hM₁ hM using fun i => hU.span (V i) (hV i)
  let A : Matrix (Fin n) (Fin n) Ω := M
  have det_bound_divisibility : ∀ φ : Ω, eval_2 dual_algebraic_closure_Q φ V = eval_2 dual_algebraic_closure_Q (φ * A.det) U := fun φ => (hB dual_algebraic_closure_Q Ω n U).1 φ V A fun i => hM i
  have uniq : ∀ ψ ψ' : Ω, eval_2 dual_algebraic_closure_Q ψ U = eval_2 dual_algebraic_closure_Q ψ' U → ψ = ψ' := fun ψ ψ' e => by
    obtain ⟨y, -, hy⟩ := ((hB dual_algebraic_closure_Q Ω n U).2.2 hU.basis).1 (eval_2 dual_algebraic_closure_Q ψ U)
    exact (hy ψ rfl).trans (hy ψ' e).symm
  have complex_sign_to_zmod2 : w (α * A.det) = w β := by
    rcases h with h | h
    · rw [uniq _ _ ((det_bound_divisibility α).symm.trans h)]
    · rw [uniq _ _ (((det_bound_divisibility α).symm.trans h).trans (determinant_negation β U).symm), Valuation.map_neg]
  have hα : w α ≠ 0 := by rw [hw]; exact (Valuation.ne_zero_iff w).2 hβ
  have h_det_eq_9 : w A.det = 1 := by
    apply mul_left_cancel₀ hα
    rw [mul_one, ← map_mul, complex_sign_to_zmod2, hw]
  have h_det_ne_zero_16 : A.det ≠ 0 := fun h₀ => by simp [h₀] at h_det_eq_9
  have hadj : ∀ i j, w (A.adjugate i j) ≤ 1 := by
    intro i j
    let A' : Matrix (Fin n) (Fin n) w.integer := fun i j => ⟨A i j, hM₁ i j⟩
    have hA : A = w.integer.subtype.mapMatrix A' := by ext i j; rfl
    rw [hA, ← RingHom.map_adjugate]
    exact (A'.adjugate i j).2
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) Ω, N = A.det⁻¹ • A.adjugate := ⟨_, rfl⟩
  have h_norm_convergence : N * A = 1 := by
    rw [hN, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h_det_ne_zero_16, one_smul]
  have hN₁ : ∀ i j, w (N i j) ≤ 1 := fun i j => by
    rw [hN, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, h_det_eq_9, inv_one, one_mul]
    exact hadj i j
  have h_mul_le_11 : ∀ j, KaehlerDifferential.D dual_algebraic_closure_Q Ω (U j) = ∑ k, N j k • KaehlerDifferential.D dual_algebraic_closure_Q Ω (V k) := by
    intro j
    simp_rw [hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ l, ∑ k, N j k * M k l = (N * A) j l := fun l => (Matrix.mul_apply ..).symm
    simp_rw [hc, h_norm_convergence]
    simp [Matrix.one_apply]
  refine ⟨?_, hV, fun f hf => ?_⟩
  · refine ((hB dual_algebraic_closure_Q Ω n U).2.2 hU.basis).2.1 V ((hB dual_algebraic_closure_Q Ω n V).2.1.2 ?_)
    rw [det_bound_divisibility 1, one_mul, determinant_scales_by_scalar]
    exact smul_ne_zero h_det_ne_zero_16 ((hB dual_algebraic_closure_Q Ω n U).2.1.1 hU.basis.1)
  · obtain ⟨a, ha₁, ha⟩ := hU.span f hf
    refine ⟨fun k => ∑ j, a j * N j k, fun k => w.map_sum_le fun j _ => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha₁ j) (hN₁ j k)
    · rw [ha]
      simp_rw [h_mul_le_11, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]

end determinant_valuation_transfer

public theorem determinant_product_formula_valuation_independence_main_theorems (hP : dual_kaehler_differential_transfer) (a b : F →ₐ[dual_algebraic_closure_Q] Ω) {φ ψ ψ' : F} {x T T' : Fin g → F}
    (hx : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x) (h : eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q ψ T) (h' : eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q ψ' T') :
    wedge_product_def a b φ x = eval_2 dual_algebraic_closure_Q (a ψ * b ψ') (Fin.append (a ∘ T) (b ∘ T')) := by
  let i : Bool → (F →ₐ[dual_algebraic_closure_Q] Ω) := fun j => bif j then b else a
  let e : Fin (g + g) ≃ Bool × Fin g := finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm
  have key := hP Bool (fun _ => F) Ω i g (g + g) e (fun _ => φ) (fun j => bif j then ψ' else ψ) (fun _ => x)
    (fun j => bif j then T' else T) (fun _ => hx) (fun j => by cases j <;> assumption)
  have vec : ∀ y y' : Fin g → F, (fun n => i (e n).1 ((bif (e n).1 then y' else y) (e n).2)) =
      Fin.append (a ∘ y) (b ∘ y') := by
    intro y y'
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n <;>
      simp only [e, i, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Fin.append_left, Fin.append_right] <;> simp
  calc wedge_product_def a b φ x = eval_2 dual_algebraic_closure_Q (∏ j : Bool, i j φ) fun n => i (e n).1 (x (e n).2) := by
        unfold wedge_product_def
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · simpa using (vec x x).symm
    _ = eval_2 dual_algebraic_closure_Q (∏ j : Bool, i j (bif j then ψ' else ψ)) fun n => i (e n).1 ((bif (e n).1 then T' else T) (e n).2) :=
        key
    _ = _ := by
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · exact vec T T'

public theorem main_result_correlation_vanishing_to_valuation : implication_from_correlation_to_valuation_triangle := by
  intro K h_le_hi F Φ _ _ _ _ a b c s w g φ x t₁ t₂ hab hcb hx hφ bounded_dep_constant hw h_generic h₁ h₂
  have weak := determinant_valuation_transfer.strong_implies_weak hw
  obtain ⟨⟨T₁, ψ₁, c₁, e₁, v₁⟩, -⟩ := (K.dual_prop_1 F s (edge_point w a) g).2 _ _ h₁
  obtain ⟨⟨T₂, ψ₂, c₂, e₂, v₂⟩, -⟩ := (K.dual_prop_1 F s (edge_point w b) g).2 _ _ h₂
  subst v₁ v₂
  have frame_ratio : matrix_submodule_retraction w (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    (h_le_hi F F Φ a b s w weak g g T₁ T₂ hab hw c₁ c₂).1 h_generic
  have dual_place_compat : dual_place_compatibility s (edge_point w c) := hw.reindex_T c
  obtain ⟨T₃, c₃⟩ : ∃ T₃ : Fin g → F, dual_structure_full s (edge_point w c) T₃ := by
    letI : Algebra F Φ := (c : F →+* Φ).toAlgebra
    haveI : IsScalarTower dual_algebraic_closure_Q F Φ := IsScalarTower.of_algebraMap_eq fun r => (c.commutes r).symm
    obtain ⟨T', hT', hG⟩ := K.dual_prop_9 F Φ s w g (g + g) x _ hx frame_ratio.basis (K.dual_independence_from_valuation_theorem Φ s w _ _ hw frame_ratio)
    exact (K.dual_prop_1 F s (edge_point w c) g).1 T' dual_place_compat hT' hG
  obtain ⟨h_dual_det, e₃, -⟩ := ((K.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g T₃).2.2 c₃.frame.basis).1 (eval_2 dual_algebraic_closure_Q φ x)
  refine ⟨edge_point w c h_dual_det, ⟨dual_place_compat, T₃, h_dual_det, c₃.frame, e₃, rfl⟩, ?_⟩
  have torus_element : wedge_product_def a b φ x = eval_2 dual_algebraic_closure_Q (a ψ₁ * b ψ₂) (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    determinant_product_formula_valuation_independence_main_theorems K.dual_product_form_multiplicativity_dual_height_bound_instances a b hx e₁ e₂
  have analytic_shift_preservation : wedge_product_def c b φ x = eval_2 dual_algebraic_closure_Q (c h_dual_det * b ψ₂) (Fin.append (c ∘ T₃) (b ∘ T₂)) :=
    determinant_product_formula_valuation_independence_main_theorems K.dual_product_form_multiplicativity_dual_height_bound_instances c b hx e₃ e₂
  have integral : ∀ {d : F →ₐ[dual_algebraic_closure_Q] Φ} {T : Fin g → F}, matrix_submodule_retraction (edge_point w d) T →
      ∀ i, w (Fin.append (d ∘ T) (b ∘ T₂) i) ≤ 1 := fun hT i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hT.mem k
    · rw [Fin.append_right]; exact c₂.frame.mem k
  have dual_submodule_nonzero : eval_2 dual_algebraic_closure_Q φ x ≠ 0 := determinant_valuation_transfer.witness_nonzero K.dual_frame_determinant_characterization_dual_height_bound_instances hx.1 hφ
  have hψ₁ : ψ₁ ≠ 0 := by rintro rfl; exact dual_submodule_nonzero (by rw [e₁]; simp [eval_2])
  have hψ₂ : ψ₂ ≠ 0 := by rintro rfl; exact dual_submodule_nonzero (by rw [e₂]; simp [eval_2])
  have pos₂ : 0 < w (b ψ₂) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ((map_ne_zero b).2 hψ₂))
  have dual_prop := fun ω t => (K.dual_prop_1 Φ s w (g + g)).2 ω t
  have le₁ : w (a ψ₁ * b ψ₂) ≤ w (c h_dual_det * b ψ₂) := by
    have base_u_squared : dual_form_representable s w (wedge_product_def a b φ x) (w (a ψ₁ * b ψ₂)) := ⟨hw, _, _, frame_ratio, torus_element, rfl⟩
    rcases bounded_dep_constant with h | h
    · exact (dual_prop _ _ base_u_squared).2 _ _ (integral c₃.frame) (by rw [← h, analytic_shift_preservation])
    · have := (dual_prop _ _ base_u_squared).2 _ (-(c h_dual_det * b ψ₂)) (integral c₃.frame)
        (by rw [determinant_valuation_transfer.determinant_negation, ← analytic_shift_preservation, h, neg_neg])
      rwa [Valuation.map_neg] at this
  rw [map_mul, map_mul] at le₁
  have h_edge_point_le : edge_point w a ψ₁ ≤ edge_point w c h_dual_det := le_of_mul_le_mul_right le₁ pos₂
  refine ⟨h_edge_point_le, fun hf => le_antisymm ?_ h_edge_point_le, fun heq => ?_⟩
  · have hf_2 := (h_le_hi F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).1 hf
    have h_product_ne_bot : dual_form_representable s w (wedge_product_def c b φ x) (w (c h_dual_det * b ψ₂)) := ⟨hw, _, _, hf_2, analytic_shift_preservation, rfl⟩
    have le₂ : w (c h_dual_det * b ψ₂) ≤ w (a ψ₁ * b ψ₂) := by
      rcases bounded_dep_constant with h | h
      · exact (dual_prop _ _ h_product_ne_bot).2 _ _ (integral c₁.frame) (by rw [h, torus_element])
      · have := (dual_prop _ _ h_product_ne_bot).2 _ (-(a ψ₁ * b ψ₂)) (integral c₁.frame) (by rw [h, torus_element, determinant_valuation_transfer.determinant_negation])
        rwa [Valuation.map_neg] at this
    rw [map_mul, map_mul] at le₂
    exact le_of_mul_le_mul_right le₂ pos₂
  · refine (h_le_hi F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).2 (determinant_valuation_transfer.valuation_independence_from_determinant_equality K.dual_frame_determinant_characterization_dual_height_bound_instances frame_ratio
      (integral c₃.frame) (by rw [← torus_element, ← analytic_shift_preservation]; exact bounded_dep_constant)
      (mul_ne_zero ((map_ne_zero a).2 hψ₁) ((map_ne_zero b).2 hψ₂)) ?_)
    rw [map_mul, map_mul]
    exact congrArg (· * w (b ψ₂)) heq

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
