import Proofs.height_bound_polynomial_generators
import Proofs.etale_point_height_bound

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

def cubic_lower_bound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.size_parameter_class g →
      etale_point_data 𝓛 c₀ x V A →
  ∀ l, (∀ i, bounded_rational_expression (aux_bound_ng (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, bounded_rational_expression (aux_bound_ng (card σ + r) g) (Sum.elim c₀ x) (A k l)

def matrix_sum_elim : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def jacobian_degree_bound : Prop := polynomial_l1_norm_height → cramer_rule_determinant → cubic_lower_bound

structure lifting_data_structure_implication_chain_lifting {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : system_data σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.size_parameter_class g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : etale_point_data 𝓛 c₀ x V A
  normal : ∀ b, tangent_space_condition_field_jacobian_criterion_main 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = normalize_matrix_ratios 𝒩.ε x V A ν
  named : ∀ k φ, build_triple 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (jacobian_matrix_outside_set fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
      if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else eval_split_vars_hom c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((normalize_matrix_ratios 𝒩.ε x V A ν).A (.inl i))
    ((normalize_matrix_ratios 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  branch_shift : ∀ f, (𝒩.pair_adjoin_ratios f).bounded_error_term W
  submatrix_determinant_matrix_quadratic_forms_2 : ∀ f, (∃ p, q (nm p) = (𝒩.pair_adjoin_ratios f).pair_def (normalize_matrix_ratios 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.pair_adjoin_ratios f).reduction_leading_minor (normalize_matrix_ratios 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  polarization_condition_dual_rational_subgroup : ∀ f, local_constraint_prop q (𝒩.pair_adjoin_ratios f).real (some (𝒩.classes.β f))
      ((𝒩.pair_adjoin_ratios f).power_param (normalize_matrix_ratios 𝒩.ε x V A ν) D W l') ∧
    ∀ i, local_constraint_prop q (𝒩.pair_adjoin_ratios f).real (𝒩.classes.z f i)
        ((𝒩.pair_adjoin_ratios f).indicator_map (normalize_matrix_ratios 𝒩.ε x V A ν) i)

def degree_height_transfer : Prop := polynomial_l1_norm_height →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, eval_split_vars_hom c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (jacobian_matrix_outside_set fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, eval_split_vars_hom c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else eval_split_vars_hom c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def variable_type_substitution : Prop := polynomial_l1_norm_height → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      eval_split_vars_hom c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, eval_split_vars_hom c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def ball_containment_aeval : Prop := polynomial_l1_norm_height → kappa_map_commutes →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.pair_adjoin_ratios f).place_good_condition z W ∧ local_constraint_prop v (𝒩.pair_adjoin_ratios f).real (some (𝒩.classes.β f))
      ((𝒩.pair_adjoin_ratios f).power_param z D W l') ∧
    ∀ i, local_constraint_prop v (𝒩.pair_adjoin_ratios f).real (𝒩.classes.z f i) ((𝒩.pair_adjoin_ratios f).indicator_map z i)

def exceptional_set_implication_chain_lifting {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : system_data σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := normalize_matrix_ratios ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = build_triple z k) ∨ y = aeval x (jacobian_matrix_outside_set fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else eval_split_vars_hom c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s 𝓛.s r, κ.place_good_condition z W ∧ (y = κ.pair_def z ∨ (∃ i, y = κ.reduction_leading_minor z i) ∨
      y = (κ.power_param z D W l').1 / (κ.power_param z D W l').2.1 ∨ ∃ i, y =
          (κ.indicator_map z i).1 / (κ.indicator_map z i).2.1))}

def exceptional_set_finiteness : Prop := polynomial_l1_norm_height → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.size_parameter_class g → etale_point_data 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) →
  let P := exceptional_set_implication_chain_lifting 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ bad_set_cardinality_bound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, bounded_rational_expression (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def no_common_zero_property : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.size_parameter_class g → etale_point_data 𝓛 c₀ x V A → (∀ i, main_estimates_and_descent g (extended_polynomial_rename 𝓛 γ' i)) ∧
    independent_extension_on_complement (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (extended_polynomial_rename 𝓛 γ' i)) x

def rational_point_transfer : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (𝓜 : auxiliary_structure_system_frame γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (valuation_ratio_of_bases : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), root_inversion_property 𝓜 I → q ∘ co = x →
  lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f) ∧ eval_split_vars_hom (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    eval_split_vars_hom (Sum.elim c₀ c') x (den f) * q (sym f) = eval_split_vars_hom (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c →
      unit_solution_condition 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (eval_split_vars_hom (c ∘ valuation_ratio_of_bases) (v ∘ co) (den f)) ∧
      v (sym f) * eval_split_vars_hom (c ∘ valuation_ratio_of_bases) (v ∘ co) (den f) = eval_split_vars_hom (c ∘ valuation_ratio_of_bases) (v ∘ co) (num f)) →
    (∀ h, main_estimates_and_descent (2 * (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      eval_split_vars_hom (Sum.elim c₀ c') x h = 0 → eval_split_vars_hom (c ∘ valuation_ratio_of_bases) (v ∘ co) h = 0) →
    𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c ∘ valuation_ratio_of_bases ∘ Sum.inl) T v

def combined_hypotheses_a : Prop := cubic_lower_bound → rational_function_split → kappa_map_commutes → polynomial_height_bound →
    problem_data_encoding →
  exceptional_set_finiteness

def combined_hypotheses_b : Prop := polynomial_l1_norm_height → denominator_clearing_height → degree_height_transfer → variable_type_substitution → ball_containment_aeval →
    kappa_map_commutes →
  rational_point_transfer

def combined_hypotheses_c : Prop := no_common_zero_property → exceptional_set_finiteness → matrix_sum_elim → problem_data_encoding →
    rational_point_transfer → chain_of_upper_bounds →
  inductive_step_G_to_Gprime

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace matrix_sum_elim

def prodLift_x {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem row_span_full {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (prodLift_x A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end matrix_sum_elim

open matrix_sum_elim in
theorem span_determinant_nonzero_holds : matrix_sum_elim := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, h_deformation, hli⟩ := exists_linearIndependent' F (prodLift_x A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (prodLift_x A ν ∘ a)) := by
    rw [h_deformation, row_span_full A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (prodLift_x A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, prodLift_x]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace ball_containment_aeval

private theorem height_le_mono (hB : polynomial_l1_norm_height) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem height_variable_polynomial_height_bounds_3 (hB : polynomial_l1_norm_height) {τ : Type} (i : τ) :
    main_estimates_and_descent 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem degree_one_is_any (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) :
    main_estimates_and_descent g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem of_zero_x (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) :
    main_estimates_and_descent g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem map_commutes_with_extract {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S)
    (k : extended_index_type_height_bound_main_4 ι s s' r') : build_triple (z.map f) k = f (build_triple z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem map_aeval_roundtrip {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : matrix_data_bundle ι s s' r' S) :
    (mv_polynomial_generators ι s s' r').map (aeval (R := ℤ) (build_triple z)).toRingHom = z := by
  cases z
  simp [matrix_data_bundle.map, mv_polynomial_generators, build_triple]

private theorem kappa_commutes_with_aeval (hN : kappa_map_commutes) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r) {R : Type} [CommRing R] (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.reduction_leading_minor z i = aeval (build_triple z) (κ.reduction_leading_minor (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
      κ.pair_def z = aeval (build_triple z) (κ.pair_def (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.indicator_map z i = Prod.map (aeval (build_triple z)) (Prod.map (aeval (build_triple z)) id)
        (κ.indicator_map (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
      κ.power_param z D W l' = Prod.map (aeval (build_triple z)) (Prod.map (aeval (build_triple z)) id)
        (κ.power_param (mv_polynomial_generators (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (build_triple z)).toRingHom
      (mv_polynomial_generators (σ ⊕ Fin r) s s' r')
  rw [map_aeval_roundtrip] at h
  exact h

open scoped Classical in
def lift_variable_polynomial {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : matrix_data_bundle ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : extended_index_type_height_bound_main_4 ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, build_triple name k = some (nm p) then X (.inr h.choose) else 0

private theorem lift_variable_polynomial_degree_bound (hB : polynomial_l1_norm_height) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : matrix_data_bundle ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : extended_index_type_height_bound_main_4 ι s s' r') :
    main_estimates_and_descent 1 (lift_variable_polynomial (γ := γ) name nm k) := by
  unfold lift_variable_polynomial
  split_ifs
  exacts [height_variable_polynomial_height_bounds_3 hB _, of_zero_x hB 1]

private theorem aeval_map_option_elim {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : matrix_data_bundle ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h_range_coverage : ∀ k φ, build_triple name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : extended_index_type_height_bound_main_4 ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (lift_variable_polynomial name nm k) = build_triple (name.map fun o => o.elim 0 u) k := by
  rw [map_commutes_with_extract]
  unfold lift_variable_polynomial
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : build_triple name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := h_range_coverage k φ hk
      exact absurd ⟨p, hk⟩ h

variable {subexponential_growth γ Ξ S : Type} [CommRing S]

private theorem aeval_subst_composition {R : Type} [CommRing R] (θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : subexponential_growth → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial subexponential_growth ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : polynomial_l1_norm_height) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, main_estimates_and_descent 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (h_cubic_bound_2 : algebraic_specialization_preservation G y w)
    {eval_mv_poly_map : subexponential_growth → F}
    {embed_torsion : subexponential_growth → S} (hy : ∀ k, aeval y (θ k) = eval_mv_poly_map k) (hw : ∀ k, aeval w (θ k) = embed_torsion k)
    {P Q : MvPolynomial subexponential_growth ℤ}
    (hP : main_estimates_and_descent b P) (hQ : main_estimates_and_descent b Q) (o : Option Ξ)
    (h : aeval eval_mv_poly_map Q * o.elim 1 (y ∘ .inr) = aeval eval_mv_poly_map P) :
    aeval embed_torsion Q * o.elim 1 (w ∘ .inr) = aeval embed_torsion P := by
  have hP' := (hB subexponential_growth (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB subexponential_growth (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : main_estimates_and_descent 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [degree_one_is_any hB 1, height_variable_polynomial_height_bounds_3 hB _]
  have hE : main_estimates_and_descent G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (height_le_mono hB (Nat.le_succ _) hn)
    exact height_le_mono hB (by omega) hs
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : subexponential_growth → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aeval_subst_composition θ u e he, aeval_subst_composition θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := h_cubic_bound_2 _ hE (by rw [homogeneous_form_eval_diophantine_approximation_main_2 y eval_mv_poly_map hy, h, sub_self])
  rwa [homogeneous_form_eval_diophantine_approximation_main_2 w embed_torsion hw, sub_eq_zero] at h0

private theorem transfer_unit_condition (hB : polynomial_l1_norm_height) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : subexponential_growth → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, main_estimates_and_descent 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (h_cubic_bound_2 : algebraic_specialization_preservation G y w) {eval_mv_poly_map : subexponential_growth → F} {embed_torsion : subexponential_growth → S} (hy : ∀ k, aeval y (θ k) = eval_mv_poly_map k)
    (hw : ∀ k, aeval w (θ k) = embed_torsion k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (boolean_component_weight : ∀ p, w (.inr p) = v (nm p)) (full_witness_property : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial subexponential_growth ℤ × MvPolynomial subexponential_growth ℤ × ℤ × ℤ) (h₁ : main_estimates_and_descent b Y.1) (h₂ : main_estimates_and_descent b Y.2.1)
    (h : local_constraint_prop q full_witness_property μ (Prod.map (aeval eval_mv_poly_map) (Prod.map (aeval eval_mv_poly_map) id) Y)) :
    local_constraint_prop v full_witness_property μ (Prod.map (aeval embed_torsion) (Prod.map (aeval embed_torsion) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval eval_mv_poly_map Y.1 = 0 := h
    have := transfer hB hG hθ h_cubic_bound_2 hy hw h₁ (of_zero_x hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval embed_torsion Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ h_cubic_bound_2 hy hw h₁ h₂ (some p)
      (by show aeval eval_mv_poly_map Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval embed_torsion Y.2.1 * w (.inr p) = aeval embed_torsion Y.1 at this
    rwa [boolean_component_weight, hp] at this

end ball_containment_aeval

open ball_containment_aeval in
theorem holds_implication_chain_lifting_3 : ball_containment_aeval := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h_good_regime h_cubic_bound_2 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h_good_regime.branch_shift f
  obtain ⟨h_height_bound_13, hbase, h_p_divides, cl_plus_aj_bound⟩ := construction_output_height_bound_height_bound_main_4_3 hB σ s 𝓛.s r r' D W l' (𝒩.pair_adjoin_ratios f) hs hl
  have hG : 2 * aux_bound_nwdl (card σ + r) W D l' + 2 ≤ combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' := by
    unfold combined_degree_bound_height_bound_main_4
    omega
  have hθ := lift_variable_polynomial_degree_bound (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aeval_map_option_elim 𝒩.name nm h_good_regime.named c₀ q
  rw [h_good_regime.names] at hy
  have hw := aeval_map_option_elim 𝒩.name nm h_good_regime.named c v
  obtain ⟨commute_data, h_16, h_kappa_commute_2, h_kappa_commute_result⟩ := kappa_commutes_with_aeval hN (𝒩.pair_adjoin_ratios f) (normalize_matrix_ratios 𝒩.ε x V A ν) D W l'
  obtain ⟨kappa_commute, kappa_commute_2, h_kappa_commute, h_fourth⟩ := kappa_commutes_with_aeval hN (𝒩.pair_adjoin_ratios f) z D W l'
  have unit : ∀ P, main_estimates_and_descent (aux_bound_nwdl (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (build_triple (normalize_matrix_ratios 𝒩.ε x V A ν)) P → IsUnit (aeval (build_triple z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ h_cubic_bound_2 hy hw hP (degree_one_is_any hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h_good_regime.submatrix_determinant_matrix_quadratic_forms_2 f).1
    rw [kappa_commute_2]
    exact unit _ hbase p (hp.trans h_16)
  · obtain ⟨p, hp⟩ := (h_good_regime.submatrix_determinant_matrix_quadratic_forms_2 f).2 i
    rw [kappa_commute]
    exact unit _ (h_height_bound_13 i) p (hp.trans (commute_data i))
  · have h := (h_good_regime.polarization_condition_dual_rational_subgroup f).1
    rw [h_kappa_commute_result] at h
    rw [h_fourth]
    exact transfer_unit_condition hB hG hθ h_cubic_bound_2 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h_good_regime.classes f).1) _ cl_plus_aj_bound.1 cl_plus_aj_bound.2 h
  · have h := (h_good_regime.polarization_condition_dual_rational_subgroup f).2 i
    rw [h_kappa_commute_2] at h
    rw [h_kappa_commute]
    exact transfer_unit_condition hB hG hθ h_cubic_bound_2 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((h_good_regime.classes f).2 i) _ (h_p_divides i).1 (h_p_divides i).2 h

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame

end
