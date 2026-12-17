import Proofs.conjecture_encoding_bound
import Proofs.sieve_functional_additivity
import Proofs.witt_vector_frobenius_7

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace canonical_bound_property

variable {p : ℕ} [Fact p.Prime]

theorem matrix_property_preserved {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : witt_vector_over_Zp p) {M : Matrix σ A (witt_vector_over_Zp p)}
    (hM : matrix_submodule_retraction M) :
    matrix_submodule_retraction (matrix_row_update_add top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold matrix_submodule_retraction at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrix_row_update_add, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def matrix_row_update_matrix_row_update_preservation {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : witt_vector_over_Zp p)
    (w : Matrix σ A (witt_vector_over_Zp p))
    (S : Finset B) : Matrix σ A (witt_vector_over_Zp p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem split_matrix_reindex_eq {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : witt_vector_over_Zp p)
    (w : Matrix σ A (witt_vector_over_Zp p))
    (S : Finset B) : matrix_row_update_matrix_row_update_preservation top bot t w S =
        matrix_row_update_add (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrix_row_update_matrix_row_update_preservation, matrix_row_update_add]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem split_matrix_preserves_property {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : witt_vector_over_Zp p) {w : Matrix σ A (witt_vector_over_Zp p)}
    (hw : matrix_submodule_retraction w)
    (S : Finset B) : matrix_submodule_retraction (matrix_row_update_matrix_row_update_preservation top bot t w S) := by
  rw [split_matrix_reindex_eq]
  refine matrix_property_preserved ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem split_matrix_insert_row_update {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : witt_vector_over_Zp p) (w : Matrix σ A (witt_vector_over_Zp p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrix_row_update_matrix_row_update_preservation top bot t w (insert β S) =
      (matrix_row_update_matrix_row_update_preservation top bot t w S).updateRow (top β)
        (matrix_row_update_matrix_row_update_preservation top bot t w S (top β) + ((p : witt_vector_over_Zp p) ^ 0 * t) • matrix_row_update_matrix_row_update_preservation top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrix_row_update_matrix_row_update_preservation, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem split_matrix_preserves_evaluation [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ξ : morphism_family_type W n}
    {κ : ℝ} {ζ : greedy_basis_inductive W n} (hR : good_morphism_structure ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
        (top bot : B → σ) (t : witt_vector_over_Zp p)
    (b : σ × Fin n → ℝ≥0) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (hw : matrix_submodule_retraction w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrix_row_update_add top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrix_row_update_matrix_row_update_preservation top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrix_row_update_matrix_row_update_preservation]
    | insert β S hβ ih =>
      have kernel_nonzero : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [split_matrix_insert_row_update hinj t w hβ, hR.shear_map Z _ b (top β) (bot β) 0 t kernel_nonzero morphism_evaluation_at_points
          (split_matrix_preserves_property hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrix_row_update_add top bot t w = matrix_row_update_matrix_row_update_preservation top bot t w Finset.univ := by
    ext α l
    simp only [matrix_row_update_add, matrix_row_update_matrix_row_update_preservation]
  rw [hu]
  exact key _

end canonical_bound_property

theorem main_namespace_alias_fiber_degree_bound_chain : canonical_bound_property := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b morphism_evaluation_at_points hw hinj hb
  have h_approx_cond_2 : ∀ t, ξ Z (matrix_row_update_add top bot t w) b = ξ Z w b := fun t =>
    canonical_bound_property.split_matrix_preserves_evaluation hR Z w top bot t b morphism_evaluation_at_points hw hinj hb
  have hm : top_bot_entropy_difference κ top bot b = 0 := by
    unfold top_bot_entropy_difference
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨probabilistic_independence_bounds.adelic_transcendence_setup.triangle_inequality_distance_collinear_betweenness_and_frame_decomposition _, ?_, ?_, ?_⟩
  · rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_of_lift, h_approx_cond_2]
  · exact Eventually.of_forall fun t => by rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_of_lift, h_approx_cond_2]
  · simp only [h_approx_cond_2, hm, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.lipschitz_extension_on_trivial_submodule, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_value, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.lift_vanishing_invariant, ENNReal.toReal_zero, sub_zero,
        le_refl]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace additivity_of_sieve_functional

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem additivity_inner_product_bilinear_additivity {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    top_bot_entropy_difference κ top bot (a + b) = top_bot_entropy_difference κ top bot a + top_bot_entropy_difference κ top bot b := by
  unfold top_bot_entropy_difference
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [measure_minkowski_constructions.top_val, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem zeta_inner_product_additive {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ξ : morphism_family_type W n} {κ : ℝ} {ζ : greedy_basis_inductive W n}
    (hR : good_morphism_structure ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → product_finite_type → ZMod (p ^ n)} {w : Matrix σ A (witt_vector_over_Zp p)} (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    (hw : matrix_submodule_retraction w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    inner_product_form (ξ Z w a) (ξ Z w (b₁ + b₂)) = inner_product_form (ξ Z w a) (ξ Z w b₁) + inner_product_form (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ morphism_evaluation_at_points hw, hR.gram Z w a _ morphism_evaluation_at_points hw, hR.gram Z w a _ morphism_evaluation_at_points hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem up_n_eq_low_iff {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ξ : morphism_family_type W n} {κ : ℝ} {ζ : greedy_basis_inductive W n}
    (hR : good_morphism_structure ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → product_finite_type → ZMod (p ^ n)} {w : Matrix σ A (witt_vector_over_Zp p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : witt_vector_over_Zp p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M}
    (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (hw : matrix_submodule_retraction w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : fiber_degree_bound_structure ξ κ Z w top bot N s a b₁ c₁) (h₂ : fiber_degree_bound_structure ξ κ Z w top bot N s a b₂ c₂) :
    inner_product_form c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n κ x y * b₂ y := by
  have hlim := (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.tendsto_map_cofinite c₁ c₂).comp
    (OnePoint.coe_injective (X := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.lift_poly_with_tau_coefficients, h₂.lift_poly_with_tau_coefficients] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ morphism_evaluation_at_points (canonical_bound_property.matrix_property_preserved hinj _ hw)).symm

end additivity_of_sieve_functional

theorem namespace_alias : additivity_of_sieve_functional := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ morphism_evaluation_at_points hw hinj hN h₁ h₂
  have hfr : ∀ x, matrix_submodule_retraction (matrix_row_update_add top bot x w) :=
      fun x => canonical_bound_property.matrix_property_preserved hinj x hw
  have hip := additivity_of_sieve_functional.up_n_eq_low_iff hR morphism_evaluation_at_points hw hinj h₁ h₂
  have height_product_bound_height_invariance_and_dependence : ∀ t x, c₁.ef t = ξ Z (matrix_row_update_add top bot x w) b₁ → c₂.ef t =
      ξ Z (matrix_row_update_add top bot x w) b₂ →
      (c₁ ⊞₂ c₂).ef t = ξ Z (matrix_row_update_add top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.map_add_under_bound c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ morphism_evaluation_at_points (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ morphism_evaluation_at_points (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, height_product_bound_height_invariance_and_dependence _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.lift_poly_with_tau_coefficients, h₂.lift_poly_with_tau_coefficients] with t e₁ e₂ using height_product_bound_height_invariance_and_dependence _ _ e₁ e₂
  · have existence_special_eigenvector : Function.Injective fun v => embed_zmod_to_algebraic_closure (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M,
        matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (Finset.univ.map ⟨_, existence_special_eigenvector⟩)
          (Function.extend (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p))
            (fun v => ξ Z (matrix_row_update_add top bot (N v : witt_vector_over_Zp p) w) a) fun _ => 0) c =
        ∑ v, c.lipschitz_extension (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z (matrix_row_update_add top bot (N v : witt_vector_over_Zp p) w) a) - c.sup_value := by
      intro c
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_map]
      refine congrArg (· - c.sup_value) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.lipschitz_extension _ y c) (existence_special_eigenvector.extend_apply _ (fun _ => 0) v)
    have hsup := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.finite_height_sup_additivity_prop (Finset.univ.map ⟨_, existence_special_eigenvector⟩)
      (Function.extend (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p))
        (fun v => ξ Z (matrix_row_update_add top bot (N v : witt_vector_over_Zp p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [additivity_of_sieve_functional.additivity_inner_product_bilinear_additivity, Finset.sum_congr rfl fun v _ =>
        additivity_of_sieve_functional.zeta_inner_product_additive hR morphism_evaluation_at_points (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def two_weight_function {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrix_row_swap {A : Type} (t : witt_vector_over_Zp p) (w : Matrix Bool A (witt_vector_over_Zp p)) : Matrix Bool A (witt_vector_over_Zp p) :=
  matrix_row_update_add (fun _ : Unit => false) (fun _ => true) t w

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

def witt_matrix_row_combination_invariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
      (ξ : morphism_family_type W n) (κ : ℝ),
    good_morphism_structure ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_over_Zp p)) (j : Fin n) (N N' s : witt_vector_over_Zp p), uniform_random_variable (fun ω α => Z α ω) →
          matrix_submodule_retraction w →
      IsUnit (N - N') →
      ξ Z (matrix_row_swap N w) (indicator_pair_function j) ⊞₂ ξ Z (matrix_row_swap N' w) (indicator_pair_function j) =
          ξ Z (matrix_row_swap s w) (two_weight_function j)

def bilinear_form_indicator_decomposition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
      (ξ : morphism_family_type W n) (κ : ℝ),
    good_morphism_structure ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_over_Zp p)) (j : Fin n), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
      norm_from_origin (ξ Z w (indicator_pair_function j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      inner_product_form (ξ Z w (indicator_pair_function j)) (ξ Z w (two_weight_function j)) = 2 * norm_from_origin (ξ Z w (indicator_pair_function j)) ^ 2 - κ ∧
      inner_product_form (ξ Z w (two_weight_function j)) (ξ Z w (two_weight_function j)) + 4 * norm_from_origin (ξ Z w (indicator_pair_function j)) ^ 2 -
        4 * inner_product_form (ξ Z w (indicator_pair_function j)) (ξ Z w (two_weight_function j)) = 2 * κ

def metric_shift_distance_bounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * norm_from_origin z ^ 2 - κ ≤ inner_product_form h z → dist h V ≤ c * norm_from_origin z → inner_product_form z V = 2 * norm_from_origin z ^ 2 - κ →
    inner_product_form V V + 4 * norm_from_origin z ^ 2 - 4 * inner_product_form z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def orthogonal_branch_evaluation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
      (ξ : morphism_family_type W n) (κ : ℝ),
    good_morphism_structure ζ ξ κ → pull_inequality_condition ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_over_Zp p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : witt_vector_over_Zp p),
      uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : witt_vector_over_Zp p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * norm_from_origin (ξ Z (matrix_row_swap s w) (indicator_pair_function j)) ^ 2 - κ ≤
        inner_product_form (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p))
                            (fun v => c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j))
          (constant_term_to_one_point s)) (ξ Z (matrix_row_swap s w) (indicator_pair_function j))

def distance_bound_convolution : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : witt_vector_over_Zp p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k,
        norm_from_origin (u v.succ.succ)

def teichmuller_update_unit_preservation : Prop := witt_matrix_row_combination_invariance → bilinear_form_indicator_decomposition → metric_shift_distance_bounds → orthogonal_branch_evaluation → distance_bound_convolution →
    fibre_transfer_hypothesis

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace bilinear_form_indicator_decomposition

variable {n : ℕ}

def bilinear_form_double_sum_kernel (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula Bool n κ x y * b y

def indicator_function_bilinear_form_swap_decomposition (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem bilinear_form_add_left_bilinear_form_indicator_decomposition (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    bilinear_form_double_sum_kernel κ (a + a') b = bilinear_form_double_sum_kernel κ a b + bilinear_form_double_sum_kernel κ a' b := by
  simp only [bilinear_form_double_sum_kernel, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem bilinear_form_add_right_bilinear_form_swap_decomposition (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    bilinear_form_double_sum_kernel κ a (b + b') = bilinear_form_double_sum_kernel κ a b + bilinear_form_double_sum_kernel κ a b' := by
  simp only [bilinear_form_double_sum_kernel, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem kernel_bool_eq (κ : ℝ) (q r : Bool × Fin n) :
    bilinear_form_double_sum_kernel κ (indicator_function_bilinear_form_swap_decomposition q) (indicator_function_bilinear_form_swap_decomposition r) = inner_product_of_up_maps_formula Bool n κ q r := by
  simp only [bilinear_form_double_sum_kernel, indicator_function_bilinear_form_swap_decomposition, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem zero_index_eq_false_pair (h : 0 < n) : indicator_pair_function (⟨0, h⟩ : Fin n) =
    indicator_function_bilinear_form_swap_decomposition (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [indicator_pair_function, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

theorem succ_decomposition_bilinear_form_indicator_decomposition_2 {k : ℕ} (h : k + 1 < n) :
    indicator_pair_function (⟨k + 1, h⟩ : Fin n) = indicator_function_bilinear_form_swap_decomposition (false, ⟨k + 1, h⟩) + indicator_function_bilinear_form_swap_decomposition
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [indicator_pair_function, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

theorem two_indicator_sum_at_zero_index (h : 0 < n) :
    two_weight_function (⟨0, h⟩ : Fin n) = indicator_function_bilinear_form_swap_decomposition (false, ⟨0, h⟩) + indicator_function_bilinear_form_swap_decomposition (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [two_weight_function, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

theorem succ_decomposition_bilinear_form_indicator_decomposition_3 {k : ℕ} (h : k + 1 < n) :
    two_weight_function (⟨k + 1, h⟩ : Fin n) = (indicator_function_bilinear_form_swap_decomposition (false, ⟨k + 1, h⟩) + indicator_function_bilinear_form_swap_decomposition
        (true, ⟨k + 1, h⟩)) +
      (indicator_function_bilinear_form_swap_decomposition (false, ⟨k, by omega⟩) + indicator_function_bilinear_form_swap_decomposition (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [two_weight_function, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

end bilinear_form_indicator_decomposition

open bilinear_form_indicator_decomposition in
theorem quadratic_form_identities_main : bilinear_form_indicator_decomposition := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j morphism_evaluation_at_points hw
  have key : ∀ a b, inner_product_form (ξ Z w a) (ξ Z w b) = bilinear_form_double_sum_kernel κ a b := fun a b => hξ.gram Z w a b morphism_evaluation_at_points hw
  rw [← dist_self_eq_norm_sq, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [zero_index_eq_false_pair hj, two_indicator_sum_at_zero_index hj]
    simp only [bilinear_form_add_left_bilinear_form_indicator_decomposition, bilinear_form_add_right_bilinear_form_swap_decomposition, kernel_bool_eq]
    simp [inner_product_of_up_maps_formula]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [succ_decomposition_bilinear_form_indicator_decomposition_2 hj, succ_decomposition_bilinear_form_indicator_decomposition_3 hj]
    simp only [bilinear_form_add_left_bilinear_form_indicator_decomposition, bilinear_form_add_right_bilinear_form_swap_decomposition, kernel_bool_eq]
    simp [inner_product_of_up_maps_formula]
    exact ⟨by ring, by ring, by ring⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant normed_smul_metric_space

namespace metric_shift_distance_bounds

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem dist_bound_via_c_shift {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_diff : (c + 2) * norm_from_origin z ^ 2 - κ ≤ inner_product_form h z)
    (h_not_in_ideal : dist h V ≤ c * norm_from_origin z) (hzV : inner_product_form z V = 2 * norm_from_origin z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := inner_add_le_right h (c • z) V
  rw [bregman_smul_right] at hy
  have hn := norm_add_sq_x (c • z) V
  rw [norm_smul_normed_cone_structure, bregman_smul_left] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm_from_origin z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_not_in_ideal 2
  rw [dist_sq_formula_geodesic_square_embedding] at hsq
  have hd := dist_sq_formula_geodesic_square_embedding h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_V_to_2z_eq_sqrt {z V : X} {κ : ℝ} (h_exp_v_ge_one : inner_product_form V V + 4 * norm_from_origin z ^ 2 - 4 * inner_product_form z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_formula_geodesic_square_embedding V ((2 : ℝ≥0) • z)
  rw [norm_smul_normed_cone_structure, bregman_smul_right, ← dist_self_eq_norm_sq, dist_symm_normed_cone_structure V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_exp_v_ge_one]
  ring_nf

theorem dist_scaled_shift_bound (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← midpoint_smul_add c 2 z]
  simpa using shift_isometry (c • z) V (c • z) ((2 : ℝ≥0) • z)

end metric_shift_distance_bounds

theorem distance_bound_via_quadratic_form : metric_shift_distance_bounds := by
  intro p _ _ W h z V c κ h_diff h_not_in_ideal hzV h_exp_v_ge_one
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (metric_shift_distance_bounds.dist_bound_via_c_shift h_diff h_not_in_ideal hzV) (metric_shift_distance_bounds.dist_scaled_shift_bound z V c)
    _ = √(2 * κ) := by rw [zero_add, metric_shift_distance_bounds.dist_V_to_2z_eq_sqrt h_exp_v_ge_one]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end
