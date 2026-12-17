import Mathlib
import Proofs.theta_series_modular
import Proofs.linear_map_frechet_deriv
import Proofs.analytic_matrix_frechet_derivatives
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

def property_R_monotone_with_params (i j : Fin g) : finset_inr_univ g := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem sym_apply_via_unordered_pair (v : upper_triangle_function g) (i j : Fin g) : sym v i j = v (property_R_monotone_with_params i j) := by
  unfold sym property_R_monotone_with_params
  rw [of_apply]
  split_ifs <;> rfl
theorem unordered_pair_symmetric (i j : Fin g) : property_R_monotone_with_params i j = property_R_monotone_with_params j i := by
  unfold property_R_monotone_with_params
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_matrix_is_symmetric (v : upper_triangle_function g) : (sym v)ᵀ = sym v := by
  ext i j
  rw [transpose_apply, sym_apply_via_unordered_pair, sym_apply_via_unordered_pair, unordered_pair_symmetric]
theorem sym_inv_x (v : upper_triangle_function g) : restrict_upper (sym v) = v := by
  funext p
  unfold restrict_upper
  rw [sym_apply_via_unordered_pair, property_R_monotone_with_params, dif_pos p.2]
theorem sym_is_symm_inv {A : triplet_structure g} (h : Aᵀ = A) : sym (restrict_upper A) = A := by
  ext i j
  unfold sym restrict_upper
  rw [of_apply]
  split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem sym_injective_analytic_parametrization {v w : upper_triangle_function g} (h : sym v = sym w) : v = w := by rw [← sym_inv_x v, h, sym_inv_x]
def antisym_to_sym_linear : upper_triangle_function g →ₗ[ℂ] triplet_structure g where
  toFun := sym
  map_add' := fun v w => by ext i j; simp only [sym_apply_via_unordered_pair, Pi.add_apply, Matrix.add_apply]
  map_smul' := fun c v => by ext i j; simp only [sym_apply_via_unordered_pair, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
def extract_linear_map : triplet_structure g →ₗ[ℂ] upper_triangle_function g where
  toFun := restrict_upper
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem sym_of_single_diagonal (a : Fin g) : sym (Pi.single (⟨(a, a), le_rfl⟩ : finset_inr_univ g) (1 : ℂ)) = single a a 1 := by
  rw [← sym_is_symm_inv (A := single a a 1) (transpose_single a a 1)]
  congr 1
  funext p
  simp only [restrict_upper, single, of_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]

theorem gamma_preserves_j_form (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) : (coord_is_special R γ)ᵀ * Matrix.J (Fin g) R * coord_is_special R γ = Matrix.J (Fin g) R := by
  have left_kernel_of_one_minus_eps : (Matrix.J (Fin g) ℤ).map (Int.castRingHom R) = Matrix.J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply]
  have := congrArg (fun A => A.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map, left_kernel_of_one_minus_eps] at this
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem sym_entry_analytic {φ : E → upper_triangle_function g} {x : E} (h : AnalyticAt ℂ φ x) (i j : Fin g) :
    AnalyticAt ℂ (fun y => sym (φ y) i j) x := by
  simp only [sym_apply_via_unordered_pair]
  exact analyticAt_pi_iff.1 h _
theorem fderiv_sym_eq_sym_fderiv {φ : E → upper_triangle_function g} {x : E} (h : DifferentiableAt ℂ φ x) (z : E) :
    matrix_fderiv ℂ (fun y => sym (φ y)) x z = sym (fderiv ℂ φ x z) := by
  ext i j
  simp only [matrix_fderiv, of_apply, sym_apply_via_unordered_pair]
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt (property_R_monotone_with_params i j)).fderiv]
  rfl
theorem fderiv_const_x {m n : Type} (A : Matrix m n ℂ) (x z : E) : matrix_fderiv ℂ (fun _ => A) x z = 0 := by
  ext i j
  simp [matrix_fderiv]
theorem fderiv_fromRows_distributes {m m' n : Type} (f : E → Matrix m n ℂ) (f' : E → Matrix m' n ℂ) (x z : E) :
    matrix_fderiv ℂ (fun y => fromRows (f y) (f' y)) x z = fromRows (matrix_fderiv ℂ f x z) (matrix_fderiv ℂ f' x z) := by
  ext (i | i) j <;> rfl
theorem analyticAt_fromRows_of_analyticAt_entries {m m' n : Type} {f : E → Matrix m n ℂ} {f' : E → Matrix m' n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (h' : ∀ i j, AnalyticAt ℂ (fun y => f' y i j) x) :
    ∀ i j, AnalyticAt ℂ (fun y => fromRows (f y) (f' y) i j) x := by
  rintro (i | i) j
  exacts [h i j, h' i j]
theorem fderiv_const_matrix_mul {l m n : Type} [Fintype m] (A : Matrix l m ℂ) {f : E → Matrix m n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (z : E) : matrix_fderiv ℂ (fun y => A * f y) x z = A * matrix_fderiv ℂ f x z := by
  rw [frechet_derivative_matrix_product (f := fun _ => A) (fun _ _ => analyticAt_const) h, fderiv_const_x, Matrix.zero_mul, zero_add]
theorem fderiv_linear_in_direction {m n κ : Type} [Fintype κ] (f : E → Matrix m n ℂ) (x : E) (t : κ → ℂ) (z : κ → E) :
    matrix_fderiv ℂ f x (∑ p, t p • z p) = ∑ p, t p • matrix_fderiv ℂ f x (z p) := by
  ext i j
  simp only [matrix_fderiv, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
end

theorem fderiv_sym_eq_sym (v z : upper_triangle_function g) : matrix_fderiv ℂ (fun y => sym y) v z = sym z := by
  have h1 := fderiv_sym_eq_sym_fderiv (g := g) (differentiableAt_id (x := v)) z
  rw [fderiv_id] at h1
  exact h1

theorem analyticAt_den_sym_entry (γ : multiplicative_submultiplicative g) (v : upper_triangle_function g) (i j : Fin g) : AnalyticAt ℂ (fun y => den γ.1 (sym y) i j) v :=
  (analytic_at_matrix_product (f := fun _ => (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) (fun _ _ => analyticAt_const)
    (sym_entry_analytic analyticAt_id) i j).add analyticAt_const

theorem fromRows_one_mul_J_eq_sub (τ a b : triplet_structure g) : (fromRows τ (1 : triplet_structure g))ᵀ * Matrix.J (Fin g) ℂ * fromRows a b = a - τᵀ * b := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]

theorem hypotheses_e_instance : hypotheses_e_implies_fderiv_identity := by
  intro _ prove_group_action_analyticity g γ v z hd
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ y in 𝓝 v, (den γ.1 (sym y)).det ≠ 0 := (analytic_at_matrix_det (analyticAt_den_sym_entry γ v)).continuousAt.eventually_ne hd
  obtain ⟨han, -, hP, -⟩ := (prove_group_action_analyticity g v).2 γ hd
  have h1 := fderiv_congr_eventuallyEq (𝕜 := ℂ) (homogeneous_form_eval_diophantine_approximation_main_2.mono fun y hy => ((prove_group_action_analyticity g y).2 γ hy).2.2.1) z
  rw [fderiv_const_matrix_mul (f := fun y => fromRows (sym y) (1 : triplet_structure g)) _
      (analyticAt_fromRows_of_analyticAt_entries (f' := fun _ => 1) (sym_entry_analytic analyticAt_id) fun _ _ => analyticAt_const),
    frechet_derivative_matrix_product (f := fun y => fromRows (sym (extend_action γ y)) (1 : triplet_structure g))
      (analyticAt_fromRows_of_analyticAt_entries (f' := fun _ => 1) (sym_entry_analytic han) fun _ _ => analyticAt_const) (analyticAt_den_sym_entry γ v),
    fderiv_fromRows_distributes, fderiv_fromRows_distributes, fderiv_const_x, fderiv_sym_eq_sym_fderiv han.differentiableAt, fderiv_sym_eq_sym] at h1
  have h2 := congrArg (fun A => (coord_is_special ℂ γ * fromRows (sym v) (1 : triplet_structure g))ᵀ * Matrix.J (Fin g) ℂ * A) h1
  conv_rhs at h2 => rw [hP]
  have h3 : ∀ A : Matrix (topologically_generates g) (Fin g) ℂ, (coord_is_special ℂ γ * fromRows (sym v) (1 : triplet_structure g))ᵀ * Matrix.J (Fin g) ℂ *
      (coord_is_special ℂ γ * A) = (fromRows (sym v) (1 : triplet_structure g))ᵀ * Matrix.J (Fin g) ℂ * A := fun A => by
    conv_rhs => rw [← gamma_preserves_j_form ℂ γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  have h4 : ∀ (P A : Matrix (topologically_generates g) (Fin g) ℂ) (j k : triplet_structure g), (P * j)ᵀ * Matrix.J (Fin g) ℂ * (A * k) =
      jᵀ * (Pᵀ * Matrix.J (Fin g) ℂ * A) * k := fun P A j k => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [h3, Matrix.mul_add, h4, h4, fromRows_one_mul_J_eq_sub, fromRows_one_mul_J_eq_sub, fromRows_one_mul_J_eq_sub, sym_matrix_is_symmetric, sym_matrix_is_symmetric] at h2
  simpa using h2.symm

section
variable {X : Type} (𝓜 : Subalgebra ℂ (X → ℂ))
def matrix_meromorphic_entries {m n : Type} (f : X → Matrix m n ℂ) : Prop := ∀ i j, (fun v => f v i j) ∈ 𝓜
variable {𝓜}
theorem finset_sum_meromorphic {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∑ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.sum_mem (t := s) fun k _ => h k
  rwa [Finset.sum_fn] at this
theorem finset_prod_meromorphic {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∏ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.prod_mem (t := s) fun k _ => h k
  rwa [Finset.prod_fn] at this
theorem constant_function_is_meromorphic (c : ℂ) : (fun _ => c) ∈ 𝓜 := 𝓜.algebraMap_mem c
theorem matrix_meromorphic_entries.const {m n : Type} (A : Matrix m n ℂ) : matrix_meromorphic_entries 𝓜 fun _ => A := fun _ _ => constant_function_is_meromorphic _
theorem matrix_meromorphic_entries.mul {l m n : Type} [Fintype m] {f : X → Matrix l m ℂ} {f' : X → Matrix m n ℂ} (h : matrix_meromorphic_entries 𝓜 f)
    (h' : matrix_meromorphic_entries 𝓜 f') : matrix_meromorphic_entries 𝓜 fun v => f v * f' v := fun i j =>
  finset_sum_meromorphic Finset.univ fun k => 𝓜.mul_mem (h i k) (h' k j)
theorem matrix_meromorphic_entries.transpose_2 {m n : Type} {f : X → Matrix m n ℂ} (h : matrix_meromorphic_entries 𝓜 f) : matrix_meromorphic_entries 𝓜 fun v => (f v)ᵀ := fun i j => h j i
theorem matrix_meromorphic_entries.smul {m n : Type} {f : X → Matrix m n ℂ} {c : X → ℂ} (hc : c ∈ 𝓜) (h : matrix_meromorphic_entries 𝓜 f) :
    matrix_meromorphic_entries 𝓜 fun v => c v • f v := fun i j => 𝓜.mul_mem hc (h i j)
theorem matrix_meromorphic_entries.det {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : matrix_meromorphic_entries 𝓜 f) :
    (fun v => (f v).det) ∈ 𝓜 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact finset_sum_meromorphic _ fun σ => 𝓜.mul_mem (constant_function_is_meromorphic _) (finset_prod_meromorphic _ fun i => h (σ i) i)
theorem matrix_meromorphic_entries.val_adjugate {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : matrix_meromorphic_entries 𝓜 f) :
    matrix_meromorphic_entries 𝓜 fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine matrix_meromorphic_entries.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases hh : a = j
  · subst hh
    simp only [Matrix.updateRow_self]
    exact constant_function_is_meromorphic _
  · simp only [Matrix.updateRow_ne hh]
    exact h a b
theorem matrix_meromorphic_entries.action_preserves_membership {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : matrix_meromorphic_entries 𝓜 f)
    (hd : (fun v => (f v).det⁻¹) ∈ 𝓜) : matrix_meromorphic_entries 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.val_adjugate.smul hd
end

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
