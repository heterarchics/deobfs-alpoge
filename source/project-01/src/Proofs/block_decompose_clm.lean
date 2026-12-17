import Proofs.product_manifold_charts
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.product_manifold_block_decomposition
variable {n r : ℕ}

theorem block_decompose_left_inverse (y : Fin r → E n) (i : Fin r) : index_var (lift_concat y) i = y i := by
  funext j; simp only [index_var, lift_concat, Equiv.symm_apply_apply]
theorem block_decompose_right_inverse (y : E (r * n)) : lift_concat (fun i => index_var y i) = y := by
  funext a; simp only [index_var, lift_concat, Prod.mk.eta, Equiv.apply_symm_apply]
theorem block_extract_single (i i' : Fin r) (j : Fin n) (c : ℂ) :
    index_var (Pi.single (finProdFinEquiv (i', j)) c : E (r * n)) i = if i = i' then Pi.single j c else 0 := by
  funext k
  by_cases h : i = i' <;> simp [index_var, Pi.single_apply, h]

def block_map (f : Fin r → E n → E n) : E (r * n) → E (r * n) := fun z => lift_concat fun i => f i (index_var z i)

section
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
def block_projection_clm (i : Fin r) : E (r * n) →L[𝕜] E n := ContinuousLinearMap.pi fun j => .proj (finProdFinEquiv (i, j))
def block_assembly_clm : (Fin r → E n) →L[𝕜] E (r * n) := ContinuousLinearMap.pi fun a =>
  (ContinuousLinearMap.proj (finProdFinEquiv.symm a).2 : E n →L[𝕜] ℂ) ∘L .proj (finProdFinEquiv.symm a).1
variable {𝕜}
def main_existence_theorem_homogeneous_approximation_4 (A : Fin r → E n →L[𝕜] E n) : E (r * n) →L[𝕜] E (r * n) := block_assembly_clm 𝕜 ∘L ContinuousLinearMap.pi fun i => A i ∘L block_projection_clm 𝕜 i
theorem block_diagonal_clm_apply (A : Fin r → E n →L[𝕜] E n) (w : E (r * n)) : main_existence_theorem_homogeneous_approximation_4 A w = lift_concat fun i => A i (index_var w i) := rfl
theorem block_map_has_fderiv {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, DifferentiableAt 𝕜 (f i) (index_var z i)) :
    HasFDerivAt (block_map f) (main_existence_theorem_homogeneous_approximation_4 fun i => fderiv 𝕜 (f i) (index_var z i)) z :=
  (block_assembly_clm 𝕜).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => HasFDerivAt.comp z (h i).hasFDerivAt (block_projection_clm 𝕜 i).hasFDerivAt)
theorem block_map_cont_diff {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt 𝕜 ∞ (f i) (index_var z i)) : ContDiffAt 𝕜 ∞ (block_map f) z :=
  (block_assembly_clm 𝕜).contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => ContDiffAt.comp z (h i) (block_projection_clm 𝕜 i).contDiff.contDiffAt)
theorem block_diagonal_clm_comp (A B : Fin r → E n →L[𝕜] E n) : main_existence_theorem_homogeneous_approximation_4 A ∘L main_existence_theorem_homogeneous_approximation_4 B = main_existence_theorem_homogeneous_approximation_4 fun i => A i ∘L B i := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, block_diagonal_clm_apply, block_decompose_left_inverse]
end

theorem block_diagonal_clm_restriction (A : Fin r → E n →L[ℝ] E n) : P_monotone_decreasing (main_existence_theorem_homogeneous_approximation_4 A) = main_existence_theorem_homogeneous_approximation_4 fun i => P_monotone_decreasing (A i) :=
  ContinuousLinearMap.ext fun _ => funext fun _ => rfl

def swap_flag : Fin (r * n) ≃ Fin n × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
def mollified_bound (g : Fin r → sq_matrix n) : sq_matrix (r * n) := (blockDiagonal g).submatrix swap_flag swap_flag
theorem block_diag_matrix_entry (g : Fin r → sq_matrix n) (i i' : Fin r) (j j' : Fin n) :
    mollified_bound g (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = if i = i' then g i j j' else 0 := by
  simp only [mollified_bound, swap_flag, submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    blockDiagonal_apply]
theorem block_diag_to_matrix_commutes (A : Fin r → E n →L[ℝ] E n) : to_matrix (main_existence_theorem_homogeneous_approximation_4 A) = mollified_bound fun i => to_matrix (A i) := by
  ext a b
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [block_diag_matrix_entry]
  show index_var (main_existence_theorem_homogeneous_approximation_4 A (Pi.single _ 1)) i j = _
  rw [block_diagonal_clm_apply, block_decompose_left_inverse, block_extract_single]
  by_cases h : i = i' <;> simp [h, to_matrix]
theorem block_diag_pull_commutes (A : Fin r → E n →L[ℝ] E n) (g : Fin r → sq_matrix n) : pull (main_existence_theorem_homogeneous_approximation_4 A) (mollified_bound g) = mollified_bound fun i => pull (A i) (g i) := by
  unfold pull
  rw [block_diag_to_matrix_commutes]
  unfold mollified_bound
  rw [transpose_submatrix, ← submatrix_map, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal_transpose,
    blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul, ← blockDiagonal_mul]
theorem block_diag_bilinear_decomp (g : Fin r → sq_matrix n) (w v : E (r * n)) : w ⬝ᵥ mollified_bound g *ᵥ v = ∑ i, index_var w i ⬝ᵥ g i *ᵥ index_var v i := by
  simp only [dotProduct, mulVec]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [block_diag_matrix_entry, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl
theorem block_diag_quadratic_form_decomp (g : Fin r → sq_matrix n) (w : E (r * n)) : quadratic_form_re (mollified_bound g) w = ∑ i, quadratic_form_re (g i) (index_var w i) := by
  unfold quadratic_form_re
  rw [block_diag_bilinear_decomp, Complex.re_sum]
  rfl
theorem block_diag_pos_def_product_manifold_block_decomposition {g : Fin r → sq_matrix n} (h : ∀ i, (g i).PosDef) : (mollified_bound g).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold mollified_bound IsHermitian
    rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, funext fun i => (h i).1.eq]
  · rw [block_diag_bilinear_decomp]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact Finset.sum_pos' (fun l _ => (h l).posSemidef.dotProduct_mulVec_nonneg (index_var x l))
      ⟨i, Finset.mem_univ _, (h i).dotProduct_mulVec_pos (x := index_var x i) fun e => ha (congrFun e j)⟩

def pi_equiv_prod_homeomorph : (Fin r → E n) ≃ₜ E (r * n) where
  toFun := lift_concat
  invFun y := fun i => index_var y i
  left_inv y := funext (block_decompose_left_inverse y)
  right_inv := block_decompose_right_inverse
  continuous_toFun := (block_assembly_clm ℂ).continuous
  continuous_invFun := continuous_pi fun i => (block_projection_clm ℂ i).continuous

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : Y ≃ₜ (Fin r → X))
def is_pi_partial_homeomorph (c : Fin r → refined_local_solution_data n X) (c' : refined_local_solution_data (r * n) Y) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = lift_concat fun i => c i (π y i)
def mk (c : Fin r → refined_local_solution_data n X) : refined_local_solution_data (r * n) Y :=
  π.transOpenPartialHomeomorph ((OpenPartialHomeomorph.pi c).transHomeomorph pi_equiv_prod_homeomorph)
theorem mk_pi_is_pi (c : Fin r → refined_local_solution_data n X) : is_pi_partial_homeomorph π c (mk π c) :=
  ⟨Set.ext fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩, fun _ _ => rfl⟩

variable {π} {c d : Fin r → refined_local_solution_data n X} {c' d' : refined_local_solution_data (r * n) Y} {y : Y}
theorem is_pi_partial_homeomorph.mem_2 (h : is_pi_partial_homeomorph π c c') : y ∈ c'.source ↔ ∀ i, π y i ∈ (c i).source := by rw [h.1]; rfl
theorem is_pi_partial_homeomorph.at (h : is_pi_partial_homeomorph π c c') (hy : y ∈ c'.source) (i : Fin r) : index_var (c' y) i = c i (π y i) := by rw [h.2 y hy, block_decompose_left_inverse]
theorem is_pi_partial_homeomorph.ev (h : is_pi_partial_homeomorph π c c') (hy : y ∈ c'.source) {P : Fin r → E n → Prop} (hP : ∀ i, ∀ᶠ z in 𝓝 (c i (π y i)), P i z) :
    ∀ᶠ z in 𝓝 (c' y), ∃ x ∈ c'.source, z = c' x ∧ ∀ i, P i (c i (π x i)) := by
  have e : ∀ i, ∀ᶠ z in 𝓝 (c' y), P i (index_var z i) := fun i =>
    ((block_projection_clm ℂ i).continuous.tendsto' _ _ (h.at hy i)).eventually (hP i)
  filter_upwards [c'.open_target.mem_nhds (c'.map_source hy), eventually_all.2 e] with z hz hz'
  refine ⟨_, c'.map_target hz, (c'.right_inv hz).symm, fun i => ?_⟩
  rw [← h.at (c'.map_target hz), c'.right_inv hz]
  exact hz' i
theorem is_pi_partial_homeomorph.non_degeneracy_transfer_matrix_transcendence (h : is_pi_partial_homeomorph π c c') (h' : is_pi_partial_homeomorph π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source) :
    d' ∘ c'.symm =ᶠ[𝓝 (c' y)] block_map fun i => d i ∘ (c i).symm := by
  filter_upwards [h.ev hy (P := fun _ _ => True) fun _ => Eventually.of_forall fun _ => trivial,
    (c'.continuousAt_symm (c'.map_source hy)).preimage_mem_nhds (d'.open_source.mem_nhds (by rwa [c'.left_inv hy]))] with z hz hz'
  obtain ⟨x, hx, rfl, -⟩ := hz
  show d' (c'.symm (c' x)) = lift_concat fun i => d i ((c i).symm (index_var (c' x) i))
  rw [h'.2 _ hz', c'.left_inv hx]
  exact congrArg lift_concat (funext fun i => by rw [h.at hx, (c i).left_inv (h.mem_2.1 hx i)])
theorem is_pi_partial_homeomorph.sqrt_eight_lambda_eta (h : is_pi_partial_homeomorph π c c') (h' : is_pi_partial_homeomorph π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source)
    (hd : ∀ i, DifferentiableAt ℂ (d i ∘ (c i).symm) (c i (π y i))) :
    DifferentiableAt ℂ (d' ∘ c'.symm) (c' y) ∧ sqrt_eight_lambda_eta c' d' (c' y) = main_existence_theorem_homogeneous_approximation_4 fun i => sqrt_eight_lambda_eta (c i) (d i) (c i (π y i)) := by
  simp only [← h.at hy] at hd ⊢
  exact ⟨((block_map_has_fderiv hd).congr_of_eventuallyEq (h.non_degeneracy_transfer_matrix_transcendence h' hy hy')).differentiableAt,
    ((block_map_has_fderiv fun i => (hd i).restrictScalars ℝ).congr_of_eventuallyEq (h.non_degeneracy_transfer_matrix_transcendence h' hy hy')).fderiv⟩

variable [ChartedSpace (E n) X] [ChartedSpace (E (r * n)) Y]
  (pair_chartAt : ∀ y, is_pi_partial_homeomorph π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (h : is_pi_partial_homeomorph π c c') (hc : ∀ i, complex_differentiable_chart (c i))
include pair_chartAt h hc
theorem c_prime_is_valid : complex_differentiable_chart c' := fun x₀ x hx =>
  have q := fun i => hc i (π x₀ i) (π x i) ⟨h.mem_2.1 hx.1 i, (pair_chartAt x₀).mem_2.1 hx.2 i⟩
  ⟨(h.sqrt_eight_lambda_eta (pair_chartAt x₀) hx.1 hx.2 fun i => (q i).1).1, ((pair_chartAt x₀).sqrt_eight_lambda_eta h hx.2 hx.1 fun i => (q i).2).1⟩
theorem c_prime_projection_decomposition (hy : y ∈ c'.source) : toP c' (c' y) = main_existence_theorem_homogeneous_approximation_4 (fun i => toP (c i) (c i (π y i))) ∧
    continuous_linear_map c' (c' y) = main_existence_theorem_homogeneous_approximation_4 fun i => continuous_linear_map (c i) (c i (π y i)) := by
  have q := fun i => hc i (π y i) (π y i) ⟨h.mem_2.1 hy i, mem_chart_source _ _⟩
  have e := fun i => (c i).left_inv (h.mem_2.1 hy i)
  simp only [toP, continuous_linear_map, c'.left_inv hy, e]
  exact ⟨(h.sqrt_eight_lambda_eta (pair_chartAt y) hy (mem_chart_source _ _) fun i => (q i).1).2,
    ((pair_chartAt y).sqrt_eight_lambda_eta h (mem_chart_source _ _) hy fun i => (q i).2).2⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic.product_manifold_block_decomposition
