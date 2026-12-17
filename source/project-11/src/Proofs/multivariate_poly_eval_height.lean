import Proofs.height_bound_constructions

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)

namespace jacobian_degree_bound

theorem eval_split_vars_eq_aeval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P = aeval (Sum.elim c x) P := by
  rw [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem subst_then_aeval_eq_eval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (height_bound_framework_3.recursive_height_bound_chain.subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [height_bound_framework_3.recursive_height_bound_chain.subst]
  | add q q' hq hq' => simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst_eq_pderiv_inr {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (height_bound_framework_3.recursive_height_bound_chain.subst c q) = height_bound_framework_3.recursive_height_bound_chain.subst c (pderiv (Sum.inr l)
        q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [height_bound_framework_3.recursive_height_bound_chain.subst]
  | add q q' hq hq' => simp only [height_bound_framework_3.recursive_height_bound_chain.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [height_bound_framework_3.recursive_height_bound_chain.subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst_eq_aeval_pderiv_inr {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (height_bound_framework_3.recursive_height_bound_chain.subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l)
        q) := by
  rw [pderiv_subst_eq_pderiv_inr, subst_then_aeval_eq_eval]

theorem degree_bound_monotone_jacobian_degree_bound (hB : polynomial_l1_norm_height) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : bounded_rational_expression g w y) : bounded_rational_expression g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem of_zero_x (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem degree_pderiv (hB : polynomial_l1_norm_height) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : main_estimates_and_descent g P) (i : τ) :
    main_estimates_and_descent (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem height_rename_preserves (hB : polynomial_l1_norm_height) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : main_estimates_and_descent g P)
    (f : τ → τ') : main_estimates_and_descent g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem degree_bound_ite_constant (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    main_estimates_and_descent g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact of_zero_x hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r)

def jacobian_matrix_def_jacobian_degree_height : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def sigma_indicator_vector (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def modified_jacobian_matrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def constraint_indicator_vector (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem kernel_trivial_on_sigma_inr {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (h_extra_7 : 𝓛.good_point_structure_auxiliary_data_good_points x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with left_kernel_of_one_minus_eps
  have det_bound_divisibility : J.det ≠ 0 := by
    have h := h_extra_7.h_det_ne_zero_2
    rw [jacobian_matrix_outside_set, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [left_kernel_of_one_minus_eps, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aeval_pderiv_subst_eq_aeval_pderiv_inr]
  have boolean_component_weight : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, left_kernel_of_one_minus_eps, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility boolean_component_weight
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}

omit [Fintype σ] in
theorem jacobian_entry_degree_bound (hB : polynomial_l1_norm_height) {g : ℕ} (hS : 𝓛.size_parameter_class g) (a l : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (jacobian_matrix_def_jacobian_degree_height 𝓛 a l) := by
  rcases a with j | i
  · simp only [jacobian_matrix_def_jacobian_degree_height, Matrix.of_apply, Sum.elim_inl]
    exact degree_bound_ite_constant hB _ _
  · exact degree_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem height_doubles (hB : polynomial_l1_norm_height) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (sigma_indicator_vector 𝓛 i a) := by
  rcases a with j | i'
  · exact degree_bound_ite_constant hB _ _
  · exact of_zero_x hB _

omit [Fintype σ] in
theorem of_jacobian_degree_bound_3 (hB : polynomial_l1_norm_height) {g : ℕ} (hS : 𝓛.size_parameter_class g) (a l : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (modified_jacobian_matrix 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact degree_bound_ite_constant hB _ _
    · simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact height_rename_preserves hB (degree_pderiv hB (hS.2.1 j) (.inr l')) _
      · exact of_zero_x hB _
  · exact degree_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem of_jacobian_degree_bound_4 (hB : polynomial_l1_norm_height) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    main_estimates_and_descent (2 * g) (constraint_indicator_vector 𝓛 k a) := by
  rcases a with j | i'
  · exact degree_bound_ite_constant hB _ _
  · exact of_zero_x hB _

theorem jacobian_V_product_identity (h_extra_7 : 𝓛.good_point_structure_auxiliary_data_good_points x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (jacobian_matrix_def_jacobian_degree_height 𝓛 a l) * V i l =
        aeval (Sum.elim 𝓛.c x) (sigma_indicator_vector 𝓛 i a) := by
  rcases a with j | i'
  · simp [jacobian_matrix_def_jacobian_degree_height, sigma_indicator_vector, apply_ite, h_extra_7.dual i j]
  · simpa [jacobian_matrix_def_jacobian_degree_height, sigma_indicator_vector, eval_split_vars_eq_aeval] using h_extra_7.tangent i i'

theorem pairing_V_nondegenerate (h_extra_7 : 𝓛.good_point_structure_auxiliary_data_good_points x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (jacobian_matrix_def_jacobian_degree_height 𝓛 a l) * u l = 0) : u = 0 := by
  refine kernel_trivial_on_sigma_inr 𝓛 h_extra_7 u (fun j => ?_) (fun i => ?_)
  · simpa [jacobian_matrix_def_jacobian_degree_height, apply_ite] using hu (.inl j)
  · simpa only [jacobian_matrix_def_jacobian_degree_height, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem jacobian_A_product_identity (h_extra_7 : 𝓛.good_point_structure_auxiliary_data_good_points x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (modified_jacobian_matrix 𝓛 a l) * A k l =
        aeval (Sum.elim 𝓛.c x) (constraint_indicator_vector 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [modified_jacobian_matrix, constraint_indicator_vector, apply_ite, h_extra_7.rational_independence_exponentiation k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have kernel_nonzero : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h_extra_7.shift_le_x k).2 j hj
      simp only [eval_split_vars_eq_aeval] at h
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [constraint_indicator_vector, kernel_nonzero, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [modified_jacobian_matrix, constraint_indicator_vector, eval_split_vars_eq_aeval] using (h_extra_7.shift_le_x k).1 i'

theorem kernel_of_trivial (h_extra_7 : 𝓛.good_point_structure_auxiliary_data_good_points x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (modified_jacobian_matrix 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h_extra_7.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
        aeval_rename, Sum.elim_comp_map] at h
      simp only [aeval_pderiv_subst_eq_aeval_pderiv_inr, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact kernel_trivial_on_sigma_inr 𝓛 h_extra_7 u (fun j => congrFun hσ j)
    (fun i => by simpa only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end jacobian_degree_bound

open jacobian_degree_bound in
theorem main_module_theorem_bounded_height_main_theorem : jacobian_degree_bound := by
  intro hB hC σ _ _ r g 𝓛 x V A hS h_extra_7 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      aux_bound_ng (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, aux_bound_ng]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact degree_bound_monotone_jacobian_degree_bound hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (jacobian_matrix_def_jacobian_degree_height 𝓛)
      (sigma_indicator_vector 𝓛 i) (V i) (jacobian_entry_degree_bound hB hS) (height_doubles hB g i) (pairing_V_nondegenerate h_extra_7)
          (jacobian_V_product_identity h_extra_7 i) l)
  · exact degree_bound_monotone_jacobian_degree_bound hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (modified_jacobian_matrix 𝓛)
      (constraint_indicator_vector 𝓛 k) (A k) (of_jacobian_degree_bound_3 hB hS) (of_jacobian_degree_bound_4 hB g k) (kernel_of_trivial h_extra_7)
          (jacobian_A_product_identity h_extra_7 k) l)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
