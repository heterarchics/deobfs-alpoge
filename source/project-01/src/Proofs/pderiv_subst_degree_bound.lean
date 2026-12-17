import Proofs.solution_lifting_property

noncomputable section
namespace bounded_height_framework_2.field_jacobian_criterion_main.cone_data_transcendence_cone_existence
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.One
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace main_theorem_implication_height_bound_main_4

theorem aeval_split_sum_elim {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x P = aeval (Sum.elim c x) P := by
  rw [ring_hom_from_pq, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst_composition {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst_commute_jacobian_degree_bounds {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_R {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [pderiv_subst_commute_jacobian_degree_bounds, aeval_subst_composition]

theorem approx_monotone_in_bound_v2 (hB : polynomial_l1_norm_height) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : bounded_rational_expression g w y) : bounded_rational_expression g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem coeff_bound_zero_coefficient_bound_shift (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem degree_pderiv (hB : polynomial_l1_norm_height) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (h : bounded_height_number_field_conditions g P) (i : τ) :
    bounded_height_number_field_conditions (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem height_rename_height_degree_bounds_2 (hB : polynomial_l1_norm_height) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (h : bounded_height_number_field_conditions g P)
    (f : τ → τ') : bounded_height_number_field_conditions g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem degree_bound_ite_constant (hB : polynomial_l1_norm_height) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    bounded_height_number_field_conditions g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact coeff_bound_zero_coefficient_bound_shift hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r) {c₀ : 𝓛.γ → F}

def jacobian_matrix_jacobian_degree_bound : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def sigma_indicator_vector (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def modified_jacobian_matrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def constraint_indicator_vector (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem tangent_space_triviality {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (h_extra_37 : tale_point_data 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with left_kernel_of_one_minus_eps
  have det_bound_divisibility : J.det ≠ 0 := by
    have h := h_extra_37.h_det_ne_zero_14
    rw [det_ratio_def, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [left_kernel_of_one_minus_eps, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aeval_pderiv_R]
  have ratio_le_sum_cross : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, left_kernel_of_one_minus_eps, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility ratio_le_sum_cross
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

omit [Fintype σ] in
theorem jacobian_entry_degree_bound (hB : polynomial_l1_norm_height) {g : ℕ} (hS : 𝓛.size_bound_class g) (a l : σ ⊕ Fin r) :
    bounded_height_number_field_conditions (2 * g) (jacobian_matrix_jacobian_degree_bound 𝓛 a l) := by
  rcases a with j | i
  · simp only [jacobian_matrix_jacobian_degree_bound, Matrix.of_apply, Sum.elim_inl]
    exact degree_bound_ite_constant hB _ _
  · exact degree_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem of_jacobian_degree_bound_2 (hB : polynomial_l1_norm_height) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) : bounded_height_number_field_conditions (2 * g) (sigma_indicator_vector 𝓛 i a) := by
  rcases a with j | i'
  · exact degree_bound_ite_constant hB _ _
  · exact coeff_bound_zero_coefficient_bound_shift hB _

omit [Fintype σ] in
theorem of_jacobian_degree_bound_3 (hB : polynomial_l1_norm_height) {g : ℕ} (hS : 𝓛.size_bound_class g) (a l : σ ⊕ Fin r) :
    bounded_height_number_field_conditions (2 * g) (modified_jacobian_matrix 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact degree_bound_ite_constant hB _ _
    · simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact height_rename_height_degree_bounds_2 hB (degree_pderiv hB (hS.2.1 j) (.inr l')) _
      · exact coeff_bound_zero_coefficient_bound_shift hB _
  · exact degree_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem of_jacobian_degree_bound_4 (hB : polynomial_l1_norm_height) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    bounded_height_number_field_conditions (2 * g) (constraint_indicator_vector 𝓛 k a) := by
  rcases a with j | i'
  · exact degree_bound_ite_constant hB _ _
  · exact coeff_bound_zero_coefficient_bound_shift hB _

theorem V_matrix_jacobian_identity (h_extra_37 : tale_point_data 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (jacobian_matrix_jacobian_degree_bound 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (sigma_indicator_vector 𝓛 i a) := by
  rcases a with j | i'
  · simp [jacobian_matrix_jacobian_degree_bound, sigma_indicator_vector, apply_ite, h_extra_37.dual i j]
  · simpa [jacobian_matrix_jacobian_degree_bound, sigma_indicator_vector, aeval_split_sum_elim] using h_extra_37.tangent i i'

theorem V_kernel_trivial (h_extra_37 : tale_point_data 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (jacobian_matrix_jacobian_degree_bound 𝓛 a l) * u l = 0) : u = 0 := by
  refine tangent_space_triviality 𝓛 h_extra_37 u (fun j => ?_) (fun i => ?_)
  · simpa [jacobian_matrix_jacobian_degree_bound, apply_ite] using hu (.inl j)
  · simpa only [jacobian_matrix_jacobian_degree_bound, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem A_matrix_jacobian_identity (h_extra_37 : tale_point_data 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (modified_jacobian_matrix 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (constraint_indicator_vector 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [modified_jacobian_matrix, constraint_indicator_vector, apply_ite, h_extra_37.rational_independence_exponentiation k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have kernel_nonzero : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h_extra_37.shift_le_x k).2 j hj
      simp only [aeval_split_sum_elim] at h
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [constraint_indicator_vector, kernel_nonzero, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [modified_jacobian_matrix, constraint_indicator_vector, aeval_split_sum_elim] using (h_extra_37.shift_le_x k).1 i'

theorem A_kernel_trivial (h_extra_37 : tale_point_data 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (modified_jacobian_matrix 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h_extra_37.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type, Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename, Sum.elim_comp_map] at h
      simp only [aeval_pderiv_R, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact tangent_space_triviality 𝓛 h_extra_37 u (fun j => congrFun hσ j)
    (fun i => by simpa only [modified_jacobian_matrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end main_theorem_implication_height_bound_main_4

open main_theorem_implication_height_bound_main_4 in
theorem main_result_height_bound_main_4_3 : main_theorem_implication_height_bound_main_4 := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS h_extra_37 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤ aux_bound_ng (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, aux_bound_ng]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact approx_monotone_in_bound_v2 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (jacobian_matrix_jacobian_degree_bound 𝓛) (sigma_indicator_vector 𝓛 i)
      (V i) (jacobian_entry_degree_bound hB hS) (of_jacobian_degree_bound_2 hB g i) (V_kernel_trivial h_extra_37) (V_matrix_jacobian_identity h_extra_37 i) l)
  · exact approx_monotone_in_bound_v2 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (modified_jacobian_matrix 𝓛) (constraint_indicator_vector 𝓛 k)
      (A k) (of_jacobian_degree_bound_3 hB hS) (of_jacobian_degree_bound_4 hB g k) (A_kernel_trivial h_extra_37) (A_matrix_jacobian_identity h_extra_37 k) l)

end bounded_height_framework_2.field_jacobian_criterion_main.cone_data_transcendence_cone_existence
