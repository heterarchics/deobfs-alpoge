module

public import Proofs.jordan_block_gauss_sum
public import Proofs.submodule_rank_lattice
public import Proofs.poly_degree_bounds_2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
namespace step_filtration_projection
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_map_preserves_span (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (singletons_iInf fun _ : ι => S).1) :
    base_tag_true M.W t x ∈ (singletons_iInf fun _ : κ => S).1 := by
  refine (pi_sub_mem_iff _ _).2 fun k => ?_
  have e : (fun _ : Unit => base_tag_true M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [mulVec_apply_x]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((pi_sub_mem_iff _ _).1 hx i)

theorem invertible_matrix_span_membership [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : base_tag_true M.W t x ∈ (singletons_iInf fun _ : ι => S).1) : x ∈ (singletons_iInf fun _ : ι => S).1 := by
  have := matrix_map_preserves_span t⁻¹ hx
  rwa [matrix_apply_mul, Matrix.nonsing_inv_mul t ht.isUnit, mulVec_one_x] at this

theorem rank_le_of_map (t : Matrix κ ι K) (A : M.Sub ι) : log_cubed_bound (M := M) (A.map t) ≤ log_cubed_bound A := by
  rw [entropy_map_add_comap t A]
  exact le_add_of_nonneg_right (rank_nonneg_matrix_rank_submodule _)

theorem rank_subadditivity_under_map (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    log_cubed_bound A ≤ log_cubed_bound (M := M) (A ⊓ Z.reindex_T t) + log_cubed_bound B := by
  have h₁ := entropy_map_add_comap t A
  have h₂ := entropy_map_add_comap t (A ⊓ Z.reindex_T t)
  have h₃ := modular_law (M := M) (A.map t) Z
  have h₄ := modular_law B Z
  have h₅ := rank_mono_2 (M := M) (sup_le h le_sup_right)
  have h₆ := rank_nonneg_matrix_rank_submodule (B ⊓ Z)
  rw [sub_map_inf_comap, inf_assoc, inf_eq_right.2 (sub_comap_mono t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem column_proportional_rank_inequality {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : pair_valuation_existence.bool_injection g A e ≤ pair_valuation_existence.bool_injection g' A e := by
  have hl : matrix_row_to_poly g 0 = C c * matrix_row_to_poly g' 0 := by simp [matrix_row_to_poly, h, mul_add, mul_assoc]
  have := pair_valuation_existence.block_submodule_map_between_matrices g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * matrix_row_to_poly g 1 ^ (e - 1 - i), pair_valuation_existence.product_degree_bound_polynomial_basis_filtration_scaling_2 (m := 0) (by rw [← C_pow, natDegree_C]) (pair_valuation_existence.degree_bound_of_entry_power g hi) le_rfl, by
      simp only [pair_valuation_existence.basis_repr_decomposition, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [pair_valuation_existence.identity_linear_map_matrix_is_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one] at this

theorem rank_sum_bound {a : good_tuple_structure_truncated_gauge_approximation M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).reindex_T (bidiagonal_matrix p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    log_cubed_bound (a e) ≤ ∑ r ∈ Finset.range e, log_cubed_bound (M := M) ((a (r + 1)).map (pair_to_monomial_matrix p (r + 1))) := by
  induction e with
  | zero => rw [submodule_eq_of_isEmpty (a 0) ⊥, val_bot_eq_zero_matroid_filtration_valuation, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, entropy_map_add_comap (pair_to_monomial_matrix p (e + 1)), pair_kernel_is_line hp, inf_comm, ← sub_map_comap]
    linarith [rank_le_of_map (bidiagonal_matrix p.2 (-p.1) e) ((a (e + 1)).reindex_T (bidiagonal_matrix p.2 (-p.1) e)), rank_mono_2 (h e)]

theorem eval2_mul_coeff_identity (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    pair_to_monomial_matrix (s, 1) e' * poly_shift_matrix q e e' = q.eval s • pair_to_monomial_matrix (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, pair_to_monomial_matrix, poly_shift_matrix, this, mul_comm]

variable {k : ℕ} (D : bounded_degree_polynomial_system M k)

def product_polynomial_power (i : ℕ) : K[X] := ∏ v, matrix_row_to_poly (D.g v) 0 ^ i

theorem product_polynomial_degree_bound_step_filtration_projection_2 (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, matrix_row_to_poly (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => pair_valuation_existence.matrix_entry_power_degree_bound _ 0 i).trans_eq (smul_eq_mul ..))

theorem full_product_polynomial_degree_bound (i : ℕ) : (product_polynomial_power D i).natDegree ≤ k * i := by
  simpa [product_polynomial_power] using product_polynomial_degree_bound_step_filtration_projection_2 D Finset.univ i

def predicate_closed_under_iterate (S : M.Sub Unit) (i : ℕ) : good_tuple_structure_truncated_gauge_approximation M := fun e =>
  (D.atom_collection (k * i + e) ⊓ singletons_iInf fun _ => S).reindex_T (poly_shift_matrix (product_polynomial_power D i) e (k * i + e))

theorem filtered_submodule_membership_step_filtration_projection {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (singletons_iInf fun _ => S).1)
    (hx : ∀ v, x ∈ (pair_valuation_existence.bool_injection (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (predicate_closed_under_iterate D S i e).1 := by
  refine mem_sub_comap.2 ⟨cocycle_rotation_degree_bounds.mem_iInf_iff_forall_mem.2 fun v => ?_, matrix_map_preserves_span _ hS⟩
  refine pair_valuation_existence.block_submodule_map_between_matrices (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (product_polynomial_power D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := product_polynomial_degree_bound_step_filtration_projection_2 D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, pair_valuation_existence.product_degree_bound_polynomial_basis_filtration_scaling_2 hd (pair_valuation_existence.degree_bound_of_entry_power (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, product_polynomial_power, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), pair_valuation_existence.basis_repr_decomposition]
    ring

variable [Infinite K]

theorem exists_property : ∃ s : K, ∀ v, (matrix_row_to_poly (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, matrix_row_to_poly (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    simp only [matrix_row_to_poly, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem step_bound_via_filtration (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    log_cubed_bound (predicate_closed_under_iterate D S i e) ≤ ∑ r ∈ Finset.range e, log_cubed_bound (M := M) (S ⊓ (D.mk_step_function_data.ef p).step (D.total_rank_sum - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_property D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.exists_nonvanishing_homogeneous (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [bounded_degree_polynomial_system.linear_map_preserves_reduction] at h
    simp only [matrix_row_to_poly, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := full_product_polynomial_degree_bound D i
  refine (rank_sum_bound hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : poly_shift_matrix (product_polynomial_power D i) (e + 1) (k * i + e + 1) * bidiagonal_matrix 1 (-s) e =
        bidiagonal_matrix 1 (-s) (k * i + e) * poly_shift_matrix (product_polynomial_power D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [binary_fn_equals_poly_fn, pair_valuation_existence.mul_left_matrix_eq_linear_map_matrix]
      rw [pair_valuation_existence.matrix_rep_multiplicative_polynomial_basis_filtration_scaling _ _ _ fun j hj => pair_valuation_existence.product_degree_bound_polynomial_basis_filtration_scaling_2 h₁ (pair_valuation_existence.pow_degree_bound_polynomial_basis_filtration_scaling hj) le_rfl,
        pair_valuation_existence.matrix_rep_multiplicative_polynomial_basis_filtration_scaling _ _ _ fun j hj => pair_valuation_existence.product_degree_bound_polynomial_basis_filtration_scaling_2 hd (pair_valuation_existence.pow_degree_bound_polynomial_basis_filtration_scaling hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (product_polynomial_power D i)]
    intro x hx
    have hx' : base_tag_true M.W (bidiagonal_matrix 1 (-s) (k * i + e)) (base_tag_true M.W (poly_shift_matrix (product_polynomial_power D i) e (k * i + e)) x) ∈
        (D.atom_collection (k * i + e + 1) ⊓ singletons_iInf fun _ => S).1 := by
      rw [matrix_apply_mul, ← comm, ← matrix_apply_mul]
      exact hx
    exact ⟨(D.succ_valuation_identity (α := 1) (β := -s) hoff _).le hx'.1, (good_tuple_structure_truncated_gauge_approximation.const_seq_isCompleteLattice S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.make_bound_element (k * i + r + 1)).combine_x (integral_element_structure.const S)
    have h₁ : (predicate_closed_under_iterate D S i (r + 1)).map (pair_to_monomial_matrix (s, 1) (r + 1)) ≤ 𝔟.ef (s, 1) := by
      have hc : (product_polynomial_power D i).eval s ≠ 0 := by
        rw [product_polynomial_power, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← submodule_map_smul_matrix_eq hc.isUnit, ← eval2_mul_coeff_identity s (e' := k * i + (r + 1)) (by omega), ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]
      refine le_iSup_of_le (k * i + r + 1) (sub_map_mono _ ((sub_comap_map_le_submodule_lattice_operations _ _).trans ?_))
      exact inf_le_inf_right _ (D.single_lower_le_upper_bound le_rfl)
    have h₂ : 𝔟.ef p ≤ S ⊓ (D.mk_step_function_data.ef p).step (D.total_rank_sum - (k * i + r : ℕ)) := by
      refine le_inf ((integral_element_structure.valuation_monotone_in_basis (fun _ => inf_le_right) p).trans_eq (integral_element_structure.const_eval_eq S p)) ?_
      have : D.top_index (D.total_rank_sum - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [bounded_degree_polynomial_system.top_index, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [bounded_degree_polynomial_system.step_commutes_with_scaling_step_submodule_rank_defects, this]
      exact integral_element_structure.valuation_monotone_in_basis (fun _ => inf_le_left) p
    exact (rank_mono_2 h₁).trans (((𝔟.pointwise_equals_global_limit hs₀).trans (𝔟.pointwise_equals_global_limit hp).symm).trans_le (rank_mono_2 h₂))

end step_filtration_projection
end entropy_decomposition_determinant.matrix_step_filtration_foundations
