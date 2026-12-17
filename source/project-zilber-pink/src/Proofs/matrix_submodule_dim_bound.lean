module
public import Proofs.jordan_block_expansion
public import Proofs.submodule_matrix_rank_properties
public import Proofs.matrix_polynomial_degree_bounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
namespace step_filtration_projection
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_action_preserves_submodule_membership (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (singletons_iInf fun _ : ι => S).1) :
    multiplicative_action_instance M.W t x ∈ (singletons_iInf fun _ : κ => S).1 := by
  refine (pi_mem_iff_forall _ _).2 fun j => ?_
  rw [show (fun _ : Unit => multiplicative_action_instance M.W t x j) = ∑ i, t j i • fun _ : Unit => x i by
    funext; simp [mulVec_apply_x, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((pi_mem_iff_forall _ _).1 hx i)

theorem invertible_matrix_preserves_span_membership [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : multiplicative_action_instance M.W t x ∈ (singletons_iInf fun _ : ι => S).1) : x ∈ (singletons_iInf fun _ : ι => S).1 := by
  have h := matrix_action_preserves_submodule_membership t⁻¹ hx
  rwa [witt_matrix_action_mul, Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht), gl_rep_one] at h

theorem rank_map_leq (t : Matrix κ ι K) (A : M.Sub ι) : theta_log_map (M := M) (A.map t) ≤ theta_log_map A := by
  linarith [rank_map_decomposition t A, rank_nonneg_matrix_rank_submodule (A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥)]

theorem matrix_map_dim_bound_with_complement (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    theta_log_map A ≤ theta_log_map (M := M) (A ⊓ Z.preimage_2 t) + theta_log_map B := by
  have h₂ := rank_map_decomposition t (A ⊓ Z.preimage_2 t)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, inf_assoc, inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono t bot_le)] at h₂
  linarith [rank_map_decomposition t A, rank_modular_law_matroid_filtration_valuation (A.map t) Z, rank_modular_law_matroid_filtration_valuation B Z, rank_nonneg_matrix_rank_submodule (B ⊓ Z),
    rank_monotone_in_naturals (sup_le h le_sup_right : A.map t ⊔ Z ≤ B ⊔ Z)]

theorem scaled_column_monotone_dim_inequality {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : growth_bound_structure.sigma_w_bound g A e ≤ growth_bound_structure.sigma_w_bound g' A e := by
  have hl : matrix_row_to_poly g 0 = C c * matrix_row_to_poly g' 0 := by
    simp only [matrix_row_to_poly, congrFun h 0, congrFun h 1, Pi.smul_apply, smul_eq_mul, C_mul]; ring
  have hm := growth_bound_structure.map_submodule_bound_via_degree_factorization g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir => hA hir) fun i hi => ⟨C c ^ i * matrix_row_to_poly g 1 ^ (e - 1 - i), growth_bound_structure.natDegree_lt_imp_degree_lt ?_, ?_⟩
  · rwa [growth_bound_structure.coeff_matrix_id_is_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at hm
  · refine (natDegree_mul_le.trans ?_).trans_lt (show e - 1 - i < e - id i by simp; omega)
    rw [← C_pow, natDegree_C, zero_add]
    exact growth_bound_structure.matrix_entry_polynomial_power_degree_bound g 1 _
  · rw [LinearMap.id_apply, growth_bound_structure.ext_galois_basis, hl, mul_pow, id]; ring

theorem size_le_sum_over_finset {a : compatible_family_truncated_gauge_approximation M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).preimage_2 (bidiagonal_matrix p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    theta_log_map (a e) ≤ ∑ r ∈ Finset.range e, theta_log_map (M := M) ((a (r + 1)).map (row_vector_from_pair p (r + 1))) := by
  induction e with
  | zero => simp [show a 0 = ⊥ from Subtype.ext Submodule.eq_bot_of_subsingleton, rank_bot_zero]
  | succ e ih =>
    have hk : a (e + 1) ⊓ preimage_2 (row_vector_from_pair p (e + 1)) ⊥ =
        (preimage_2 (bidiagonal_matrix p.2 (-p.1) e) (a (e + 1))).map (bidiagonal_matrix p.2 (-p.1) e) := by
      rw [submodule_orthogonal_complement_eq_map hp, inf_comm, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, top_inf_eq]
    have h₁ := rank_map_decomposition (row_vector_from_pair p (e + 1)) (a (e + 1))
    rw [hk] at h₁
    rw [Finset.sum_range_succ]
    linarith [rank_map_leq (bidiagonal_matrix p.2 (-p.1) e) (preimage_2 (bidiagonal_matrix p.2 (-p.1) e) (a (e + 1))),
      rank_monotone_in_naturals (h e)]

theorem polynomial_eval_jackson_lemma (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    row_vector_from_pair (s, 1) e' * poly_coeff_matrix_matrix_step_filtration_foundations q e e' = q.eval s • row_vector_from_pair (s, 1) e := by
  ext u i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  have hs : ∑ r : Fin e', s ^ (r : ℕ) * (q * X ^ (i : ℕ)).coeff r = (q * X ^ (i : ℕ)).eval s := by
    simp [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, mul_comm]
  simp only [Matrix.mul_apply, row_vector_from_pair, poly_coeff_matrix_matrix_step_filtration_foundations, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [hs, eval_mul, eval_pow, eval_X]

variable {k : ℕ} (D : matrix_step_function_data_structure M k)

def product_polynomial_power (i : ℕ) : K[X] := ∏ v, matrix_row_to_poly (D.g v) 0 ^ i

theorem product_polynomial_degree_bound_step_filtration_projection_3 (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, matrix_row_to_poly (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ => growth_bound_structure.matrix_entry_polynomial_power_degree_bound (D.g v) 0 i

theorem full_product_polynomial_degree_bound (i : ℕ) : (product_polynomial_power D i).natDegree ≤ k * i := by
  simpa [product_polynomial_power] using product_polynomial_degree_bound_step_filtration_projection_3 D Finset.univ i

def iterated_power_tower_bounded_height_finiteness (S : M.Sub Unit) (i : ℕ) : compatible_family_truncated_gauge_approximation M := fun e =>
  (D.atom_collection (k * i + e) ⊓ singletons_iInf fun _ => S).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_power D i) e (k * i + e))

theorem step_membership_implies {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (singletons_iInf fun _ => S).1)
    (hx : ∀ v, x ∈ (growth_bound_structure.sigma_w_bound (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (iterated_power_tower_bounded_height_finiteness D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, matrix_action_preserves_submodule_membership _ hS⟩
  rw [matrix_step_function_data_structure.atom_collection, ← Finset.inf_univ_eq_iInf, matroid_structure_entropy_decomposition_determinant_4.Sub.finset_inf_carrier, Finset.inf_univ_eq_iInf,
    Submodule.mem_iInf]
  intro v
  have hle := growth_bound_structure.map_submodule_bound_via_degree_factorization (D.g v) (D.det v)
    (A := fun r => (D.z v).step (D.R v - (i + r : ℕ)))
    (A' := fun j : ℕ => (D.z v).step (D.R v - j))
    (LinearMap.mulLeft K (product_polynomial_power D i)) (e := e) (e' := k * i + e) (fun r => i + r)
    (fun r j hj => (D.z v).anti (by gcongr))
    fun r hr => ⟨(∏ w ∈ Finset.univ.erase v, matrix_row_to_poly (D.g w) 0 ^ i) * matrix_row_to_poly (D.g v) 1 ^ (e - 1 - r),
      growth_bound_structure.natDegree_lt_imp_degree_lt ?_, ?_⟩
  · exact hle ⟨x, hx v, rfl⟩
  · refine (natDegree_mul_le.trans (add_le_add (product_polynomial_degree_bound_step_filtration_projection_3 D _ i)
      (growth_bound_structure.matrix_entry_polynomial_power_degree_bound (D.g v) 1 _))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [LinearMap.mulLeft_apply, product_polynomial_power, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), growth_bound_structure.ext_galois_basis,
      pow_add]; ring

private theorem transition_matrix_multiplication_lemma {u v : K[X]} {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') :
    poly_coeff_matrix_matrix_step_filtration_foundations v e' e'' * poly_coeff_matrix_matrix_step_filtration_foundations u e e' = poly_coeff_matrix_matrix_step_filtration_foundations (v * u) e e'' := by
  rw [growth_bound_structure.mul_left_matrix_eq_linear_map_matrix, growth_bound_structure.mul_left_matrix_eq_linear_map_matrix, growth_bound_structure.mul_left_matrix_eq_linear_map_matrix,
    growth_bound_structure.coeff_matrix_mul_composition _ _ _ fun i hi => growth_bound_structure.product_degree_bound_polynomial_basis_filtration_scaling_3 le_rfl (growth_bound_structure.monomial_degree_lt_polynomial_basis_filtration_scaling hi) h, LinearMap.mulLeft_mul]

variable [Infinite K]

theorem exists_nonvanishing_pair : ∃ s : K, ∀ v, (matrix_row_to_poly (D.g v) 0).eval s ≠ 0 := by
  have kernel_nonzero : ∏ v, matrix_row_to_poly (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ boolean_component_weight => D.det v (by
    have h₀ := congrArg (coeff · 0) boolean_component_weight
    have h₁ := congrArg (coeff · 1) boolean_component_weight
    simp [matrix_row_to_poly] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  by_contra! h
  exact kernel_nonzero (Polynomial.funext fun s => by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)

theorem dim_bound_step_decomposition (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    theta_log_map (iterated_power_tower_bounded_height_finiteness D S i e) ≤ ∑ r ∈ Finset.range e, theta_log_map (M := M) (S ⊓ (D.prime_power_vanishing.box_sum_over_finite_set p).step (D.is_real_vector - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_nonvanishing_pair D
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  have hP : (product_polynomial_power D i).eval s ≠ 0 := by simp [product_polynomial_power, eval_prod, Finset.prod_eq_zero_iff, pow_eq_zero_iff', hs]
  have hoff : D.bounded_prime_predicate (-s, -1) := ⟨by simp,
    fun v boolean_component_weight => hs v (by
      simp only [matrix_step_function_data_structure.linear_combination_of_evaluations] at boolean_component_weight
      simp [matrix_row_to_poly]
      linear_combination -boolean_component_weight)⟩
  have h_t_mem_invariant : ∀ e, (iterated_power_tower_bounded_height_finiteness D S i (e + 1)).preimage_2 (bidiagonal_matrix 1 (-s) e) ≤ iterated_power_tower_bounded_height_finiteness D S i e := fun e => by
    have hc : poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_power D i) (e + 1) (k * i + e + 1) * bidiagonal_matrix 1 (-s) e =
        bidiagonal_matrix 1 (-s) (k * i + e) * poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_power D i) e (k * i + e) := by
      rw [linear_poly_trunc_eq, linear_poly_trunc_eq,
        transition_matrix_multiplication_lemma _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]),
        transition_matrix_multiplication_lemma _ (by linarith [full_product_polynomial_degree_bound D i]), mul_comm (product_polynomial_power D i)]
    rw [iterated_power_tower_bounded_height_finiteness, iterated_power_tower_bounded_height_finiteness, ← add_assoc, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, hc, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf,
      D.distance_increment_step_pair hoff,
      compatible_family_truncated_gauge_approximation.const_family_is_cauchy S 1 (-s) (k * i + e) fun h => one_ne_zero (congrArg Prod.fst h)]
  refine (size_le_sum_over_finset hq h_t_mem_invariant e).trans (Finset.sum_le_sum fun r _ => ?_)
  set n := k * i + (r + 1) with hn
  set b : integral_element_structure M := (D.make_bound_element n).good_map_inter (integral_element_structure.const S)
  have complex_sign_to_zmod2 : (iterated_power_tower_bounded_height_finiteness D S i (r + 1)).map (row_vector_from_pair (s, 1) (r + 1)) ≤ b.box_sum_over_finite_set (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e => (b.b e).map (row_vector_from_pair (s, 1) e)) n)
    rintro _ ⟨f, hf, rfl⟩
    rw [← inv_smul_smul₀ hP (multiplicative_action_instance M.W (row_vector_from_pair (s, 1) (r + 1)) f), ← matrix_vec_mul_smul,
      ← polynomial_eval_jackson_lemma s (by linarith [full_product_polynomial_degree_bound D i] : r + 1 + _ ≤ n), ← witt_matrix_action_mul]
    exact Submodule.smul_mem _ _ ⟨_, (inf_le_inf_right _ (D.single_lower_le_upper_bound le_rfl) : D.atom_collection n ⊓ _ ≤ _) hf, rfl⟩
  have last_component_5 : b.box_sum_over_finite_set p ≤ S ⊓ (D.prime_power_vanishing.box_sum_over_finite_set p).step (D.is_real_vector - (k * i + r : ℕ)) := by
    have hidx : D.property_R_monotone_with_params ((D.is_real_vector : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.step_of_eval_map_decomposition, hidx, inf_comm]
    exact le_inf (integral_element_structure.monotone_in_height_filtration_winding_number_lattice (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_left) p)
      ((integral_element_structure.monotone_in_height_filtration_winding_number_lattice (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_right) p).trans (integral_element_structure.const_eq_set S p).le)
  calc _ ≤ theta_log_map (b.box_sum_over_finite_set (s, 1)) := rank_monotone_in_naturals complex_sign_to_zmod2
    _ = theta_log_map (b.box_sum_over_finite_set p) := by rw [integral_element_structure.norm_of_eq_step_size b hq, integral_element_structure.norm_of_eq_step_size b hp]
    _ ≤ _ := rank_monotone_in_naturals last_component_5

end step_filtration_projection
end entropy_decomposition_determinant.matrix_step_filtration_foundations
