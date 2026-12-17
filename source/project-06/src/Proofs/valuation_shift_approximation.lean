module

public import Proofs.approx_embedding_distance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace approximate_embedding_pairing
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {A : adelic_structure} {σ : divergence_data} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section section_start_6
variable {X X' : multiplicative_submultiplicative A σ} {t : X.lattice_scaling_condition Unit} {t' : X'.lattice_scaling_condition Unit}

def rel_prod_x (v : ρ → ℤ) (t : X.lattice_scaling_condition Unit) : X.lattice_scaling_condition ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem scale_by_valuation_alt_form (v : ρ → ℤ) (t : X.lattice_scaling_condition Unit) : rel_prod_x v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [rel_prod_x, Matrix.mul_apply]

omit [Fintype ρ] in
theorem approximate_embedding.rel_prod_x (h : approximate_embedding a X' t' X t) (v : ρ → ℤ) : approximate_embedding a X' (rel_prod_x v t') X (rel_prod_x v t) := by
  simpa only [scale_by_valuation_alt_form] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem subexponential_matrix.rel_prod_x (h : subexponential_matrix σ a t) (v : ρ → ℤ) : subexponential_matrix σ a (rel_prod_x v t) := by
  simpa only [scale_by_valuation_alt_form, zero_add] using (hasSubexpMatrix_constant (of fun j (_ : Unit) => (v j : ℚ))).mul (const_cubic_dominated_approximate_embedding_pairing_2 σ _) h

theorem unit_to_rho_approximation (v : ρ → ℤ) (φ : ℝ) :
    approximate_embedding 0 (multiplicative_submultiplicative.top A σ Unit) (rel_prod_x (X := multiplicative_submultiplicative.top A σ Unit) v (scalar_matrix σ Unit φ)) (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) := by
  refine ⟨_, hasSubexpMatrix_constant (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨top_sub_contains_all _, ?_⟩⟩
  rw [scale_by_valuation_alt_form, mulVec_mul_assoc, scalar_matrix_pairing, scalar_matrix_pairing, _root_.map_smul]

theorem columnwise_approx_implies_global [DecidableEq ρ] {φ : ℝ} {s : X.lattice_scaling_condition ρ} (h : ∀ j, approximate_embedding a (multiplicative_submultiplicative.top A σ Unit)
    (rel_prod_x (X := multiplicative_submultiplicative.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (scalar_matrix σ Unit φ)) X s) :
    approximate_embedding a (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) X s := by
  let col (j : ρ) := rel_prod_x (X := multiplicative_submultiplicative.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (scalar_matrix σ Unit φ)
  have one : ∀ j, approximate_embedding 0 (multiplicative_submultiplicative.top A σ ρ) (fun J => col j J * if_then_pick ℚ fun _ : Unit => j) (multiplicative_submultiplicative.top A σ Unit) (col j) :=
    fun j => .approximate_embedding_of_map (fun _ _ => j) fun J x _ => ⟨top_sub_contains_all _, by rw [mulVec_mul_assoc, reindex_map_apply_eq_comp]⟩
  have sum := approximate_embedding.eval_finset_sum_valuation_height_bounds_5 Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, rel_prod_x, scalar_matrix, if_then_pick, Matrix.sum_apply, Matrix.mul_apply, one_apply, eq_comm]
end section_start_6

variable {X : κ → multiplicative_submultiplicative A σ} {X' : κ' → multiplicative_submultiplicative A σ} {t : ∀ i, (X i).lattice_scaling_condition Unit} {t' : ∀ i, (X' i).lattice_scaling_condition Unit}

def flat_case_split (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).lattice_scaling_condition Unit) : (multiplicative_submultiplicative.approx_pi X).lattice_scaling_condition ρ := sup_map_matrix fun i => rel_prod_x (v · i) (t i)
abbrev product_top_component (ρ : Type) [Fintype ρ] (X : κ → multiplicative_submultiplicative A σ) : multiplicative_submultiplicative A σ := (multiplicative_submultiplicative.approx_pi X).binary_sum (multiplicative_submultiplicative.top A σ ρ)
def shift_join (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).lattice_scaling_condition Unit) : (product_top_component ρ X).lattice_scaling_condition ρ :=
  fun J => fromCols (flat_case_split v t J) (scalar_matrix σ ρ φ J)

theorem product_sphere_membership {J : ℕ} {x} :
    x ∈ ((product_top_component ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (top_sub_contains_all _)).trans multiplicative_submultiplicative.sigma_subset_characterization

theorem product_approximation_via_components (φ : ℝ) (v : Matrix ρ κ ℤ) : approximate_embedding 0 (multiplicative_submultiplicative.approx_pi X) (flat_case_split v t) (product_top_component ρ X) (shift_join φ v t) :=
  .sum_elim_inl _ (multiplicative_submultiplicative.top A σ ρ) _ _
theorem product_approximates_top_rho (φ : ℝ) (v : Matrix ρ κ ℤ) : approximate_embedding 0 (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) (product_top_component ρ X) (shift_join φ v t) :=
  .approx_snd_col_pair _ (multiplicative_submultiplicative.top A σ ρ) _ _
theorem component_approximates_product (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    approximate_embedding 0 (X i) (rel_prod_x (v · i) (t i)) (product_top_component ρ X) (shift_join φ v t) :=
  (approximate_embedding.hom_to_matroid X (fun i => rel_prod_x (v · i) (t i)) i).trans (product_approximation_via_components φ v)
theorem product_satisfies_approximate_embedding_pairing (φ : ℝ) (v : Matrix ρ κ ℤ) : normalization_structure (product_top_component ρ X) (shift_join φ v t) := (product_approximates_top_rho φ v).int_valuation (top_filtration_is_full φ)

theorem sub_one_le_o_pow {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : multiplicative_submultiplicative A σ} {s : Y.lattice_scaling_condition ρ}
    (h : ∀ i, approximate_embedding a (X i) (rel_prod_x (v · i) (t i)) Y s) (h' : approximate_embedding a (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) Y s) :
    approximate_embedding a (product_top_component ρ X) (shift_join φ v t) Y s :=
  (approximate_embedding.approx_pi h).binary_sum h'

theorem bounded_shift_gives_negative_c_approx {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, subexponential_matrix σ c (t i)) (hc : -c ≤ φ) :
    approximate_embedding 0 (product_top_component ρ X) (shift_join φ v t) (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ (-c)) :=
  sub_one_le_o_pow (fun i => ((h i).rel_prod_x _).zero_shift_relation_consequence) ((relation_shift_composition_approximate_embedding_pairing _ _).mono (by linarith))

theorem matrix_composition_approximation {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → approximate_embedding a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    approximate_embedding a (product_top_component ρ X') (shift_join φ' (v * q) t') (product_top_component ρ X) (shift_join φ v t) := by
  refine sub_one_le_o_pow (fun i' => ?_) (((relation_shift_composition_approximate_embedding_pairing φ φ').mono hφ).trans (product_approximates_top_rho φ v))
  have term : ∀ i, approximate_embedding a (X' i') (fun J => (q i i' : ℚ) • rel_prod_x (v · i) (t' i') J) (product_top_component ρ X) (shift_join φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using approximate_embedding.zero_2
    · have := (approximate_embedding.approx_scalar_family (hasSubexpConstant_zero σ (q i i')) fun _ => rfl).trans' ((h i i' hq).rel_prod_x (v · i))
      rw [zero_add] at this
      exact this.trans (component_approximates_product φ v i)
  convert approximate_embedding.eval_finset_sum_valuation_height_bounds_5 Finset.univ term using 2 with J
  ext j k
  simp [rel_prod_x, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem bidirectional_product_approximation [DecidableEq ρ] {X : κ ⊕ ρ → multiplicative_submultiplicative A σ} {t : ∀ i, (X i).lattice_scaling_condition Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, approximate_embedding 0 (X (.inr j)) (t (.inr j)) (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ))
    (h' : ∀ j, approximate_embedding 0 (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ) (X (.inr j)) (t (.inr j))) :
    approximate_embedding 0 (product_top_component ρ X) (shift_join φ' (fromCols v 1) t) (product_top_component ρ fun i => X (.inl i)) (shift_join φ v fun i => t (.inl i)) ∧
    approximate_embedding 0 (product_top_component ρ fun i => X (.inl i)) (shift_join φ v fun i => t (.inl i)) (product_top_component ρ X) (shift_join φ' (fromCols v 1) t) := by
  refine ⟨sub_one_le_o_pow ?_ (((relation_shift_composition_approximate_embedding_pairing φ φ').mono (by linarith)).trans (product_approximates_top_rho φ v)),
    sub_one_le_o_pow (fun i => component_approximates_product φ' (fromCols v 1) (.inl i))
      (columnwise_approx_implies_global fun j => ((h' j).rel_prod_x _).trans (component_approximates_product φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact component_approximates_product (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).rel_prod_x _).trans (unit_to_rho_approximation _ φ)).trans (product_approximates_top_rho φ v)

theorem det_one_matrix_action_invariance (d : entropy_structure A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    almost_leq σ (atom_2 d (product_top_component ρ X) (shift_join φ (p * v) t)) (atom_2 d (product_top_component ρ X) (shift_join φ v t)) := by
  have le : approximate_embedding 0 (product_top_component ρ X) (shift_join φ (p * v) t) (product_top_component ρ X) fun J => matrix_map_int_to_ring ℚ p * shift_join φ v t J := by
    refine sub_one_le_o_pow (fun i => .trans (.approx_eq_gamma fun J => ?_) ((component_approximates_product φ v i).mul fun _ => matrix_map_int_to_ring ℚ p))
      (.trans ⟨_, hasSubexpMatrix_constant (matrix_map_int_to_ring ℚ p'), .of_forall fun J x _ => ⟨top_sub_contains_all _, ?_⟩⟩
        ((product_approximates_top_rho φ v).mul fun _ => matrix_map_int_to_ring ℚ p))
    · ext j k
      simp [rel_prod_x, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : matrix_map_int_to_ring ℚ p * matrix_map_int_to_ring ℚ p' = 1 := by
        rw [matrix_map_int_to_ring, matrix_map_int_to_ring, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [mulVec_mul_assoc, scalar_matrix_pairing, scalar_matrix_pairing, _root_.map_smul, matrix_apply_mul, this, mulVec_one_x]
  have unit_inverse_configuration : (matrix_map_int_to_ring ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.zero_error_same_limit d (product_satisfies_approximate_embedding_pairing φ _)).trans fun ε hε => ?_
  filter_upwards [product_satisfies_approximate_embedding_pairing (t := t) φ v, divergence_data_dominates_constant σ 0 hε] with J full left_kernel_of_one_minus_eps
  rw [atom_2, d.d_transform_by_invertible_matrix ((product_top_component ρ X).word J) full (unit_inverse_configuration ▸ one_ne_zero), unit_inverse_configuration]
  simpa [atom_2] using left_kernel_of_one_minus_eps

theorem block_matrix_decomposition_approximate_embedding_pairing_2 (d : entropy_structure A) {X : κ ⊕ κ' → multiplicative_submultiplicative A σ} (t : ∀ i, (X i).lattice_scaling_condition Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    atom_2 d (product_top_component (ρ ⊕ ρ') X) (shift_join φ (fromBlocks v w 0 v') t) J =
      atom_2 d ((product_top_component ρ fun i => X (.inl i)).binary_sum (product_top_component ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (shift_join φ v (fun i => t (.inl i)) J) (fromCols (flat_case_split w (fun i => t (.inr i)) J) 0) 0
          (shift_join φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine distance_equivariant d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (multiplicative_submultiplicative.word _ J) (fun x => ?_) ?_
  · refine product_sphere_membership.trans (Sum.forall.trans (mem_sub_sup.trans ?_).symm)
    exact and_congr (product_sphere_membership (X := fun i => X (.inl i))) (product_sphere_membership (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [shift_join, flat_case_split, sup_map_matrix, rel_prod_x, scalar_matrix_entry]

end approximate_embedding_pairing
end entropy_decomposition_determinant
