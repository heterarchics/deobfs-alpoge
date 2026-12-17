import Proofs.subvariety_filtration
import Proofs.theta_series_torus

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.product_structure_property
open matrix_quadratic_form_bounds Matrix Complex matrix_quadratic_form_bounds.torus_fourier_theta_series
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

section
variable {n κ R : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing R] (e : n × Fin j ≃ κ)
def extract_witness_from_existential_bounded_field_degree_framework (R : Type) [CommRing R] : (Fin j → Matrix n n R) →ₐ[R] Matrix κ κ R := .ofLinearMap
  { toFun := fun A => (blockDiagonal A).submatrix e.symm e.symm
    map_add' := fun A B => by rw [blockDiagonal_add]; rfl
    map_smul' := fun c A => by rw [blockDiagonal_smul]; rfl }
  (by show (blockDiagonal 1).submatrix _ _ = 1; rw [blockDiagonal_one, submatrix_one_equiv])
  fun A B => by
    show (blockDiagonal fun k => A k * B k).submatrix _ _ = (blockDiagonal A).submatrix _ _ * (blockDiagonal B).submatrix _ _
    rw [blockDiagonal_mul, submatrix_mul_equiv]
theorem block_diagonal_entry (A : Fin j → Matrix n n R) (p q : n) (i k : Fin j) :
    extract_witness_from_existential_bounded_field_degree_framework e R A (e (p, i)) (e (q, k)) = if i = k then A i p q else 0 := by
  show blockDiagonal A (e.symm (e _)) (e.symm (e _)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal_apply]
theorem map_transpose (A : Fin j → Matrix n n R) : (extract_witness_from_existential_bounded_field_degree_framework e R A)ᵀ = extract_witness_from_existential_bounded_field_degree_framework e R fun i => (A i)ᵀ := by
  show ((blockDiagonal A).submatrix _ _)ᵀ = _
  rw [transpose_submatrix, blockDiagonal_transpose]; rfl
theorem block_diagonal_map {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Fin j → Matrix n n R) :
    (extract_witness_from_existential_bounded_field_degree_framework e R A).map f = extract_witness_from_existential_bounded_field_degree_framework e R' fun i => (A i).map f := by
  show ((blockDiagonal A).map f).submatrix e.symm e.symm = _
  rw [blockDiagonal_map _ _ h]; rfl
theorem block_diagonal_injective : Function.Injective (extract_witness_from_existential_bounded_field_degree_framework e R) := fun A B h => funext fun i => Matrix.ext fun p q => by
  simpa [block_diagonal_entry] using congrFun (congrFun h (e (p, i))) (e (q, i))
theorem inv_closed_in {A : Fin j → Matrix n n R} (h : ∀ i, IsUnit (A i).det) : (extract_witness_from_existential_bounded_field_degree_framework e R A)⁻¹ = extract_witness_from_existential_bounded_field_degree_framework e R fun i => (A i)⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, ← map_one (extract_witness_from_existential_bounded_field_degree_framework e R)]; exact congrArg _ (funext fun i => mul_nonsing_inv _ (h i)))
omit [DecidableEq n] [DecidableEq κ] in
theorem dot_product_decomposition_block_diagonal_algebra_hom (x y : κ → R) : x ⬝ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]; rfl
theorem block_matrix_vector_product_block_diagonal_algebra_hom (A : Fin j → Matrix n n R) (x y : κ → R) :
    x ⬝ᵥ extract_witness_from_existential_bounded_field_degree_framework e R A *ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ A i *ᵥ fun p => y (e (p, i)) := by
  rw [dot_product_decomposition_block_diagonal_algebra_hom e]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
  rw [mulVec, dot_product_decomposition_block_diagonal_algebra_hom e, Finset.sum_eq_single i (fun k _ h => by simp [dotProduct, block_diagonal_entry, h.symm]) (by simp)]
  simp [dotProduct, mulVec, block_diagonal_entry]
theorem block_diagonal_posdef_block_diagonal_algebra_hom {A : Fin j → Matrix n n ℝ} (h : ∀ i, (A i).PosDef) : (extract_witness_from_existential_bounded_field_degree_framework e ℝ A).PosDef := by
  refine .of_dotProduct_mulVec_pos ((map_transpose e A).trans (congrArg _ (funext fun i => (h i).1))) fun x hx => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
  rw [block_matrix_vector_product_block_diagonal_algebra_hom]
  exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, (h i).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, ha⟩)⟩
end

def single_index (g j : ℕ) : Fin g × Fin j ≃ Fin (j * g) := (Equiv.prodComm _ _).trans finProdFinEquiv
def e2 (g j : ℕ) : fin_g_coproduct g × Fin j ≃ fin_g_coproduct (j * g) := (Equiv.sumProdDistrib _ _ _).trans ((single_index g j).sumCongr (single_index g j))
abbrev φ (R : Type) [CommRing R] : (Fin j → matrix_over g R) →ₐ[R] matrix_over (j * g) R := extract_witness_from_existential_bounded_field_degree_framework (e2 g j) R
theorem block_diag_eq_map (τ : Fin j → triplet_structure g) : reindex_family_via_equiv_structure_transfer_via_reindexing τ = extract_witness_from_existential_bounded_field_degree_framework (single_index g j) ℂ τ := rfl
variable {R : Type} [CommRing R]
theorem block_diag_commutes_with_fromBlocks (a b c d : Fin j → Matrix (Fin g) (Fin g) R) : φ R (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
    fromBlocks (extract_witness_from_existential_bounded_field_degree_framework (single_index g j) R a) (extract_witness_from_existential_bounded_field_degree_framework (single_index g j) R b) (extract_witness_from_existential_bounded_field_degree_framework (single_index g j) R c) (extract_witness_from_existential_bounded_field_degree_framework (single_index g j) R d) := by
  ext (x | x) (y | y) <;> rfl
theorem block_diag_preserves_J : φ R (fun _ : Fin j => J (Fin g) R) = J (Fin (j * g)) R :=
  (block_diag_commutes_with_fromBlocks 0 (-1) 1 0).trans (by rw [map_zero, map_neg, map_one]; rfl)
theorem block_diag_invertibility_iff (A : Fin j → matrix_over g R) : anti_commutes_with_J (φ R A) ↔ ∀ i, anti_commutes_with_J (A i) := by
  rw [anti_commutes_with_J, map_transpose, ← block_diag_preserves_J, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (block_diagonal_injective _), funext_iff]; rfl
theorem block_diag_toR_commutes (A : Fin j → matrix_over g ℚ) : toR (φ ℚ A) = φ ℝ fun i => toR (A i) := block_diagonal_map _ _ Rat.cast_zero A
theorem block_matrix_symm_posdef {τ : Fin j → triplet_structure g} (h : ∀ i, τ i ∈ symm_implies g) : reindex_family_via_equiv_structure_transfer_via_reindexing τ ∈ symm_implies (j * g) :=
  ⟨(map_transpose (single_index g j) τ).trans (congrArg _ (funext fun i => (h i).1)), by rw [block_diag_eq_map, block_diagonal_map _ _ zero_im]; exact block_diagonal_posdef_block_diagonal_algebra_hom _ fun i => (h i).2⟩
theorem block_diag_real_map_decomposition {τ : Fin j → triplet_structure g} (h : ∀ i, τ i ∈ symm_implies g) : cast_to_complex (reindex_family_via_equiv_structure_transfer_via_reindexing τ) = φ ℝ fun i => cast_to_complex (τ i) := by
  refine Eq.trans ?_ (block_diag_commutes_with_fromBlocks _ _ _ _).symm
  rw [cast_to_complex, block_diag_eq_map, block_diagonal_map _ _ zero_im, block_diagonal_map _ _ zero_re, inv_closed_in _ fun i => (h i).2.det_pos.ne'.isUnit]
  simp only [← map_mul, ← map_add, ← map_neg]
  rfl
def symplectic_block_diag (γ : Fin j → multiplicative_submultiplicative g) : multiplicative_submultiplicative (j * g) := ⟨φ ℤ fun i => (γ i).1, SymplecticGroup.mem_iff.2 (by
  rw [← block_diag_preserves_J, map_transpose, ← map_mul, ← map_mul]; exact congrArg _ (funext fun i => SymplecticGroup.mem_iff.1 (γ i).2))⟩
theorem symplectic_block_diag_pairing (choice_q_H_pi_bound : symplectic_action_axiom) (γ : Fin j → multiplicative_submultiplicative g) {τ : Fin j → triplet_structure g} (h : ∀ i, τ i ∈ symm_implies g) :
    multiplicative_action_instance (symplectic_block_diag γ).1 (reindex_family_via_equiv_structure_transfer_via_reindexing τ) = reindex_family_via_equiv_structure_transfer_via_reindexing fun i => multiplicative_action_instance (γ i).1 (τ i) := by
  have e : (symplectic_block_diag γ).1.map (Int.cast : ℤ → ℂ) = _ := (block_diagonal_map _ _ Int.cast_zero _).trans
    ((congrArg _ (funext fun i => (fromBlocks_toBlocks _).symm)).trans (block_diag_commutes_with_fromBlocks _ _ _ _))
  rw [multiplicative_action_instance, den, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, block_diag_eq_map, block_diag_eq_map]
  simp only [← map_mul, ← map_add]
  rw [inv_closed_in, ← map_mul]
  · rfl
  · exact fun i => (((choice_q_H_pi_bound g).2.1 (γ i)).2 _ (h i)).1.isUnit
theorem product_of_summable_series {κ : Type} (j : ℕ) (f : Fin j → κ → ℂ) (h : ∀ i, Summable fun k => ‖f i k‖) :
    (Summable fun n : Fin j → κ => ‖∏ i, f i (n i)‖) ∧ ∑' n : Fin j → κ, ∏ i, f i (n i) = ∏ i, ∑' k, f i k := by
  induction j with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    rw [← (Fin.consEquiv fun _ => κ).summable_iff, ← (Fin.consEquiv fun _ => κ).tsum_eq, Fin.prod_univ_succ, ← b,
      tsum_mul_tsum_of_summable_norm (h 0) a]
    have e : ∀ x : κ × (Fin j → κ), f 0 x.1 * ∏ i : Fin j, f i.succ (x.2 i) = ∏ i, f i (Fin.consEquiv (fun _ => κ) x i) :=
      fun x => by rw [Fin.prod_univ_succ]; rfl
    have s := Summable.mul_norm (f := f 0) (g := fun n : Fin j → κ => ∏ i : Fin j, f i.succ (n i)) (h 0) a
    exact ⟨s.congr fun x => congrArg norm (e x), tsum_congr fun x => (e x).symm⟩
theorem block_diag_theta_decomposition {τ : Fin j → triplet_structure g} (h : ∀ i, τ i ∈ symm_implies g) (y : fin_g_coproduct (j * g) → ℂ) :
    base_scale_factor (reindex_family_via_equiv_structure_transfer_via_reindexing τ) y = ∏ i, base_scale_factor (τ i) (y ∘ Sum.map (fiber_set_bounded_dependence_structure i) (fiber_set_bounded_dependence_structure i)) := by
  refine Eq.trans ?_ (product_of_summable_series j _ fun i => term_series_abs_summable (h i) _).2
  rw [← ((finProdFinEquiv.symm.arrowCongr (Equiv.refl ℤ)).trans (Equiv.curry _ _ _)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term, block_diag_eq_map, block_matrix_vector_product_block_diagonal_algebra_hom, dot_product_decomposition_block_diagonal_algebra_hom (single_index g j), dot_product_decomposition_block_diagonal_algebra_hom (single_index g j) (y ∘ .inr), Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ex, Finset.mul_sum, exp_sum]
  rfl

theorem fromBlocks_2 (choice_q_H_pi_bound : symplectic_action_axiom) : product_structure_property := fun _ _ => ⟨fun _ h => ⟨block_matrix_symm_posdef h, fun M c => by
    simp only [rational_theta_series, eval_monomial_eq_theta]; exact block_diag_theta_decomposition h _⟩,
  ⟨fun R _ => φ R, fun _ _ => ⟨block_diagonal_injective _, block_diag_invertibility_iff⟩, block_diag_toR_commutes, fun _ => block_diag_real_map_decomposition⟩, fun γ => ⟨symplectic_block_diag γ, fun _ => symplectic_block_diag_pairing choice_q_H_pi_bound γ⟩⟩

theorem toR_mem_span_toR (𝔩 : Lie g) (Y : matrix_over g ℝ) : Y ∈ real_span_lie 𝔩 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔩.smul_mem (l 1) hA using 1
      ext a b
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => intro l; rw [Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have e : Y = ∑ k ∈ Finset.univ.biUnion fun q : fin_g_coproduct g × fin_g_coproduct g => (b.repr (Y q.1 q.2)).support, b k • toR (Y.map (b.coord k)) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun q : fin_g_coproduct g × fin_g_coproduct g => (b.repr (Y q.1 q.2)).support) (Finset.mem_univ (p, q)))
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      simp only [Matrix.sum_apply, Matrix.smul_apply, toR, map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
      rfl
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem integral_form_monotone {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : real_span_lie 𝔩 ≤ real_span_lie 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem rational_lie_element_in_real_span (𝔩 : Lie g) (A : matrix_over g ℚ) (h : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem block_diag_lattice_membership_iff {τ : Fin j → triplet_structure g} (h : ∀ i, τ i ∈ symm_implies g) (Y : Fin j → matrix_over g ℝ) :
    φ ℝ Y ∈ mono_order (reindex_family_via_equiv_structure_transfer_via_reindexing τ) ↔ ∀ i, Y i ∈ mono_order (τ i) := by
  show cast_to_complex (reindex_family_via_equiv_structure_transfer_via_reindexing τ) * φ ℝ Y + φ ℝ Y * cast_to_complex (reindex_family_via_equiv_structure_transfer_via_reindexing τ) = 0 ↔ _
  rw [block_diag_real_map_decomposition h, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (block_diagonal_injective _), funext_iff]; rfl

end approximation_growth_bounds.U.product_structure_property
