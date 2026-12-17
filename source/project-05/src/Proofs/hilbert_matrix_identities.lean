module
public import Proofs.integral_element_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open Matrix Module

theorem succ_above_eq {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    skip_index_height_and_lattice_definitions (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [skip_index_height_and_lattice_definitions, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all

theorem vandermonde_determinant_identity_height_and_lattice_definitions {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, eval_generator (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (skip_index_height_and_lattice_definitions (N := m + 1) j i) := by
    ext b i
    simp [succ_above_eq]
  rw [h]
  simp only [eval_generator, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _

theorem hilbert_matrix_dot_product_zero {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : eval_generator (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, vandermonde_determinant_identity_height_and_lattice_definitions]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp

theorem hilbert_matrix_nonzero_for_independent {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : eval_generator (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push_neg at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, boolean_component_weight⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have det_bound_divisibility : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply det_bound_divisibility
  rw [← vandermonde_determinant_identity_height_and_lattice_definitions, h0]
  simp

theorem hilbert_matrix_orthogonal_vector_proportionality : orthogonal_vector_proportionality := by
  intro N F _ hN y hy ξ hξ h_intro_73
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have existence_of_differentiable_determinant_function : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v boolean_component_weight
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact boolean_component_weight b
  have h_surj_witness_2 := hmem ξ h_intro_73
  have hxk := hmem (eval_generator (N := m + 1) y) (hilbert_matrix_dot_product_zero y)
  have kernel_nonzero : (⟨ξ, h_surj_witness_2⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ kernel_nonzero).1 existence_of_differentiable_determinant_function ⟨_, hxk⟩
  have hc' : c • ξ = eval_generator (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply hilbert_matrix_nonzero_for_independent y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
