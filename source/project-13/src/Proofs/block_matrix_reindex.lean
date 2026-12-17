import Proofs.lattice_galois_extension
import Proofs.int_matrix_ring_map
import Proofs.matrix_vec_mul_properties

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace block_matrix_lattice_determinant

section section_open
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem matrix_reindex_vandermonde [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    base_tag_true W (matrix_map_int_to_ring R (scalar_block_matrix_algebraic_number_theory_minkowski_3 n t)) y = fun p => base_tag_true W (matrix_map_int_to_ring R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [mulVec_apply_x, mulVec_apply_x, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [matrix_map_int_to_ring, scalar_block_matrix_algebraic_number_theory_minkowski_3, Ne.symm hc]) (by simp)]
  simp [matrix_map_int_to_ring, scalar_block_matrix_algebraic_number_theory_minkowski_3]

theorem block_matrix_map_f (f : κ → ι) : scalar_block_matrix_algebraic_number_theory_minkowski_3 n (if_then_pick ℤ f) = if_then_pick ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [scalar_block_matrix_algebraic_number_theory_minkowski_3, if_then_pick, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem block_matrix_equiv_e (e : ι ≃ κ) : scalar_block_matrix_algebraic_number_theory_minkowski_3 n (equivalence_permutation_matrix ℤ e) = equivalence_permutation_matrix ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [scalar_block_matrix_algebraic_number_theory_minkowski_3, equivalence_permutation_matrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end section_open

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem basis_change_int_matrix (t : Matrix κ ι ℤ) : left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (matrix_map_int_to_ring 𝔽 t) = matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply, scalar_block_matrix_algebraic_number_theory_minkowski_3]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem change_ring_map_index (R : Type) [CommRing R] (f : κ → ι) : matrix_map_int_to_ring R (if_then_pick ℤ f) = if_then_pick R f := reindex_map_ring_hom (Int.castRingHom R) f

theorem change_ring_equiv_index (R : Type) [CommRing R] (e : ι ≃ κ) : matrix_map_int_to_ring R (equivalence_permutation_matrix ℤ e) = equivalence_permutation_matrix R e := by
  funext k i; simp [matrix_map_int_to_ring, equivalence_permutation_matrix, apply_ite (Int.cast : ℤ → R)]

theorem index_map_commutes_with (f : κ → ι) : left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (if_then_pick 𝔽 f) = if_then_pick ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← change_ring_map_index, basis_change_int_matrix, block_matrix_map_f, change_ring_map_index]

end Regular

section Stable
variable {A : adelic_structure} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : finite_strict_complete_distance.{0} 𝔽} (st : bounded_lattice_extension_data b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem e_decompose_sum (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.Sub_sum S') =
      adelic_structure.bounded_equiv (Equiv.sumProdDistrib ι κ n).symm (adelic_structure.sub_equiv_congr (st.e ι S) (st.e κ S')) := by
  have h : (S.Sub_sum S' : N.Sub (ι ⊕ κ)) = S.reindex_T (if_then_pick 𝔽 Sum.inl) ⊓ S'.reindex_T (if_then_pick 𝔽 Sum.inr) :=
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_ext_iff_mem fun x => by
      simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_inf_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, reindex_map_apply_eq_comp]; rfl
  rw [h, map_inf, st.comap, st.comap, index_map_commutes_with, index_map_commutes_with]
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.sub_ext_iff_mem fun x => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_inf_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, reindex_map_apply_eq_comp, integer_matrix_height_bounds.mem_equiv_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup]
  rfl

end Stable

theorem sum_prod_distrib {A : adelic_structure} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.galois_action_hom (left_inclusion_matrix (ι × n) (κ × n)) (adelic_structure.bounded_equiv (Equiv.sumProdDistrib ι κ n) X) = A.galois_action_hom (scalar_block_matrix_algebraic_number_theory_minkowski_3 n (left_inclusion_matrix ι κ)) X := by
  have h : (scalar_block_matrix_algebraic_number_theory_minkowski_3 n (left_inclusion_matrix ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      left_inclusion_matrix (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [scalar_block_matrix_algebraic_number_theory_minkowski_3, left_inclusion_matrix, eq_comm]
    · simp [scalar_block_matrix_algebraic_number_theory_minkowski_3, left_inclusion_matrix]
  rw [← h]
  exact matrix_word_quotient_entropy.matrix_index_submatrix_equiv_invariant _ _ _ _

section parameter_constraints_structure_lattice_approximation_construction
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem block_matrix_invariant [Nonempty n] (g : Matrix κ ι ℤ) : matrix_max_abs_entry (scalar_block_matrix_algebraic_number_theory_minkowski_3 n g) = matrix_max_abs_entry g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [scalar_block_matrix_algebraic_number_theory_minkowski_3, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (scalar_block_matrix_algebraic_number_theory_minkowski_3 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [scalar_block_matrix_algebraic_number_theory_minkowski_3]

omit [Fintype κ] in
theorem block_matrix_mulVec_decompose (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (scalar_block_matrix_algebraic_number_theory_minkowski_3 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, scalar_block_matrix_algebraic_number_theory_minkowski_3, ite_mul]

omit [Fintype κ] in
theorem block_matrix_mulVec_injective_block_matrix_lattice_determinant {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (scalar_block_matrix_algebraic_number_theory_minkowski_3 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← block_matrix_mulVec_decompose, ← block_matrix_mulVec_decompose, h]
  exact congrFun (hg h') i

theorem height_scaled_matrix_eq_card_mul_height (g : Matrix κ ι ℤ) : row_support_log_sum (scalar_block_matrix_algebraic_number_theory_minkowski_3 n g) = Fintype.card n * row_support_log_sum g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => scalar_block_matrix_algebraic_number_theory_minkowski_3 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [scalar_block_matrix_algebraic_number_theory_minkowski_3]
    · intro i h
      simp_all [scalar_block_matrix_algebraic_number_theory_minkowski_3]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [scalar_block_matrix_algebraic_number_theory_minkowski_3]
    · intro i _
      rfl
  unfold row_support_log_sum
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end parameter_constraints_structure_lattice_approximation_construction

section bounded_expression_complexity_2
variable {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A 𝔽} (valuation_frame_bundle : structure_with_basis_and_compatibility (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include valuation_frame_bundle

theorem lattice_det_finite_for_expanded (d : entropy_structure A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.sub_module_closure_inductive S) : B.log_weighted_sum_ennreal t S ≠ ∞ := by
  have h := d.summable (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t) (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.log_weighted_sum_ennreal (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t) (valuation_frame_bundle.st.e ι S) = finrank ℚ 𝔽 * B.log_weighted_sum_ennreal t S := by
    simp only [adelic_structure.log_weighted_sum_ennreal, ← valuation_frame_bundle.tau, witt_vector_structure_algebraic_number_theory_minkowski.log_weighted_sum_ennreal, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end bounded_expression_complexity_2

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def expand_matrix_to_int (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem basis_repr_eq_omega_repr {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem basis_map_commutes_with_lifting {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 g) = matrix_map_int_to_ring ℚ (expand_matrix_to_int ω g) := by
  funext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_3, matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring, expand_matrix_to_int, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    basis_repr_eq_omega_repr ω hb]

omit [NumberField 𝔽] in
theorem expand_matrix_mulVec_formula (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (expand_matrix_to_int ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have boolean_component_weight : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [boolean_component_weight] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, expand_matrix_to_int]

omit [NumberField 𝔽] in
theorem expand_matrix_mulVec_injective {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (expand_matrix_to_int ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← expand_matrix_mulVec_formula, ← expand_matrix_mulVec_formula, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem fromRows_log_bound {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    row_support_log_sum g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold row_support_log_sum
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem mahler_measure_nonneg {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ log_house x :=
  Real.log_nonneg (le_max_left _ _)

theorem discr_nonneg (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : good_basis 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

end Bounds

section Main
variable {A : adelic_structure} (d : entropy_structure A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A 𝔽} (good : good_basis 𝔽 ω) (valuation_frame_bundle : structure_with_basis_and_compatibility (ω := ω) B)

theorem finrank_positive_block_matrix_lattice_determinant : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

end Main

end block_matrix_lattice_determinant

end bounded_height_framework.algebraic_number_theory_minkowski
