import Proofs.scalar_extension_lattices
import Proofs.int_to_rat_matrix_map_2
import Proofs.matrix_vector_submodule_actions

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace block_matrix_lattice_determinant

section section_open
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem matrix_reindex_vandermonde [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    multiplicative_action_instance W (matrix_map_int_to_ring R (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t)) y = fun p => multiplicative_action_instance W (matrix_map_int_to_ring R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [mulVec_apply_x, mulVec_apply_x, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [matrix_map_int_to_ring, scalar_block_matrix_algebraic_number_theory_minkowski_2, Ne.symm hc]) (by simp)]
  simp [matrix_map_int_to_ring, scalar_block_matrix_algebraic_number_theory_minkowski_2]

theorem block_matrix_map_f (f : κ → ι) : scalar_block_matrix_algebraic_number_theory_minkowski_2 n (ite_choice ℤ f) = ite_choice ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [scalar_block_matrix_algebraic_number_theory_minkowski_2, ite_choice, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem block_matrix_equiv_e (e : ι ≃ κ) : scalar_block_matrix_algebraic_number_theory_minkowski_2 n (equivalence_permutation_matrix ℤ e) = equivalence_permutation_matrix ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [scalar_block_matrix_algebraic_number_theory_minkowski_2, equivalence_permutation_matrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end section_open

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem change_ring_block_matrix (t : Matrix κ ι ℤ) : left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (matrix_map_int_to_ring 𝔽 t) = matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply, scalar_block_matrix_algebraic_number_theory_minkowski_2]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem change_ring_map_index (R : Type) [CommRing R] (f : κ → ι) : matrix_map_int_to_ring R (ite_choice ℤ f) = ite_choice R f := diagonal_matrix_map (Int.castRingHom R) f

theorem change_ring_equiv_index (R : Type) [CommRing R] (e : ι ≃ κ) : matrix_map_int_to_ring R (equivalence_permutation_matrix ℤ e) = equivalence_permutation_matrix R e := by
  funext k i; simp [matrix_map_int_to_ring, equivalence_permutation_matrix, apply_ite (Int.cast : ℤ → R)]

theorem index_map_commutes_with (f : κ → ι) : left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (ite_choice 𝔽 f) = ite_choice ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← change_ring_map_index, change_ring_block_matrix, block_matrix_map_f, change_ring_map_index]

theorem change_ring_equiv_finite_field (e : ι ≃ κ) : left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (equivalence_permutation_matrix 𝔽 e) = equivalence_permutation_matrix ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← change_ring_equiv_index, change_ring_block_matrix, block_matrix_equiv_e, change_ring_equiv_index]
end Regular

section Stable
variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : finite_strict_complete_distance.{0} 𝔽} (st : scalar_extension_data b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem e_map_commute (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matrix_map_int_to_ring 𝔽 t)) = matroid_structure_entropy_decomposition_determinant_3.g_S_bound (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t) (st.e ι S) := by
  rw [st.map, change_ring_block_matrix]

theorem st_e_equiv_block_matrix (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (equivalence_permutation_matrix 𝔽 e)) = matroid_structure_entropy_decomposition_determinant_3.perm_2 (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, change_ring_equiv_finite_field]

theorem equiv_sup_decomposition (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.sum_submodule S') =
      matroid_structure_entropy_decomposition_determinant_3.perm_2 (Equiv.sumProdDistrib ι κ n).symm (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (st.e ι S) (st.e κ S')) := by
  have h : (S.sum_submodule S' : N.Sub (ι ⊕ κ)) = S.preimage_2 (ite_choice 𝔽 Sum.inl) ⊓ S'.preimage_2 (ite_choice 𝔽 Sum.inr) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => by
      simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, reindex_map_apply_eq_comp]; rfl
  rw [h, map_inf, st.comap, st.comap, index_map_commutes_with, index_map_commutes_with]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, reindex_map_apply_eq_comp, integer_matrix_height_bounds.mem_reindex_iff_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
  rfl

theorem st_e_proj_kappa_sum (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.preimage_2 (matrix_map_int_to_ring 𝔽 (right_inclusion_matrix ι κ))) = matroid_structure_entropy_decomposition_determinant_3.flat (matroid_structure_entropy_decomposition_determinant_3.perm_2 (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, change_ring_block_matrix]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun y => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_reindex_vandermonde, integer_matrix_height_bounds.sum_elim_zero, integer_matrix_height_bounds.mem_reindex_iff_comp]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

theorem st_e_proj_iota_sum (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (matrix_map_int_to_ring 𝔽 (left_inclusion_matrix ι κ))) = matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero (matroid_structure_entropy_decomposition_determinant_3.perm_2 (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, change_ring_block_matrix]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun y => ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), integer_matrix_height_bounds.mem_reindex_iff_comp.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [matrix_reindex_vandermonde, integer_matrix_height_bounds.sum_inl_reindex_eq_inl_comp]
  · rintro ⟨x, hx, rfl⟩
    rw [integer_matrix_height_bounds.mem_reindex_iff_comp] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [matrix_reindex_vandermonde, integer_matrix_height_bounds.sum_inl_reindex_eq_inl_comp]
end Stable

theorem sum_prod_distrib {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.delta_i (left_inclusion_matrix (ι × n) (κ × n)) (matroid_structure_entropy_decomposition_determinant_3.perm_2 (Equiv.sumProdDistrib ι κ n) X) = A.delta_i (scalar_block_matrix_algebraic_number_theory_minkowski_2 n (left_inclusion_matrix ι κ)) X := by
  have h : (scalar_block_matrix_algebraic_number_theory_minkowski_2 n (left_inclusion_matrix ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      left_inclusion_matrix (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [scalar_block_matrix_algebraic_number_theory_minkowski_2, left_inclusion_matrix, eq_comm]
    · simp [scalar_block_matrix_algebraic_number_theory_minkowski_2, left_inclusion_matrix]
  rw [← h]
  exact matrix_word_quotient_entropy.height_submatrix_equiv _ _ _ _

section good_parameters_structure_diophantine_approximation_parameters
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem block_matrix_invariant [Nonempty n] (g : Matrix κ ι ℤ) : matrix_max_abs_entry (scalar_block_matrix_algebraic_number_theory_minkowski_2 n g) = matrix_max_abs_entry g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [scalar_block_matrix_algebraic_number_theory_minkowski_2, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (scalar_block_matrix_algebraic_number_theory_minkowski_2 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [scalar_block_matrix_algebraic_number_theory_minkowski_2]

omit [Fintype κ] in
theorem block_matrix_mulVec_decompose (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (scalar_block_matrix_algebraic_number_theory_minkowski_2 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, scalar_block_matrix_algebraic_number_theory_minkowski_2, ite_mul]

omit [Fintype κ] in
theorem block_matrix_mulVec_injective_block_matrix_lattice_determinant {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (scalar_block_matrix_algebraic_number_theory_minkowski_2 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← block_matrix_mulVec_decompose, ← block_matrix_mulVec_decompose, h]
  exact congrFun (hg h') i

theorem height_scaled_matrix_eq_card_mul_height (g : Matrix κ ι ℤ) : row_support_log_sum (scalar_block_matrix_algebraic_number_theory_minkowski_2 n g) = Fintype.card n * row_support_log_sum g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => scalar_block_matrix_algebraic_number_theory_minkowski_2 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [scalar_block_matrix_algebraic_number_theory_minkowski_2]
    · intro i h
      simp_all [scalar_block_matrix_algebraic_number_theory_minkowski_2]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [scalar_block_matrix_algebraic_number_theory_minkowski_2]
    · intro i _
      rfl
  unfold row_support_log_sum
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end good_parameters_structure_diophantine_approximation_parameters

section bounded_expression_complexity_2
variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : structure_tate_data A 𝔽} (valuation_frame_bundle : compatible_basis_structure (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include valuation_frame_bundle

theorem lattice_determinant_scaled_matrix (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.delta_i (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) (valuation_frame_bundle.st.e ι S) = finrank ℚ 𝔽 * B.delta_i t S := by
  simp only [matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, ← valuation_frame_bundle.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, structure_tate_data.delta_i,
    ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

theorem lattice_det_finite_for_expanded (d : entropy_structure A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.sub_module_closure_inductive S) : B.global_relation_ennreal t S ≠ ∞ := by
  have h := d.summable (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.global_relation_ennreal (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) (valuation_frame_bundle.st.e ι S) = finrank ℚ 𝔽 * B.global_relation_ennreal t S := by
    simp only [matroid_structure_entropy_decomposition_determinant_3.global_relation_ennreal, ← valuation_frame_bundle.tau, structure_tate_data.global_relation_ennreal, ← ENNReal.tsum_mul_left]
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
theorem repr_int_basis_compat {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem matrix_det_basis_change {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (quotient_alg_hom_cyclotomic_quotient_ring_construction g) = matrix_map_int_to_ring ℚ (expand_matrix_to_int ω g) := by
  funext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring, expand_matrix_to_int, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    repr_int_basis_compat ω hb]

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

theorem sparse_matrix_log_bound {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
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

omit [Fintype ι] [Fintype κ] in
theorem expand_matrix_entry_bound (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(expand_matrix_to_int ω g k i : ℝ)| ≤ house_bound_algebraic_number_theory_minkowski 𝔽 ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski 𝔽) * Real.exp (log_house (g k.1 i.1)) := by
  simp only [expand_matrix_to_int, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.repr_coeff_bound _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.abs_le_mul_height_one i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (log_house (g k.1 i.1)) := by
    rw [log_house, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ house_bound_algebraic_number_theory_minkowski 𝔽 := (Real.exp_pos _).le
  calc house_bound_algebraic_number_theory_minkowski 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ house_bound_algebraic_number_theory_minkowski 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ ≤ house_bound_algebraic_number_theory_minkowski 𝔽 * (Real.exp (log_house (g k.1 i.1)) * (house_bound_algebraic_number_theory_minkowski 𝔽 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring

theorem bounded_entry_log_bound [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, log_house (g k i) ≤ c) :
    Real.log (matrix_max_abs_entry (expand_matrix_to_int ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (mahler_measure_nonneg _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski 𝔽 := by
    have := discr_nonneg 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (expand_matrix_to_int ω g p.1 p.2).natAbs)
  rw [matrix_max_abs_entry, hp]
  rcases Nat.eq_zero_or_pos (expand_matrix_to_int ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (expand_matrix_entry_bound good g p.1 p.2).trans ?_
  rw [house_bound_algebraic_number_theory_minkowski, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds

section Main
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : structure_tate_data A 𝔽} (good : good_basis 𝔽 ω) (valuation_frame_bundle : compatible_basis_structure (ω := ω) B)

theorem finrank_positive_block_matrix_lattice_determinant : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

include valuation_frame_bundle in
theorem expand_matrix_sublattice_det_commutes {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    valuation_frame_bundle.st.e ι (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction g)) = matroid_structure_entropy_decomposition_determinant_3.g_S_bound (expand_matrix_to_int ω g) (valuation_frame_bundle.st.e ι S) := by
  rw [valuation_frame_bundle.st.map, matrix_det_basis_change ω valuation_frame_bundle.b_eq]

include d good valuation_frame_bundle in
theorem degree_lower_bound_expanded_sublattice {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.sub_module_closure_inductive S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, log_house (g k i) ≤ c) :
    d.deg (valuation_frame_bundle.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + degree_dependent_constant 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (valuation_frame_bundle.st.e ι (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction g))) / finrank ℚ 𝔽 := by
  have hD := finrank_positive_block_matrix_lattice_determinant (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction g) : B.M.Sub ι) = S := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := valuation_frame_bundle.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := valuation_frame_bundle.word ι S hS
  have h := d.g_S_bound (expand_matrix_to_int ω g) X hX (expand_matrix_mulVec_injective ω hg)
  rw [← expand_matrix_sublattice_det_commutes valuation_frame_bundle] at h
  have h_measure_bound_3 := matrix_word_quotient_entropy.matrix_form_nonneg (expand_matrix_to_int ω g) hX
  have hlg : finite_strict_complete_distance.theta_log_map X ≤ m * D := by
    refine (finite_strict_complete_distance.val_strictMono_x.monotone le_top).trans_eq ?_
    rw [finite_strict_complete_distance.rank_top_formula, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_log_nonneg_29 : 0 ≤ Real.log (matrix_max_abs_entry (expand_matrix_to_int ω g)) := Real.log_natCast_nonneg _
  have nonvanishing_log_representation := bounded_entry_log_bound good g c hc
  have filter_eval_clear_denominator := sparse_matrix_log_bound (expand_matrix_to_int ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at filter_eval_clear_denominator
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have H_product_rule : finite_strict_complete_distance.theta_log_map X * Real.log (matrix_max_abs_entry (expand_matrix_to_int ω g)) ≤
      m * D * (c + 8 * s + normalized_log_discriminant_algebraic_number_theory_minkowski 𝔽) :=
    mul_le_mul hlg nonvanishing_log_representation h_log_nonneg_29 (by positivity)
  have h_mul_bound : 0 ≤ m * D := by positivity
  have h_row_support_log_sum : row_support_log_sum (expand_matrix_to_int ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact filter_eval_clear_denominator.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) h_mul_bound)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold degree_dependent_constant
  nlinarith

include d good valuation_frame_bundle in
def scaled_degree_instance : degree_function_axioms d B where
  deg S := d.deg (valuation_frame_bundle.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := lattice_det_finite_for_expanded valuation_frame_bundle d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (valuation_frame_bundle.word _ S hS)) (Nat.cast_nonneg _)
  sum_submodule S S' hS hS' := by
    rw [equiv_sup_decomposition valuation_frame_bundle.st, d.reindex _ _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (valuation_frame_bundle.word _ S hS) (valuation_frame_bundle.word _ S' hS')),
      d.sum_submodule _ _ (valuation_frame_bundle.word _ S hS) (valuation_frame_bundle.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [st_e_equiv_block_matrix valuation_frame_bundle.st, d.reindex _ _ (valuation_frame_bundle.word _ S hS)]
  act g := fun S hS => by
    rw [valuation_frame_bundle.act, d.act _ _ (valuation_frame_bundle.word _ S hS)]
  g_S_bound g S hS hg := by
    have hD := finrank_positive_block_matrix_lattice_determinant (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.g_S_bound (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) g) (valuation_frame_bundle.st.e _ S) (valuation_frame_bundle.word _ S hS) (block_matrix_mulVec_injective_block_matrix_lattice_determinant hg)
    rw [← e_map_commute valuation_frame_bundle.st, block_matrix_invariant, height_scaled_matrix_eq_card_mul_height, lattice_determinant_scaled_matrix valuation_frame_bundle, valuation_frame_bundle.st.theta_log_map, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := finrank_positive_block_matrix_lattice_determinant (𝔽 := 𝔽)
    have hX := valuation_frame_bundle.word _ S hS
    have h := d.cut _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map (equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, sum_prod_distrib, lattice_determinant_scaled_matrix valuation_frame_bundle, ← st_e_proj_kappa_sum valuation_frame_bundle.st, ← st_e_proj_iota_sum valuation_frame_bundle.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  h_injective_mul_vec g S c hS hg hc := degree_lower_bound_expanded_sublattice d good valuation_frame_bundle g S c hS hg hc
  deg_ext_eq_deg U hU := by
    rw [valuation_frame_bundle.poly_eq_of_sum_type, integer_matrix_height_bounds.degree_subprod_eq_sum d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(finrank_positive_block_matrix_lattice_determinant (𝔽 := 𝔽)).ne']
end Main

end block_matrix_lattice_determinant

theorem degree_function_nonempty_construction : degree_nonempty_construction := fun _A d degree_nonempty_hyp _ _ _ω _B good valuation_frame_bundle =>
  ⟨block_matrix_lattice_determinant.scaled_degree_instance d good valuation_frame_bundle⟩

end bounded_height_framework.algebraic_number_theory_minkowski
