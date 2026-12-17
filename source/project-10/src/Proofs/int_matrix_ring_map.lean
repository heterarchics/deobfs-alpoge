module

public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_lattice_preservation
public import Proofs.indicator_matrix_submodule
public import Proofs.submodule_relation_properties_2
import Proofs.pi_submodule_lattice

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace integer_matrix_height_bounds
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem map_matrix_one_is_one [DecidableEq ι] : matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem map_int_matrix_zero : matrix_map_int_to_ring ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem map_matrix_mul_submodule_elimination_and_entropy [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (s * t) = matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem map_int_matrix_sub_integer_matrix_height_bounds_2 (s t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (s - t) = matrix_map_int_to_ring ℚ s - matrix_map_int_to_ring ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem map_int_matrix_smul_integer_matrix_height_bounds_2 (q : ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (q • t) = (q : ℚ) • matrix_map_int_to_ring ℚ t := by ext; simp

theorem map_int_matrix_from_cols_integer_matrix_height_bounds_2 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    matrix_map_int_to_ring ℚ (fromCols t t') = fromCols (matrix_map_int_to_ring ℚ t) (matrix_map_int_to_ring ℚ t') := Matrix.fromCols_map _ _ _

theorem map_int_matrix_from_rows_integer_matrix_height_bounds_2 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    matrix_map_int_to_ring ℚ (fromRows t t') = fromRows (matrix_map_int_to_ring ℚ t) (matrix_map_int_to_ring ℚ t') := Matrix.fromRows_map _ _ _

theorem map_int_matrix_from_blocks_integer_matrix_height_bounds_2 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    matrix_map_int_to_ring ℚ (fromBlocks t 0 0 t') = fromBlocks (matrix_map_int_to_ring ℚ t) 0 0 (matrix_map_int_to_ring ℚ t') := by
  simp [matrix_map_int_to_ring, Matrix.fromBlocks_map]

theorem map_int_matrix_injective_integer_matrix_height_bounds_2 : Function.Injective (matrix_map_int_to_ring ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem denom_positive (t : Matrix κ ι ℚ) : 0 < product_of_denominators_entropy_decomposition_determinant t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem scale_by_denominator (t : Matrix κ ι ℚ) : matrix_map_int_to_ring ℚ (clear_denominators_matrix t) = (product_of_denominators_entropy_decomposition_determinant t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ product_of_denominators_entropy_decomposition_determinant t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (product_of_denominators_entropy_decomposition_determinant t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, clear_denominators_matrix, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem rational_matrix_has_integer_clearing (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ matrix_map_int_to_ring ℚ u = (q : ℚ) • t :=
  ⟨product_of_denominators_entropy_decomposition_determinant t, clear_denominators_matrix t, by exact_mod_cast (denom_positive t).ne', by exact_mod_cast scale_by_denominator t⟩

theorem exists_integer_scaling_of_rational_matrices (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ matrix_map_int_to_ring ℚ u = (q : ℚ) • t ∧ matrix_map_int_to_ring ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := rational_matrix_has_integer_clearing t
  obtain ⟨q', u', hq', h'⟩ := rational_matrix_has_integer_clearing t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [map_int_matrix_smul_integer_matrix_height_bounds_2, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [map_int_matrix_smul_integer_matrix_height_bounds_2, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem map_eq_on_subspace_below_kernel (h : X ≤ reindex_T (t - t') ⊥) {x} (hx : x ∈ X.1) : base_tag_true M.W t x = base_tag_true M.W t' x := by
  have := mem_submodule_bot_iff.1 (mem_sub_comap.1 (h hx))
  rwa [matrix_toLin_sub_apply, sub_eq_zero] at this

theorem map_congr_on_submodule (h : X ≤ reindex_T (t - t') ⊥) : X.map t = X.map t' :=
  sub_ext_iff_mem fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [map_eq_on_subspace_below_kernel h hx]

theorem inf_kernel_eq_of_subspace_below_kernel_diff (h : X ≤ reindex_T (t - t') ⊥) : X ⊓ reindex_T t ⊥ = X ⊓ reindex_T t' ⊥ :=
  sub_ext_iff_mem fun _ => and_congr_right fun hx => mem_sub_comap.trans (map_eq_on_subspace_below_kernel h hx ▸ mem_sub_comap.symm)

theorem block_matrix_map_fromCols_identity [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.Sub_sum X' ⊓ reindex_T (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ reindex_T t' (X.map t) := sub_ext_iff_mem fun y => by
  simp only [mem_sub_map, mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromCols, mulVec_zero_2, mulVec_one_x, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change base_tag_true M.W t (-x) + base_tag_true M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem block_matrix_triple_inf_identity [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.Sub_sum X' ⊓ reindex_T (fromCols t t') ⊥ ⊓ reindex_T (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ reindex_T t ⊥).Sub_sum ⊥ := sub_ext_iff_mem fun x => by
  simp only [mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromCols, mulVec_zero_2, mulVec_one_x, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem block_matrix_pairing_decomposition (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.Sub_sum X' ⊓ reindex_T (fromBlocks t 0 0 t') ⊥ = (X ⊓ reindex_T t ⊥).Sub_sum (X' ⊓ reindex_T t' ⊥) := sub_ext_iff_mem fun x => by
  simp only [mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromBlocks, mulVec_zero_2, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : adelic_structure} {S : A.M.Sub ι}

theorem valuation_antisymmetric {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : matrix_map_int_to_ring ℚ u = q • t)
    (S : A.M.Sub ι) : mapped_sub u S = S.map t := by rw [mapped_sub, h, submodule_map_smul_matrix_eq hq.isUnit]

theorem submodule_eq_span_monomial_top {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : matrix_map_int_to_ring ℚ u = q • t)
    (S : A.M.Sub ι) : psi_bot_comap u S = S ⊓ reindex_T t ⊥ := by rw [psi_bot_comap, h, submodule_comap_smul_matrix_eq hq.isUnit]

theorem minor_of_product (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapped_sub (s * t) S = mapped_sub s (mapped_sub t S) := by
  rw [mapped_sub, map_matrix_mul_submodule_elimination_and_entropy, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]

theorem integer_matrix_preimage_map_interaction (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    mapped_sub t (psi_bot_comap (s * t) S) = psi_bot_comap s (mapped_sub t S) := by rw [psi_bot_comap, map_matrix_mul_submodule_elimination_and_entropy, ← sub_comap_comap, mapped_sub, sub_map_inf_comap]

theorem integer_matrix_preimage_idempotent_composition (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : psi_bot_comap t (psi_bot_comap (s * t) S) = psi_bot_comap t S := by
  rw [psi_bot_comap, psi_bot_comap, map_matrix_mul_submodule_elimination_and_entropy, ← sub_comap_comap, inf_assoc, ← sub_comap_inf, inf_bot_eq]

omit [Fintype κ] in
theorem equiv_matrix_vec_mul (e : ι ≃ κ) (x : ι → A.M.W) : base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) x = fun k => x (e.symm k) :=
  matrix_vecMul_of_selection_matrix e.symm _ (fun k => by simp [equivalence_permutation_matrix]) (fun k i h => by simp [equivalence_permutation_matrix, ← Equiv.eq_symm_apply, h]) x

theorem mem_equiv_iff {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (bounded_equiv e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [equiv_matrix_vec_mul] using hz
  · exact fun h => ⟨_, h, by simp [equiv_matrix_vec_mul]⟩

theorem sum_inl_reindex (x : ι ⊕ κ → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) x = fun i => x (.inl i) :=
  matrix_vecMul_of_selection_matrix Sum.inl _ (fun k => by simp [left_inclusion_matrix]) (fun k i h => by simp [left_inclusion_matrix, h]) x

omit [Fintype ι] in
theorem sum_inr_reindex (x : κ → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [mulVec_apply_x, right_inclusion_matrix]

omit [Fintype ι] [Fintype κ] in
theorem sum_elim_eta_integer_matrix_height_bounds {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem sub_module_map_eq_bot_flat (X : A.M.Sub (ι ⊕ κ)) : psi_bot_comap (left_inclusion_matrix ι κ) X = sub_equiv_congr ⊥ (flat X) := sub_ext_iff_mem fun x => by
  simp only [mem_submodule_inf_iff, mem_sub_comap, mem_sub_sup, mem_submodule_bot_iff, sum_inl_reindex, sum_inr_reindex]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, sum_elim_eta_integer_matrix_height_bounds]

theorem sub_module_map_eq_bot (X : A.M.Sub κ) : mapped_sub (right_inclusion_matrix ι κ) X = sub_equiv_congr ⊥ X := sub_ext_iff_mem fun y => by
  simp only [mem_sub_map, mem_sub_sup, mem_submodule_bot_iff, sum_inr_reindex]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, sum_elim_eta_integer_matrix_height_bounds]⟩

theorem map_submatrix_commute (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (bounded_equiv e S).map (t.submatrix f.symm e.symm) = bounded_equiv f (S.map t) := by
  refine Subtype.ext ?_
  simp only [sub_map_coe, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [equiv_matrix_vec_mul, matrix_toLin_submatrix, Function.comp_def]

theorem inf_submatrix_commute (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    bounded_equiv e S ⊓ reindex_T (t.submatrix f.symm e.symm) ⊥ = bounded_equiv e (S ⊓ reindex_T t ⊥) := sub_ext_iff_mem fun x => by
  simp only [mem_submodule_inf_iff, mem_equiv_iff, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_submatrix, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => base_tag_true A.M.W t (fun i => x (e i)) k = 0)

theorem degree_invariant_under_equiv (e : ι ≃ κ) (S : A.M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (bounded_equiv e S) = finite_strict_complete_distance.log_cubed_bound S := by
  have : S ⊓ reindex_T (equivalence_permutation_matrix ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := mem_submodule_bot_iff.1 (mem_sub_comap.1 hx.2)
    rw [equiv_matrix_vec_mul] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [finite_strict_complete_distance.entropy_map_add_comap (equivalence_permutation_matrix ℚ e) S, this, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero]

variable (d : entropy_structure A)

theorem degree_preserved_by_transfer (e : ι ≃ κ) (hS : A.sub_module_closure_inductive S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (sub_ext_iff_mem fun x => (h x).trans mem_equiv_iff.symm)

theorem degree_empty_index_zero_integer_matrix_height_bounds_2 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.sub_module_closure_inductive S := submodule_eq_of_isEmpty ⊥ S ▸ bot_vanishing
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (vanishing_product hS hS)
  rw [submodule_eq_of_isEmpty (bounded_equiv _ _) S, d.Sub_sum S S hS hS] at h
  linarith

theorem degree_subprod_eq_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.sub_module_closure_inductive (S j)) →
    d.deg (Sub_prod S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.sub_module_closure_inductive (S j)) →
    d.deg (Sub_prod S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degree_preserved_by_transfer d ((Equiv.refl ι).prodCongr e) (vanishing_finite_family fun j => hS (e j)) fun x => ?_
    rw [mem_sub_iSup, mem_sub_iSup]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degree_empty_index_zero_integer_matrix_height_bounds_2 d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.sub_module_closure_inductive (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.Sub_sum _ _ (hS none) (vanishing_finite_family hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degree_preserved_by_transfer d e (vanishing_product (hS none) (vanishing_finite_family hS')) fun x => ?_
    rw [mem_sub_iSup, mem_sub_sup, mem_sub_iSup, Option.forall]
    rfl

theorem degree_prod_eq_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.sub_module_closure_inductive (U j)) : d.deg (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, d.deg (U j) := by
  rw [← degree_subprod_eq_sum d ι U h]
  refine degree_preserved_by_transfer d (Equiv.uniqueProd ι Unit) (vanishing_finite_family h) fun x => ?_
  rw [matrix_step_filtration_foundations.pi_sub_mem_iff, mem_sub_iSup]
  rfl

theorem degree_bot_eq_zero_height_and_prime_bounds_2 : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ bot_vanishing) (by
    simpa [finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation] using d.step ⊥ A.bot_in_step_set)
  have e : (⊥ : A.M.Sub ι) = matrix_step_filtration_foundations.singletons_iInf fun _ => ⊥ := sub_ext_iff_mem fun x => by
    simp only [matrix_step_filtration_foundations.pi_sub_mem_iff, mem_submodule_bot_iff, funext_iff, forall_const, Pi.zero_apply]
  rw [e, degree_prod_eq_sum d fun _ => bot_vanishing, unit, Finset.sum_const_zero]

theorem degree_top_eq_zero_height_and_prime_bounds_2 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ top_vanishing) (by
    simpa [finite_strict_complete_distance.val_top_formula, A.mass] using d.step ⊤ A.top_in_step_set)
  have e : (⊤ : A.M.Sub ι) = matrix_step_filtration_foundations.singletons_iInf fun _ => ⊤ := sub_ext_iff_mem fun x => by
    simp only [matrix_step_filtration_foundations.pi_sub_mem_iff, top_sub_contains_all, implies_true]
  rw [e, degree_prod_eq_sum d fun _ => top_vanishing, unit, Finset.sum_const_zero]

end integer_matrix_height_bounds
end entropy_decomposition_determinant
