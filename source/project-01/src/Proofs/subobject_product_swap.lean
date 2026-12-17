module

public import Proofs.entropy_determinant_submodule_degree
public import Proofs.empty_module_10

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace entropy_matrix_height_bounds
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {A : adelic_structure} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_equiv_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (bounded_equiv e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have h_base_tag_eq : ∀ z : ι → A.M.W, H_det_one A.M.W (equivalence_permutation_matrix ℚ e) z = fun k => z (e.symm k) := fun z =>
    matrix_vecMul_of_selection_matrix e.symm _ (fun k => by simp [equivalence_permutation_matrix]) (fun k i h => by simp [equivalence_permutation_matrix, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [h_base_tag_eq] using hz
  · exact fun h => ⟨_, h, by simp [h_base_tag_eq]⟩

theorem pi_sub_mem_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (matrix_step_filtration_foundations.singletons_iInf U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [matrix_step_filtration_foundations.singletons_iInf, ← Finset.inf_univ_eq_iInf]
  refine submodule_inf_mem_iff_submodule_lattice_operations_3.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (mem_sub_comap.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (matrix_vecMul_of_selection_matrix (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem sum_elim_eta_integer_matrix_height_bounds {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := bounded_equiv (Equiv.sumComm ι ι') X

theorem swap_product_subobject (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (sub_equiv_congr S S') = sub_equiv_congr S' S :=
  sub_ext_iff_mem fun _ => by rw [mem_equiv_iff]; exact and_comm

theorem swap_product_with_column_space (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t t') ⊥) = sub_equiv_congr S' S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t' t) ⊥ :=
  sub_ext_iff_mem fun _ => by
    simp only [mem_equiv_iff, mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, matrix_toLin_fromCols, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem meet_column_space_preserves_property {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) : A.sub_module_closure_inductive (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) :=
  vanishing_inter hS (vanishing_map_backward t bot_vanishing)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem fromBlocks_height_bound {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : matrix_bounded_by_entropy_decomposition_determinant a N) (hb : matrix_bounded_by_entropy_decomposition_determinant b N) (hc : matrix_bounded_by_entropy_decomposition_determinant c N) (he : matrix_bounded_by_entropy_decomposition_determinant e N) : matrix_bounded_by_entropy_decomposition_determinant (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem zero_matrix_height_bound : matrix_bounded_by_entropy_decomposition_determinant (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem identity_matrix_height_bound_entropy_matrix_height_bounds [DecidableEq ι] : matrix_bounded_by_entropy_decomposition_determinant (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [one_apply]; split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem scalar_mul_height_bound {g : Matrix κ ι ℚ} {N : ℝ} (hg : matrix_bounded_by_entropy_decomposition_determinant g N) (x : ℚ) : matrix_bounded_by_entropy_decomposition_determinant (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem height_bound_monotone_entropy_matrix_height_bounds {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : matrix_bounded_by_entropy_decomposition_determinant g N) (h : N ≤ N') : matrix_bounded_by_entropy_decomposition_determinant g N' :=
  fun k i => (hg k i).trans h

theorem exists_rational_height_bound {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : matrix_bounded_by_entropy_decomposition_determinant g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ matrix_bounded_by_entropy_decomposition_determinant g x := by
  obtain ⟨q, hq₀, h_rat_between⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact h_rat_between.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem log_two_lower_bound_on_function (m : ℕ) : m * Real.log 2 ≤ entropy_bound_m m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [entropy_bound_m]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem fromRows_log_bound (g : Matrix ι ι ℤ) : row_support_log_sum g ≤ entropy_bound_m (Fintype.card ι) := by
  classical
  rw [row_support_log_sum, entropy_bound_m, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem log_determinant_inequality_entropy_matrix_height_bounds {g : Matrix κ ι ℚ} (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) :
    Real.log (matrix_max_abs_entry (clear_denominators_matrix g)) ≤ Real.log (product_of_denominators_entropy_decomposition_determinant g) := by
  have hd := denom_positive g
  have le : matrix_max_abs_entry (clear_denominators_matrix g) ≤ product_of_denominators_entropy_decomposition_determinant g := Finset.sup_le fun p _ => by
    have e : ((clear_denominators_matrix g p.1 p.2 : ℤ) : ℚ) = product_of_denominators_entropy_decomposition_determinant g * g p.1 p.2 := congrFun (congrFun (scale_by_denominator g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((clear_denominators_matrix g p.1 p.2 : ℤ) : ℚ)| ≤ product_of_denominators_entropy_decomposition_determinant g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (matrix_max_abs_entry (clear_denominators_matrix g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : entropy_structure A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem determinant_height_bound_entropy_matrix_height_bounds [DecidableEq ι] (hS : A.sub_module_closure_inductive S) {g s : Matrix ι ι ℚ} (hs : s * g = 1) (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) :
    d.entropy_adjusted_by_matrix S g ≤ entropy_bound_m (Fintype.card ι) := by
  have hd : (product_of_denominators_entropy_decomposition_determinant g : ℚ) ≠ 0 := by exact_mod_cast (denom_positive g).ne'
  have hs' : ((product_of_denominators_entropy_decomposition_determinant g : ℚ)⁻¹ • s) * matrix_map_int_to_ring ℚ (clear_denominators_matrix g) = 1 := by
    rw [scale_by_denominator, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (clear_denominators_matrix g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (matrix_map_int_to_ring ℚ (clear_denominators_matrix g)).mulVec (fun i => (z i : ℚ)) = fun k => ((clear_denominators_matrix g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((product_of_denominators_entropy_decomposition_determinant g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have existence_of_differentiable_determinant_function : psi_bot_comap (clear_denominators_matrix g) S = ⊥ := by rw [psi_bot_comap, sub_comap_bot_eq_bot hs', inf_bot_eq]
  have hlg : finite_strict_complete_distance.r_log_bound (M := A.M) (S.map g) = finite_strict_complete_distance.r_log_bound S := by
    rw [finite_strict_complete_distance.entropy_map_add_comap g S, sub_comap_bot_eq_bot hs, inf_bot_eq, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero]
  have := d.mapped_sub (clear_denominators_matrix g) S hS inj
  have := fromRows_log_bound (clear_denominators_matrix g)
  have := mul_le_mul_of_nonneg_left (log_determinant_inequality_entropy_matrix_height_bounds hg) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  rw [entropy_structure.entropy_adjusted_by_matrix, entropy_structure.atom_2, existence_of_differentiable_determinant_function, d.degree_bot_eq_zero_height_and_prime_bounds_2, hlg]
  linarith

theorem determinant_column_bound [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.sub_module_closure_inductive X) :
    d.entropy_adjusted_by_matrix X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  have cast : matrix_map_int_to_ring ℚ (left_inclusion_matrix ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [left_inclusion_matrix, one_apply, eq_comm]
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ x : ι' → A.M.W, H_det_one A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [mulVec_apply_x, right_inclusion_matrix]
  have existence_of_differentiable_determinant_function : psi_bot_comap (left_inclusion_matrix ι ι') X = sub_equiv_congr ⊥ (flat X) := sub_ext_iff_mem fun x => by
    simp only [psi_bot_comap, cast, mem_submodule_inf_iff, mem_sub_comap, mem_sub_sup, mem_submodule_bot_iff, matrix_toLin_fromCols, mulVec_one_x, mulVec_zero_2, add_zero, homogeneous_lift_valuation_coefficient_matrix_encoding]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, sum_elim_eta_integer_matrix_height_bounds]
  have := d.cut X hX
  have := log_two_lower_bound_on_function (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.degree_coe_int_eq hX, entropy_structure.atom_2, existence_of_differentiable_determinant_function, d.Sub_sum _ _ bot_vanishing (vanishing_map_backward _ hX), d.degree_bot_eq_zero_height_and_prime_bounds_2,
    ← Fintype.card_sum]
  linarith

theorem swap_column_order {X : A.M.Sub (ι ⊕ ι')} (hX : A.sub_module_closure_inductive X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.entropy_adjusted_by_matrix (swap X) (fromCols t' t) = d.entropy_adjusted_by_matrix X (fromCols t t') := by
  rw [← d.d_invariant_under_equiv (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem determinant_zero_col_bound [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.sub_module_closure_inductive X) :
    d.entropy_adjusted_by_matrix X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  rw [← swap_column_order d hX, add_comm]
  exact determinant_column_bound d (vanishing_map_forward _ hX)

theorem determinant_intersection_formula [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromCols t t') = d.entropy_adjusted_by_matrix S' t' -
      d.entropy_adjusted_by_matrix (sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← swap_column_order d (vanishing_product hS hS'), swap_product_subobject, d.d_column_concatenation_formula hS' hS t' t h, ← swap_product_with_column_space,
    swap_column_order d (meet_column_space_preserves_property (vanishing_product hS hS') _)]

theorem determinant_intersection_zero_col [DecidableEq ι'] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.sub_module_closure_inductive X → d.entropy_adjusted_by_matrix X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.d_of_trivial_map_eq_zero hX (le_bot_iff.1 (submodule_map_le_comap_iff.2 (by rw [sub_comap_zero]; exact le_top)))
  have := d.d_column_concatenation_formula hS hS' (0 : Matrix Unit ι ℚ) 0
    ((submodule_map_le_comap_iff.2 (by rw [sub_comap_zero]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (vanishing_product hS hS'), zero hS, sub_comap_zero, inf_top_eq] at this
  linarith

theorem determinant_intersection_one_col [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← swap_column_order d (vanishing_product hS hS'), swap_product_subobject, determinant_intersection_zero_col d hS' hS]

theorem distance_mul_decomposition [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (p * g) ⊥ ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (g - 1) ⊥) :
    d.entropy_adjusted_by_matrix S (p * g) = d.entropy_adjusted_by_matrix S g + d.entropy_adjusted_by_matrix (S.map g : A.M.Sub ι) p := by
  have hK := meet_column_space_preserves_property hS (p * g)
  rw [← d.d_product_formula hS p g, d.d_congruence_mod_kernel hK h, d.d_of_identity_eq_zero hK, add_zero]

theorem distance_from_cols_zero_block (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t' : Matrix κ ι' ℚ) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.entropy_adjusted_by_matrix S' t' := by
  classical
  have := d.d_product_formula (vanishing_product hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have existence_of_differentiable_determinant_function : sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = sub_equiv_congr S (S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t' ⊥) :=
    sub_ext_iff_mem fun x => by
      simp only [mem_submodule_inf_iff, mem_sub_comap, mem_sub_sup, matrix_toLin_fromCols, mulVec_zero_2, zero_add, and_assoc]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (sub_equiv_congr S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, sup_eq_right]
    exact submodule_map_le_comap_iff.2 (by rw [sub_comap_zero]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, existence_of_differentiable_determinant_function, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, determinant_intersection_zero_col d hS hS',
    determinant_intersection_zero_col d hS (meet_column_space_preserves_property hS' _), add_zero, zero_add] at this

theorem distance_from_rows_zero_block (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) :
    d.entropy_adjusted_by_matrix S (fromRows t (0 : Matrix κ' ι ℚ)) = d.entropy_adjusted_by_matrix S t := by
  classical
  have := d.d_product_formula hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = sub_equiv_congr (S.map t) ⊥ := sub_ext_iff_mem fun y => by
    simp only [sigma_iff_under_map, mem_sub_sup, mem_submodule_bot_iff, matrix_toLin_fromRows, mulVec_zero_2]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', sum_elim_eta_integer_matrix_height_bounds]⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : d.entropy_adjusted_by_matrix (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.d_of_trivial_map_eq_zero (meet_column_space_preserves_property hS t) <| le_bot_iff.1 <| submodule_map_le_comap_iff.2 fun x hx => by
      rw [mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromRows, mulVec_zero_2, mem_submodule_bot_iff.1 (mem_sub_comap.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, house_zero_eq_zero_house_function_and_theta_polynomials, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions,
    determinant_intersection_one_col d (vanishing_map_forward t hS) bot_vanishing] at this
  linarith

end entropy_matrix_height_bounds
end entropy_decomposition_determinant
