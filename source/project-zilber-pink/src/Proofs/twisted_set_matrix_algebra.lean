import Proofs.matrix_commutator_centralizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : integer_vector r} {s : Finset (integer_vector r)} {col I : Finset (Fin r)} {i : Fin r}

theorem mem_up_iff {π : ℤ} {p : s} : p ∈ p_adic_field_data s I π ↔ Even (col_defect_vanishes I p.1 + π) := by simp [p_adic_field_data]
theorem complement_indicator_formula (π : ℤ) : trace_sequence (p_adic_field_data s I π) = diagonal fun p : s => -(-1 : ℂ) ^ (col_defect_vanishes I p.1 + π) := congrArg _ (funext fun p => by
  simp only [mem_up_iff]
  split_ifs with h
  exacts [by rw [h.neg_one_zpow], by rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_neg]])
theorem commutation_with_column_vector (π : ℤ) : trace_sequence (p_adic_field_data s I π) * def_height_bounds_and_constructions_4 A ϖ s col v = (-1 : ℂ) ^ col_defect_vanishes I v • (def_height_bounds_and_constructions_4 A ϖ s col v * trace_sequence (p_adic_field_data s I π)) := by
  rw [complement_indicator_formula, ← Matrix.mul_smul, ← diagonal_smul]
  refine col_diag_commute fun p q e => ?_
  rw [Pi.smul_apply, e, col_defect_additive, smul_eq_mul, mul_neg, ← zpow_add₀ (by norm_num)]
  exact congrArg _ (sum_cubic_bound ⟨-col_defect_vanishes I v, by ring⟩)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι)
theorem matrix_U_is_involutive : trace_sequence U * trace_sequence U = 1 := by
  rw [trace_sequence, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun p => by split_ifs <;> simp)
theorem matrix_U_is_hermitian : (trace_sequence U)ᴴ = trace_sequence U := by
  rw [trace_sequence, diagonal_conjTranspose]
  exact congrArg _ (funext fun p => by simp [apply_ite star])
theorem commuting_matrix_preserves_support {C : algebraic_structure_data_centralizer_adjoin_approximation ι} (h : linear_map_lift U * C = C * linear_map_lift U) {p q : ι} (n : C p q ≠ 0) : p ∈ U ↔ q ∈ U := by
  have := congrFun₂ h p q
  simp only [linear_map_lift, diagonal_mul, mul_diagonal] at this
  grind
end
theorem commutation_implies_center_membership {C : algebraic_structure_data_centralizer_adjoin_approximation s} (a : ∀ v, triangular_group_structure A I v → C * def_height_bounds_and_constructions_4 A ϖ s col v = def_height_bounds_and_constructions_4 A ϖ s col v * C)
    (b : ∀ i ∈ I, C * col_dual_map A ϖ s (Pi.single i 1) = col_dual_map A ϖ s (Pi.single i 1) * C) : main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) C := fun _ m =>
  sub_eq_zero.1 (commutator_decomposition_matrix_factorization_inductive (W := ⊥) m (fun v h => sub_eq_zero.2 (a v h)) fun v h => sub_eq_zero.2 (b v h))
theorem twisted_set_matrix_is_central (π : ℤ) : main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) (linear_map_lift (p_adic_field_data s I π)) :=
  commutation_implies_center_membership (fun _ h => col_diag_commute fun p q e => by simp only [mem_up_iff, e, col_defect_additive, h.col_defect_vanishes, add_zero]) fun _ _ => indicator_vec _ _
theorem column_vector_is_algebraic_over_Q (E : IntermediateField ℚ ℂ) : entries_in_ring E (def_height_bounds_and_constructions_4 A ϖ s col v) := fun p q => by
  rw [def_height_bounds_and_constructions_4, of_apply]
  split_ifs
  exacts [zpow_mem (neg_mem (one_mem _)) _, zero_mem _]
theorem matrix_is_symmetric : (def_height_bounds_and_constructions_4 A ϖ s col v)ᴴ = (def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ := Matrix.ext fun p q => by simp [def_height_bounds_and_constructions_4, reindexed_product_function, apply_ite star]
theorem diagonal_conjugation_commutation {η : Fin r → ℂ} (n : ∀ i, η i ≠ 0) : (diagonal fun p : s => ∏ i, η i ^ p.1 i) * (def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ =
    (∏ i, η i ^ v i) • ((def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ * diagonal fun p : s => ∏ i, η i ^ p.1 i) := by
  refine transpose_injective ?_
  rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.smul_mul, ← diagonal_smul]
  exact (col_diag_commute fun p q e => by simp [e, zpow_add₀ (n _), prod_mul_distrib, mul_comm]).symm
theorem commutator_with_dot_product_matrix (μ : integer_vector r) : def_height_bounds_and_constructions_4 A ϖ s col v * digit_weighted_with_piecewise_gamma (fun p : s => p.1 ⬝ᵥ μ) - digit_weighted_with_piecewise_gamma (fun p : s => p.1 ⬝ᵥ μ) * def_height_bounds_and_constructions_4 A ϖ s col v =
    (v ⬝ᵥ μ) • def_height_bounds_and_constructions_4 A ϖ s col v := by
  rw [← neg_sub, col_diag_commutator (c := -(v ⬝ᵥ μ)) fun p q e => by simp [e]]
  simp [← Int.cast_smul_eq_zsmul ℂ]
theorem eigenvalue_bound_condition {μ : integer_vector r} (a : |v ⬝ᵥ μ| ≤ 1) (b : v ⬝ᵥ μ ≠ 0) : eigenvector_equation (fun p : s => p.1 ⬝ᵥ μ) (def_height_bounds_and_constructions_4 A ϖ s col v) := fun p q n => by
  simp only [(ite_ne_right_iff.1 n).1, add_dotProduct, add_sub_cancel_left]
  rw [← sq_abs, le_antisymm a (Int.one_le_abs b), one_pow]
theorem nonzero_entry_implies_nonzero_weight {μ : integer_vector r} {Z : algebraic_structure_data_centralizer_adjoin_approximation s} (m : Z ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) (h : eigenvector_equation (fun p : s => p.1 ⬝ᵥ μ) Z) {p q : s} (n : Z p q ≠ 0) :
    (q.1 - p.1) ⬝ᵥ μ ≠ 0 ∧ q.1 - p.1 ≠ 0 ∧ triangular_group_structure A I (q.1 - p.1) := by
  have a : (q.1 - p.1) ⬝ᵥ μ ≠ 0 := fun z => by simpa [← sub_dotProduct, z] using h p q n
  have b : q.1 - p.1 ≠ 0 := fun z => a (by rw [z, zero_dotProduct])
  exact ⟨a, b, ((rep m).1 p q n).resolve_left b⟩

namespace cartan_positive_definite_data
variable (w : cartan_positive_definite_data A ϖ s col)
include w
theorem commuting_single_entry_weight_condition {C : algebraic_structure_data_centralizer_adjoin_approximation s} (h : C * col_dual_map A ϖ s (Pi.single i 1) = col_dual_map A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) :
    wt A ϖ p i = wt A ϖ q i ∧ (A *ᵥ (q.1 - p.1)) i = 0 := by
  have := support_constraint_from_commuting_diagonal h n
  exact ⟨by simpa using this, by simpa using (w.log_ratio_expr p q).symm.trans (sub_eq_zero.2 this)⟩
theorem commuting_all_single_entries_implies_diagonal {C : algebraic_structure_data_centralizer_adjoin_approximation s} (h : ∀ i, C * col_dual_map A ϖ s (Pi.single i 1) = col_dual_map A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) : q = p :=
  Subtype.ext (sub_eq_zero.1 (w.injectivity_outside_I (I := univ) (by simp) fun i _ => (w.commuting_single_entry_weight_condition (h i) n).2))
theorem scaled_sum_in_span (c : mask_deterministic A I) {μ x : integer_vector r} (a : ∃ j ∈ I, μ j ≠ 0) (h : ∀ v, triangular_group_structure A I v → v ⬝ᵥ μ ≠ 0 → v ⬝ᵥ x = 0) : ∀ j ∈ I, x j = 0 := by
  classical
  have zeta_norm_bounds : ∀ i ∈ I, ∀ v, triangular_group_structure A I v → triangular_group_structure A I (v + Pi.single i (-(A *ᵥ v) i)) := fun i m v b => w.add_single_preserves_property m b.2 (by rw [b.1]; ring)
  have k := (c.2 {i ∈ I | ∃ v, triangular_group_structure A I v ∧ v ⬝ᵥ μ ≠ 0 ∧ (A *ᵥ v) i ≠ 0} (filter_subset _ _) (a.imp fun j b => mem_filter.2
    ⟨b.1, _, w.basis_vector_is_reduced b.1, by simpa using b.2, by simp [w.two]⟩) fun i b j m z => by
      obtain ⟨b, v, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := mem_filter.1 b
      rw [← congrFun₂ w.sym i j, transpose_apply] at z
      refine mem_filter.2 ⟨m, ?_⟩
      by_cases e : μ i = 0
      · by_cases q : (A *ᵥ v) j = 0
        exacts [⟨_, zeta_norm_bounds i b v bound_iterated, by simpa [e] using k_leq_R_bound, by simp [mulVec_add, q, z, card_le_two_pow_T]⟩, ⟨v, bound_iterated, k_leq_R_bound, q⟩]
      · exact ⟨_, w.basis_vector_is_reduced b, by simpa using e, by simpa using z⟩).ge
  intro j m
  obtain ⟨-, v, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := mem_filter.1 (k m)
  by_cases e : μ j = 0
  · simpa [h v bound_iterated k_leq_R_bound, card_le_two_pow_T] using h _ (zeta_norm_bounds j m v bound_iterated) (by simpa [e] using k_leq_R_bound)
  · simpa using h _ (w.basis_vector_is_reduced m) (by simpa using e)
theorem trace_vanishing_condition (c : mask_deterministic A I) {d : s → ℂ} (h : main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) (diagonal d)) (a : i ∈ I)
    (z : ∑ p : s, (if wt A ϖ p i = 1 then d p else 0) = 0) : ∀ X ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I, (X * X * diagonal d).trace = 0 := by
  let W := factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I ⊓ ⨅ Z ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I, LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (Z * diagonal d))
  have mem_sup_iff_sub_mul : ∀ X, X ∈ W ↔ X ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I ∧ ∀ Z ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I, (X * (Z * diagonal d)).trace = 0 := by simp [W, mul_assoc]
  refine fun X m => mul_assoc X X _ ▸ ((mem_sup_iff_sub_mul X).1 ((((w.submatrix_2 c).min W inf_le_left fun Y b X m => ?_).resolve_left
    fun e => w.col_vector_single_nonzero i (transpose_eq_zero.1 (e.le ((mem_sup_iff_sub_mul _).2 ⟨w.transpose_col_vector_membership (w.basis_vector_is_reduced a), fun Z m => ?_⟩)))).ge m)).2 X m
  · refine (mem_sup_iff_sub_mul _).2 ⟨w.p_adic_span_submodule Y b X m.1, fun Z k => ?_⟩
    have := ((mem_sup_iff_sub_mul X).1 m).2 _ (w.p_adic_span_submodule Z k Y b)
    simp only [sub_mul, mul_sub, trace_sub, mul_assoc, trace_mul_comm Y, h Y b] at this ⊢
    exact this
  obtain ⟨t, e⟩ := (rep m).2.2 (Pi.single i 1) (by simp)
  have : ((def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1))ᵀ * (Z * diagonal d)).trace =
      ((def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1))ᵀ * (t • def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) * diagonal d)).trace := by
    simp only [← e, trace, Matrix.diag, mul_apply (M := _ᵀ), mul_diagonal, transpose_apply, w.col_vector_single_entry, of_apply, sub_eq_iff_eq_add']
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [this, Matrix.smul_mul, Matrix.mul_smul, ← h _ (col_elem_in_span (w.basis_vector_is_reduced a)), trace_smul, trace_mul_comm, mul_assoc,
    (w.col_product_relations (w.basis_vector_is_reduced a)).1]
  simp [linear_map_lift, z, -univ_eq_attach]
end cartan_positive_definite_data

theorem tower_10_pow_100 : theta_abelian_variety_heights := by
  intro r A ϖ s col E η μ w hη extract_witness_from_existential_bounded_field_degree_framework
  have parabolic_automorphism_structure := fun I i (a : i ∈ I) => col_dual_map_support (A := A) (ϖ := ϖ) (s := s) (col := col) (w.basis_vector_is_reduced a).2
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  refine ⟨w.submatrix_2 w.con, fun C h => ⟨C ⟨0, w.z.1⟩ ⟨0, w.z.1⟩, ?_⟩, fun U C h => mt_implies fun p q n => by
    rw [w.commuting_all_single_entries_implies_diagonal (fun i => h _ (parabolic_automorphism_structure _ i (mem_univ i)) (indicator_vec _ _)) n], fun I I' β t i π => ⟨?_, fun o a X m => ?_⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, C = diagonal d := ⟨_, (IsDiag.diagonal_diag fun p q n => by_contra fun z =>
      n (w.commuting_all_single_entries_implies_diagonal (fun i => h _ (parabolic_automorphism_structure _ i (mem_univ i))) z).symm).symm⟩
    rw [smul_one_eq_diagonal, diagonal_apply_eq]
    refine congrArg _ (funext fun p => w.lift_equiv (P := fun m => ∀ a, d ⟨m, a⟩ = d ⟨0, w.z.1⟩) (fun _ => rfl) (fun m a i _ k b => ?_) _ p.2 _)
    have := congrFun₂ (h _ (col_elem_in_span (w.basis_vector_is_reduced (mem_univ i)))) ⟨m, a⟩ ⟨_, b⟩
    rw [diagonal_mul, mul_diagonal, w.col_vector_single_entry, if_pos rfl, mul_one, one_mul] at this
    exact this ▸ k a
  swap
  · have c : ∀ (P : integer_vector r → Prop) [DecidablePred P], (#{m ∈ s | P m} : ℂ) = ∑ p : s, if P p then 1 else 0 := fun P _ => by
      rw [sum_coe_sort s fun m => if P m then (1 : ℂ) else 0, sum_boole]
    generalize e : (#{m ∈ s | wt A ϖ m o = 1} : ℂ) = N
    generalize e' : (#{m ∈ s | Even (col_defect_vanishes (I' i) m + π) ∧ wt A ϖ m o = 1} : ℂ) = N'
    have k : diagonal (fun p => N * (if p ∈ p_adic_field_data s (I' i) π then 1 else 0) - N') = N • linear_map_lift (p_adic_field_data s (I' i) π) - N' • 1 := by
      rw [linear_map_lift, ← diagonal_smul, smul_one_eq_diagonal, diagonal_sub]; rfl
    have := w.trace_vanishing_condition (d := fun p => N * (if p ∈ p_adic_field_data s (I' i) π then 1 else 0) - N') (t.sub i).2
      (fun X m => by rw [k]; simp [sub_mul, mul_sub, twisted_set_matrix_is_central π X m]) a (by
      refine Eq.trans ?_ (sub_eq_zero.2 (mul_comm N N'))
      nth_rw 2 [← e']
      nth_rw 3 [← e]
      rw [c, c, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [mem_up_iff]; grind) X m
    rw [k] at this
    simpa [mul_sub, sub_eq_zero, mul_comm] using this
  obtain ⟨le, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, nd⟩ := t.nd i
  have finrank_eigenspace_bound_and_ker_condition : entries_in_ring E (trace_sequence (p_adic_field_data s (I' i) π)) := fun p q => by
    rw [trace_sequence, diagonal_apply]
    split_ifs
    exacts [neg_mem (one_mem _), one_mem _, zero_mem _]
  have height_of_evaluation : ∀ d, trace_sequence (p_adic_field_data s (I' i) π) * diagonal d * trace_sequence (p_adic_field_data s (I' i) π) = diagonal d := fun d => by
    rw [show trace_sequence _ * diagonal d = _ from indicator_vec _ _, mul_assoc]
    exact (congrArg _ (matrix_U_is_involutive _)).trans (mul_one _)
  refine ⟨⟨⟨matrix_U_is_involutive _, finrank_eigenspace_bound_and_ker_condition, finrank_eigenspace_bound_and_ker_condition, by rw [matrix_U_is_hermitian, height_of_evaluation]⟩, fun _ => indicator_vec _ _, fun X m => and_self_iff.2 (col_span_le_submodule (P := .comap
    (LinearMap.mulRight ℂ (trace_sequence (p_adic_field_data s (I' i) π)) ∘ₗ LinearMap.mulLeft ℂ (trace_sequence (p_adic_field_data s (I' i) π))) (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I)) (fun v a => ?_)
      (fun j a => (congrArg (· ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I) (height_of_evaluation _)).mpr (parabolic_automorphism_structure _ j a)) m)⟩,
    ⟨w.submatrix_2 cn, col_span_le_submodule (fun v a => col_elem_in_span (a.mono le)) fun j a => parabolic_automorphism_structure _ j (le a), twisted_set_matrix_is_central π⟩, fun τ X m pp c => block_sign_matrix m fun p q n => ?_,
    ⟨σ, fun W lw h Z m => ?_⟩, ?_⟩
  · show trace_sequence _ * def_height_bounds_and_constructions_4 A ϖ s col v * trace_sequence _ ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I
    rw [commutation_with_column_vector, Matrix.smul_mul, mul_assoc, matrix_U_is_involutive, mul_one]
    exact Submodule.smul_mem _ _ (col_elem_in_span a)
  · obtain ⟨a1, a2, a3⟩ := nonzero_entry_implies_nonzero_weight m pp n
    have := commuting_matrix_preserves_support _ c n
    rw [mem_up_iff, mem_up_iff, ← sub_add_cancel q.1 p.1, col_defect_additive] at this
    exact ⟨a2, col_elem_in_span (t.tag_of i _ _ ⟨τ, rfl⟩ a3 a1 (by grind))⟩
  · convert comp (𝒟 := (fun v (p : s) => v ⬝ᵥ wt A ϖ p.1) '' {v | triangular_group_structure A (I' i) v ∧ v ⬝ᵥ μ σ ≠ 0}) (Set.forall_mem_image.2 fun v a => ?_) m
      (fun p q => -((q.1 - p.1) ⬝ᵥ μ σ : ℤ)) fun p q p' q' n n' k => ?_ using 1
    · ext p q
      simp [digit_weighted_with_piecewise_gamma]; ring
    · have b := eigenvalue_bound_condition (A := A) (ϖ := ϖ) (s := s) (col := col) (extract_witness_from_existential_bounded_field_degree_framework σ v (a.1.mono (subset_univ _))) a.2
      exact (congrArg (good_tuple_structure_polynomial_representation_and_determinant_solvers · W) (w.col_vector_norm_identity a.1)).mp ((h _ (col_elem_in_span a.1) b).commutator_x (h _ (w.transpose_col_vector_membership a.1) fun p q n => by rw [← b q p n]; ring))
    · rw [nd _ _ ((rep (lw m)).1 p q n) ((rep (lw m)).1 p' q' n') fun j a => sub_eq_zero.1 (w.scaled_sum_in_span cn m0 (x := A *ᵥ _ - A *ᵥ _)
        (fun v b c => by rw [dotProduct_sub, ← w.log_ratio_expr, ← w.log_ratio_expr]; exact sub_eq_zero.2 (k _ ⟨v, ⟨b, c⟩, rfl⟩)) j a)]
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.basis_vector_is_reduced (g1 a)
  refine ⟨_, A.submatrix g g, fun a => def_height_bounds_and_constructions_4 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.col_vector_single_nonzero _, column_vector_is_algebraic_over_Q E, ?_, fun τ => by rw [commutator_with_dot_product_matrix, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.p_adic_span_submodule, fun a => w.orbit_is_least_element.1.2 _ (g1 a)⟩,
    fun W h => w.orbit_is_least_element.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [matrix_is_symmetric, diagonal_conjugation_commutation eta_pos, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [eta_pos]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.commutator_x (re a) (re b).neg_2 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.transfer_data_e7_padic_matrix_and_dense_action, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.col_vector_norm_identity (re b), w.evaluation_structure_derivation_wronskian_galois_invariance, w.derivation_as_end, Int.cast_smul_eq_zsmul]
    simp

end almost_complex_lattice_automorphic.matrix_factorization_inductive
