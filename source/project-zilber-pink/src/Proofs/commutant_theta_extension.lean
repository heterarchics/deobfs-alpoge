import Proofs.indicator_matrix_filtration

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : integer_vector r} {s : Finset (integer_vector r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} (w : cartan_positive_definite_data A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w c
theorem commutant_and_invariance_properties {η : Fin r → ℂ} (eta_pos : ∀ i, η i ≠ 0) (m₀ : integer_vector r) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : x.det = 1) :
    (∀ m ∈ s, prod_pow_units A ϖ g m = {0} → analytic_path_structure A ϖ s g x * poly_bounded_at s g m = poly_bounded_at s g m * x) ∧
    (∀ C, main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (univ.image g)) C → C * analytic_path_structure A ϖ s g x = analytic_path_structure A ϖ s g x * C) ∧
    (∀ W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation s), (∀ X ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (univ.image g), good_tuple_structure_polynomial_representation_and_determinant_solvers X W) → ∃ G', G' * analytic_path_structure A ϖ s g x = 1 ∧ seminorm_structure W (analytic_path_structure A ϖ s g x) G') ∧
    ∀ y, yᵀ * (diagonal fun k => ∏ i, η i ^ (m₀ + seminorm_vanishes_on_j g k) i) * x = (diagonal fun k => ∏ i, η i ^ (m₀ + seminorm_vanishes_on_j g k) i) →
      (analytic_path_structure A ϖ s g y)ᵀ * (diagonal fun p : s => ∏ i, η i ^ p.1 i) * analytic_path_structure A ϖ s g x = diagonal fun p : s => ∏ i, η i ^ p.1 i := by
  have ad : ∀ u v : integer_vector r, ∏ i, η i ^ (u + v) i = (∏ i, η i ^ u i) * ∏ i, η i ^ v i := fun u v => by
    simp only [Pi.add_apply, zpow_add₀ (eta_pos _), prod_mul_distrib]
  have nz : ∀ u : integer_vector r, ∏ i, η i ^ u i ≠ 0 := fun u => prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (eta_pos i)
  revert x
  refine special_linear_group_generated_by_transvections ?_ fun a b t x ad_orthogonality ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩ => ?_
  · rw [map_preserves_identity_matrix_factorization_inductive w c]
    refine ⟨by simp, by simp, fun W _ => ⟨1, by simp [seminorm_structure]⟩, fun y e => ?_⟩
    rw [transpose_eq_one.1 ((isUnit_diagonal.2 (Pi.isUnit_iff.2 fun k => (nz _).isUnit)).mul_right_cancel
      ((mul_one _).symm.trans (e.trans (one_mul _).symm))), map_preserves_identity_matrix_factorization_inductive w c]
    simp
  have ne : a ≠ b := by rintro rfl; simp [weight_split_data] at ad_orthogonality
  obtain ⟨n1, shift_two⟩ := shift_in_col_and_nilpotent (g := g) w ad_orthogonality
  rw [map_transvection_formula w c ad_orthogonality]
  refine ⟨fun m u e => ?_, fun C k => Commute.mul_right (inv_gamma_mul_eq_one C k) ((Commute.one_right C).add_right (Commute.smul_right (k _ n1) t)),
    fun W k => ?_, fun y e => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, m_def_7 w c u e ne, ← Matrix.mul_assoc, ← i_two_ge_one m u e,
      Matrix.mul_assoc, transvection, Matrix.mul_add _ 1, Matrix.mul_one, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  · obtain ⟨G', g1, g2⟩ := iterate_three_eq_compose W k
    refine ⟨_, ?_, g2.mul (apply_equiv_x (k _ n1) shift_two t)⟩
    rw [mul_assoc, ← mul_assoc G', g1, one_mul]
    simp [add_mul, mul_add, shift_two]
  have k := shift_diagonal_commute (s := s) (g := g) (a := a) (b := b) (d := fun p => ∏ i, η i ^ p.1 i)
    (d' := (∏ i, η i ^ (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) i) • fun p => ∏ i, η i ^ p.1 i) fun p q e => by rw [e, ad, mul_comm]; rfl
  have k' : ∏ i, η i ^ (m₀ + seminorm_vanishes_on_j g b) i = (∏ i, η i ^ (m₀ + seminorm_vanishes_on_j g a) i) * ∏ i, η i ^ (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) i := by
    rw [← ad, add_add_sub_cancel]
  have z := nz (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a)
  generalize ∏ i, η i ^ (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) i = κ at k k' z
  have := iterate_four_eq_compose (y * transvection b a (t / κ)) (by
    have := congrArg (· * transvection a b (-t)) e
    simp only [mul_assoc, transvection_mul_transvection_same _ _ ne, add_neg_cancel, transvection_zero, mul_one] at this
    rw [transpose_mul, mul_assoc, mul_assoc, this]
    ext i j
    simp only [transvection, transpose_add, transpose_one, transpose_single, mul_add, add_mul, mul_one, one_mul, ← mul_assoc,
      single_mul_mul_single, diagonal_apply_ne _ ne.symm, Matrix.add_apply, mul_diagonal, diagonal_mul, single_apply]
    grind)
  rw [← mul_one y, ← transvection_zero b a, ← add_neg_cancel (t / κ), ← transvection_mul_transvection_same _ _ ne.symm,
    ← mul_assoc y, map_transvection_formula w c ad_orthogonality.symm, transpose_mul, mul_assoc _ _ᵀ, mul_assoc, ← mul_assoc _ (analytic_path_structure A ϖ s g x), this]
  simp only [transpose_add, transpose_one, transpose_smul, shift_matrix_transpose, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc, k, diagonal_smul]
  simp only [mul_assoc, shift_two, mul_zero, smul_zero]
  match_scalars <;> field_simp <;> ring

omit w c
theorem min_gap_nnreal : extension_step_statement := by
  intro r A ϖ s col E η μ w hη _ I' π n g ⟨⟨c, _, h_nat_sum_eq⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : prod_pow_units A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (wt_at_gi_formula w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, col_defect_vanishes I' (m + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a)) = col_defect_vanishes I' m := fun m a b => col_defect_additive.trans (add_eq_left.2 (sum_eq_zero
    fun j u => g_diff_vanishes_outside_image j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => h_nat_sum_eq i) j v)))
  have o' : ∀ m k, col_defect_vanishes I' (m + seminorm_vanishes_on_j g k) = col_defect_vanishes I' m := fun m k => by simpa [g_zero_is_zero] using o m 0 k
  let U' : Finset s := {p | Even (col_defect_vanishes I' p.1 + π) ∧ #(prod_pow_units A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (col_defect_vanishes I' p.1 + π) ∧ #(prod_pow_units A ϖ g p) = 1 := by simp [U']
  have col_dot_symm : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (col_defect_vanishes I' m + π) ∧ prod_pow_units A ϖ g m = {0}) ∧ prod_pow_units A ϖ g p = {k} ∧ p.1 = m + seminorm_vanishes_on_j g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (singleton_fiber_shift_exists w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (singleton_fiber_shift_exists w c p.2 e 0).2⟩, e, by simp [g_zero_is_zero]⟩
  have pB : ∀ m ∈ s, Even (col_defect_vanishes I' m + π) → prod_pow_units A ϖ g m = {0} → linear_map_lift U' * poly_bounded_at s g m = poly_bounded_at s g m := fun m a b e => Matrix.ext fun p k => by
    rw [linear_map_lift, diagonal_mul, poly_bounded_at, of_apply]
    by_cases q : p.1 = m + seminorm_vanishes_on_j g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (base_three_property_automorphism_valuation_transfer w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have matrix_to_complex : ∀ C, main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → prod_pow_units A ϖ g p = prod_pow_units A ϖ g q := fun C k p q z =>
    wt_determines fun i => (w.commuting_single_entry_weight_condition (k _ (col_dual_map_support (w.basis_vector_is_reduced (mem_image_of_mem g (mem_univ i))).2)) z).1
  have param_bound : main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (univ.image g)) (linear_map_lift U') := commuting_with_shifts_implies_central w fun a b ne => (shift_diagonal_commute fun p q e => by
    have := (monotonicity_in_degree_parameter w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, fiber_shift_formula w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (base_three_property_automorphism_valuation_transfer w c h₀ c₀ k).1⟩
  have reindex_family_via_equiv_structure_transfer_via_reindexing : ∀ x : algebraic_structure_data_centralizer_adjoin_approximation s, x.submatrix u u = (poly_bounded_at s g m₀)ᵀ * x * poly_bounded_at s g m₀ := fun x => Matrix.ext fun a b =>
    ((power_bound_formula w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (power_bound_formula w c h₀ c₀ _ _ a))).symm
  refine ⟨U', ⟨fun p a => mem_up_iff.2 ((mU p).1 a).1, param_bound, fun C k => mt_implies fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    mt_implies fun p q z => ?_, analytic_path_structure A ϖ s g (of fun a b => .X (u a, u b)), ?_⟩
  · have a := fun j m => (w.commuting_single_entry_weight_condition (k _ (col_dual_map_support (w.basis_vector_is_reduced (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, wt_determines fun i => a _ (h_nat_sum_eq i)]
    grind
  · refine (((w.submatrix_2 cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (linear_map_lift U'))) inf_le_left fun Y a Z b => ⟨w.p_adic_span_submodule Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * linear_map_lift U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← param_bound Y a, ← mul_assoc Z, show Z * linear_map_lift U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (col_dual_map_support (w.basis_vector_is_reduced (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [col_dual_map_single, linear_map_lift, mU, e₀, c₀, s₀ _] at this
  · simp only [linear_map_lift, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨matrix_right_inverse, m, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩, l, m', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := And.intro (col_dot_symm p z.1.1.1) (col_dot_symm q z.2.1)
    have st : ∀ m ∈ s, prod_pow_units A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [wt_at_gi_formula w c a, e]
    simp only [a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly, add_dotProduct, singleton_injective (a3.symm.trans ((matrix_to_complex C k p q z.1.2).trans card_le_two_pow_T)),
      iso _ ⟨σ, rfl⟩ m a1 m' bound_iterated a2.1 k_leq_R_bound.1 (st m a1 a2.2) (st m' bound_iterated k_leq_R_bound.2)]
  intro G
  have gb_result : ∀ x, G x = analytic_path_structure A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, analytic_path_structure, map_apply, of_apply]
    split_ifs
    · refine (map_castSucc (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [gb_result]
  refine ⟨by rw [reindex_family_via_equiv_structure_transfer_via_reindexing, Matrix.mul_one, shifted_basis_orthogonal w c h₀ c₀, map_preserves_identity_matrix_factorization_inductive w c], fun x x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T => ?_⟩
  have hx_lower_bound : ∀ m ∈ s, Even (col_defect_vanishes I' m + π) → prod_pow_units A ϖ g m = {0} → x * poly_bounded_at s g m = poly_bounded_at s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, linear_map_lift, diagonal_transpose] at t
    have := congrArg (· * poly_bounded_at s g m₀) (c0_prime_bound (poly_bounded_at s g m * (poly_bounded_at s g m₀)ᵀ) (commuting_with_shifts_implies_central w fun a' b' ne => by
      rw [← Matrix.mul_assoc, m_def_7 w c a e ne, Matrix.mul_assoc, ← shift_matrix_transpose, ← transpose_mul, m_def_7 w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (linear_map_lift U'), pB m a b e, Matrix.mul_assoc (poly_bounded_at s g m), linear_map_lift, t] at this
    simpa only [reindex_family_via_equiv_structure_transfer_via_reindexing, Matrix.mul_assoc, shifted_basis_orthogonal w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine delta_le_v0_times_two_pow_T _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← shifted_basis_orthogonal w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := poly_bounded_at s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, hx_lower_bound _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (col_defect_vanishes I' p.1 + π) ∧ prod_pow_units A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (col_defect_vanishes I' p.1 + π) ∧ #(prod_pow_units A ϖ g p) = 1} := fun z => ⟨⟨_, (base_three_property_automorphism_valuation_transfer w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (base_three_property_automorphism_valuation_transfer w c z.2.1.2 z.2.2.2 z.1).2⟩
    have block_index_injection : ∀ (a b : M) k l, a.1.1 + seminorm_vanishes_on_j g k = b.1.1 + seminorm_vanishes_on_j g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((base_three_property_automorphism_valuation_transfer w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (base_three_property_automorphism_valuation_transfer w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have n_is_positive_choice_cardinality_bounds : ∀ p q : s, ¬ (Even (col_defect_vanishes I' q.1 + π) ∧ #(prod_pow_units A ϖ g q) = 1) → x p q = (1 : algebraic_structure_data_centralizer_adjoin_approximation s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [linear_map_lift, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (n_is_positive_choice_cardinality_bounds p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (col_defect_vanishes I' p.1 + π) ∧ #(prod_pow_units A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (n_is_positive_choice_cardinality_bounds _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (block_index_injection _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, a_le_t_minus_invR_times_J_with_Q⟩ := col_dot_symm _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext a_le_t_minus_invR_times_J_with_Q.symm)⟩⟩)] at n0_times_c0_cubed_bound
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (hx_lower_bound _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (power_bound_formula w c b.2.1.2 b.2.2.2 x _ b.1)))).trans n0_times_c0_cubed_bound
    simp [mul_apply, poly_bounded_at, e, block_index_injection, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := commutant_and_invariance_properties w c eta_pos m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, two_pow_le_ack_three, fun y e => pow_four_le_two_pow _ ?_⟩
  · rw [linear_map_lift, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := col_dot_symm q a
      rw [show q = ⟨_, (base_three_property_automorphism_valuation_transfer w c a1 a2.2 k).1⟩ from Subtype.ext a_le_t_minus_invR_times_J_with_Q, ← power_bound_formula w c a1 a2.2 x, ← power_bound_formula w c a1 a2.2 (analytic_path_structure A ϖ s g _),
        p1 m a1 a2.2, hx_lower_bound m a1 a2.1 a2.2]
    · simp
  have hB : (poly_bounded_at s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + seminorm_vanishes_on_j g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      poly_bounded_at s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, poly_bounded_at, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, reindex_family_via_equiv_structure_transfer_via_reindexing yᵀ, Matrix.mul_assoc _ (poly_bounded_at s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (poly_bounded_at s g m₀),
    ← hx_lower_bound _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    shifted_basis_orthogonal w c h₀ c₀, Matrix.one_mul]

end almost_complex_lattice_automorphic.matrix_factorization_inductive
