import Proofs.matrix_block_embedding
import Proofs.invariant_center_stabilizer
import Proofs.lie_algebra_rational_span_2
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (equivariant_projection)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def base_three_property_automorphism_valuation_transfer {R : Type} [Zero R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + m)) (Fin (n + n)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
section
variable {R R' : Type} [CommRing R] [CommRing R'] {m n k : ℕ}
theorem block_diag_mul_mul (A B : Matrix (Fin m) (Fin n) R) (C D : Matrix (Fin n) (Fin k) R) : base_three_property_automorphism_valuation_transfer A B * base_three_property_automorphism_valuation_transfer C D = base_three_property_automorphism_valuation_transfer (A * C) (B * D) := by
  simp [base_three_property_automorphism_valuation_transfer, fromBlocks_multiply]
theorem block_diag_one_height_bounds_and_theta_series_approximation : base_three_property_automorphism_valuation_transfer (1 : Matrix (Fin m) (Fin m) R) 1 = 1 := by simp [base_three_property_automorphism_valuation_transfer]
theorem base_property_preserved_under_equiv (A B : Matrix (Fin m) (Fin n) R) (f : R → R') (h : f 0 = 0) : (base_three_property_automorphism_valuation_transfer A B).map f = base_three_property_automorphism_valuation_transfer (A.map f) (B.map f) := by
  rw [base_three_property_automorphism_valuation_transfer, base_three_property_automorphism_valuation_transfer, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h]
theorem block_diag_transpose_height_bounds_and_theta_series_approximation (A B : Matrix (Fin m) (Fin n) R) : (base_three_property_automorphism_valuation_transfer A B)ᵀ = base_three_property_automorphism_valuation_transfer Aᵀ Bᵀ := by simp [base_three_property_automorphism_valuation_transfer, fromBlocks_transpose]
theorem block_diag_add_add (A B C D : Matrix (Fin m) (Fin n) R) : base_three_property_automorphism_valuation_transfer A B + base_three_property_automorphism_valuation_transfer C D = base_three_property_automorphism_valuation_transfer (A + C) (B + D) := by
  ext a b
  simp only [base_three_property_automorphism_valuation_transfer, Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem block_diag_smul_height_bounds_and_theta_series_approximation (c : R) (A B : Matrix (Fin m) (Fin n) R) : c • base_three_property_automorphism_valuation_transfer A B = base_three_property_automorphism_valuation_transfer (c • A) (c • B) := by
  ext a b
  simp only [base_three_property_automorphism_valuation_transfer, Matrix.smul_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem block_diag_neg_height_bounds_and_theta_series_approximation (A B : Matrix (Fin m) (Fin n) R) : -base_three_property_automorphism_valuation_transfer A B = base_three_property_automorphism_valuation_transfer (-A) (-B) := by
  simpa using block_diag_smul_height_bounds_and_theta_series_approximation (-1) A B
theorem block_diag_inv_height_bounds_and_theta_series_approximation {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (base_three_property_automorphism_valuation_transfer A B)⁻¹ = base_three_property_automorphism_valuation_transfer A⁻¹ B⁻¹ :=
  inv_eq_right_inv (by rw [block_diag_mul_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit), block_diag_one_height_bounds_and_theta_series_approximation])
end
theorem block_diag_index_cast_add (j : Bool) (i : Fin g) : fintype_index j (Fin.castAdd r i) = Fin.castAdd (r + r) (pair_shift j i) := by
  cases j <;> simp [fintype_index, box_add_rearrangement, pair_shift]
theorem block_diag_index_nat_add (j : Bool) (i : Fin r) : fintype_index j (Fin.natAdd g i) = Fin.natAdd (g + g) (pair_shift j i) := by
  cases j <;> simp [fintype_index, box_add_rearrangement, pair_shift]
theorem bool_map_injective (j : Bool) : Function.Injective (fintype_index (g := g) (r := r) j) := fun a b h => by
  cases j <;> simpa [fintype_index] using h
theorem block_diag_entry_formula_height_bounds_and_theta_series_approximation (A B : triplet_structure (g + r)) (i j : Bool) (a b : Fin (g + r)) :
    combine_integrals A B (fintype_index i a) (fintype_index j b) = if i = j then cond j B A a b else 0 := by
  cases i <;> cases j <;> simp [combine_integrals, fintype_index]
theorem block_diag_eq_of_entries {R : Type} [Zero R] {m n : ℕ} {M : Matrix (Fin (m + m)) (Fin (n + n)) R} {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ i j a b, M (pair_shift i a) (pair_shift j b) = if i = j then cond j B A a b else 0) : M = base_three_property_automorphism_valuation_transfer A B := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [base_three_property_automorphism_valuation_transfer, submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  exacts [h false false a b, h false true a b, h true false a b, h true true a b]
theorem vec_mul_block_diag (A B : triplet_structure (g + r)) : delta_i (combine_integrals A B) = base_three_property_automorphism_valuation_transfer (delta_i A) (delta_i B) := block_diag_eq_of_entries fun i j a b => by
  rw [delta_i, submatrix_apply, ← block_diag_index_cast_add, ← block_diag_index_cast_add, block_diag_entry_formula_height_bounds_and_theta_series_approximation]; cases j <;> rfl
theorem block_matrix_column_compatibility {A B : triplet_structure (g + r)} (hA : A ∈ extended_siegel_domain g r) (hB : B ∈ extended_siegel_domain g r) : at_5 (combine_integrals A B) = base_three_property_automorphism_valuation_transfer (at_5 A) (at_5 B) := by
  have e1 : twist_unit (combine_integrals A B) = base_three_property_automorphism_valuation_transfer (twist_unit A) (twist_unit B) := block_diag_eq_of_entries fun i j a b => by
    rw [twist_unit, submatrix_apply, ← block_diag_index_cast_add, ← block_diag_index_nat_add, block_diag_entry_formula_height_bounds_and_theta_series_approximation]; cases j <;> rfl
  have e2 : (combine_integrals A B).submatrix (Fin.natAdd (g + g)) (Fin.natAdd (g + g)) =
      base_three_property_automorphism_valuation_transfer (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) (B.submatrix (Fin.natAdd g) (Fin.natAdd g)) := block_diag_eq_of_entries fun i j a b => by
    rw [submatrix_apply, ← block_diag_index_nat_add, ← block_diag_index_nat_add, block_diag_entry_formula_height_bounds_and_theta_series_approximation]; cases j <;> rfl
  have g_inverse_lipschitz : real_cast_bound_at_level (abs_ev (combine_integrals A B)).toRows₂ = base_three_property_automorphism_valuation_transfer (real_cast_bound_at_level (abs_ev A).toRows₂) (real_cast_bound_at_level (abs_ev B).toRows₂) := by
    simp only [abs_ev, toRows₂_fromRows]
    rw [vec_mul_block_diag, e1, base_property_preserved_under_equiv _ _ im rfl, base_property_preserved_under_equiv _ _ im rfl, block_diag_inv_height_bounds_and_theta_series_approximation (A := (delta_i A).map im) (B := (delta_i B).map im) hA.2.2 hB.2.2,
      block_diag_mul_mul, block_diag_neg_height_bounds_and_theta_series_approximation, real_cast_bound_at_level, base_property_preserved_under_equiv _ _ ofReal rfl]
    rfl
  rw [at_5, e1, e2, g_inverse_lipschitz, block_diag_transpose_height_bounds_and_theta_series_approximation, block_diag_transpose_height_bounds_and_theta_series_approximation, block_diag_mul_mul, block_diag_mul_mul, block_diag_add_add, block_diag_smul_height_bounds_and_theta_series_approximation, block_diag_add_add]
  rfl
theorem up_submatrix_block_diag (lam : ℝ) (T : triplet_structure ((g + g) + (r + r))) (j : Bool) :
    (up lam T).submatrix (fintype_index j) (fintype_index j) = up lam (T.submatrix (fintype_index j) (fintype_index j)) :=
  matrix_eq_of_blocks (fun i b => by simp [up, block_diag_index_cast_add]) (fun i b => by simp [up, block_diag_index_cast_add]) fun a b => by
    simp [up, block_diag_index_nat_add, Matrix.one_apply, bool_inj_injective]
theorem block_diag_mul_sum_inl {R : Type} [Zero R] (A B : matrix_over (g + r) R) (i j : Bool) (p q : fin_g_coproduct (g + r)) :
    map_finset_sum_matrix A B (Sum.map (fintype_index i) (fintype_index i) p) (Sum.map (fintype_index j) (fintype_index j) q) = if i = j then cond j B A p q else 0 := by
  cases i <;> cases j <;> rcases p with p | p <;> rcases q with q | q <;> simp [map_finset_sum_matrix, fintype_index]
theorem block_diag_det_bool (A : Bool → matrix_over (g + r) ℤ) : submatrix_top_left_sum_type (map_finset_sum_matrix (A false) (A true)) = block_matrix_from_bool fun j => submatrix_top_left_sum_type (A j) :=
  from_blocks_ext fun i j p q => by
    have e : ∀ (j : Bool) (p : topologically_generates g), Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (matrix_update_algebra_hom j p) =
        Sum.map (fintype_index j) (fintype_index j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) p) := by
      rintro j (p | p) <;> simp [block_diag_index_cast_add]
    rw [from_blocks_apply, submatrix_top_left_sum_type, submatrix_apply, e, e, block_diag_mul_sum_inl]; cases j <;> rfl
theorem block_diag_norm_bound {B : ℝ} (h0 : 0 ≤ B) {A A' : matrix_over (g + r) ℂ} (h : shift_le_out B A) (h' : shift_le_out B A') : shift_le_out B (map_finset_sum_matrix A A') := by
  have : shift_le_out B (fromBlocks A 0 0 A') := by
    rintro (p | p) (q | q)
    exacts [h p q, norm_zero.trans_le h0, norm_zero.trans_le h0, h' p q]
  exact fun _ _ => this _ _
theorem submatrix_preserves_rank_one {G G' N : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {A : matrix_over G ℤ} (h : approx_mod_integer N A 1) :
    approx_mod_integer N (A.submatrix (Sum.map ι ι) (Sum.map ι ι)) 1 := fun p q => by
  simpa [Matrix.one_apply, (Sum.map_injective.2 ⟨hι, hι⟩).eq_iff] using h (Sum.map ι ι p) (Sum.map ι ι q)

def sym_submatrix_restrict {G G' : ℕ} (ι : Fin G' → Fin G) (w : upper_triangle_function G) : upper_triangle_function G' := restrict_upper ((sym w).submatrix ι ι)
theorem sym_preserves_symmetry {G : ℕ} (w : upper_triangle_function G) : (sym w).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_of_sym_submatrix_restrict {G G' : ℕ} (ι : Fin G' → Fin G) (w : upper_triangle_function G) : sym (sym_submatrix_restrict ι w) = (sym w).submatrix ι ι :=
  sym_is_symm_inv ((sym_preserves_symmetry w).submatrix ι)
theorem sym_submatrix_restrict_analytic {G G' : ℕ} (ι : Fin G' → Fin G) (w : upper_triangle_function G) : AnalyticAt ℂ (sym_submatrix_restrict ι) w := by
  refine AnalyticAt.pi fun a => ?_
  simp only [sym_submatrix_restrict, restrict_upper, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : good_uniformization_hypotheses.finset_inr_univ G => ℂ) _).analyticAt w
theorem sym_submatrix_restrict_maps_to {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) : Set.MapsTo (sym_submatrix_restrict ι) (transcendence_flatness_framework G) (transcendence_flatness_framework G') :=
  fun w hw => by show sym _ ∈ symm_implies G'; rw [sym_of_sym_submatrix_restrict]; exact submatrix_preserves_property_height_bounds_and_theta_series_approximation hι hw
theorem sym_continuous {G : ℕ} : Continuous (sym : upper_triangle_function G → triplet_structure G) := (antisym_to_sym_linear G).continuous_of_finiteDimensional
def lmap_domain_finsupp (lam : ℝ) (w : upper_triangle_function (g + r)) : upper_triangle_function (g + r) := w + restrict_upper (corner_pair g (((lam : ℂ) * I) • (1 : triplet_structure r)))
theorem sym_imaginary_shift (lam : ℝ) (w : upper_triangle_function (g + r)) : sym (lmap_domain_finsupp lam w) = up lam (sym w) :=
  ((antisym_to_sym_linear _).map_add _ _).trans (congrArg (sym w + ·) (sym_is_symm_inv (embed_preserves_symmetry (embed_identity_symmetric _))))

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point G d e)} {Γ : Subgroup (multiplicative_submultiplicative G)}
theorem equivariance_of_sym_on_connected_set (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (block_sign_matrix : good_uniformization_hypotheses.exists_representations_on_product) (ht : kronecker_product_existence) (pair_four_eq_neg_2 : good_uniformization_hypotheses.residue_ring_homomorphism) (mon : good_uniformization_hypotheses.analytic_selection_on_convex_set) (lie_subalg_existence : good_uniformization_hypotheses.lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (le_H_plus_one_times_pi : gram_matrix_determinant)
    (hc : good_set_conditions h S Γ) (cn : IsConnected S) (X : equivariant_projection S Γ g) (bracket_mul_vec_commute_phi : ∀ γ : Γ, approx_mod_integer 4 (X.π γ).1 1) :
    compatible_family_truncated_gauge_approximation (fun _ => X.π) ((fun p _ => sym (X.pr p.2.1)) '' S) := by
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun _ => sym_continuous.comp_continuousOn fun p a =>
    (ContinuousAt.comp (f := fun p : full_point G d e => p.2.1) (X.analytic p a).1.continuousAt (by fun_prop)).continuousWithinAt),
    fun _ => bracket_mul_vec_commute_phi, fun _ _ Λ hΛ => ?_, fun _ => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ _; exact (X.analytic p a).2
  · rintro γ _ ⟨p, a, rfl⟩
    exact ⟨_, hc.u_range_countable γ γ.2 p a, funext fun _ => (congrArg sym (X.r_equivariance_under_sl2z γ p a)).trans (sym_commutes_with_group_action delta_eq_difference _ (X.analytic p a).2).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact stabilizer_contains_difference_projections block_sign_matrix ht pair_four_eq_neg_2 hc cn X Λ hΛ p hp q hq
  · obtain ⟨Z, integer_matrix_one, total_scale⟩ := existence_invariant_center h_main_implication mon lie_subalg_existence le_H_plus_one_times_pi hc cn X
    refine ⟨Z, integer_matrix_one, ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := total_scale p hp
    refine (v x).symm.subst (motive := (· ∈ U)) (sum_mem fun γ a => Submodule.smul_mem _ _ ?_)
    obtain ⟨δ, rfl⟩ := u γ a
    exact hU δ x hx
end

theorem lie_algebra_ad_nilpotent_extension {Γ : Subgroup (multiplicative_submultiplicative (g + r))} {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ)
    (γ : Fin n → multiplicative_submultiplicative (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, is_block_upper_triangular Y → A * Y - Y * A = ∑ i, c i • (omega_is_good (γ i).1 * Y * omega_is_good (γ i)⁻¹.1 - Y))
    {D : matrix_over (g + r) ℂ} (hD : D ∈ theta_series_lie_algebra.cons_bit 𝔩) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y, is_block_upper_triangular Y →
      D * theta_series_lie_algebra.toC Y - theta_series_lie_algebra.toC Y * D = ∑ i, c i • theta_series_lie_algebra.toC (omega_is_good (γ i).1.1 * Y * omega_is_good (γ i)⁻¹.1.1 - Y) := by
  let Ψ : matrix_over (g + r) ℂ →ₗ[ℂ] {Y : matrix_over (g + r) ℚ // is_block_upper_triangular Y} → matrix_over (g + r) ℂ :=
    .pi fun Y => LinearMap.mulRight ℂ (theta_series_lie_algebra.toC Y.1) - LinearMap.mulLeft ℂ (theta_series_lie_algebra.toC Y.1)
  let φ : Γ → {Y : matrix_over (g + r) ℚ // is_block_upper_triangular Y} → matrix_over (g + r) ℂ := fun γ Y => theta_series_lie_algebra.toC (omega_is_good γ.1.1 * Y.1 * omega_is_good γ⁻¹.1.1 - Y.1)
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 (span_membership_via_generators (p := .span ℂ (Set.range φ)) Ψ hD (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨n, c, γ, u, v⟩ := h A hA
    have : Ψ (theta_series_lie_algebra.toC A) = ∑ i, (c i : ℂ) • φ ⟨γ i, u i⟩ := funext fun Y => by
      have := congrArg (Rat.castHom ℂ).mapMatrix (v Y.1 Y.2)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      refine this.trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b
      exact Rat.cast_mul _ _
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  choose γ hγ using fun i => (y i).2
  refine ⟨n, c, γ, fun Y hY => (congrFun e ⟨Y, hY⟩).symm.trans ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← hγ i]; rfl

theorem uniform_bound_conjugation (choice_q_H_pi_bound : symplectic_action_axiom) (equiv_preserves_unit_coordinate : group_action_bounds) (G : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ symm_implies G, ∀ τ' ∈ symm_implies G, ∀ (α α' κ : multiplicative_submultiplicative G) (B K : ℝ),
    1 ≤ K → shift_le_out B (cast_to_complex (multiplicative_action_instance α.1 τ)) → shift_le_out B (cast_to_complex (multiplicative_action_instance α'.1 τ')) → Eqv K τ' (multiplicative_action_instance κ.1 τ) → shift_le_out (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, hC, E⟩ := equiv_preserves_unit_coordinate G
  have am : ∀ (γ : multiplicative_submultiplicative G), ∀ τ ∈ symm_implies G, multiplicative_action_instance γ.1 τ ∈ symm_implies G := fun γ τ h => by
    rw [(choice_q_H_pi_bound G).1]; exact (((choice_q_H_pi_bound G).2.2.2 _ ((choice_q_H_pi_bound G).2.1 γ).1).2 τ h).1
  refine ⟨C, hC, fun τ h τ' h' α α' κ B K hK bound_iterated k_leq_R_bound e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (coord_is_special ℝ (α' * κ * α⁻¹)) (by linarith) bound_iterated k_leq_R_bound (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (coord_is_special ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← rep_mul_is_mul, mul_inv_cancel, rep_one_is_one, one_mulVec] at a1
  rw [rep_mul_is_mul, rep_mul_is_mul, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : quadratic_form_prop_consequence τ' _ ≤ K * quadratic_form_prop_consequence (multiplicative_action_instance κ.1 τ) _ := (e (coord_is_special ℝ κ *ᵥ coord_is_special ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (nonneg_of τ h _))

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
