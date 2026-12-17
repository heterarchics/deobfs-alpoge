import Proofs.quadratic_form_bounded_approx
import Proofs.rational_bounded_decomposition
import Proofs.rational_approx_bounds
import Proofs.adjoint_eigenvector_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open approximation_growth_bounds (growth_param_conditions E Le)

variable {B j R : ℕ} {q : ℚ}
theorem height_invariance_under_inverse (h : rational_bounded_by B q) : rational_bounded_by B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem predicate_multiplicative_over_product {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, rational_bounded_by B (f i)) : rational_bounded_by (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact bounded_mul_monotonicity_growth_bounds (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : growth_param_conditions R) (l : Fintype.card κ ≤ R) (h : matrix_entry_bound_diophantine_approximation_bounds_7 j R M)
include g l h
theorem path_lifting_at_shifted_index_five : bounded_at_level (j + 5) R M.det := by
  rw [det_apply]
  refine bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 g (Fintype.card_perm (α := κ) ▸ (Le.le_of_le_R l).le_factorial) fun σ => ?_
  have : bounded_at_level (j + 2) R (∏ i, M (σ i) i) := ⟨_, predicate_multiplicative_over_product _ fun i => (h _ i).bound_witness g, Le.pow (fun _ => le_rfl) (.le_of_le_R l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.neg_2
theorem matrix_entrywise_approx_at_shifted_index_six : matrix_entry_bound_diophantine_approximation_bounds_7 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine matrix_entry_bound_diophantine_approximation_bounds_7.smul ((path_lifting_at_shifted_index_five g l h).imp fun _ a => ⟨height_invariance_under_inverse a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ path_lifting_at_shifted_index_five g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [bounded_at_level.one_2, bounded_at_level.ite_bound False bounded_at_level.one_2, h u v]
end
theorem linear_combination_of_evaluations : bounded_coefficient_growth := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := rapid_growth_sequence A
  have m : ∀ j, matrix_entry_bound_diophantine_approximation_bounds_7 j R (A.submatrix id f) := fun j x y => .le_of_le_R (h _ _) le_rfl
  have t : ∀ j, matrix_entry_bound_diophantine_approximation_bounds_7 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => bounded_at_level.approximate_function (k := 0) g (matrix_entry_bound_diophantine_approximation_bounds_7.mul g (l.trans lb) (matrix_entry_bound_diophantine_approximation_bounds_7.mul g (l.trans lb) (fun x y => matrix_entry_bound_diophantine_approximation_bounds_7.one_2 x (f y))
    (matrix_entrywise_approx_at_shifted_index_six g (l.trans lb) (matrix_entry_bound_diophantine_approximation_bounds_7.mul g la (t 0) (m 0)))) (t _) x y)⟩
theorem ad_preserves_property_shifted {n R' : ℕ} {L : structure_alt_jac n} (s : choice_admissibility L R') (g : growth_param_conditions R) (l : R' ≤ R) {v : vec_2 n ℚ} (h : ∀ i, bounded_at_level j R (v i)) :
    matrix_entry_bound_diophantine_approximation_bounds_7 (j + 4) R (ad L ℚ v) := matrix_entry_bound_diophantine_approximation_bounds_7.height_sum_le_bounded_arithmetic_instances_3 g ((Fintype.card_fin n).trans_le (s.1.trans l)) fun i => matrix_entry_bound_diophantine_approximation_bounds_7.smul (h i) fun x y =>
  .le_of_le_R (integer_is_bounded ((s.2 i x y).trans (Nat.cast_le.2 l)) (lt_of_lt_of_le (by norm_num) g)) le_rfl
theorem existence_of_commuting_projection (lin : bounded_coefficient_growth) {a : Type} [Fintype a] {n k : ℕ} (g : growth_param_conditions R) (la : Fintype.card a ≤ E k R) (l : n ≤ R) {A : Matrix a (Fin n) ℚ}
    (h : ∀ x y, rational_bounded_by (E k R) (A x y)) : ∃ π : sq_matrix n ℚ, matrix_entry_bound_diophantine_approximation_bounds_7 6 (E (k + 1) R) π ∧ (∀ i, A *ᵥ πᵀ i = 0) ∧ ∀ (K : Type) [Field K] [CharZero K]
      (v : vec_2 n K), A.map (Rat.castHom K) *ᵥ v = 0 → v = ∑ i, v i • fun x => (πᵀ i x : K) := by
  obtain ⟨G, e, p⟩ := lin a _ _ A (g.E k) la ((Fintype.card_fin n).trans_le (approximation_growth_bounds.le_R_implies_le_E k l)) h
  refine ⟨1 - G * A, matrix_entry_bound_diophantine_approximation_bounds_7.one_2.sub_2 (matrix_entry_bound_diophantine_approximation_bounds_7.mul (j := 0) (g.E _) (approximation_growth_bounds.up la k.le_succ) (fun x y => .le_of_le_R (p x y) le_rfl) fun x y =>
    .le_of_le_R (h x y) (approximation_growth_bounds.E_mono_left k.le_succ R)), fun i => funext fun x => show (A * (1 - G * A : sq_matrix n ℚ) : Matrix a (Fin n) ℚ) x i = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]; rfl, fun K _ _ v z => ?_⟩
  have : (1 - G * A).map (Rat.castHom K) *ᵥ v = v := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, z, mulVec_zero, sub_zero]
  exact this.symm.trans (funext fun x => by simp [mulVec, dotProduct, mul_comm])
theorem bounded_search_existence : hypotheses_chain_d_implies_full_conclusion := fun lin D R ⟨g, s, y, m, b⟩ => by
  choose a a1 a2 using fun i => bounded_height_from_chain g (b i)
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : vec_2 D.n ℚ, ∀ i, (a i / (R ^ 8 : ℕ) : ℚ) = v i := ⟨_, fun _ => rfl⟩
  have p : ∀ i, bounded_at_level 4 R (v i) := fun i => ⟨_, bounded_iff_rat_decomposition.2 ⟨a i, _, a1 i, pow_pos (lt_of_lt_of_le (by norm_num) g) 8,
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) g)).trans (Nat.le_succ _), (boolean_component_weight i).symm⟩,
    (((Le.le_of_le_R (j := 0) le_rfl).pow .rational_num_bound).mul (.le_of_le_R le_rfl)).add .rational_num_bound⟩
  simp only [boolean_component_weight] at a2
  obtain ⟨x, x1, -, c0_prime_bound, n0_times_c0_cubed_bound⟩ := separation_and_homogeneous_bound_structure.ad_joint_eigenvector_bound D y m (int_to_rat_coe v) (by
    have := Z_satisfies_relation g s.1 (c := fun i => (D.L.c i).map Int.cast) (fun i j k => by rw [map_apply]; exact_mod_cast s.2 i j k) b (w := int_to_rat_coe v - y) a2
    rwa [show (of fun i j => _) = transpose_relation D.L ℝ from Matrix.ext fun i j => by simp [transpose_relation, trace, mul_apply]] at this)
  have c := (Fintype.card_fin D.n).trans_le s.1
  obtain ⟨π, p1, p2, two_pow_le_ack_three⟩ := existence_of_commuting_projection lin (k := 1) g (approximation_growth_bounds.le_R_implies_le_E 1 c) s.1 fun x y => bounded_at_level.approximate_function (k := 0) g (ad_preserves_property_shifted s g le_rfl p x y)
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := existence_of_commuting_projection lin (k := 3) (A := of fun (i : Option (Fin D.n) × Fin D.n) => ad D.L ℚ (i.1.elim v πᵀ) i.2) g
    (approximation_growth_bounds.up (j := 1) (approximation_growth_bounds.le_one_of_le_enum g (by
      rw [Fintype.card_prod, Fintype.card_option]; exact (((Le.le_of_le_R (j := 0) c).add .rational_num_bound).mul (.le_of_le_R c)).mono))) s.1 fun i k =>
    bounded_at_level.approximate_function g (ad_preserves_property_shifted (j := 6) s (g.E 2) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 2 R) (fun l => by
      rcases i with ⟨_ | i, _⟩
      exacts [.le_of_le_R (bounded_at_level.approximate_function (k := 0) g (p l)) (approximation_growth_bounds.E_mono_left one_le_two R), p1 l i]) i.2 k)
  have z : ∀ (i : Option _) l, ad D.L ℚ (i.elim v πᵀ) *ᵥ uᵀ l = 0 := fun i l => funext fun k => congrFun (double_submodule_via_product l) (i, k)
  refine ⟨x, uᵀ, ⟨x1, fun k l => ?_, ?_⟩, fun k i => bounded_at_level.approximate_function g (u1 i k)⟩
  · rw [two_pow_le_ack_three ℚ (uᵀ k) (z none k), ad_finset_sum, sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact smul_eq_zero_of_right _ (z (some i) l)
  · rw [triple_product_of_t_minus_one_is_zero ℝ x (funext fun i => congrFun (show map_to_real_x (ad D.L ℚ (i.1.elim v πᵀ)) *ᵥ x = 0 by
      rw [← ad_real_commutes_with_coe]
      rcases i with ⟨_ | i, _⟩
      · exact (c0_prime_bound x x1).2 rfl
      · exact (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (n0_times_c0_cubed_bound _ ((ad_real_mulVec_coe _ _).trans ((congrArg int_to_rat_coe (p2 i)).trans
          (funext fun _ => Rat.cast_zero)))))) i.2)]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx
