import Proofs.bounded_complex_properties
import Proofs.bounded_predicate_tower
import Proofs.coeff_matrix_valuation_encoding

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K.filtration_structure_filtration_weight_decomposition
open Matrix MvPolynomial tower_exp_and_integral_bounds

variable {N : ℕ} {a ι : Type} [Fintype ι] {V : ValuationSubring ℂ}
theorem det_algebraic_bound [DecidableEq ι] (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {M : Matrix ι ι ℂ} (h : ∀ i j, vanishing_ideal_cone_geometry N (M i j)) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[12] N) M.det := by
  rw [det_apply', Function.iterate_add_apply nat_poly_bound_growth_bound_predicates 4 8]
  refine bounded_finsum ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (c.trans (Nat.le_add_right N 2))).trans ((Nat.factorial_le_pow _).trans (subring_monotonicity (by norm_num : 1 ≤ 8) N))
  · have := t.trans (R_le_iterated_F 4 N)
    rw [Function.iterate_add_apply nat_poly_bound_growth_bound_predicates 4 4]
    exact set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; omega) (by omega)) (bounded_finprod c fun i _ => h _ i) this
theorem small (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {T : Matrix a ι ℂ} (h : ∀ i j, vanishing_ideal_cone_geometry N (T i j))
    (hV : ∀ z, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[20] N) z → z ∈ V) (v : ι → ℂ) (l : ∀ i, V.valuation ((T *ᵥ v) i) < 1) :
    ∃ w, T *ᵥ w = T *ᵥ v ∧ ∀ j, V.valuation (w j) < 1 := by
  obtain ⟨κ, _, _, f, k, e⟩ := inner_product_of_Z_up T
  have s : ∀ i j, vanishing_ideal_cone_geometry N ((T.submatrix f id)ᴴ i j) := fun i j => (bounded_complex_number_property_holds_root_norm_and_integrality N _ (h (f j) i)).2.2.2.1 starRingAut
  have g : ∀ i j, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[8] N) ((T.submatrix f id * (T.submatrix f id)ᴴ) i j) := fun i j => by
    rw [Function.iterate_add_apply nat_poly_bound_growth_bound_predicates 4 4]
    exact bounded_finsum (c.trans (R_le_iterated_F 4 N)) fun x _ => set_closed_under_mul_representation_galois_scaled_hom (h (f i) x) (s x j) t
  refine ⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) e), ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine matrix_vec_mul_valuation_lt_one (fun i j => hV _ (denominator_monotone (s i j) (R_le_iterated_F 20 N))) (matrix_vec_mul_valuation_lt_one (fun i j => ?_) fun i => l (f i))
  generalize T.submatrix f id * (T.submatrix f id)ᴴ = G at g
  have t' := t.trans (R_le_iterated_F 8 N)
  have d := fun {M : Matrix κ κ ℂ} => det_algebraic_bound t' (k.trans (c.trans (R_le_iterated_F 8 N))) (M := M)
  rw [Function.iterate_add_apply nat_poly_bound_growth_bound_predicates 12 8] at hV
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine mul_mem (hV _ (property_preserved_under_inverse (d g))) (hV _ (d fun x y => ?_))
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using alpha_k_is_integer (K := ℂ) (c := 1) (by rw [abs_one]; omega) (one_le_two.trans t'), zero_bounded_tower_exp_and_integral_bounds (one_le_two.trans t'), g x y]
theorem flat (he : matrix_kernel_degree_bound_bounded_complex_field_properties) (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) : matrix_coefficient_valuation := fun σ μ ν _ _ R M g c c' h p pp l V boolean_component_weight => by
  have g' : 65536 ≤ R := g
  have d1 : R + 1 < A 1 (R + 1) := lt_ack_right 6 _
  have d2 : nat_poly_bound_growth_bound_predicates^[20] (nat_poly_bound_growth_bound_predicates (A 1 (R + 1))) ≤ A 3 R := (iterated_map_bound_bounded_k (k := 21) (R := A 1 (R + 1)) (le_trans (by omega) d1.le)).trans
    (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R)))
  have hV : ∀ z, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[20] (nat_poly_bound_growth_bound_predicates (A 1 (R + 1)))) z → z ∈ V := fun z a => (bounded_complex_number_property_holds_root_norm_and_integrality _ z a).2.2.2.2.2.1 p pp (d2.trans_lt l) V boolean_component_weight
  replace he := fun N d => (he (IsLocalRing.ResidueField V) (Option σ) μ ν (R + 1) N (g'.trans R.le_succ)
    (by rw [Fintype.card_option]; omega) (by omega) d).1
  generalize A 1 (R + 1) = D at d1 hV he
  have r : R ≤ nat_poly_bound_growth_bound_predicates D := le_trans (by omega) (R_le_iterated_F 1 D)
  refine lift_with_coeff_predicate (P := vanishing_ideal_cone_geometry R) (zero_bounded_tower_exp_and_integral_bounds (by omega)) h fun N hN => lift (fun i j => ⟨(hN i j).1, fun m =>
    hV _ (denominator_monotone ((hN i j).2 m) (r.trans (R_le_iterated_F 20 _)))⟩) (fun N d => he N fun i j => (d i j).trans R.le_succ) fun v v1 v2 => ?_
  obtain ⟨s, s1, s2⟩ := box (K := ℂ) (Option σ) D
  obtain ⟨v, rfl⟩ := surjective_encoding fun j => s2 _ (v1 j)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := small bounded_complex_number_property_holds_root_norm_and_integrality (T := witt_vector_twist N s) (by omega) (by
    rw [Fintype.card_prod, Fintype.card_coe, nat_poly_bound_growth_bound_predicates, pow_succ' _ (D + 1)]
    rw [Fintype.card_option] at s1
    exact Nat.mul_le_mul (by omega) (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
    (fun i j => denominator_monotone (by
      classical
      rw [witt_vector_twist, of_apply, coeff_mul_monomial', mul_one]
      split_ifs
      exacts [(hN _ _).2 _, zero_bounded_tower_exp_and_integral_bounds (by omega)]) r) hV v fun i => coeff_matrix_mul_vec_eq v i ▸ v2 _ _
  exact ⟨_, coeff_matrix_mul_vec_inj_iff.1 w_of_EE_identity, (all_coeffs_predicate_iff_entries (P := (V.valuation · < 1)) (by simp)).2 w_of_WEx_identity⟩

end fast_growing_bounds_algebraic.K.filtration_structure_filtration_weight_decomposition
