import Proofs.subvariety_transcendence_framework
import Proofs.bounded_complex_properties_2
import Proofs.rank_bound_monotonicity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open almost_complex_lattice_automorphic Matrix Finset MvPolynomial fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)
open fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation (bounded_complex_number_property_holds_root_norm_and_integrality bounded_field_operations_property_holds main_K_tensor_ranking_instance K_satisfies_bounded_equivalence_instance property_implies_bounded_rational_solution_existence)
variable {F G : Sc} {R R' k n : ℕ} {σ τ υ ι K K' : Type} {L : structure_alt_jac n} {D : data_bundle_almost_complex_lattice_automorphic} {E : filtration_structure_filtration_weight_decomposition}

theorem a_k_r_le_f_r_small_k (g : fast_growing_structure F) (R : ℕ) (h : k ≤ 9 := by omega) : A k R ≤ F R := (tower_index_monotone h R).trans (g.le R)
theorem r_le_f_r (g : fast_growing_structure F) (R : ℕ) : R ≤ F R := a_k_r_le_f_r_small_k g R (k := 0)
theorem f_preserves_bound (g : fast_growing_structure F) (b : growth_param_conditions R) : growth_param_conditions (F R) := b.trans (r_le_f_r g R)
theorem iterate_le_f_r (g : fast_growing_structure F) (b : growth_param_conditions R) (h : k ≤ 16384 := by omega) : nat_poly_bound_growth_bound_predicates^[k] R ≤ F R := (iterated_map_bound_bounded_k b h).trans (a_k_r_le_f_r_small_k g R)
theorem up (g : fast_growing_structure F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (r_le_f_r g) h R
theorem iterate_preserves_bound (g : fast_growing_structure F) (b : growth_param_conditions R) (k : ℕ) : growth_param_conditions (F^[k] R) := b.trans (up g R 0 k)
theorem separable_property.iterate_le_g_r (h : separable_property F G) (R k : ℕ) (l : k ≤ 99 := by omega) : F^[k] R ≤ G R := (up h.1 R k 99).trans (h.2 R)
theorem separable_property.a_9_le_g_r (h : separable_property F G) (R : ℕ) : A 9 R ≤ G R := (h.1.le R).trans (h.iterate_le_g_r R 1)
theorem k_leq_R_bound (b : growth_param_conditions R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b

section
variable (l : R ≤ R')
include l
theorem vector_weight_support.mono [CommRing K] {x : σ → K} (h : vector_weight_support R x) : vector_weight_support R' x := fun i => denominator_monotone (h i) l
theorem theta_function_properties_trace_identities_and_valuation_bounds.mono [CommRing K] {M : Matrix σ τ K} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) : theta_function_properties_trace_identities_and_valuation_bounds R' M := fun i j => denominator_monotone (h i j) l
theorem bounded_by_s_class.mono (h : bounded_by_s_class R L) : bounded_by_s_class R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem diag_bound_mono (h : bounded_integral_element_bounded_integrality D R) : bounded_integral_element_bounded_integrality D R' := ⟨h.1.trans l, (bounded_by_s_class.mono l ⟨h.1, h.2.1⟩).2, fun j => denominator_monotone (h.2.2 j) l⟩
theorem bounded_sum_inductive.mono {U : nat_le_mul_class n} (h : bounded_sum_inductive R U) : bounded_sum_inductive R' U := le_trans h (Submodule.span_mono fun _ a => ⟨a.1, a.2.mono l⟩)
theorem bounded_moment_condition.mono (h : bounded_moment_condition R E) : bounded_moment_condition R' E := le_trans h (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, denominator_monotone a.2 l⟩)
theorem multiplicative_submultiplicative.mono {J r U} {A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r} {P : Lie.root_data_structure L J E A U} (h : multiplicative_submultiplicative R P) : multiplicative_submultiplicative R' P := ⟨h.1.mono l, fun i => (h.2 i).imp (.mono l) (.mono l)⟩
theorem integral_decomposition_existence.mono {P} (h : integral_decomposition_existence R D E P) : integral_decomposition_existence R' D E P := ⟨diag_bound_mono l h.1, h.2.1.mono l, h.2.2.imp fun _ a => ⟨a.1, fun j => (a.2 j).mono l⟩⟩
theorem good_subspace_with_prime_rank.mono {U} (h : good_subspace_with_prime_rank R D U) : good_subspace_with_prime_rank R' D U :=
  ⟨h.1.mono l, h.2.1, h.2.2.imp fun _ a => ⟨a.1.mono l, a.2.imp fun _ c => ⟨c.1.trans l, c.2⟩⟩⟩
theorem exists_good_structure_data.mono (h : exists_good_structure_data R D) : exists_good_structure_data R' D :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h; ⟨diag_bound_mono l s, J, j, E, r, A, P, a, b, c, d, e.mono l⟩
theorem good_trivialization_at_R.mono {c 𝔱} (h : good_trivialization_at_R R D c 𝔱) : good_trivialization_at_R R' D c 𝔱 := ⟨diag_bound_mono l h.1, h.2.1, h.2.2.1.mono l, h.2.2.2.mono l⟩
theorem good_pair_with_structure.mono {y t} (h : good_pair_with_structure R D y t) : good_pair_with_structure R' D y t := ⟨h.1, h.2.1.mono l, h.2.2.1.mono l, fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono l (h.2.2.2 i)⟩
theorem good_decomposition_data_basis_existence_decomposition.mono {t H φ c} (h : good_decomposition_data_basis_existence_decomposition R D t H φ c) : good_decomposition_data_basis_existence_decomposition R' D t H φ c := ⟨h.1, diag_bound_mono l h.2.1, theta_function_properties_trace_identities_and_valuation_bounds.mono l h.2.2.1, h.2.2.2.mono l⟩
variable {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {y : vec_2 D.n ℝ}
theorem good_automorphism_extension.mono {φ : Matrix (Fin D.n) (Fin k) ℚ} {e} (h : good_automorphism_extension R ρ ψ a y φ e) : good_automorphism_extension R' ρ ψ a y φ e :=
  ⟨h.1, theta_function_properties_trace_identities_and_valuation_bounds.mono l h.2.1, h.2.2.imp fun _ a => ⟨fun i j => mv_poly_height_bound_mono (a.1 i j) l, a.2⟩⟩
theorem iterative_good_structure.mono {z t e} (h : iterative_good_structure R ρ ψ a y z t e) : iterative_good_structure R' ρ ψ a y z t e :=
  let ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset⟩ := h.sz
  ⟨⟨h.exists_decomposition.1, h.exists_decomposition.2.mono l⟩, ⟨s1.trans l, fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono l (s2 i), theta_function_properties_trace_identities_and_valuation_bounds.mono l cancellation_mod_three, theta_function_properties_trace_identities_and_valuation_bounds.mono l existence_bound_nat_param, iterated_ack_right_bound.mono l, fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono l (e6_weight_finset i)⟩, fun i =>
    let ⟨H, φ, c, y', t', p, q, u⟩ := h.sub i
    ⟨H, φ, c, y', t', p.mono l, q.mono l, fun j => let ⟨H', φ', c', e', p, q, v, w⟩ := u j; ⟨H', φ', c', e', p.mono l, q, v, w.mono l⟩⟩⟩
theorem main_hypothesis_bundle_derivations_valuations_frobenius.mono {t} (h : main_hypothesis_bundle_derivations_valuations_frobenius R D y t) : main_hypothesis_bundle_derivations_valuations_frobenius R' D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.mono l⟩
theorem exists_good_decomposition_basis_existence_decomposition.mono (h : exists_good_decomposition_basis_existence_decomposition R D) : exists_good_decomposition_basis_existence_decomposition R' D := let ⟨y, t, c⟩ := h; ⟨y, t, c.mono l⟩
theorem eigendecomposition_data.mono [Fintype ι] {J} {ρ : vec_2 D.n ℂ →ₗ[ℂ] matrix_factorization_inductive.algebraic_structure_data_centralizer_adjoin_approximation ι} (h : eigendecomposition_data R E D J ρ) : eigendecomposition_data R' E D J ρ :=
  ⟨diag_bound_mono l h.1, h.2.1.mono l, h.2.2.1.mono l, h.2.2.2.1.trans l, fun k => (h.2.2.2.2 k).mono l⟩
end
theorem property_iff : bounded_integral_element_bounded_integrality D R ↔ bounded_by_s_class R D.L ∧ vector_weight_support R D.y₀ := ⟨fun h => ⟨⟨h.1, h.2.1⟩, rank_condition_equiv.1 h.2.2⟩, fun h => ⟨h.1.1, h.1.2, rank_condition_equiv.2 h.2⟩⟩
theorem good_subspace_with_prime_rank.exists_witness_bounded_search_witness {U} (h : good_subspace_with_prime_rank R D U) : Top.good_subspace_with_prime_rank D U := let ⟨_, f, E, ⟨_, _, p, a, _⟩, r, _, c⟩ := h; ⟨f, E, p, a, r, c⟩
theorem exists_good_structure_data.exists_witness_bounded_search_witness (h : exists_good_structure_data R D) : matrix_determinant_diophantine_approximation.exists_good_structure_data D := let ⟨_, J, j, E, r, A, P, a, b, c, d, _⟩ := h; ⟨J, j, E, r, A, P, a, b, c, d⟩
theorem main_hypothesis_bundle_derivations_valuations_frobenius.exists_witness_bounded_search_witness {y t} (h : main_hypothesis_bundle_derivations_valuations_frobenius R D y t) : matrix_determinant_diophantine_approximation.main_hypothesis_bundle_derivations_valuations_frobenius D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.exists_decomposition.1⟩
theorem exists_good_decomposition_basis_existence_decomposition.exists_witness_bounded_search_witness (h : exists_good_decomposition_basis_existence_decomposition R D) : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D := let ⟨y, t, c⟩ := h; ⟨y, t, c.exists_witness_bounded_search_witness⟩

section
variable [CommRing K] [CommRing K'] {x y : K}
theorem algebraic_element_preserved_forward (f : K →+* K') (h : vanishing_ideal_cone_geometry R x) : vanishing_ideal_cone_geometry R (f x) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem height_of_map_injective (f : K →+* K') (i : Function.Injective f) (h : vanishing_ideal_cone_geometry R (f x)) : vanishing_ideal_cone_geometry R x := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  i (((Polynomial.aeval_algHom_apply f.toIntAlgHom x P).symm.trans p.2.2.2).trans (map_zero f).symm)⟩
theorem limit_coordinate_one (b : growth_param_conditions R) : vanishing_ideal_cone_geometry R (1 : K) := Int.cast_one (R := K) ▸ alpha_k_is_integer (Int.ofNat_le.2 (k_leq_R_bound b (k := 1))) (k_leq_R_bound b)
theorem height_int_abs_bound {c : ℤ} (h : vanishing_ideal_cone_geometry R c) : |c| ≤ R := by
  simpa using ((bounded_complex_number_property_holds_root_norm_and_integrality R c (algebraic_element_preserved_forward (Int.castRingHom ℂ) h)).2.2.2.2.2.2 c (by simp)).2
theorem sup_norm_single_one [DecidableEq σ] (b : growth_param_conditions R) (i : σ) : vector_weight_support R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]; split_ifs; exacts [limit_coordinate_one b, zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)]
theorem theta_function_properties_trace_identities_and_valuation_bounds.map (f : K →+* K') {M : Matrix σ τ K} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) : theta_function_properties_trace_identities_and_valuation_bounds R (M.map f) := fun i j => algebraic_element_preserved_forward f (h i j)
variable (g : fast_growing_structure F) (b : growth_param_conditions R)
include g b
theorem height_add_basis_existence_decomposition (h : vanishing_ideal_cone_geometry R x) (h' : vanishing_ideal_cone_geometry R y) : vanishing_ideal_cone_geometry (F R) (x + y) := denominator_monotone (bounded_add_tower_exp_and_integral_bounds h h' (k_leq_R_bound b)) (iterate_le_f_r g b)
theorem height_mul_basis_existence_decomposition (h : vanishing_ideal_cone_geometry R x) (h' : vanishing_ideal_cone_geometry R y) : vanishing_ideal_cone_geometry (F R) (x * y) := denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom h h' (k_leq_R_bound b)) (iterate_le_f_r g b)
theorem height_sub_basis_existence_decomposition (h : vanishing_ideal_cone_geometry R x) (h' : vanishing_ideal_cone_geometry R y) : vanishing_ideal_cone_geometry (F R) (x - y) := by
  have := bounded_add_tower_exp_and_integral_bounds (denominator_monotone h (R_le_iterated_F 4 R)) (set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer (c := -1) (by simpa using k_leq_R_bound b (k := 1)) (k_leq_R_bound b)) h' (k_leq_R_bound b)) ((k_leq_R_bound b).trans (R_le_iterated_F 4 R))
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact denominator_monotone this (iterate_le_f_r g b (k := 8))
theorem height_neg_basis_existence_decomposition (h : vanishing_ideal_cone_geometry R x) : vanishing_ideal_cone_geometry (F R) (-x) := zero_sub x ▸ height_sub_basis_existence_decomposition g b (zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)) h
theorem height_finset_sum_basis_existence_decomposition {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, vanishing_ideal_cone_geometry R (f a)) : vanishing_ideal_cone_geometry (F R) (∑ a ∈ s, f a) := denominator_monotone (bounded_finsum c h) (iterate_le_f_r g b)
theorem height_finset_prod_basis_existence_decomposition {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, vanishing_ideal_cone_geometry R (f a)) : vanishing_ideal_cone_geometry (F R) (∏ a ∈ s, f a) := denominator_monotone (bounded_finprod c h) (iterate_le_f_r g b)
theorem height_dot_product {s : Finset ι} {u v : ι → K} (c : #s ≤ R) (h : vector_weight_support R u) (h' : vector_weight_support R v) : vanishing_ideal_cone_geometry (F R) (∑ a ∈ s, u a * v a) :=
  denominator_monotone (bounded_finsum (c.trans (R_le_iterated_F 4 R)) fun a _ => set_closed_under_mul_representation_galois_scaled_hom (h a) (h' a) (k_leq_R_bound b)) (iterate_le_f_r g b (k := 8))
theorem sup_norm_finset_sum_vector {s : Finset ι} {f : ι → σ → K} (c : #s ≤ R) (h : ∀ a ∈ s, vector_weight_support R (f a)) : vector_weight_support (F R) (∑ a ∈ s, f a) := fun i =>
  (Finset.sum_apply i s f).symm ▸ height_finset_sum_basis_existence_decomposition g b c fun a m => h a m i
theorem sup_norm_finset_sum_matrix {s : Finset ι} {f : ι → Matrix σ τ K} (c : #s ≤ R) (h : ∀ a ∈ s, theta_function_properties_trace_identities_and_valuation_bounds R (f a)) : theta_function_properties_trace_identities_and_valuation_bounds (F R) (∑ a ∈ s, f a) := fun i j =>
  (Matrix.sum_apply i j s f).symm ▸ height_finset_sum_basis_existence_decomposition g b c fun a m => h a m i j
theorem matrix_vec_mult_preserves_integer_entries [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {v : τ → K} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) (h' : vector_weight_support R v) : vector_weight_support (F R) (M *ᵥ v) :=
  fun i => height_dot_product g b c (h i) h'
theorem strong_pred_mul_left [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {N : Matrix τ υ K} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) (h' : theta_function_properties_trace_identities_and_valuation_bounds R N) : theta_function_properties_trace_identities_and_valuation_bounds (F R) (M * N) :=
  fun i j => height_dot_product g b c (h i) (h' · j)
theorem det_algebraic_bound [Fintype τ] [DecidableEq τ] (c : Fintype.card τ ≤ R) {M : Matrix τ τ K} (h : theta_function_properties_trace_identities_and_valuation_bounds R M) : vanishing_ideal_cone_geometry (F R) M.det := by
  rw [det_apply']
  refine denominator_monotone (bounded_finsum (R := nat_poly_bound_growth_bound_predicates^[8] R) ?_ fun p _ => set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer ?_ ((k_leq_R_bound b).trans (R_le_iterated_F 4 R))) (bounded_finprod c fun i _ => h _ i)
    ((k_leq_R_bound b).trans (R_le_iterated_F 4 R))) (iterate_le_f_r g b (k := 12))
  · rw [card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (factorial_le_tower_exp R)).trans (subring_monotonicity (k := 1) (by omega) R)
  · rw [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)]
    exact Int.ofNat_le.2 ((k_leq_R_bound b (k := 1)).trans (R_le_iterated_F 4 R))
theorem three_pow_k_le_F_R (h : k ≤ R) : 3 ^ k ≤ F R := (two_pow_q_leq_C ((k_leq_R_bound b).trans (Nat.le_add_right _ _)) (h.trans (Nat.le_add_right _ _))).trans (iterate_le_f_r g b (k := 1))
theorem sum_k_n_le_F_R (h : k ≤ R) (h' : n ≤ R) : k + n ≤ F R := le_trans (show _ ≤ nat_poly_bound_growth_bound_predicates R by nlinarith [sq_le_pow_three R]) (iterate_le_f_r g b (k := 1))
omit b
theorem adjoint_mult_preserves_integrality (s : bounded_by_s_class R L) {v : vec_2 n K} (h : vector_weight_support R v) : theta_function_properties_trace_identities_and_valuation_bounds (F R) (ad L K v) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact height_dot_product g s.1 ((card_fin n).trans_le s.2.1) h fun a => alpha_k_is_integer (s.2.2 a i j) (k_leq_R_bound s.1)
theorem adjoint_vec_mult_double_integrality (s : bounded_by_s_class R L) {v w : vec_2 n K} (h : vector_weight_support R v) (h' : vector_weight_support R w) : vector_weight_support (F (F R)) (ad L K v *ᵥ w) :=
  matrix_vec_mult_preserves_integer_entries g (f_preserves_bound g s.1) (((Fintype.card_fin n).trans_le s.2.1).trans (r_le_f_r g R)) (adjoint_mult_preserves_integrality g s h) (h'.mono (r_le_f_r g R))
theorem D_L_K_is_FF (s : bounded_by_s_class R L) : theta_function_properties_trace_identities_and_valuation_bounds (F^[3] R) (transpose_relation L K) := fun i j => by
  have c := fun k => ((Fintype.card_fin n).trans_le s.2.1).trans (up g R 0 k)
  have := almost_complex_lattice_automorphic.L.ad_trace_bilinear_form (L := L) (R := K) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact (show transpose_relation L K i j = _ from this) ▸ height_finset_sum_basis_existence_decomposition g (iterate_preserves_bound g s.1 2) (c 2) fun a _ =>
    strong_pred_mul_left g (f_preserves_bound g s.1) (c 1) (adjoint_mult_preserves_integrality g s (sup_norm_single_one s.1 i)) (adjoint_mult_preserves_integrality g s (sup_norm_single_one s.1 j)) a a
end
theorem range_mulVecLin_is_integral {m : ℕ} {φ : Matrix (Fin n) (Fin m) ℚ} (h : neighborhood_structure R φ) : bounded_sum_inductive R (LinearMap.range φ.mulVecLin) :=
  (range_mulVecLin φ).le.trans (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨Pi.single j 1, mulVec_single_one φ j⟩, (h · j)⟩))

end fast_growing_bounds_algebraic.basis_existence_decomposition
