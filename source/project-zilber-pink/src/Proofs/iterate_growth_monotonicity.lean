import Proofs.integral_closure_basis
import Proofs.rank_bound_monotonicity
import Proofs.bounded_complex_properties_2
import Proofs.lattice_embedding_galois
import Proofs.lie_algebra_embedding_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.iterate_growth_monotonicity
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.LT.A fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Submodule
variable {F G : Sc} {R R' k n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : Top.filtration_structure_filtration_weight_decomposition} {M : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r} {U : nat_le_mul_class n} {x y : vec_2 n ℂ} {z : ℂ}

theorem k_leq_R_bound (b : growth_param_conditions R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem bound_A_by_F (g : fast_growing_structure F) (R : ℕ) : A 1 R ≤ F R := (tower_index_monotone (by omega) R).trans (g.le R)
theorem r_le_f_r (g : fast_growing_structure F) (R : ℕ) : R ≤ F R := (bound_A_monotone 1 R).trans (bound_A_by_F g R)
theorem F_j_maps_into_G (g : fast_growing_structure F) (b : growth_param_conditions R) (k : ℕ) (h : k ≤ 16384 := by omega) : nat_poly_bound_growth_bound_predicates^[k] R ≤ F R := (iterated_map_bound_bounded_k b h).trans (bound_A_by_F g R)
theorem up (g : fast_growing_structure F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (r_le_f_r g) h R
theorem monotone_in_R_iterate_growth_monotonicity_2 {σ K : Type} [CommRing K] {x : σ → K} (h : vector_weight_support R x) (l : R ≤ R') : vector_weight_support R' x := fun i => denominator_monotone (h i) l
theorem monotone_in_R_iterate_growth_monotonicity_3 (h : bounded_by_s_class R L) (l : R ≤ R') : bounded_by_s_class R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem ring_hom_equiv_iterate_growth_monotonicity {K : Type} [CommRing K] (f : K →+* ℂ) (i : Function.Injective f) {x : K} : vanishing_ideal_cone_geometry R (f x) ↔ vanishing_ideal_cone_geometry R x :=
  exists_congr fun P => by rw [show Polynomial.aeval (f x) P = f _ from Polynomial.aeval_algHom_apply f.toIntAlgHom x P, map_eq_zero_iff f i]
theorem sigma_invariant (σ : fixed_weight_structure) (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R (σ z) := (ring_hom_equiv_iterate_growth_monotonicity σ.toRingHom σ.injective).2 h
open Polynomial in
theorem I_holds (l : 2 ≤ R) : vanishing_ideal_cone_geometry R I := by
  refine ⟨.X ^ 2 + .C 1, (monic_X_pow_add_C (1 : ℤ) two_ne_zero).ne_zero, by rwa [natDegree_X_pow_add_C], fun i => ?_, by simp⟩
  rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
  split_ifs <;> omega
theorem dot_product {u v : Fin n → ℂ} (l : 2 ≤ R) (c : n ≤ R) (h : vector_weight_support R u) (h' : vector_weight_support R v) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[8] R) (∑ a, u a * v a) :=
  bounded_finsum (R := nat_poly_bound_growth_bound_predicates^[4] R) (((Finset.card_fin n).trans_le c).trans (R_le_iterated_F 4 R)) fun a _ => set_closed_under_mul_representation_galois_scaled_hom (h a) (h' a) l
theorem ad_holds (s : bounded_by_s_class R L) (h : vector_weight_support R x) : theta_function_properties_trace_identities_and_valuation_bounds (nat_poly_bound_growth_bound_predicates^[8] R) (ad L ℂ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact dot_product (k_leq_R_bound s.1) s.2.1 h fun a => alpha_k_is_integer (s.2.2 a i j) (k_leq_R_bound s.1)
theorem s_of_ad_bracket (s : bounded_by_s_class R L) (h : vector_weight_support R x) (h' : vector_weight_support R y) : vector_weight_support (nat_poly_bound_growth_bound_predicates^[16] R) (B L x y) := fun i =>
  dot_product (R := nat_poly_bound_growth_bound_predicates^[8] R) ((k_leq_R_bound s.1).trans (R_le_iterated_F 8 R)) (s.2.1.trans (R_le_iterated_F 8 R)) (ad_holds s h i) (monotone_in_R_iterate_growth_monotonicity_2 h' (R_le_iterated_F 8 R))
theorem scaled_sum_in_span (s : bounded_by_s_class R L) {W : Submodule ℂ (vec_2 n ℂ)} (w : Lie.Sub L W) : ∃ k ≤ n, Lie.Sub L (span ℂ {x ∈ W | vector_weight_support (nat_poly_bound_growth_bound_predicates^[16 * k] R) x}) := by
  by_contra! c
  have : ∀ k ≤ n + 1, k ≤ Module.finrank ℂ (span ℂ {x ∈ W | vector_weight_support (nat_poly_bound_growth_bound_predicates^[16 * k] R) x}) := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      refine fun l => (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (lt_of_le_of_ne (span_mono fun x a =>
        ⟨a.1, monotone_in_R_iterate_growth_monotonicity_2 a.2 (subring_monotonicity (by omega) R)⟩) fun e => c k (by omega) fun x a y b => e.ge ?_))
      refine (span_le (p := comap ((B L).flip y) (span ℂ {x ∈ W | vector_weight_support (nat_poly_bound_growth_bound_predicates^[16 * (k + 1)] R) x}))).2 (fun x a => ?_) a
      refine (span_le (p := comap (B L x) (span ℂ {x ∈ W | vector_weight_support (nat_poly_bound_growth_bound_predicates^[16 * (k + 1)] R) x}))).2
        (fun y b => subset_span ⟨w x a.1 y b.1, ?_⟩) b
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact s_of_ad_bracket (monotone_in_R_iterate_growth_monotonicity_3 s (R_le_iterated_F _ R)) a.2 b.2
  exact absurd (((this _ le_rfl).trans (finrank_le _)).trans_eq (Module.finrank_fin_fun ℂ)) (by omega)
theorem uniform_bound_on_J_prime (c : finite_type_cartan_matrix M) : M.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := c.pos
  obtain ⟨v, a, e⟩ := exists_vecMul_eq_zero_iff.2 z
  exact (p.dotProduct_mulVec_pos a).ne' (by rw [star_trivial, dotProduct_mulVec, ← vecMul_vecMul, e, zero_vecMul, zero_dotProduct])
variable (P : root_data_structure L J E M U)
include P
theorem rank_le_dimension : r ≤ n := by
  have t := three_way_shifted_sum P
  have li : LinearIndependent ℂ fun j => B L (P.e j) (P.f j) := Fintype.linearIndependent_iff.2 fun c z => congrFun
    (eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix M)
      (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (uniform_bound_on_J_prime P.eval_shift_hom.1)) (funext fun i => by
        have := congrArg (B L · (P.e i)) z
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, t.he, smul_smul, ← Finset.sum_smul, map_zero,
          LinearMap.zero_apply] at this
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans ((smul_eq_zero.1 this).resolve_right (t.e0 i))))
  simpa using li.fintype_card_le_finrank
theorem centralizer_zero (h : J ∈ special_mu_set L) (a : x ∈ cons_bit U) (b : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 := by
  have s : Lie.Sub L (cons_bit U) := P.gen.1.1
  have spectral_sum_mul_e := fun σ i => linear_map_preserves_set σ _ (span_le_subalgebra P (e_i_in_minimal_lie_sub i))
  refine Q_to_B h (linear_map_preserves_set matrix_conjugate) (fun w a => (gen P (shift_deriv s s (unit_conjugate J)) (fun σ i => ⟨spectral_sum_mul_e σ i,
    mem_comap.2 (by rw [eigenvalue_equation_for_P_e]; exact smul_mem _ _ (spectral_sum_mul_e σ i))⟩) a).2) x a fun u c => ?_
  have k : ∀ u ∈ cons_bit U, ∀ y, toBilin' (transpose_relation L ℂ) x (B L u y) = 0 := fun u c y => by
    rw [toBilin'_apply', b_eq_ad_mul_vec, ← neg_eq_zero, ← ad_skew_orthogonality, ← b_eq_ad_mul_vec, b_antisymmetric,
      show B L x u = 0 from (gen P (shift_deriv s B_with_bot_is_bot x) (fun σ i => ⟨spectral_sum_mul_e σ i, b σ i⟩) c).2, neg_zero, zero_dotProduct]
  refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := cons_bit U ⊓ LinearMap.ker (toBilin' (transpose_relation L ℂ) x))
    (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨spectral_sum_mul_e σ i, ?_⟩) c).2
  have := k _ (linear_map_preserves_set σ _ (span_le_subalgebra P (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)))) (S σ (P.e i))
  rw [← s_preserves_b, (three_way_shifted_sum P).ad_B_E_L_identity, s_smul_compat, map_smul, map_ofNat] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem mu_bounded_by_one (h : J ∈ special_mu_set L) (σ : fixed_weight_structure) (i : Fin r) : |P.μ σ i| ≤ 1 := by
  obtain ⟨m, a, b⟩ := LT.span_covers_top h (s_nonzero_preservation ((three_way_shifted_sum P).e0 i)) (eigenvalue_equation_for_P_e P σ i)
  rwa [Int.cast_injective (mul_left_cancel₀ I_ne_zero b)]
theorem iterate_40_maps_e_to_f (s : bounded_by_s_class R L) {i : Fin r} (h : vector_weight_support R (P.e i)) : vector_weight_support (nat_poly_bound_growth_bound_predicates^[40] R) (P.f i) := fun k => by
  have t := three_way_shifted_sum P
  have l : ∀ j, 2 ≤ nat_poly_bound_growth_bound_predicates^[j] R := fun j => (k_leq_R_bound s.1).trans (R_le_iterated_F j R)
  have c : vector_weight_support R (S matrix_conjugate (P.e i)) := fun k => sigma_invariant matrix_conjugate (h k)
  obtain ⟨j, a⟩ := Function.ne_iff.1 (t.e0 i)
  have := set_closed_under_mul_representation_galois_scaled_hom (set_closed_under_mul_representation_galois_scaled_hom (denominator_monotone (bounded_add_tower_exp_and_integral_bounds (h j) (h j) (l 0)) (subring_monotonicity (l := 32) (by omega) R))
    (property_preserved_under_inverse (s_of_ad_bracket (monotone_in_R_iterate_growth_monotonicity_3 s (R_le_iterated_F 16 R)) (s_of_ad_bracket s h c) (monotone_in_R_iterate_growth_monotonicity_2 h (R_le_iterated_F 16 R)) j)) (l 32)) (denominator_monotone (c k) (R_le_iterated_F 36 R)) (l 36)
  rw [t.property_embedding_monotone_in_R, map_smul, map_smul, LinearMap.smul_apply, t.ad_B_E_L_identity] at this
  have e : P.f i k = (P.e i j + P.e i j) * (P.c i * (2 * P.e i j))⁻¹ * (P.c i * P.f i k) := by
    have := t.c_i_nonzero i
    replace a : P.e i j ≠ 0 := a
    field_simp <;> ring
  exact (congrArg (vanishing_ideal_cone_geometry _) e).mpr this
omit P

theorem growth_implies_property_G (g : fast_growing_structure F) (h : ∀ R, iterate_99 F R ≤ G R) (lin : bounded_coefficient_growth F) (at_5 : separable_element F) : bounded_by_power_of_scheme G := fun D R J E r M U P s left_kernel_of_one_minus_eps _ p => by
  have t := three_way_shifted_sum P
  have hp : J ∈ special_mu_set D.L := connectedComponentIn_subset _ _ left_kernel_of_one_minus_eps
  have l_sq_le_g : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => monotone_in_R_iterate_growth_monotonicity_3 s (up g R 0 k)
  have property_embedding_monotone_in_R : ∀ σ i, vector_weight_support R (S σ (P.e i)) := fun σ i k => sigma_invariant σ ((p.2 i).1 k)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := scaled_sum_in_span s (W := cons_bit U) P.gen.1.1
  have choice_q_H_pi_bound : nat_poly_bound_growth_bound_predicates^[16 * k] R ≤ F^[2] R := ((strict_mono_iff.iterate _ (r_le_f_r g R)).trans (iterate_bound_le_A (((mul_assoc 4 16 k).ge.trans
    (matrix_mul_span_mem (k_leq_R_bound s.1) (matrix_right_inverse.trans s.2.1))).trans (F_j_maps_into_G g s.1 1)))).trans (bound_A_by_F g _)
  have sp : cons_bit U ≤ span ℂ {x ∈ cons_bit U | vector_weight_support (F^[2] R) x} := (gen P matrix_left_inverse fun σ i => subset_span
    ⟨linear_map_preserves_set σ _ (span_le_subalgebra P (e_i_in_minimal_lie_sub i)), monotone_in_R_iterate_growth_monotonicity_2 (property_embedding_monotone_in_R σ i) (R_le_iterated_F _ R)⟩).trans (span_mono fun _ a => ⟨a.1, monotone_in_R_iterate_growth_monotonicity_2 a.2 choice_q_H_pi_bound⟩)
  refine ⟨rank_le_dimension P, fun i => ?_, le_trans ((at_5 D _ U U (sl 2)).1 sp) (span_mono fun _ a => ⟨a.1, monotone_in_R_iterate_growth_monotonicity_2 a.2 (l_sq_le_g 3 (by omega))⟩), fun hj => ?_⟩
  · obtain ⟨k, a⟩ := Function.ne_iff.1 (t.f_i_nonzero i)
    rw [(eq_mul_inv_iff_mul_eq₀ a).2 (congrFun (t.property_embedding_monotone_in_R i) k).symm]
    exact denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (property_embedding_monotone_in_R matrix_conjugate i k) (property_preserved_under_inverse ((p.2 i).2 k)) (k_leq_R_bound s.1)) ((F_j_maps_into_G g s.1 4).trans (l_sq_le_g 1 (by omega)))
  obtain ⟨u, u1, double_submodule_via_product, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ cons_bit U | vector_weight_support (F^[2] R) x}
  have c := ((finrank_le (span ℂ {x ∈ cons_bit U | vector_weight_support (F^[2] R) x})).trans_eq (Module.finrank_fin_fun ℂ)).trans s.2.1
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun ℂ).1 (double_submodule_via_product.ge (sp (maps_into_submodule.2 hj)))
  have mv : ∀ w (q : fixed_weight_structure × Fin r × Fin D.n), (of (fun (q : fixed_weight_structure × Fin r × Fin D.n) a => B D.L (u a) (S q.1 (P.e q.2.1)) q.2.2) *ᵥ w) q =
      B D.L (∑ a, w a • u a) (S q.1 (P.e q.2.1)) q.2.2 := fun w q => by
    simp only [mulVec, dotProduct, of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨v, v1, v2, -⟩ := ((lin (F^[3] R) _ _ _ (fun q : fixed_weight_structure × Fin r × Fin D.n => B D.L (unit_conjugate J) (S q.1 (P.e q.2.1)) q.2.2) ⊤ (sl 3).1
    (((Fintype.card_fin _).trans_le c).trans (up g R 0 3))
    (fun q a => denominator_monotone (s_of_ad_bracket (sl 2) (u1 a).2 (monotone_in_R_iterate_growth_monotonicity_2 (property_embedding_monotone_in_R _ _) (up g R 0 2)) q.2.2) (F_j_maps_into_G g (sl 2).1 16)) fun q => by
      beta_reduce
      rw [eigenvalue_equation_for_P_e P]
      exact denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (set_closed_under_mul_representation_galois_scaled_hom (I_holds (k_leq_R_bound s.1)) (alpha_k_is_integer ((mu_bounded_by_one P hp _ _).trans (Int.ofNat_le.2 (k_leq_R_bound s.1 (k := 1)))) (k_leq_R_bound s.1)) (k_leq_R_bound s.1))
        (denominator_monotone (property_embedding_monotone_in_R _ _ _) (R_le_iterated_F 4 R)) ((k_leq_R_bound s.1).trans (R_le_iterated_F 4 R))) ((F_j_maps_into_G g s.1 8).trans (up g R 1 3))).1
    fun _ => ⟨trivial, fun _ => trivial⟩).2 w (funext fun q => (mv w q).trans (by rw [hw]))
  have e := sub_eq_zero.1 (centralizer_zero P hp (sub_mem (maps_into_submodule.2 hj) (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (v a) (u1 a).1)) fun σ i => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact funext fun l => ((mv v (σ, i, l)).symm.trans (congrFun v1 _)).symm)
  refine fun l => (ring_hom_equiv_iterate_growth_monotonicity ofRealHom ofReal_injective).1 ?_
  rw [show ofRealHom (J l) = ∑ a, v a * u a l from (congrFun e l).trans (Finset.sum_apply _ _ _)]
  exact denominator_monotone (dot_product (k_leq_R_bound (sl 4).1) (c.trans (up g R 0 4)) v2 fun a => denominator_monotone ((u1 a).2 l) (up g R 2 4))
    ((F_j_maps_into_G g (sl 4).1 8).trans (l_sq_le_g 5 (by omega)))

theorem exists_skew_eigenspace (b : growth_param_conditions R) : ∃ E, matrix_entrywise_bounded_analytic E ∧ bounded_moment_condition R E ∧ ∀ l, vanishing_ideal_cone_geometry R l → (∀ σ : fixed_weight_structure, star (σ l) = -σ l) → l ∈ E := by
  have m : ∀ l, vanishing_ideal_cone_geometry R l → (∀ σ : fixed_weight_structure, star (σ l) = -σ l) → l ∈ IntermediateField.adjoin ℚ {l : ℂ | vanishing_ideal_cone_geometry R l ∧ ∀ σ : fixed_weight_structure, star (σ l) = -σ l} :=
    fun l a c => IntermediateField.subset_adjoin ℚ _ (by exact ⟨a, c⟩)
  have : Finite {l : ℂ | vanishing_ideal_cone_geometry R l ∧ ∀ σ : fixed_weight_structure, star (σ l) = -σ l} := (K.holds_free_lattice_evaluation.pair_action_identity R _ b fun _ a => a.1).1
  refine ⟨IntermediateField.adjoin ℚ {l : ℂ | vanishing_ideal_cone_geometry R l ∧ ∀ σ : fixed_weight_structure, star (σ l) = -σ l}, ⟨IntermediateField.finiteDimensional_adjoin fun l ⟨⟨P, k⟩, _⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
    ⟨P, k.1, k.2.2.2⟩).isIntegral, ⟨I, m I (I_holds (k_leq_R_bound b)) fun σ => ?_, by simp⟩, fun σ a k => ?_⟩,
    IntermediateField.adjoin.mono _ _ _ fun l a => ⟨m l a.1 a.2, a.1⟩, m⟩
  · obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show σ I ^ 2 = I ^ 2 by rw [← map_pow, I_sq, map_neg, map_one]) <;> simp [e]
  induction k using IntermediateField.adjoin_induction with
  | mem a k => exact ⟨m _ (sigma_invariant σ k.1) fun τ => k.2 (σ.trans τ), by rw [k.2 σ, show star a = -a from k.2 (.refl ℂ), map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition.iterate_growth_monotonicity

namespace fast_growing_bounds_algebraic.basis_existence_decomposition.iterate_growth_monotonicity
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.LT fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Module
variable {F G : Sc} {R n : ℕ} {L : structure_alt_jac n} {y : vec_2 n ℝ} {E : Top.filtration_structure_filtration_weight_decomposition}
def eigenvalue_in_field (F : Sc) : Prop := ∀ R n (M : sq_matrix n ℂ) (l : ℂ) x, growth_param_conditions R → n ≤ R → theta_function_properties_trace_identities_and_valuation_bounds R M → x ≠ 0 → M *ᵥ x = l • x → vanishing_ideal_cone_geometry (F R) l
variable (L y E) in
def tau_condition (H : Submodule ℂ (vec_2 n ℂ)) (Q : vec_2 n ℂ → Prop) : Prop := unit_conjugate y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
  (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
  ∀ (β : vec_2 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : vec_2 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧ Q w ∧
    ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w
theorem construct_weight_decomposition (g : fast_growing_structure F) (ln : bounded_coefficient_growth F) (ev : eigenvalue_in_field F) (s : bounded_by_s_class R L) (h : y ∈ special_mu_set L) {a : nat_le_mul_class n} (a0 : bounded_sum_inductive R a) (a1 : y ∈ real_span_lie a)
    (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) : ∃ H E, matrix_entrywise_bounded_analytic E ∧ bounded_moment_condition (F^[2] R) E ∧ tau_condition L y E H (vector_weight_support (F^[4] R)) := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (rational_to_complex_matrix_embedding n '' a) ↔ ∀ t ∈ a, ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ x = 0 := fun x =>
    (span_rational_characterization (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((ad_rational_lift t ▸ linear_map_commutes_matrix_vec φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← linear_map_commutes_matrix_vec, ← ad_rational_lift, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (T : Set (vec_2 n ℚ)) (β : vec_2 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ T, ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ z = β (rational_to_complex_matrix_embedding n t) • z) →
      ∀ x ∈ Submodule.span ℂ (rational_to_complex_matrix_embedding n '' T), ad L ℂ x *ᵥ z = β x • z := fun T β z k x u => (ad_antisymmetric_simultaneous_diagonalization_lie x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (ad_antisymmetric_simultaneous_diagonalization_lie _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (int_to_rat_coe t) *ᵥ y = 0 := fun t u => ad_real_span_closure (W := ⊥) (fun x v => by
    rw [ad_real_mulVec_coe, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => ad_L_anticommutes_with (x := x) (l := l) h ((ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← embedding_equals_composition_map] at sk
  have sl := fun k => monotone_in_R_iterate_growth_monotonicity_3 s (up g R 0 k)
  obtain ⟨E, cm, sf, m⟩ := exists_skew_eigenspace (sl 2).1
  refine ⟨_, E, cm, sf, (hc _).2 fun t u => by rw [embedding_equals_composition_map, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← sigma_fixes_rational_matrices σ, ← sigma_commutes_with_ad_product, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin _ 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  have property_B_monotone_in_R : ∀ t, vector_weight_support R t → theta_function_properties_trace_identities_and_valuation_bounds (F R) (ad L ℂ (rational_to_complex_matrix_embedding n t)) := fun t u i =>
    monotone_in_R_iterate_growth_monotonicity_2 (ad_holds s (fun j => (ring_hom_equiv_iterate_growth_monotonicity (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2 (u j)) i) (F_j_maps_into_G g s.1 8)
  have block_extract_lower_right : ∀ t ∈ a, vector_weight_support R t → vanishing_ideal_cone_geometry (F^[2] R) (β (rational_to_complex_matrix_embedding n t)) := fun t u v => ev _ _ _ _ _ (sl 1).1 (sl 1).2.1 (property_B_monotone_in_R t v) d (k t u)
  have e : ∀ t w, (ad L ℂ (rational_to_complex_matrix_embedding n t) + diagonal fun _ => -β (rational_to_complex_matrix_embedding n t)) *ᵥ w = 0 ↔ ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ w = β (rational_to_complex_matrix_embedding n t) • w := fun t w => by
    rw [add_mulVec, diagonal_const_mulVec, neg_smul, add_neg_eq_zero]
  let N : Matrix ({t // t ∈ a ∧ vector_weight_support R t} × Fin n) (Fin n) ℂ := of fun q j => ad L ℂ (rational_to_complex_matrix_embedding n q.1) q.2 j + diagonal (fun _ => -β (rational_to_complex_matrix_embedding n q.1)) q.2 j
  have mv : ∀ w, N *ᵥ w = 0 ↔ ∀ t ∈ {t | t ∈ a ∧ vector_weight_support R t}, ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ w = β (rational_to_complex_matrix_embedding n t) • w := fun w =>
    ⟨fun o t v => (e t w).1 (funext fun i => by exact congrFun o (⟨t, v⟩, i)),
      fun o => funext fun q => by exact congrFun ((e _ w).2 (o _ q.1.2)) q.2⟩
  have n1 : theta_function_properties_trace_identities_and_valuation_bounds (F^[3] R) N := fun q j => by
    refine denominator_monotone (bounded_add_tower_exp_and_integral_bounds (R := F^[2] R) (denominator_monotone (property_B_monotone_in_R _ q.1.2.2 q.2 j) (up g R 1 2)) ?_ (k_leq_R_bound (sl 2).1)) (F_j_maps_into_G g (sl 2).1 4)
    rw [diagonal_apply]
    split_ifs
    · rw [← (sk _ q.1.2.1 z _).1 d (k _ q.1.2.1)]
      exact sigma_invariant starRingAut (block_extract_lower_right _ q.1.2.1 q.1.2.2)
    · exact zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (sl 2).1)
  have shift_two : ∀ q j, N q j ∈ E := fun q j => by
    refine add_mem (ad_entry_in_set (fun _ => E.algebraMap_mem _) _ j) ?_
    rw [diagonal_apply]
    split_ifs
    · refine neg_mem (m _ (block_extract_lower_right _ q.1.2.1 q.1.2.2) fun σ => (sk _ q.1.2.1 _ _).1 (sigma_preserves_nonzero_lie_subalgebra_classification σ d) (sigma_eigenvalue_transfer σ ?_))
      rw [sigma_fixes_rational_matrices]
      exact k _ q.1.2.1
    · exact zero_mem E
  have sp := ((ln (F^[3] R) (Fin n) _ N 0 E (sl 3).1 ((Fintype.card_fin n).trans_le (sl 3).2.1) n1 fun _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (sl 3).1)).1
    fun q => ⟨zero_mem E, shift_two q⟩).1 z ((mv z).2 fun t v => k t v.1)
  obtain ⟨w, w_is_grade_zero⟩ := not_forall.1 (mt Submodule.span_eq_bot.2 fun q => d (q.le sp))
  obtain ⟨⟨w_is_grade_zero, W_Ex_zero_if_EE_eigen, w_of_WEx_identity⟩, w_of_EE_identity⟩ := Classical.not_imp.1 w_is_grade_zero
  have W_cubed_zero : ∀ t ∈ a, ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ w = β (rational_to_complex_matrix_embedding n t) • w := fun t u => lin _ β w ((mv w).1 w_is_grade_zero) _ ((Submodule.span_le
    (p := ((Submodule.span ℂ (rational_to_complex_matrix_embedding n '' {t | t ∈ a ∧ vector_weight_support R t})).restrictScalars ℚ).comap (rational_to_complex_matrix_embedding n))).2
    (fun t v => Submodule.subset_span ⟨t, v, rfl⟩) (a0 u))
  exact ⟨w, w_of_EE_identity, w_of_WEx_identity, W_Ex_zero_if_EE_eigen, fun x u => ⟨lin _ β w W_cubed_zero x u, lin _ (-β) _ (fun t v => (sigma_eigenvalue_transfer starRingAut ((sigma_fixes_rational_matrices _ t).symm ▸ W_cubed_zero t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 w_of_EE_identity (W_cubed_zero t v)))) x u⟩⟩

theorem exists_diagonalizable_basis (aut : matrix_quadratic_form_bounds.F.structural_axioms) (p : y ∈ special_mu_set L) (eventually_bounded_equiv : finite_dg_structure L) (cm : matrix_entrywise_bounded_analytic E) {H Q} (t : tau_condition L y E H Q) :
    ∃ r A, ∃ P : root_data_structure L y E (r := r) A ⊤, (∀ σ, dominant_weight_condition A (P.μ σ)) ∧ ∀ i, Q (P.e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := t
  obtain ⟨r, A, e, f, α, S, eval_shift_hom, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → vec_2 n ℂ)
      (α : Fin r → vec_2 n ℂ →ₗ[ℂ] ℂ) (s : Set (vec_2 n ℂ)), (finite_type_cartan_matrix A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, local_solution_data_group_action_analytic_solution A v → ∃ y : vec_2 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := left_right_mul L ℂ; letI := la L ℂ
    have := membership_implies_lie_property L ℂ p
    have := Fin.pos_iff_nonempty.1 eventually_bounded_equiv.1
    exact semisimple_lie_algebra_classification (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w w_of_EE_identity w_of_WEx_identity W_Ex_zero_if_EE_eigen W_cubed_zero using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (W_cubed_zero i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (W_cubed_zero i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ w_of_EE_identity i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (w_of_EE_identity i))
  have bound_iterated : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have k_leq_R_bound : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [bound_iterated, div_self (s0 i), one_smul]
  have card_le_two_pow_T : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have block_matrix_assembly : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have iterated_power_tower_bounded_height_finiteness := fun (σ : ℂ ≃+* ℂ) i => sigma_eigenvalue_transfer σ (W_cubed_zero i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => span_covers_top p (sigma_preserves_nonzero_lie_subalgebra_classification σ (w_of_EE_identity i)) (iterated_power_tower_bounded_height_finiteness σ i)
  have block_extract_lower_right : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => analytic_zeta_polynomial_dependence_result W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨r, A, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, eval_shift_hom, fun i => ⟨w_of_EE_identity i, fun k => ⟨w_of_WEx_identity i k, ?_⟩, block_matrix_assembly i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (k_leq_R_bound j)).trans (card_le_two_pow_T i j), fun d => (bound_iterated i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ iterated_power_tower_bounded_height_finiteness σ i, fun σ i j => h3 _ (h2 σ _ ((k_leq_R_bound i).symm ▸ (g1 i).2.2.1 :)) _ ((k_leq_R_bound j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => span_rational_characterization.2 fun _ => trivial, fun _ _ => span_rational_characterization.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_, W_Ex_zero_if_EE_eigen⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (w_of_WEx_identity i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w_of_EE_identity i)
    have := div_mem (ad_product_entry_in_set (L := L) (ad_product_entry_in_set (L := L) (w_of_WEx_identity i) st) (w_of_WEx_identity i) j) (add_mem (w_of_WEx_identity i j) (w_of_WEx_identity i j))
    rw [block_matrix_assembly, mulVec_smul, k_leq_R_bound, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, card_le_two_pow_T, eval_shift_hom.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [block_matrix_assembly, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ block_extract_lower_right ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => tensor_product_smul_compat σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (sigma_commutes_with_ad_product σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (block_matrix_assembly i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := additive_map_on_field_extension aut (w_of_EE_identity ⟨0, eval_shift_hom.2⟩) (w_of_WEx_identity _) (W := V) fun σ => by
      rw [← hs, tensor_product_smul_compat]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((eventually_bounded_equiv.2 ((V.restrictScalars ℚ).comap (rational_to_complex_matrix_embedding n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change rational_to_complex_matrix_embedding n (ad L ℚ x *ᵥ z) ∈ V
    rw [ad_product_commutes_with_embedding]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (rational_to_complex_matrix_embedding n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, eta2_over_eta3_cubed (rational_to_complex_matrix_embedding n x) v k, by rw [sigma_commutes_with_ad_product, sigma_fixes_rational_matrices]; rfl⟩
  · rw [commutator_x, ← hs j, mulVec_smul]
    exact W.smul_mem _ (block_extract_lower_right W u v (eta2_over_eta3_cubed _ _ (g1 j).2.1))
  · obtain ⟨z, z0, integer_matrix_one⟩ := integer_null_vector_existence_result v k
    obtain ⟨m, m1, double_poly_map⟩ := span_covers_top p (sigma_preserves_nonzero_lie_subalgebra_classification σ z0) (sigma_eigenvalue_transfer σ (integer_matrix_one _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at double_poly_map
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast double_poly_map) ▸ m1

theorem torus_property_from_growth (aut : matrix_quadratic_form_bounds.F.structural_axioms) (g : fast_growing_structure F) (h : ∀ R, iterate_99 F R ≤ G R) (ln : bounded_coefficient_growth F) (ev : eigenvalue_in_field F) (tor : existence_x F) : coefficient_valuation_transfer G := fun D R s eventually_bounded_equiv => by
  have l_sq_le_g : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => monotone_in_R_iterate_growth_monotonicity_3 (L := D.L) ⟨s.1, s.2.1⟩ (up g R 0 k)
  obtain ⟨y, -, a, one_le_y_x, a2, a0, y2⟩ := tor D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial)
    ⟨D.y₀, trivial, mem_connectedComponentIn D.4⟩
  have p : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ one_le_y_x.1
  obtain ⟨H, E, cm, sf, t⟩ := construct_weight_decomposition g ln ev (sl 1) p a0 one_le_y_x.2.2 fun z => (SetLike.ext_iff.1 a2 z).symm.trans mem_iff_ad_zero
  obtain ⟨r, M, P, m, q⟩ := exists_diagonalizable_basis aut p eventually_bounded_equiv cm t
  exact ⟨y, one_le_y_x.1, E, r, M, cm, P, m, ⟨le_trans sf (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, denominator_monotone a.2 (l_sq_le_g 3 (by omega))⟩),
    fun i => ⟨monotone_in_R_iterate_growth_monotonicity_2 (q i) (l_sq_le_g 5 (by omega)), monotone_in_R_iterate_growth_monotonicity_2 (iterate_40_maps_e_to_f P (sl 5) (q i)) ((F_j_maps_into_G g (sl 5).1 40).trans (l_sq_le_g 6 (by omega)))⟩⟩, monotone_in_R_iterate_growth_monotonicity_2 y2 (l_sq_le_g 1 (by omega))⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition.iterate_growth_monotonicity
