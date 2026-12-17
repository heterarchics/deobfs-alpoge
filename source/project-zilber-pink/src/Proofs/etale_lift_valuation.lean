import Proofs.etale_matrix_lift
import Proofs.precision_congruence_bounds
import Proofs.valuation_subring_separation

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.C.bounded_by_s_class
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace K K.P tower_exp_and_integral_bounds
open matrix_degree_bounded (CoefficientData)
open Ideal.Quotient (mk)
attribute [local irreducible] nat_poly_bound_growth_bound_predicates
variable {c : Sc} {s : CoefficientData} {σ τ B U U' : Type} [Fintype σ] [Fintype τ] [CommRing B] [CommRing U] [CommRing U'] {R m : ℕ} {ρ : σ → B}
  {P : subspace_data_structure B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {υ : τ → U} {φ : B →+* U} {J : Fin s.N → Fin s.N × Fin s.N}
  {S : Finset (sq_matrix s.N ℚ)}

variable (P φ) in
def eval_tau_difference (y : local_index_type s → U) (z : Fin s.N → U) (Q : MvPolynomial (Fin s.N) ℤ) : U := eval z (block_extract_lower_right (Int.castRingHom U) (gl_int_to_matrix_R y) Q - map φ (P.τ Q))
theorem eval_tau_difference_ring_hom_compat (ψ : U →+* U') (y z Q) : ψ (eval_tau_difference P φ y z Q) = eval_tau_difference P (ψ.comp φ) (ψ ∘ y) (ψ ∘ z) Q := by
  rw [eval_tau_difference, map_eval, map_sub, int_eval_substitution_naturality, MvPolynomial.map_map]; rfl
theorem eval_tau_difference_expansion (y z Q) : eval_tau_difference P φ y z Q = aeval (gl_int_to_matrix_R y *ᵥ z) Q - ∑ e ∈ (P.τ Q).support, φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i := by
  rw [eval_tau_difference, map_sub, eval_map, eval₂_eq' φ, block_extract_lower_right, eval₂_comp_left, aeval_def]
  congr 2
  · exact RingHom.ext_int _ _
  · ext i; simp [mulVec, dotProduct]
theorem flatten_index_eq_some (y : local_index_type s → U) (i j) : gl_int_to_matrix_R y i j = y (some (i, j)) := rfl
theorem unit_in_valuation_subring_etale_matrix_solution_lift {V : ValuationSubring ℂ} {p : ℕ} (hp : p.Prime) (v : V.valuation p < 1) {M : ℤ} (h : ¬(p : ℤ) ∣ M) : IsUnit (M : V) := by
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).map (Int.castRingHom V)
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u =>
    v.ne (by simpa using (V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right u)))
section
variable [r : sc_reaches_class c R 0] (submatrix_2 : choice_admissibility s.L R)
include r submatrix_2
theorem good_root_condition_base_case : sc_reaches_class c s.N 0 := ⟨submatrix_2.1.trans r.le⟩
theorem indexed_case (i j k) : sc_reaches_class c (s.L.c i j k).natAbs 0 := ⟨(Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (submatrix_2.2 i j k))).trans r.le⟩
variable [sc_reaches_class c (Fintype.card τ) 8] [sc_reaches_class c m 0]
theorem valuation_bounds_etale_matrix_solution_lift {g : sq_matrix s.N U} (h : ∀ i j, OpSubgroupStructure c υ (g i j) 9) :
    (∀ i j, OpSubgroupStructure c υ (valuation_lifting J g i j) 15) ∧ OpSubgroupStructure c υ (almost_complex_lattice_automorphic.transpose_relation s.L U).det 20 ∧ OpSubgroupStructure c υ (modified_determinant_etale_matrix_solution_lift m J g) 25 := by
  have := good_root_condition_base_case (c := c) submatrix_2
  have := indexed_case (c := c) submatrix_2
  have a (i j : Fin s.N) : OpSubgroupStructure c υ (valuation_lifting J g i j) 15 := by rw [valuation_lifting, of_apply]; exact .of_exists_and_bound 15
  have b (i j : Fin s.N) : OpSubgroupStructure c υ (almost_complex_lattice_automorphic.transpose_relation s.L U i j) 15 := by
    rw [show almost_complex_lattice_automorphic.transpose_relation s.L U i j = ∑ p : Fin s.N × Fin s.N, (s.L.c i p.1 p.2 : U) * s.L.c j p.2 p.1 by
      simp [almost_complex_lattice_automorphic.transpose_relation, trace, mul_apply, Fintype.sum_prod_type]]
    exact .of_exists_and_bound 15
  exact ⟨a, .of_exists_and_bound 20, by rw [modified_determinant_etale_matrix_solution_lift]; exact .of_exists_and_bound 25⟩
variable (pd : polynomial_system_rationality R ρ P 𝒬) (hρ : ∀ i, OpSubgroupStructure c υ (φ (ρ i)) 8) {n z : Fin s.N → U} {y : local_index_type s → U} (hy : ∀ j, OpSubgroupStructure c υ (y j) 8)
include pd hρ
omit submatrix_2 in
theorem adjoin_generator_valuation_bounds {a : B} (h : bounded_by_iterated R ρ a) : OpSubgroupStructure c ρ a 8 ∧ OpSubgroupStructure c υ (φ a) 9 := by
  obtain ⟨f, p, rfl⟩ := h
  have := OpSubgroupStructure.weight_function_sieve_bilinear_intersection_axioms (c := c) (υ := ρ) (j := 8) (n := ⟨pd.1.1.trans (count_in_set c R 8)⟩) p
  exact ⟨this, this.ev φ hρ⟩
include hy
theorem valuation_bound_etale_matrix_solution_lift_2 (hn : ∀ b, OpSubgroupStructure c υ (n b) 9) (i) : OpSubgroupStructure c υ (lt_def_2 P m J φ n y i) 30 := by
  have := good_root_condition_base_case (c := c) submatrix_2
  have := indexed_case (c := c) submatrix_2
  have := (valuation_bounds_etale_matrix_solution_lift (m := m) (J := J) (g := gl_int_to_matrix_R y) submatrix_2 fun i j => (hy _).up).2.2
  have (i : Fin s.N) := (adjoin_generator_valuation_bounds pd hρ (pd.2.2.1 i).1).2
  have (i j k : Fin s.N) := (adjoin_generator_valuation_bounds pd hρ ((pd.2.2.1 i).2 j k)).2
  rcases i with _ | b | ⟨_ | i, p⟩
  · rw [lt_def_2]; exact .of_exists_and_bound 30
  · rw [lt_def_2]; exact .of_exists_and_bound 30
  all_goals
    simp only [lt_def_2, Matrix.sub_apply, mul_apply, gl_int_to_matrix_R, of_apply, subspace_data_structure.ad, ad_equivariance, almost_complex_lattice_automorphic.ad, diag_weight_shift, diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Function.comp]
    exact .of_exists_and_bound 30
theorem valuation_bound_etale_matrix_solution_lift_3 (hz : ∀ b, OpSubgroupStructure c υ (z b) 8) {Q} (q : Q ∈ 𝒬) (h : spectral_gap_data R Q) : OpSubgroupStructure c υ (eval_tau_difference P φ y z Q) 30 := by
  have := good_root_condition_base_case (c := c) submatrix_2
  have : OpSubgroupStructure c υ (aeval (gl_int_to_matrix_R y *ᵥ z) Q) 13 := OpSubgroupStructure.ev (.id U) (n := ⟨count_in_set c _ 12⟩) (.weight_function_sieve_bilinear_intersection_axioms (n := ⟨count_in_set c _ 12⟩) h) fun t => by
    simp only [RingHom.id_apply, mulVec, dotProduct, gl_int_to_matrix_R, of_apply]; exact .of_exists_and_bound 12
  have d := (pd.2.2.2 Q q).1.trans r.le
  have : sc_reaches_class c (P.τ Q).support.card 1 := ⟨(support_card_le_bound (count_in_set c _ 0) d).trans (c.approx_star 0 1)⟩
  have := OpSubgroupStructure.height_sum_le_bounded_arithmetic_instances_3 (c := c) (υ := υ) (t := (P.τ Q).support) (f := fun e => φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i) fun e u => by
    have := (adjoin_generator_valuation_bounds pd hρ ((pd.2.2.2 Q q).2 e)).2
    have (i : Fin s.N) : sc_reaches_class c (e i) 0 := ⟨(monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ i).trans d)⟩
    exact .of_exists_and_bound 20
  rw [eval_tau_difference_expansion]
  exact .of_exists_and_bound 30
theorem existence_of_local_system (h : lt_def_2 P m J φ n y = 0) {d : Derivation ℤ U U} (z : ∀ b, d (n b) = 0) {b a} (hd : ∀ j, d (φ (P.t j)) = if b = j then 1 else 0)
    (cn : differential_matrix_data P φ (gl_int_to_matrix_R y) d a) : (∀ i, OpSubgroupStructure c υ (d (φ (ρ i))) 9) ∧ (∀ i, OpSubgroupStructure c υ (a i) 30) ∧ ∀ j, OpSubgroupStructure c υ (d (y j)) 50 := by
  have := good_root_condition_base_case (c := c) submatrix_2
  have := indexed_case (c := c) submatrix_2
  have hg (i j : Fin s.N) : OpSubgroupStructure c υ (gl_int_to_matrix_R y i j) 9 := (hy _).up
  obtain ⟨_, _, -⟩ := valuation_bounds_etale_matrix_solution_lift (m := m) (J := J) submatrix_2 hg
  have (i : Fin s.N) := (adjoin_generator_valuation_bounds pd hρ (pd.2.2.1 i).1).2
  have (i j : Fin s.N) := (adjoin_generator_valuation_bounds pd hρ (((pd.2.1 b).2.2 i).2 j)).2
  have e1 : P.derivation_image φ d = (P.Γ b).map φ := by simp [subspace_data_structure.derivation_image, hd]
  have d1 (i : σ) : OpSubgroupStructure c υ (d (φ (ρ i))) 9 := by
    rw [show d (φ (ρ i)) = φ (P.d b (ρ i)) by simp [cn.1 (ρ i), hd]]
    exact (adjoin_generator_valuation_bounds pd hρ ((pd.2.1 b).2.1 i)).2
  have (i : Fin s.N) := OpSubgroupStructure.shift_deriv φ (n := ⟨count_in_set c _ 9⟩) (adjoin_generator_valuation_bounds pd hρ (pd.2.2.1 i).1).1.up (fun t => (hρ t).up) d d1
  have u : y none * modified_determinant_etale_matrix_solution_lift m J (gl_int_to_matrix_R y) = 1 := sub_eq_zero.1 (congrFun h none)
  have d2 (i : Fin s.N) : OpSubgroupStructure c υ (a i) 30 := by
    have e : a = (y none * (m * (2 * (almost_complex_lattice_automorphic.transpose_relation s.L U).det) * (gl_int_to_matrix_R y).det)) • (valuation_lifting J (gl_int_to_matrix_R y)).adjugate *ᵥ valuation_lifting J (gl_int_to_matrix_R y) *ᵥ a := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, mul_assoc, mul_assoc _ (gl_int_to_matrix_R y).det, ← modified_determinant_etale_matrix_solution_lift, u, one_smul]
    rw [e, derivation_vector_identity (reindexed_product_function h) z cn, e1]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_apply, Matrix.map_apply, Pi.sub_apply, Function.comp, flatten_index_eq_some]
    exact .of_exists_and_bound 30
  have d3 (p : Fin s.N × Fin s.N) : OpSubgroupStructure c υ (d (y (some p))) 40 := by
    rw [show d (y (some p)) = (almost_complex_lattice_automorphic.ad s.L U a * gl_int_to_matrix_R y) p.1 p.2 - (gl_int_to_matrix_R y * P.derivation_image φ d) p.1 p.2 from
      congrFun₂ (eq_sub_of_add_eq cn.2) p.1 p.2, e1, ad_matrix_product_expand]
    simp only [mul_apply, Matrix.map_apply]
    exact .of_exists_and_bound 40
  refine ⟨d1, d2, Option.forall.2 ⟨?_, fun p => (d3 p).up⟩⟩
  have : sc_reaches_class c (Fintype.card (Fin s.N × Fin s.N)) 8 := ⟨count_in_set c _ 8⟩
  have : OpSubgroupStructure c υ (d (modified_determinant_etale_matrix_solution_lift m J (gl_int_to_matrix_R y))) 44 := OpSubgroupStructure.shift_deriv (x := fun p => y (some p)) (.id U) (n := ⟨count_in_set c _ 40⟩)
    (valuation_bounds_etale_matrix_solution_lift (g := gl_int_to_matrix_R y) submatrix_2 fun i j => (OpSubgroupStructure.projection_2 (υ := fun p => y (some p)) (i, j)).up).2.2.up (fun t => (hy _).up) d d3
  rw [d.leibniz_of_mul_eq_one u, smul_eq_mul]
  exact .of_exists_and_bound 50
end
theorem approximation_property_under_constraints {N : ℕ} (g : growth_param_conditions N) (l : R ≤ N) (submatrix_2 : choice_admissibility s.L R) (pd : polynomial_system_rationality R ρ P 𝒬) (ε : τ ≃ σ ⊕ local_index_type s) {n : Fin s.N → ℕ} (hn : ∀ b, n b ≤ N) :
    valuation_subring_compatibility_p_adic_valuation_galois_3 (A 50 N) (Sum.elim (algebra_map_to_quotient P N J (.id B) (Nat.cast ∘ n) ∘ ρ) (sup_over_finset P N J (.id B) (Nat.cast ∘ n)) ∘ ε) := by
  classical
  have : sc_reaches_class (sc_from_ack_two g) R 0 := ⟨l⟩
  have := good_root_condition_base_case (c := sc_from_ack_two g) submatrix_2
  have : sc_reaches_class (sc_from_ack_two g) (Fintype.card σ) 0 := ⟨pd.1.1.trans l⟩
  have : sc_reaches_class (sc_from_ack_two g) (Fintype.card τ) 8 := ⟨(Fintype.card_congr ε).trans_le (count_in_set _ _ 8)⟩
  have (b : Fin s.N) : sc_reaches_class (sc_from_ack_two g) (n b) 0 := ⟨hn b⟩
  have v (t) : OpSubgroupStructure (sc_from_ack_two g) (Sum.elim (C ∘ ρ) X ∘ ε : _ → MvPolynomial (local_index_type s) B) (Sum.elim (C ∘ ρ) X t) 8 := ε.apply_symm_apply t ▸ .projection_2 _
  choose f f1 f2 using fun i => (valuation_bound_etale_matrix_solution_lift_2 (m := N) (J := J) (φ := C.comp (.id B)) (n := C ∘ Nat.cast ∘ n) (y := X) submatrix_2 pd
    (fun i => v (.inl i)) (fun j => v (.inr j)) (fun b => by simp only [Function.comp, map_natCast]; exact .of_exists_and_bound 9) i).toC
  refine ⟨count_in_set (sc_from_ack_two g) _ 50, eq_top_iff.2 fun a _ => ?_, ?_⟩
  · rw [ε.surjective.range_comp]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C a =>
      change algebra_map_to_quotient P N J (.id B) (Nat.cast ∘ n) a ∈ _
      refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (pd.1.2.1.ge (Subring.mem_top a)))
      exact Set.range_subset_iff.2 fun i => Subring.subset_closure ⟨.inl i, rfl⟩
    | add p q u w => exact add_mem (u trivial) (w trivial)
    | mul_X p j u => exact mul_mem (u trivial) (Subring.subset_closure ⟨.inr j, rfl⟩)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have col_dot_symm : complex_invariance (A 50 N) fun ξ : τ → ℂ => Z (ξ ∘ ε.symm ∘ .inl) ∧ ∀ i, eval ξ (f i) = 0 := by
    have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two g) (one_point_weighted_sum_probabilistic_independence_bounds ▸ pd.1.2.2 : complex_invariance R Z)).comp
    have := fun i => transcendental_witness.mv_polynomial_eval (s := sc_from_ack_two g) (f1 i)
    exact predicate_approximation_truncation (sc_from_ack_two g) 50
  subst one_point_weighted_sum_probabilistic_independence_bounds
  convert col_dot_symm using 2 with ξ
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.comp (algebra_map_to_quotient ..), funext fun i => by simp⟩, fun i => Eq.trans ?_ ((f2 i (x.comp (mk _))).symm.trans
      ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))).trans (map_zero x)))⟩
    exact congrArg (eval · (f i)) (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)
  · rintro ⟨⟨x, e⟩, h⟩
    have w : Sum.elim (x ∘ ρ) (ξ ∘ ε.symm ∘ .inr) ∘ ε = ξ := funext fun t => by
      rw [← e, ← Sum.comp_elim, ← Sum.comp_elim, Sum.elim_inl_inr]; simp
    generalize ξ ∘ ε.symm ∘ .inr = y at w
    have a : (eval₂Hom x y).comp C = x := RingHom.ext (eval₂Hom_C x y)
    have b : eval₂Hom x y ∘ X = y := funext (eval₂Hom_X' x y)
    obtain ⟨θ, rfl, rfl⟩ := convex_set_univ (P := P) (m := N) (J := J) (φ := .id B) (n := Nat.cast ∘ n) (y := y) x (funext fun i => by
      have := (lt_def_ring_hom_compat _ i).symm.trans (f2 i (eval₂Hom x y))
      rwa [← RingHom.comp_assoc, ← Function.comp_assoc, ← Function.comp_assoc _ _ ε, Sum.comp_elim, ← Function.comp_assoc _ _ ρ,
        ← RingHom.coe_comp, a, b, w, h] at this)
    exact ⟨θ, w.symm.trans (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)⟩
variable (g : growth_param_conditions R) (submatrix_2 : choice_admissibility s.L R) (hQ : ∀ Q ∈ 𝒬, spectral_gap_data R Q)
include g submatrix_2 hQ
theorem nz (h : ∀ δ ∈ S, ∀ i j, vanishing_ideal_cone_geometry R (δ i j)) {p : ℕ} (l : A 4 R < p) (k : Type) [Field k] [CharP k p] : nondegenerate_shift 𝒬 S k := fun δ d Q q e u => by
  have := good_root_condition_base_case (c := sc_from_ack_two g) submatrix_2
  have a : analytic_path_structure ((sc_from_ack_two g).tower_10_pow_100 2) (map (Int.castRingHom ℚ) Q) := mv_poly_height_bound_mono ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hQ Q q).1,
    fun m => by rw [coeff_map]; exact alpha_k_is_integer ((hQ Q q).2 m) (iterate_R_ge_two g)⟩ (count_in_set _ R 2)
  have b := arithmetical_definability.mv_poly_height_bound_sub (mv_poly_height_bound_mono (valuation_bind (f := δ.map C *ᵥ X) (count_in_set _ _ 2) (count_in_set _ _ 2) (iterate_R_ge_two ((sc_from_ack_two g).f_preserves_bound 2)) (fun t => mv_poly_height_bound_mono (valuation_finsum (count_in_set _ _ 1)
    fun j _ => mv_poly_height_bound_mono (mv_poly_height_bound_mul (count_in_set (sc_from_ack_two g) _ 0) (constant_polynomial_valuation (h δ d t j)) (variable_satisfies (iterate_R_ge_two g) j) (iterate_R_ge_two g)) ((sc_from_ack_two g).approx_star 0 8)) ((sc_from_ack_two g).approx_star 1 4)) a)
    ((sc_from_ack_two g).approx_star 2 28)) (mv_poly_height_bound_mono a (sc_from_ack_two g).up) (iterate_R_ge_two ((sc_from_ack_two g).f_preserves_bound 3))
  rw [show bind₁ _ _ = _ from (int_eval_substitution_commutes_with_map δ Q).symm] at b
  have := ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (algebraic_element_preserved_forward (Rat.castHom ℂ) ((mv_poly_height_bound_mono b ((sc_from_ack_two g).approx_star 3 8)).2 e))).2.2.2.2.2.2 _ rfl).2
  exact Rat.num_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff k p _).1 u) (this.trans_lt (Int.ofNat_lt.2 l)))
variable (pd : polynomial_system_rationality R ρ P 𝒬)
include pd
theorem exists_equivalent_predicate_characterization : ∃ Φ : (Fin s.N → Fin s.N × Fin s.N) → ((σ → ℂ) × (Fin s.N → ℂ)) × (local_index_type s → ℂ) → Prop, (∀ J, complex_invariance (A 50 R) (Φ J)) ∧
    ∀ J ε n y, sub_equiv_inductive P J 𝒬 ε n y ↔ Φ J ((ε ∘ ρ, n), y) := by
  classical
  have := good_root_condition_base_case (c := sc_from_ack_two g) submatrix_2
  have : sc_reaches_class (sc_from_ack_two g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have : sc_reaches_class (sc_from_ack_two g) (Fintype.card (σ ⊕ Fin s.N ⊕ local_index_type s ⊕ Fin s.N)) 8 := ⟨count_in_set _ _ 8⟩
  have v := OpSubgroupStructure.projection_2 (c := sc_from_ack_two g) (υ := (Sum.elim (C ∘ ρ) X : _ → MvPolynomial (Fin s.N ⊕ local_index_type s ⊕ Fin s.N) B))
  choose f f1 f2 using fun J i => (valuation_bound_etale_matrix_solution_lift_2 (m := 1) (J := J) (φ := C) (n := X ∘ .inl) (y := X ∘ .inr ∘ .inl) submatrix_2 pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => (v (.inr _)).up) i).toC
  choose e e1 e2 using fun Q : 𝒬 => (valuation_bound_etale_matrix_solution_lift_3 (φ := C) (z := X ∘ .inr ∘ .inr) (y := X ∘ .inr ∘ .inl) submatrix_2 pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => v (.inr _)) Q.2 (hQ _ Q.2)).toC
  refine ⟨fun J p => ∀ z, (∀ i, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (f J i) = 0) ∧
    ∀ Q, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (e Q) = 0, fun J => ?_, fun J ε n y => ?_⟩
  · have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_ack_two g
    have := fun i => transcendental_witness.mv_polynomial_eval (s := sc_from_ack_two g) (f1 J i)
    have := fun Q => transcendental_witness.mv_polynomial_eval (s := sc_from_ack_two g) (e1 Q)
    exact bounded_equivalence_monotone (sc_from_ack_two g) 50
  have a (w : Fin s.N ⊕ local_index_type s ⊕ Fin s.N → ℂ) : (eval₂Hom ε w).comp C = ε ∧ eval₂Hom ε w ∘ X = w ∧
      Sum.elim (ε ∘ ρ) w = eval₂Hom ε w ∘ Sum.elim (C ∘ ρ) X :=
    ⟨RingHom.ext (eval₂Hom_C ε w), funext (eval₂Hom_X' ε w), funext fun t => by cases t <;> simp⟩
  simp only [(a _).2.2, ← f2, ← e2, lt_def_ring_hom_compat, eval_tau_difference_ring_hom_compat, ← Function.comp_assoc, (a _).1, (a _).2.1]
  exact ⟨fun h z => ⟨congrFun h.1, fun Q => (congrArg (eval z) (sub_eq_zero.2 (h.2.2 Q Q.2))).trans (map_zero _)⟩,
    fun h => ⟨funext (h 0).1, (reindexed_product_function (funext (h 0).1)).1, fun Q q => sub_eq_zero.1 (MvPolynomial.funext fun z =>
      ((h z).2 ⟨Q, q⟩).trans (map_zero _).symm)⟩⟩
variable (witt_ideal : lie_ideal_nerette_bound) [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B] (hy : good_element_structure_graded_factorization_step P 𝒬 S)
include witt_ideal hy
theorem bounded_solution_existence_for_ring_hom : Ab (A 91 R) fun _ V => ∀ x : B →+* V, ∃ J, ∃ n : Fin s.N → ℕ, (∀ t, n t ≤ A 64 R) ∧ ∃ y, (∀ j, y j ∈ V) ∧
    sub_equiv_inductive P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨Φ, f1, f2⟩ := exists_equivalent_predicate_characterization g submatrix_2 hQ pd
  have := good_root_condition_base_case (c := sc_from_ack_two g) submatrix_2
  have : sc_reaches_class (sc_from_ack_two g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have f1 J := class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two g) (R := (sc_from_ack_two g).tower_10_pow_100 50) (f1 J)
  obtain ⟨M, M0, h⟩ := diophantine_union hy (G := {n | ∀ t, n t ≤ A 64 R}) fun ε => by
    obtain ⟨J, b, index_three, h⟩ := integrand hy ε
    have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_ack_two g
    have := (f1 J).comp
    simp only [f2] at h ⊢
    exact ⟨J, scaled_product_sum witt_ideal ((sc_from_ack_two g).f_preserves_bound 60) (count_in_set _ _ 60) (count_in_set _ _ 60) (S := fun p => ∃ y, Φ J (p, y)) (bounded_equivalence_monotone (sc_from_ack_two g) 60) index_three h⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have dvd_map : valuation_invariance (A 90 R) fun V (_ : Unit) => ∀ ξ, Z ξ → (∀ i, ξ i ∈ V) → ∃ J, ∃ n : Fin s.N → Fin ((sc_from_ack_two g).tower_10_pow_100 64 + 1), ∃ y, (∀ j, y j ∈ V) ∧
      Φ J ((ξ, fun t => (n t).1), y) := by
    have := holds_free_lattice_evaluation.field_base_ranking_condition.sc_from_ack_two g
    have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two g) (one_point_weighted_sum_probabilistic_independence_bounds ▸ pd.1.2.2 : complex_invariance R Z)).matrix_map_subtype.comp
    have := fun J => (f1 J).matrix_map_subtype.comp
    exact dvd_map (sc_from_ack_two g) 90
  subst one_point_weighted_sum_probabilistic_independence_bounds
  intro p hp l V v x
  obtain ⟨J, n, y, u, w⟩ := holds_free_lattice_evaluation.v_invariant_under_proj _ _ ((sc_from_ack_two g).f_preserves_bound 90) dvd_map (fun b => by
    obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (b + M.natAbs + 1)
    have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
    obtain ⟨V, v⟩ := Z.dependence_transfer.valuation_subring_from_prime_ideal_valuation_galois_descent (Int.castRingHom ℂ).injective_int (Ideal.span {(p : ℤ)})
    have v : V.valuation p < 1 := by simpa using (v p).2.2 (Ideal.mem_span_singleton_self _)
    refine ⟨p, hp, by omega, V, v, ?_⟩
    rintro _ ⟨x, rfl⟩ u
    obtain ⟨J, n, hn, y, u, w⟩ := h V (x.codRestrict V fun a => (Subring.closure_le (t := V.toSubring.comap x)).2
      (Set.range_subset_iff.2 u) (pd.1.2.1.ge trivial)) (unit_in_valuation_subring_etale_matrix_solution_lift hp v fun d => by
        have := Nat.le_of_dvd (Int.natAbs_pos.2 M0) (Int.natCast_dvd.1 d); omega)
    exact ⟨J, fun t => ⟨n t, Nat.lt_succ_of_le (hn t)⟩, y, u, (f2 ..).1 w⟩) p hp (((sc_from_ack_two g).up (j := 91)).trans_lt l) V v _ ⟨V.subtype.comp x, rfl⟩ fun i => (x _).2
  exact ⟨J, fun t => n t, fun t => Nat.le_of_lt_succ (n t).2, y, u, (f2 ..).2 w⟩
theorem index_type_constructor (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (int_weight_to_lie : integral_extension_automorphism.good_homomorphism_data (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t)) {N p : ℕ} (triangular_action_conditions : 0 < N)
    (d : (A 91 R).factorial ∣ N) (hp : p.Prime) (u : ¬p ∣ N) (𝔪 : Ideal B) [𝔪.IsPrime] (h : (p : B) ∈ 𝔪) :
    ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : sq_matrix s.N U) (n : ℕ) (υ : Fin n → U) (q : Ideal U), submodule_extension_structure s U ∧
      IsUnit (N : U) ∧ ι.Etale ∧ matroid_isomorphism P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ valuation_subring_compatibility_p_adic_valuation_galois_3 (A 70 N) υ ∧ (∀ i, bounded_by_iterated (A 70 N) υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → differential_matrix_data P ι g d a → (∀ i, bounded_by_iterated (A 70 N) υ (d (υ i))) ∧ ∀ i, bounded_by_iterated (A 70 N) υ (a i) := by
  obtain ⟨t, ht⟩ := (property_N matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 s.m
  obtain ⟨ε, i⟩ := pair_shift int_weight_to_lie R.factorial_ne_zero (ht.restrictScalars (RingHom.injective_int _))
  obtain ⟨V, v⟩ := Z.dependence_transfer.valuation_subring_from_prime_ideal_valuation_galois_descent i 𝔪
  have vp : V.valuation p < 1 := map_natCast ε p ▸ (v p).2.2 h
  have l := (Nat.self_le_factorial _).trans (Nat.le_of_dvd triangular_action_conditions d)
  have l' := (bound_A_monotone 91 R).trans l
  have g' : growth_param_conditions N := g.trans l'
  obtain ⟨J, n, hn, y, one_le_y_x, y2⟩ := bounded_solution_existence_for_ring_hom g submatrix_2 hQ pd witt_ideal hy p hp (lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)) V vp
    (ε.codRestrict V fun a => (v a).1)
  obtain ⟨e, η, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := comp (m := N) hy int_weight_to_lie ((Nat.factorial_dvd_factorial (bound_A_monotone 91 R)).trans d) _
    (Int.cast_natCast (R := V) N ▸ unit_in_valuation_subring_etale_matrix_solution_lift hp vp (mt Int.natCast_dvd_natCast.1 u)) one_le_y_x y2
  let κ := (Fintype.equivFin (σ ⊕ local_index_type s)).symm
  have smul_zero_is_zero := localization_away_preserves_condition witt_ideal ((sc_from_ack_two g').f_preserves_bound 50) (approximation_property_under_constraints (J := J) g' l' submatrix_2 pd κ fun b => (hn b).trans (((sc_from_ack_two g).up (j := 91)).trans l)) e1
  have q := poly_eval_zero_ring_hom_map (variable_satisfies_relation_in_quotient P N J (.id B) (Nat.cast ∘ n)) (algebraMap _ (Localization.Away e))
  have w := unit_det_factorization (reindexed_product_function q).2.2
  have : sc_reaches_class (sc_from_ack_two g') R 0 := ⟨l'⟩
  have := good_root_condition_base_case (c := sc_from_ack_two g') submatrix_2
  have : sc_reaches_class (sc_from_ack_two g') (Fintype.card σ) 0 := ⟨pd.1.1.trans l'⟩
  have : sc_reaches_class (sc_from_ack_two g') (Fintype.card (Fin (Fintype.card (σ ⊕ local_index_type s)))) 8 := ⟨count_in_set _ _ 8⟩
  have a (t) : OpSubgroupStructure (sc_from_ack_two g') (algebraMap _ (Localization.Away e) ∘ Sum.elim (algebra_map_to_quotient P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (sup_over_finset P N J (.id B) (Nat.cast ∘ n)) ∘ κ) (algebraMap _ _ (Sum.elim (algebra_map_to_quotient P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (sup_over_finset P N J (.id B) (Nat.cast ∘ n)) t)) 8 := κ.apply_symm_apply t ▸ .projection_2 _
  refine ⟨_, _, e2, _, _, _, _, (IsLocalRing.maximalIdeal V).comap η, w.2.1, w.1, integral_extension_automorphism.R.etale_composed_etale (etale_under_hypothesis _ _ _ _ hy.ok)
    (RingHom.etale_algebraMap.2 (.of_isLocalizationAway e)), eventually_property_c_at_top, inferInstance, ?_, smul_zero_is_zero, fun i => ((a (.inl i)).up (j := 69)).submodule_of_sub,
    fun b d z o cn => ?_⟩
  · rw [Ideal.comap_comap, g_inverse_lipschitz]
    exact Ideal.ext fun b => (V.valuation_lt_one_iff _).trans (v b).2
  obtain ⟨d1, d2, d3⟩ := existence_of_local_system submatrix_2 pd (fun i => a (.inl i)) (fun j => a (.inr j)) q (fun b => by simp) o cn
  refine ⟨fun i => OpSubgroupStructure.submodule_of_sub (c := sc_from_ack_two g') (j := 69) ?_, fun i => ((d2 i).up (j := 69)).submodule_of_sub⟩
  obtain ⟨i | j, rfl⟩ := κ.symm.surjective i <;> simp only [Function.comp_apply (g := κ), Function.comp_apply (x := κ.symm _), κ.apply_symm_apply]
  exacts [(d1 i).up, (d3 j).up]
omit g submatrix_2 hQ pd hy in
theorem rescaled_function (property_N : matrix_quadratic_form_bounds.F.structural_axioms) {F : ℕ → ℕ} (to_onnf_abbrev : fast_growing_structure F) : finite_irreducible_components_conjecture (iterate_99 F) := fun R σ B _ _ _ _ ρ g smul_zero_is_zero s l H μ 𝒬 P sh ok pd ex int_weight_to_lie N triangular_action_conditions d => by
  classical
  have : Algebra.FiniteType ℤ B := ⟨⟨Finset.univ.image ρ, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Algebra.adjoin_int, smul_zero_is_zero.2.1]; rfl⟩⟩
  obtain ⟨S, s1, s2⟩ := sh.out
  have hy : good_element_structure_graded_factorization_step P 𝒬 S := ⟨ok, Ne.isUnit fun o => sh.constant_direction_field.2.1.transpose_relation ((map_eq_zero (Rat.castHom ℂ)).1
    ((kernel_apply_x _ _).trans (sh.constant_direction_field.1 ▸ o))), ex,
    fun ε g gi => existence_of_rational_approximant_frame_derivation_lift P H 𝒬 sh.constant_direction_field.1 sh.inv S s2 ε g gi (ex ε)⟩
  have d := (Nat.factorial_dvd_factorial (infl_bound_via_A to_onnf_abbrev (j := 91) (n := 99) (by omega) R)).trans d
  have c := @index_type_constructor _ _ _ _ _ _ _ _ _ _ g sh.sz.1 sh.sz.2.2.2.2 pd witt_ideal _ _ _ hy property_N int_weight_to_lie N
  refine ⟨fun p e hp u he k _ _ _ x hx => ?_, fun 𝔪 h u => ?_⟩
  · have := RingHom.ker_isPrime x
    obtain ⟨U, _, _, ι, G, -, -, q, un, -, etale_and_subring, i, q_bracket_bound, pm_identity, -⟩ := c triangular_action_conditions d hp u (RingHom.ker x)
      ((map_natCast x p).trans (CharP.cast_eq_zero k p))
    obtain ⟨y, rfl, -⟩ := integral_extension_automorphism.R.special_mu_set etale_and_subring x q_bracket_bound pm_identity
    have l : A 91 R < p := lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)
    exact char_p_lifting hy hp he hx (solution_preserved_under_ring_homomorphism i y) ⟨map_ofNat y 2 ▸ un.1.map y, kernel_apply_x s.L y ▸ un.2.map y⟩
      (nz g sh.sz.1 sh.sz.2.2.2.2 s1 (((sc_from_ack_two g).up (i := 4) (j := 91)).trans_lt l) k)
      (sh.constant_direction_field.1 ▸ sh.lang p e k hp ((bound_A_monotone 91 R).trans_lt l) he)
  let := Ideal.Quotient.field 𝔪
  obtain ⟨p, _⟩ := CharP.exists (B ⧸ 𝔪)
  obtain hp | rfl := CharP.char_is_prime_or_zero (B ⧸ 𝔪) p
  · have o : (p : B) ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans (CharP.cast_eq_zero _ p))
    obtain ⟨U, _, _, ι, G, n, υ, q, -, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds⟩ := c triangular_action_conditions d hp
      (fun v => u (𝔪.mem_of_dvd (Nat.cast_dvd_cast v) o)) 𝔪 o
    have l := infl_bound_via_A to_onnf_abbrev (j := 70) (n := 99) (by omega) N
    have z {a : U} (h : bounded_by_iterated (A 70 N) υ a) : bounded_by_iterated (iterate_99 F N) υ a := h.imp fun _ h =>
      ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Int.ofNat_le.2 l)⟩, h.2⟩
    exact ⟨U, _, ‹_›, ι, G, n, υ, q, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, ⟨iterate_ack_four_le_ack_six.1.trans l, iterate_ack_four_le_ack_six.2.1, approx_relation_monotone_approximation_and_algebraic_transfer iterate_ack_four_le_ack_six.2.2 l⟩, fun i => z (a7 i),
      fun b d a o cn => (iterated_ackermann_bound_galois_descent_iterated_bounds b d a o cn).imp (fun h i => z (h i)) fun h i => z (h i)⟩
  · have := CharP.charP_to_charZero (B ⧸ 𝔪)
    have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P h => by
      rcases eq_or_ne P ⊥ with rfl | o
      · refine eq_bot_iff.2 fun x u => ?_
        have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 u x)
        exact show x = 0 by nlinarith [this.resolve_right (by nlinarith)]
      · have := h.isMaximal o
        exact Ideal.jacobson_eq_self_of_isMaximal
    have := finite_of_finite_type_of_isJacobsonRing ℤ (B ⧸ 𝔪)
    exact absurd (isField_of_isIntegral_of_isField (algebraMap ℤ (B ⧸ 𝔪)).injective_int (Field.toIsField _)) Int.not_isField

end fast_growing_bounds_algebraic.C.bounded_by_s_class
