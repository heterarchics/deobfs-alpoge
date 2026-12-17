import Proofs.adjoint_annihilation_bounds
import Proofs.intertwining_lattice_divisibility
import Proofs.p_adic_logarithm_torsion

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound B Filter Topology
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N discriminant_log_bound_frobenius_height_conjectures hypotheses_implies_contradiction)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open lie_adjugation_intertwining.R (condition_k_monotone_in_k abs_le_mul_height_one triangle_inequality_gsm span_le_iff map_le_map_mulVecLin bracket_span_closure set_Q_membership rational_matrix_complexification_compat col_mulVec_multiplicative rational_matrix_fixed_by_sigma)
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open almost_complex_lattice_automorphic.LT (rational_to_complex_matrix_embedding ad_rational_lift ad_product_commutes_with_embedding)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open scoped IntermediateField
open weight_decomposition_proximity (is_integer_matrix_shimura_heights_and_zariski_topology analytic_path_structure theta_function_properties_trace_identities_and_valuation_bounds)
section
variable {n n' : ℕ} {a b : Type}
theorem exists_common_denominator_algebraic {ι : Type} [Fintype ι] {z : ι → ℂ} (h : ∀ i, IsAlgebraic ℚ (z i)) : ∃ N : ℕ, 0 < N ∧ is_integer_matrix_integer_matrix_properties ((N : ℂ) • z) := by
  choose d d0 d1 using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h i)).exists_integral_multiple
  refine ⟨(∏ i, d i).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), fun i => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have := (d1 i).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this
theorem algebraic_from_algebra_map {N : ℕ} {z : ℂ} (o : 0 < N) (h : IsIntegral ℤ (N * z)) : IsAlgebraic ℚ z :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (.of_mul (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 o.ne')) (isAlgebraic_natCast N) h.isAlgebraic)
theorem coprime_scaling_implies_integral {M N : ℕ} {z : ℂ} (c : M.Coprime N) (p : IsIntegral ℤ (M * z)) (q : IsIntegral ℤ (N * z)) : IsIntegral ℤ z := by
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 c
  convert (p.smul u).add (q.smul w) using 1
  have := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at this
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul, this, one_mul]
theorem matrix_scaling_integrality [Fintype b] {M N : ℕ} {A : Matrix a b ℂ} {x : b → ℂ} (p : is_integer_matrix_shimura_heights_and_zariski_topology M A) (q : is_integer_matrix_integer_matrix_properties ((N : ℂ) • x)) :
    is_integer_matrix_integer_matrix_properties (((M * N : ℕ) : ℂ) • A *ᵥ x) := fun i => by
  rw [Nat.cast_mul, mul_smul, ← mulVec_smul, ← smul_mulVec]
  exact IsIntegral.sum _ fun j _ => (p i j).mul (q j)
theorem zeta_ratio_in_subring_gen (A : sq_matrix n ℤ) : is_integer_matrix_shimura_heights_and_zariski_topology 1 (map_ofReal_formula (map_int_to_rat A)) := fun i j => by simpa [map_ofReal_formula, map_int_to_rat] using isIntegral_intCast (R := ℤ) (B := ℂ) (A i j)
theorem valuation_bound_from_divisibility_integrality_adjoint_kernel (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (v : Val ℂ) {M N : ℕ} {x : a → ℂ} (p : is_integer_matrix_integer_matrix_properties ((M : ℂ) • x)) (d : M ∣ N) (o : 0 < N) : weight_decomposition_proximity.OpSubgroupStructure v (v.ν N)⁻¹ x := fun i => by
  obtain ⟨c, rfl⟩ := d
  rw [← mul_one (_)⁻¹, le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 o.ne')), ← map_mul, Nat.cast_mul, mul_right_comm]
  exact (one_point_to_k 3).2.1 v _ ((p i).mul (isIntegral_natCast c))
open Polynomial in
theorem P_idempotent {δ : sq_matrix n ℚ} (s : (minpoly ℚ δ).Separable) : ∃ N : ℕ, 0 < N ∧ ∀ π ∈ Algebra.adjoin ℂ {map_ofReal_formula δ}, π * π = π → is_integer_matrix_shimura_heights_and_zariski_topology N π := by
  classical
  have monomial_to_poly := minpoly.monic (Matrix.isIntegral (map_ofReal_formula δ))
  have dvd_map : minpoly ℂ (map_ofReal_formula δ) ∣ (minpoly ℚ δ).map (algebraMap ℚ ℂ) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  generalize hT : (minpoly ℂ (map_ofReal_formula δ)).roots.toFinset = T
  have scaling_factor_existence : ∀ z ∈ T, ∀ {P}, minpoly ℂ (map_ofReal_formula δ) ∣ P → P.eval z = 0 := fun z m P d =>
    (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (hT ▸ m))).dvd d
  let 𝔸 := algebraicClosure ℚ ℂ
  have al : ∀ z ∈ T, z ∈ 𝔸 := fun z m => mem_algebraicClosure_iff.2 ⟨_, s.ne_zero, (eval_map_algebraMap _ z).symm.trans (scaling_factor_existence z m dvd_map)⟩
  let 𝓜 := 𝔸.toSubfield.toSubring.matrix.comap (aeval (map_ofReal_formula δ) : ℂ[X] →ₐ[ℂ] _).toRingHom
  have c : ∀ z ∈ 𝔸, C z ∈ 𝓜 := fun z m i j => by
    show aeval (map_ofReal_formula δ) (C z) i j ∈ 𝔸
    rw [aeval_C, algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem _]
  obtain ⟨N, o, h⟩ := exists_common_denominator_algebraic (z := fun i : T × _ × _ => aeval (map_ofReal_formula δ) (Lagrange.basis T id i.1) i.2.1 i.2.2) fun i =>
    mem_algebraicClosure_iff.1 (𝓜.prod_mem (fun z m => have := al z (Finset.mem_of_mem_erase m)
      mul_mem (c _ (inv_mem (sub_mem (al _ i.1.2) this))) (sub_mem (fun a b => Set.mem_of_eq_of_mem (congrFun₂ (aeval_X (R := ℂ) (map_ofReal_formula δ)) a b)
        (SubfieldClass.ratCast_mem 𝔸 _)) (c _ this))) _ _)
  refine ⟨N, o, fun π m e i j => ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl⟩ := m
  change aeval _ P * aeval _ P = aeval _ P at e
  change IsIntegral ℤ (N * aeval (map_ofReal_formula δ) P i j)
  rw [← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval ℂ (map_ofReal_formula δ))] at e ⊢
  rw [Lagrange.eq_interpolate (s := T) (v := id) (f := P %ₘ _) (Set.injOn_id _) ((degree_modByMonic_lt _ monomial_to_poly).trans_eq (by
    rw [← hT, Multiset.toFinset_card_of_nodup (nodup_roots (s.map.of_dvd dvd_map)), IsAlgClosed.card_roots_eq_natDegree, degree_eq_natDegree monomial_to_poly.ne_zero])),
    Lagrange.interpolate_apply, map_sum, Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun z m => ?_
  have := scaling_factor_existence z m (minpoly.dvd _ _ ((map_sub _ _ _).trans (sub_eq_zero.2 ((map_mul _ _ _).trans e))))
  rw [eval_sub, eval_mul, sub_eq_zero] at this
  rw [map_mul, aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact IsIntegral.mul ((IsIdempotentElem.iff_eq_zero_or_one.1 this).elim (· ▸ isIntegral_zero) (· ▸ isIntegral_one)) (h (⟨z, m⟩, i, j))
variable {ψ : Matrix (Fin n') (Fin n) ℂ} {e : sq_matrix n ℂ}
theorem pred_pseudoinverse (h : ∀ a, ψ *ᵥ a = 0 → e *ᵥ a = 0) (p : ∀ i j, IsAlgebraic ℚ (ψ i j)) (q : ∀ i j, IsAlgebraic ℚ (e i j)) :
    ∃ (X : Matrix (Fin n) (Fin n') ℂ) (N : ℕ), X * ψ = e ∧ 0 < N ∧ is_integer_matrix_shimura_heights_and_zariski_topology N X := by
  obtain ⟨f, hf⟩ := ψ.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := f.exists_extend
  have k : e * LinearMap.toMatrix' g * ψ = e := ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, LinearMap.toMatrix'_mulVec]
    exact h _ ((mulVec_sub _ _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hf ⟨_, a, rfl⟩))))
  generalize e * LinearMap.toMatrix' g = X at k
  let 𝔸 := algebraicClosure ℚ ℂ
  obtain ⟨φ, u⟩ := (Algebra.linearMap 𝔸 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨N, o, z⟩ := exists_common_denominator_algebraic (z := fun i : _ × _ => φ (X i.1 i.2)) fun i => mem_algebraicClosure_iff.1 (φ _).2
  refine ⟨X.map fun x => φ x, N, Matrix.ext fun i j => ?_, o, fun i j => z (i, j)⟩
  refine Eq.trans ?_ (congrArg Subtype.val (LinearMap.congr_fun u ⟨_, mem_algebraicClosure_iff.2 (q i j)⟩))
  show _ = (φ (e i j) : ℂ)
  rw [← k, mul_apply, mul_apply, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_comm, mul_comm (X i x)]
    exact (congrArg Subtype.val (φ.map_smul ⟨_, mem_algebraicClosure_iff.2 (p x j)⟩ (X i x))).symm
theorem p_adic_norm_of_coprime_nat (v : Val ℂ) (N : ℕ) : v.ν N ≤ 1 := v.le_add_dup.apply_natCast_le_one (by simp) (by simp)
theorem modular_form_norm_estimates {v : Val ℂ} {W G π : sq_matrix n ℂ} {π' : sq_matrix n' ℂ} {u} {d : ℕ} {r s : ℝ} (h : ψ * W * π = π' * (ψ * W)) (s1 : 1 ≤ s) (height_zero_real : 0 ≤ r)
    (o : s * (r * (s * s)) ≤ 1) (a : lifting_condition_integrality_embedding_bounded v s ψ) (b : lifting_condition_integrality_embedding_bounded v s π) (c : lifting_condition_integrality_embedding_bounded v r (W - G)) (f : lifting_condition_integrality_embedding_bounded v 1 ((d : ℂ) • π')) (p : weight_decomposition_proximity.OpSubgroupStructure v s u)
    (q : weight_decomposition_proximity.OpSubgroupStructure v 1 (ψ *ᵥ G *ᵥ u)) : weight_decomposition_proximity.OpSubgroupStructure v 1 ((d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u) := by
  have s0 := one_pos.le.trans s1
  have t : ∀ {u}, weight_decomposition_proximity.OpSubgroupStructure v (s * s) u → weight_decomposition_proximity.OpSubgroupStructure v 1 (ψ *ᵥ (W - G) *ᵥ u) := fun p i =>
    (a.fin_enum_to_poly_ring (c.fin_enum_to_poly_ring p height_zero_real (by positivity)) s0 (by positivity) i).trans o
  have k : ψ *ᵥ W *ᵥ π *ᵥ u = π' *ᵥ ψ *ᵥ W *ᵥ u := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, h]
  rw [show (d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u = ((d : ℂ) • π') *ᵥ (ψ *ᵥ G *ᵥ u + ψ *ᵥ (W - G) *ᵥ u) + -(d : ℂ) • ψ *ᵥ (W - G) *ᵥ π *ᵥ u by
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub, add_sub_cancel, smul_mulVec, k]; module]
  refine weight_decomposition_proximity.OpSubgroupStructure.add (one_mul (1 : ℝ) ▸ f.fin_enum_to_poly_ring (q.add (t fun i => (p i).trans (le_mul_of_one_le_left s0 s1))) one_pos.le one_pos.le) fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, v.ν.map_neg]
  exact (mul_le_of_le_one_left (v.ν.nonneg _) (p_adic_norm_of_coprime_nat v d)).trans (t (b.fin_enum_to_poly_ring p s0 s0) i)
variable {l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {L' : structure_alt_jac n'}
theorem commute_via_padic_approximation (κ : ℚ_[l] →+* ℂ) {p : ℕ} {w W} (h : contraction_like_map p w W) (o : ∀ j, OpSubgroupStructure p (3 * l ^ j))
    (c : ∀ M, OpSubgroupStructure p M → Commute (map_ofReal_formula (map_int_to_rat (w M).1)) e) : Commute (W.map κ) e := by
  have t : ∀ {A B : sq_matrix n ℂ}, Commute A e → (∀ i j, B i j = A i j) → Commute B e := fun a b => Matrix.ext b ▸ a
  let V : Submodule ℚ_[l] (sq_matrix n ℚ_[l]) := ⟨⟨⟨{A | Commute (A.map κ) e}, fun a b => t (a.add_left b) fun _ _ => map_add κ _ _⟩,
    t (.zero_left e) fun _ _ => map_zero κ⟩, fun c A a => t (a.smul_left (κ c)) fun _ _ => map_mul κ _ _⟩
  refine V.closed_of_finiteDimensional.mem_of_tendsto (x := W) (b := atTop) (f := fun j => theta_linear_map (map_int_to_rat (w (3 * l ^ j)).1)) (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))) (.of_forall fun j => t (c _ (o j)) fun _ _ => map_ratCast κ _)
  simpa [norm_sub_rev] using (h _ (o j) a b).trans (padic_norm_monotone_under_divisibility (dvd_mul_left _ _))
theorem adjoint_conjugation_compatibility {g : sq_matrix n ℚ_[l]} {g' : sq_matrix n' ℚ_[l]} (p : ∃ A, auxiliary_structure_hypotheses_transcendence_flatness_framework L g A) (q : ∃ A, auxiliary_structure_hypotheses_transcendence_flatness_framework L' g' A) {m : ℕ} (o : 0 < m) :
    ∃ A A', auxiliary_structure_hypotheses_transcendence_flatness_framework L g A ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework L' g' A' ∧ ∀ (β : Matrix _ _ ℚ_[l]) a, (∀ j, g' ^ (m * j) *ᵥ β *ᵥ a = β *ᵥ g ^ (m * j) *ᵥ a) →
      ad L' ℚ_[l] A' *ᵥ β *ᵥ a = β *ᵥ ad L ℚ_[l] A *ᵥ a := by
  obtain ⟨⟨A, i, i0, p⟩, A', j, ring_int_embedding, q⟩ := And.intro p q
  have p := scaling_limit_by_integer (h := g ^ i) (by simpa only [← pow_mul] using p) (m * j)
  have q := scaling_limit_by_integer (h := g' ^ j) (by simpa only [← pow_mul] using q) (m * i)
  simp only [← pow_mul, ← mul_assoc, ← ad_smul_linear_bilinear_symplectic_bounds] at p q
  refine ⟨_, _, ⟨_, by positivity, p⟩, ⟨_, by positivity, q⟩, fun β a h => tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp q) (Tendsto.congr (fun k => ?_)
      (((continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp p))⟩
  simp only [Function.comp, id, smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, one_mulVec]
  rw [show j * m * i * l ^ k = m * (i * j * l ^ k) by ring, h, show i * m * j * l ^ k = m * (i * j * l ^ k) by ring]
end
open weight_decomposition_proximity.pairing_with_nu_definition (inj perm_cond_apply injective_map_reflects)
open lie_adjugation_intertwining.R (from_simple_lie_algebra_realization matrix_approximation_existence)
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {U 𝔱 : nat_le_mul_class D.n} {y x : vec_2 D.n ℝ}
theorem degree_inequality_subspace (field_descent_valuation_3 : F.field_descent_valuation) (t : D.stewart_theorem_identity U y) (u : U ≤ D.minimal_sub_object y) : top_divides_y0 D.L (D.minimal_sub_object y) ≤ top_divides_y0 D.L U := fun a p => by
  have b : D.minimal_sub_object y ≤ top_divides_y0 D.L U := sInf_le ⟨fun x p x' q => mem_ad_stabilizer_iff.2 fun b r => by
    rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (mem_ad_stabilizer_iff.1 p _ (mem_ad_stabilizer_iff.1 q b r)) (mem_ad_stabilizer_iff.1 q _ (mem_ad_stabilizer_iff.1 p b r)), toR_mem_span_toR.2 fun φ => mem_ad_stabilizer_iff.2
      ((lie_adjugation_intertwining.R.predicate_iff.1 t.1).2.2 φ)⟩
  refine mem_ad_stabilizer_iff.2 (((field_descent_valuation_3 D U y).2 t).2.1.ge.trans (Submodule.span_le (p := U.comap (mulVecLin _)).2 ?_))
  rintro _ ⟨x, q, x', r, rfl⟩
  have := add_mem (mem_ad_stabilizer_iff.1 (b (mem_ad_stabilizer_iff.1 p x (u q))) x' r) (neg_mem (mem_ad_stabilizer_iff.1 (b (mem_ad_stabilizer_iff.1 p x' (u r))) x q))
  rwa [← ad_antisymmetric_simultaneous_diagonalization_lie, ← twisted_discriminant] at this
theorem hom_compose {α β : sq_matrix D.n ℚ} (p : D.Hom D α) (q : D.Hom D β) : D.Hom D (α * β) := ⟨parabolic_automorphism_structure.mul p.1 q.1, fun y h =>
  Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) (rat_det_mul α β)).trans (mulVec_mulVec _ _ _).symm) (p.2 _ (q.2 y h))⟩
theorem conjugated_eigenvalue_preserves_minpoly {A A' : sq_matrix D.n ℤ} {δ : sq_matrix D.n ℚ} {N : ℕ} (h : D.Hom D (map_int_to_rat A)) (h' : D.Hom D (map_int_to_rat A')) (e : map_int_to_rat A * map_int_to_rat A' = 1)
    (t : D.good_sequence_properties 𝔱 x ∧ D.exists_commute 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) (d : is_clearable_by_scaling N δ) {hecke_witness δ'} (p : 𝔱.map (map_int_to_rat A).mulVecLin = hecke_witness)
    (q : map_int_to_rat A * δ * map_int_to_rat A' = δ') : minpoly ℚ δ' = minpoly ℚ δ ∧ (D.good_sequence_properties hecke_witness (map_to_real_x (map_int_to_rat A) *ᵥ x) ∧ D.exists_commute hecke_witness = hecke_witness ∧ ∀ a, a ∈ hecke_witness ↔ δ' *ᵥ a = a) ∧
      is_clearable_by_scaling N δ' ∧ finrank ℚ 𝔱 = finrank ℚ hecke_witness := by
  subst p q
  obtain ⟨triangular_action_conditions, d0, P, Q, hP, hQ⟩ := d
  have z : ∀ X, map_int_to_rat (A * X * A') = map_int_to_rat A * map_int_to_rat X * map_int_to_rat A' := fun X => (weight_decomposition_proximity.structure_good_function.rank_mul ℚ _ _).trans (congrArg (· * _) (weight_decomposition_proximity.structure_good_function.rank_mul ℚ _ _))
  generalize map_int_to_rat A = g, map_int_to_rat A' = g' at *
  have e' := mul_eq_one_comm.1 e
  have v : ∀ b, g *ᵥ g' *ᵥ b = b := fun b => by rw [mulVec_mulVec, e, one_mulVec]
  have v' : ∀ b, g' *ᵥ g *ᵥ b = b := fun b => by rw [mulVec_mulVec, e', one_mulVec]
  have m : ∀ b, b ∈ 𝔱.map g.mulVecLin ↔ g' *ᵥ b ∈ 𝔱 := fun b => ⟨fun ⟨c, u, f⟩ => f ▸ Set.mem_of_eq_of_mem (v' c) u, fun u => ⟨_, u, v b⟩⟩
  have j : Function.Injective g.mulVec := Function.LeftInverse.injective v'
  refine ⟨minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct (⟨g, g', e, e'⟩ : (sq_matrix _ ℚ)ˣ))) δ,
    ⟨⟨h.2 x t.1.1, fun a u b w => (m _).2 (parabolic_automorphism_structure.commutator_x h'.1 a b ▸ t.1.2.1 _ ((m a).1 u) _ ((m b).1 w)), (span_map_eq_map_span g).ge ⟨x, t.1.2.2, rfl⟩⟩,
    Submodule.ext fun b => ⟨fun u => (m b).2 (t.2.1.le (mem_iff_ad_zero.2 fun z w => j ?_)), fun u => mem_iff_ad_zero.2 fun z w => ?_⟩, fun b => ?_⟩,
    ⟨triangular_action_conditions, by rwa [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul], _, _, (z P).trans ?_, (z Q).trans ?_⟩,
    (Submodule.equivMapOfInjective g.mulVecLin j 𝔱).finrank_eq⟩
  · rw [parabolic_automorphism_structure.commutator_x h.1, v, mulVec_zero]; exact mem_iff_ad_zero.1 u _ ⟨z, w, rfl⟩
  · rw [← v (_ *ᵥ b), parabolic_automorphism_structure.commutator_x h'.1, mem_iff_ad_zero.1 (t.2.1.ge ((m b).1 u)) _ ((m z).1 w), mulVec_zero]
  · rw [m, t.2.2, ← j.eq_iff, v, mulVec_mulVec, mulVec_mulVec]
  · rw [hP, mul_smul_comm, smul_mul_assoc]
  · rw [hQ, mul_smul_comm, smul_mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_right_inv e', mul_assoc]
theorem spectrum_iff_eigenvector {n : ℕ} {A : sq_matrix n ℂ} {z} : z ∈ spectrum ℂ A ↔ ∃ b ≠ 0, z • b = A *ᵥ b := by
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, sub_mulVec,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero]
theorem divisor_x_is_variable (wf : problem_valid) {e K} (s : weight_decomposition_proximity.theta_function_properties_trace_identities_and_valuation_bounds D.L e) (c : finite_type_cartan_matrix D.L e (etale_and_subring e 𝔱)) (f : good_eta_pair D.L e (etale_and_subring e 𝔱) K) {g : sq_matrix D.n ℚ} (h : parabolic_automorphism_structure D.L g)
    (o : IsUnit (map_ofReal_formula g)) (k : Commute (map_ofReal_formula g) e) : irreducible_set_property D K e (𝔱.map g.mulVecLin) := fun ν m₀ e1 weight_bound_mul sp a u₀ => by
  have on := (span_le_iff (W := 𝔱.map g.mulVecLin) (S := (cons_bit 𝔱).map (map_ofReal_formula g).mulVecLin)).2 fun _ ⟨a, u, e⟩ => e ▸ ⟨_, set_Q_membership u, rational_matrix_complexification_compat g a⟩
  have j := mulVec_injective_iff_isUnit.2 o
  obtain ⟨⟨ν, m, rfl⟩, a, u, rfl⟩ := And.intro (on m₀) (on u₀)
  have t : ∀ b, e *ᵥ map_ofReal_formula g *ᵥ b = map_ofReal_formula g *ᵥ e *ᵥ b := fun b => by rw [mulVec_mulVec, mulVec_mulVec, k.eq]
  replace e1 : e *ᵥ ν = ν := j ((t ν).symm.trans e1)
  have n : ν ∈ e_is_idempotent D.L e (etale_and_subring e 𝔱) := ⟨⟨ν, m, e1⟩, fun z hz => by
    obtain ⟨b, index_three, q⟩ := spectrum_iff_eigenvector.1 hz
    by_cases w : e *ᵥ b = 0
    · rw [← mulVec_mulVec, w, mulVec_zero] at q
      exact ⟨0, ((smul_eq_zero.1 q).resolve_right index_three).trans Rat.cast_zero.symm⟩
    refine sp z (spectrum_iff_eigenvector.2 ⟨map_ofReal_formula g *ᵥ e *ᵥ b, fun r => w (j (r.trans (mulVec_zero _).symm)),
      Eq.trans ?_ ((ad_intertwining_map (Rat.castHom ℂ) h).commutator_x _ _)⟩)
    rw [← mulVec_smul, ← mulVec_smul, q, mulVec_mulVec b, ← mul_assoc, ← s.2.2.1 ν e1, mul_assoc, s.1, ← mulVec_mulVec]; rfl⟩
  obtain ⟨_, w⟩ := wf D.n
  refine Set.mem_of_eq_of_mem (t a) (Submodule.mem_comap (f := (map_ofReal_formula g).mulVecLin).1 (Submodule.span_le.2 ?_
    ((w D.L e _ (M_nonsingular D.mem) s c).2.1 ν n.1 (fun r => weight_bound_mul (r.symm ▸ map_zero _)) ⟨a, u, rfl⟩)))
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨τ, t1, -, t2⟩ := f ω hω
  have := t2 ν n
  rw [one_mulVec, one_mulVec] at this
  exact Submodule.subset_span ⟨τ, fixing_subgroup_membership.1 t1, ((col_mulVec_multiplicative τ _ ν).trans (by rw [rational_matrix_fixed_by_sigma, this]; rfl)).symm⟩
end
theorem bound_witness {S : zeta_measure_structure} (lv : F.theta_abelian_variety_heights) (field_descent_valuation_3 : F.field_descent_valuation) (bounded_existence_with_order : idempotent_transfer_lemma) (val : main_axiom_system) (existence_of_l_adic_element_result : existence_of_l_adic_element) (log : p_adic_log_spectrum_bound) (wf : problem_valid) (ta : bounded_growth_subalgebra) (M_of : step_2_commutator_property) (bounded_search_existence : refinement_existence)
    (gen : adjoin_closure_property) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) : hypothesis_implies_g S := fun iterate_f_bound ty D' D => by
  refine ⟨1, ?_⟩
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex iterated_power_tower_bounded_height_finiteness ev ⟨two_pow_le_ack_three, r₀, γ, c, f, δ₁, mk, span_of_algebra_map_image, -, block_extract_lower_right, a1_2, -⟩ triple_y_one_one_y_inv upper_triangular_forces_zero_column m0 H M iterated_schwartz_lemma_alg_closed
  rw [ev] at mk
  rw [pow_one]
  have trans_basis_subset := gp.energy_minus_max_def.1.1
  obtain ⟨submatrix_2, ae, ce, -, option_elim_extend, ge⟩ := (bounded_search_existence D U y trans_basis_subset).2.2 e iterated_power_tower_bounded_height_finiteness.fac.1
  obtain ⟨_, combined_gauge_map⟩ := gen D
  obtain ⟨g1, -, g2, eta2_over_eta3_cubed⟩ := combined_gauge_map y U t B gp (ty D U y gp.energy_minus_max_def.1).1
  have matrix_entry_bound_conjTranspose : D.exists_commute 𝔱 = 𝔱 := Submodule.ext fun b => mem_iff_ad_zero.trans (span_of_algebra_map_image.tor.2.1 b).symm
  obtain ⟨N, pair_index_with_even_embedding, bounded_of_succ⟩ := span_of_algebra_map_image.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N span_of_algebra_map_image.tor.1 matrix_entry_bound_conjTranspose span_of_algebra_map_image.reg.1 bounded_of_succ span_of_algebra_map_image.tor.2.2
  obtain ⟨⟨triangular_group_structure⟩, eval_shift_hom, -⟩ := M_of D U y e 𝔱 _ _ _ _ trans_basis_subset iterated_power_tower_bounded_height_finiteness.fac.1 T (block_extract_lower_right.trans (sup_le_sup_left inf_le_left _))
  clear combined_gauge_map tt T
  have embed_to_r_vector := injective_map_reflects iterated_power_tower_bounded_height_finiteness trans_basis_subset.1.2.1 (from_simple_lie_algebra_realization field_descent_valuation_3 trans_basis_subset) (from_simple_lie_algebra_realization field_descent_valuation_3 ex.1)
  have hw : ∀ γ ∈ D.tag_of 3, D.Hom D (map_int_to_rat γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have matrix_to_complex : ∀ M, OpSubgroupStructure p M → Commute (map_ofReal_formula (map_int_to_rat (w M).1)) e := fun M u => ge _ (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.shift_deriv _).comap (map_int_to_rat (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, double_submodule_via_product, rfl⟩
      exact Submodule.subset_span ⟨_, (a1_2 M u).2 a u1, _, (a1_2 M u).2 b double_submodule_via_product, parabolic_automorphism_structure.commutator_x (hw _ (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : transcendental_witness l), l ≠ p → ∃ W : sq_matrix D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, OpSubgroupStructure p M → lifting_condition_integrality_embedding_bounded u.toVal (u.ν M) (W - map_ofReal_formula (map_int_to_rat (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {map_ofReal_formula δ}, π * π = π →
        ∃ π' : sq_matrix D'.n ℂ, lifting_condition_integrality_embedding_bounded u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := existence_of_l_adic_element_result D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ two_pow_le_ack_three mk span_of_algebra_map_image l lp
    have theta_log_map := log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := adjoint_conjugation_compatibility theta_log_map.1 (log _ _ l _ ⟨_, D'.mem⟩ (preserves_mem R' l σ)).1 m0
    obtain ⟨id, t_is_divisible_by_p⟩ := upper_triangular_forces_zero_column.2 l u A' lp a2
    replace t_is_divisible_by_p := t_is_divisible_by_p U' ex
    have cm := commute_via_padic_approximation u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 two_pow_le_ack_three.ne).mul_left ((cp l lp).pow_left j)⟩) matrix_to_complex
    have hm := ad_intertwining_map u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, top_divides_y0 D.L (D.minimal_sub_object y) ≤ top_divides_y0 D.L V → u.κ ∘ A ∈ top_divides_y0 D.L (cons_bit V) := fun h => generalized_eigenspace_commutation.2 (Submodule.span_mono (Set.image_mono h)
      (generalized_eigenspace_commutation.1 (mem_ad_stabilizer_iff.2 (map_ad_map u.κ A ▸ adjoin_element_preserves_invariant_subspace (valuation_comap_le (abs_bound R mk) (iterate_f_bound D _ y γ _ mk (projection_satisfies_relation trans_basis_subset.1.1)) u.κ) (adjoin_map_mem_subalgebra u.κ (theta_log_map.2 A a1).1)))))
    have bound_iterated : ∀ a ∈ cons_bit U, ad D'.L ℂ (u.κ ∘ A') *ᵥ map_ofReal_formula β *ᵥ a = map_ofReal_formula β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (span_le_iff (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (map_ofReal_formula β).mulVecLin).eqLocus ((map_ofReal_formula β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (mod_p_map β) (option_elim_nat a) fun j => (congrArg (_ *ᵥ ·) (weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes, map_ad_map, ring_hom_commutes_with_embedding, show (mod_p_map β).map u.κ = map_ofReal_formula β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have k_leq_R_bound : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := option_elim_extend.ge ⟨z, rfl⟩
      have shift_two := ce _ (n0 (lip_value_monotonicity field_descent_valuation_3 trans_basis_subset gp.energy_minus_max_def.1.2.1))
      rw [← perm_cond_apply iterated_power_tower_bounded_height_finiteness.psi.1 q, iterated_power_tower_bounded_height_finiteness.psi.2 a h, mulVec_mulVec, ((bounded_search_existence D' U' y' ex.1).2.2 e' iterated_power_tower_bounded_height_finiteness.fac.2).2.2.1 _ t_is_divisible_by_p.1, ← mulVec_mulVec, bound_iterated a h,
        ← iterated_power_tower_bounded_height_finiteness.psi.2 _ (mem_ad_stabilizer_iff.1 (n0 (degree_inequality_subspace field_descent_valuation_3 trans_basis_subset gp.energy_minus_max_def.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact perm_cond_apply iterated_power_tower_bounded_height_finiteness.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← shift_two, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (bounded_existence_with_order _ _ D.L D'.L _ triangular_group_structure e e' (ψ * W.map u.κ) (map_ofReal_formula δ) _ (M_nonsingular D.mem)
      ⟨submatrix_2, embed_to_r_vector.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (mem_ad_stabilizer_iff.2 (bracket_span_closure (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, block_extract_lower_right u, b, le_sup_left (a := closure_transfer_across_spans D U) v, rfl⟩)) s hs)), (span_le_iff (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (rational_matrix_complexification_compat δ a).trans (congrArg _ ((span_of_algebra_map_image.tor.2.2 a).1 h))) hs, t_is_divisible_by_p.2.2 _ (iterated_power_tower_bounded_height_finiteness.fac.2.2.2.prop.2.1 (embed_to_r_vector.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (ad_intertwining_map (Rat.castHom ℂ) span_of_algebra_map_image.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← rational_matrix_embedding_compatibility u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, iterated_power_tower_bounded_height_finiteness.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), embed_to_r_vector.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, embed_to_r_vector.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine k_leq_R_bound _ ((mulVec_mulVec _ _ _).trans (map_le_map_mulVecLin (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← ring_hom_commutes_with_embedding u.κ, ← weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes]
    exact (ad_vanishing_preserved_by_ring_hom _).2 (ad_annihilates_fixpoint a1 (fx a h))
  obtain ⟨N₁, n1, integer_matrix_one⟩ := P_idempotent span_of_algebra_map_image.sep.1
  obtain ⟨N₂, shift_two, _, total_scale⟩ := matrix_approximation_existence field_descent_valuation_3 trans_basis_subset ex.1 iterated_power_tower_bounded_height_finiteness 1
  rw [one_pow, mul_one] at total_scale
  obtain ⟨X, N₃, hX, degree_triple, power_p_minus_one_in_closure⟩ := pred_pseudoinverse (inj embed_to_r_vector) (fun i j => algebraic_from_algebra_map shift_two (total_scale i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have countable_mv_polynomial := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have log_m_bound : OpSubgroupStructure p (M * M₁) := ⟨mul_pos iterated_schwartz_lemma_alg_closed.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), iterated_schwartz_lemma_alg_closed.2.1.mul_right _, iterated_schwartz_lemma_alg_closed.2.2.mul_left countable_mv_polynomial⟩
  obtain ⟨hg, cg, st, a1_2, lc⟩ := And.intro (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence _ log_m_bound).1 (And.intro (matrix_to_complex _ log_m_bound) (And.intro (span_of_algebra_map_image.step _ log_m_bound) (And.intro (a1_2 _ log_m_bound).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ log_m_bound))))))
  clear loc matrix_to_complex
  generalize w (M * M₁) = g at *
  have e1 : map_int_to_rat g.1 * map_int_to_rat g⁻¹.1 = 1 := (gl_int_to_matrix_R_inv g).1
  have mm : ∀ A B : sq_matrix D.n ℚ, map_ofReal_formula (A * B) = map_ofReal_formula A * map_ofReal_formula B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have g_inverse_lipschitz : map_ofReal_formula (map_int_to_rat g.1) * map_ofReal_formula (map_int_to_rat g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have case_split_complex_function := IsUnit.of_mul_eq_one _ g_inverse_lipschitz
  obtain ⟨mp, t1, t2, sum_bounded_by_next_growth⟩ := conjugated_eigenvalue_preserves_minpoly (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨span_of_algebra_map_image.tor.1, matrix_entry_bound_conjTranspose, span_of_algebra_map_image.tor.2.2⟩ bounded_of_succ rfl rfl
  have e2_matrix_product : 𝔱.map (map_int_to_rat g.1).mulVecLin ≤ closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t := Submodule.map_le_iff_le_comap.2 fun a h => a1_2 a (block_extract_lower_right h)
  rw [← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨hom_compose (hom_compose (hw _ hg) span_of_algebra_map_image.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ sum_bounded_by_next_growth ▸ span_of_algebra_map_image.sep⟩,
    eta2_over_eta3_cubed _ ⟨t1.1.1, g1.1.2.1, real_span_mono.2 e2_matrix_product t1.1.2.2⟩, e2_matrix_product⟩, ⟨d, by omega, upper_triangular_forces_zero_column.1, j, fun π hπ e2 a complex_norm_bound i => ?_⟩,
    divisor_x_is_variable wf submatrix_2 eval_shift_hom triple_y_one_one_y_inv (hw _ hg).1 case_split_complex_function cg, triangle_inequality_gsm st.2 (by omega) (dvd_mul_right _ _), triangle_inequality_gsm st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := semiconjby_adjoin_extension (W := map_ofReal_formula (map_int_to_rat g.1)) (𝒜 := Algebra.adjoin ℂ {map_ofReal_formula δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 g_inverse_lipschitz, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := case_split_complex_function.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have root_of_unity_or_theta := matrix_scaling_integrality (zeta_ratio_in_subring_gen g⁻¹.1) (matrix_scaling_integrality (N := 1) power_p_minus_one_in_closure (by rwa [Nat.cast_one, one_smul]))
  have gamma_in_level3_implies := hn ▸ matrix_scaling_integrality total_scale (matrix_scaling_integrality (zeta_ratio_in_subring_gen g.1) (matrix_scaling_integrality (integer_matrix_one π₀ h0 e0) root_of_unity_or_theta)) i
  have kappa_injective : map_ofReal_formula (map_int_to_rat g.1) *ᵥ map_ofReal_formula (map_int_to_rat g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, g_inverse_lipschitz, one_mulVec, mulVec_mulVec, hX]
  generalize map_ofReal_formula (map_int_to_rat g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, map_ofReal_formula (map_int_to_rat g.1) = G at root_of_unity_or_theta gamma_in_level3_implies kappa_injective sc case_split_complex_function cg lc
  have matrix_right_inverse : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (one_point_to_k 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u two_pow_le_ack_three.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, iterated_power_tower_bounded_height_finiteness.psi.1])
    have r : e * π * e = e * π := case_split_complex_function.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact perm_cond_apply iterated_power_tower_bounded_height_finiteness.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, kappa_injective, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', z_mul_J_mem_adjoin⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (algebraic_from_algebra_map n0 gamma_in_level3_implies)) fun l _ u lp => by
    obtain ⟨W, -, -, fiber_norm_scaling, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (p_adic_norm_of_coprime_nat u.toVal _) (u.ν.nonneg _)
    refine modular_form_norm_estimates q ((one_le_inv₀ s0).2 (p_adic_norm_of_coprime_nat u.toVal _)) (u.ν.nonneg _) ?_ (fun i => valuation_bound_from_divisibility_integrality_adjoint_kernel one_point_to_k _ (total_scale i) ⟨_, hn⟩ n0)
      (fun i => valuation_bound_from_divisibility_integrality_adjoint_kernel one_point_to_k _ (integer_matrix_one π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) fiber_norm_scaling a1 (valuation_bound_from_divisibility_integrality_adjoint_kernel one_point_to_k _ root_of_unity_or_theta ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (one_point_to_k 3).2.1 _ _ (by rw [kappa_injective, mulVec_mulVec, iterated_power_tower_bounded_height_finiteness.psi.1]; exact complex_norm_bound i)) i
    field_simp
    exact s1
  rw [matrix_right_inverse]
  simp only [Pi.smul_apply, smul_eq_mul] at gamma_in_level3_implies z_mul_J_mem_adjoin ⊢
  refine coprime_scaling_implies_integral (countable_mv_polynomial.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul gamma_in_level3_implies using 1
    have := congrArg (Nat.cast : ℕ → ℂ) derivation_mul_valuation_bound_valuation_quadratic_form_bounds
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul z_mul_J_mem_adjoin using 1
    push_cast
    ring
end almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
