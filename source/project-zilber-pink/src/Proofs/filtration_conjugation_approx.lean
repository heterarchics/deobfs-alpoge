import Proofs.valuation_subring_galois
import Proofs.adjoint_action_invariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate map_int_to_rat le_pow_base_bound transpose_2 tower_10_pow_100)
open transfer_structure_congruence (congruent_mod_N_iff_map_zmod congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton)
open filtration_structure_module_map_teichmuller_2.K (set_antitone_in_M)
variable {D : data_bundle_almost_complex_lattice_automorphic} {n M N Q R p j : ℕ} {γ β : gl_int D.n} {v : transcendental_witness p} {V : ValuationSubring ℂ} {U U' : sq_matrix D.n ℤ}

def main_hypothesis_structure_hypothesis_chains_and_bounded_existence (N : ℕ) (U : sq_matrix D.n ℤ) : Prop := ∀ z : sq_matrix D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → congruent_mod_n N (U * z) (z * U)
theorem algebraic_entries_approximation {z : sq_matrix D.n ℂ} (a : ∀ i j, IsAlgebraic ℚ (z i j)) (c : galois_descent_framework.adjoint_action_invariant_subspace.is_idempotent_adjoint_compatible D z) :
    holds_for_all_large_primes_def fun _ V => ∀ N (U : sq_matrix D.n ℤ), main_hypothesis_structure_hypothesis_chains_and_bounded_existence N U → ∀ i j, (to_rat_alg_hom (int_to_rat_matrix_ring_hom U) * z - z * to_rat_alg_hom (int_to_rat_matrix_ring_hom U) : sq_matrix D.n ℂ) i j ∈ p_adic_valuation_bound_spectral_decomposition_core V N := by
  let W := Submodule.span ℚ (Set.range fun q : _ × _ => z q.1 q.2)
  have : FiniteDimensional ℚ W := .span_of_finite ℚ (Set.finite_range _)
  let b := Module.finBasis ℚ W
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  choose d w _ d0 hw _ using fun k => transfer_structure_congruence.exists_common_denominator_for_two_matrices (z.map (φ k)) (z.map (φ k))
  have d1 : ∀ k, (d k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (d0 k).ne'
  have e : z = ∑ k, ((b k).1 / d k) • to_rat_alg_hom (int_to_rat_matrix_ring_hom (w k)) := Matrix.ext fun i j => by
    have := congrArg Subtype.val (b.sum_repr ⟨z i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    rw [Matrix.sum_apply]
    refine this.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [show int_to_rat_matrix_ring_hom (w k) = _ from hw k, ← b.coord_apply, ← show φ k (z i j) = _ from LinearMap.congr_fun (hφ k) ⟨z i j, _⟩]
    simp [Rat.smul_def]; field_simp [d1 k]
  have matrix_to_complex : ∀ k x, w k * ad D.L ℤ x = ad D.L ℤ x * w k := fun k x => filtration_structure_module_map_teichmuller_2.K.norm_injective (show int_to_rat_matrix_ring_hom _ = int_to_rat_matrix_ring_hom _ by
    have := c (Int.cast ∘ x)
    rw [show ad D.L ℂ (Int.cast ∘ x) = (ad D.L ℤ x).map Int.cast from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]] at this
    rw [map_mul, map_mul, show int_to_rat_matrix_ring_hom (w k) = _ from hw k, smul_mul_assoc, mul_smul_comm]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    have := congrArg (fun A => φ k (A i j)) this
    simp only [mul_apply, map_apply, mul_comm (z _ _), ← zsmul_eq_mul, map_sum, map_zsmul] at this
    simpa [mul_apply, mul_comm] using this.symm)
  refine predicate_implication_power_series_valuation_galois (finite_intersection_preserves_property fun k => ab_membership_in_valuations (c := (b k).1 / d k) (mem_algebraicClosure_iff.1 (div_mem ((Submodule.span_le
    (p := algebraic_closure_Q_in_C.toSubalgebra.toSubmodule)).2 (by rintro _ ⟨q, rfl⟩; exact mem_algebraicClosure_iff.2 (a _ _)) (b k).2)
      (natCast_mem _ _)))) fun p V _ _ h N U k i j => ?_
  rw [e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact frechet_deriv_mul (h t) (congruent_iff_valuation_diff (k _ (matrix_to_complex t)) i j)
def main_structure_valuation_subgroup_factorization (V : ValuationSubring ℂ) (N : ℕ) (U : sq_matrix D.n ℤ) : Prop := ∀ x, (∀ i, x i ∈ V) → power_bound_property D x → ∃ x', (∀ i, x' i ∈ V) ∧ power_bound_property D x' ∧
  ∀ i, (to_rat_alg_hom (int_to_rat_matrix_ring_hom U) *ᵥ x - x') i ∈ p_adic_valuation_bound_spectral_decomposition_core V N
theorem monotone_sub (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (D : data_bundle_almost_complex_lattice_automorphic) : holds_for_all_large_primes_def fun _ V => ∀ N (U : sq_matrix D.n ℤ), main_hypothesis_structure_hypothesis_chains_and_bounded_existence N U → main_structure_valuation_subgroup_factorization V N U := by
  obtain ⟨e, i_e_anticommutation, al, -⟩ := term_soudpy D
  have ce := (galois_descent_framework.adjoint_action_invariant_subspace.e_is i_e_anticommutation).map Complex.ofRealHom
  replace al : ∀ i j, IsAlgebraic ℚ (e.map Complex.ofRealHom i j) := fun i j => (al i j).algebraMap
  refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (algebraic_entries_approximation al ce) (finite_intersection_preserves_property fun q : _ × _ => ab_membership_in_valuations (al q.1 q.2))) fun p V _ _ ⟨a, b⟩ N U c x witt_index_inl derivation_vanishes_on_k0 => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.ad_trivial_kernel D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ unit_conjugate (e.col k)) (g := 0) ?_ i
    rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ← mulVec_single_one]
    have := (i_e_anticommutation.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact derivation_vanishes_on_k0 y h
    | zero => rw [show unit_conjugate (0 : vec_2 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
    | add s t _ _ h h' => rw [show unit_conjugate (s + t) = unit_conjugate s + unit_conjugate t from funext fun _ => Complex.ofReal_add _ _, L.ad_additive_adjoint_structure_constants, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show unit_conjugate (s • t) = (s : ℂ) • unit_conjugate t from funext fun _ => Complex.ofReal_mul _ _, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, h, smul_zero])
  have coordinate_condition_implies_unit_variable := matrix_vec_mul_preserves_V (int_matrix_cast_to_complex_in_V U) witt_index_inl
  refine ⟨to_rat_alg_hom (int_to_rat_matrix_ring_hom U) *ᵥ x - e.map Complex.ofRealHom *ᵥ to_rat_alg_hom (int_to_rat_matrix_ring_hom U) *ᵥ x, fun i => sub_mem (coordinate_condition_implies_unit_variable i) (matrix_vec_mul_preserves_V (fun i k => b (i, k)) coordinate_condition_implies_unit_variable i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), data_bundle_almost_complex_lattice_automorphic.embed_right_real, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ unit_conjugate y = unit_conjugate y from
      (L.mat_vec_mul_commutes_real_embedding e y).symm.trans (congrArg unit_conjugate (i_e_anticommutation.1 y h)), sub_self]
  · have := neg_mem (matrix_vec_mul_V_entries_scaled_module (a N U c) witt_index_inl i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (to_rat_alg_hom (int_to_rat_matrix_ring_hom U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem approximation_preserved_under_scaling (c : main_structure_valuation_subgroup_factorization v.V (p ^ j) U) (A : sq_matrix D.n ℤ) (h : bounded_prime_predicate v D j (int_to_rat_matrix_ring_hom γ.1) 1) : bounded_prime_predicate v D j (int_to_rat_matrix_ring_hom (A * γ.1 * U)) (int_to_rat_matrix_ring_hom (A * U)) :=
  mask_eq_zero_iff.2 fun x witt_index_inl derivation_vanishes_on_k0 => by
    obtain ⟨x', a, b, e⟩ := c x witt_index_inl derivation_vanishes_on_k0
    have := matrix_vec_mul_preserves_scaled_module (int_matrix_cast_to_complex_in_V A) fun i => add_mem (sub_mem (matrix_vec_mul_preserves_scaled_module (int_matrix_cast_to_complex_in_V γ.1) e i) (e i)) (equiv_congruence_to_identity_mod_p_j.1 h x' a b i)
    convert this using 3
    simp only [map_mul, ← mulVec_mulVec, ← mulVec_sub]
    congr 1; ext i; simp only [mulVec_sub, Pi.sub_apply]; ring
theorem approximation_relation_transitive {α β δ : sq_matrix D.n ℚ} (a : bounded_prime_predicate v D j α β) (b : bounded_prime_predicate v D j β δ) : bounded_prime_predicate v D j α δ := mask_eq_zero_iff.2 fun x m c i => by
  simpa using add_mem (mask_eq_zero_iff.1 a x m c i) (mask_eq_zero_iff.1 b x m c i)
abbrev int_to_real_matrix_map (N : ℕ) : sq_matrix n ℤ →+* sq_matrix n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem congruent_mod_n_iff_zmod_eq {A B : sq_matrix n ℤ} : congruent_mod_n N A B ↔ int_to_real_matrix_map N A = int_to_real_matrix_map N B := congruent_mod_N_iff_map_zmod
theorem rel_mul_right {A B U U' : sq_matrix n ℤ} (i : congruent_mod_n N (U * U') 1) (c : congruent_mod_n N (U * A) (B * U)) : congruent_mod_n N B (U * A * U') := by
  rw [congruent_mod_n_iff_zmod_eq] at *
  rw [map_mul, c, ← map_mul, mul_assoc, map_mul, i, map_one, mul_one]
theorem conjugation_mod_N_symmetric {A B U U' : sq_matrix n ℤ} (i : congruent_mod_n N (U * U') 1) (i' : congruent_mod_n N (U' * U) 1) (c : congruent_mod_n N (U * A) (B * U)) : congruent_mod_n N (U' * B) (A * U') := by
  have := rel_mul_right i c
  rw [congruent_mod_n_iff_zmod_eq] at *
  rw [map_mul, this, ← map_mul, mul_assoc, ← mul_assoc U', map_mul, i', map_one, one_mul]
theorem relation_group_action_transfer {A B U U' : sq_matrix n ℤ} (i : congruent_mod_n N (U * U') 1) (c : congruent_mod_n N (U * A) (B * U)) (a : congruent_mod_n N A 1) : congruent_mod_n N B 1 :=
  relation_M_transitive (rel_mul_right i c) (relation_M_transitive (by simpa using approx_cong_mul (approx_cong_mul (congruent_mod_N_refl (A := U)) a) (congruent_mod_N_refl (A := U'))) i)
theorem membership_transfer_mod_N (d : N * p ^ j ∣ R) (i : congruent_mod_n R (U * U') 1) (c : congruent_mod_n R (U * γ.1) (β.1 * U)) (k : main_structure_valuation_subgroup_factorization v.V (p ^ j) U') (b : β ∈ D.tag_of M)
    (a : γ ∈ tower_10_pow_100 v D N j) : β ∈ tower_10_pow_100 v D N j :=
  have d₁ := (Dvd.intro _ rfl).trans d; have d₂ := (Dvd.intro_left _ rfl).trans d
  ⟨coprime_with_N_implies_in_set b (relation_group_action_transfer (approx_cong_of_dvd d₁ i) (approx_cong_of_dvd d₁ c) (unit_in_set_implies_coprime a.1)),
    approximation_relation_transitive (congruent_int_matrices_satisfy_relation (approx_cong_of_dvd d₂ (rel_mul_right i c))) (approximation_relation_transitive (approximation_preserved_under_scaling k U a.2) (map_one int_to_rat_matrix_ring_hom ▸ congruent_int_matrices_satisfy_relation (approx_cong_of_dvd d₂ i)))⟩

variable {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {C : D.galois_descent_data_approximation_admissibility} {g g' : T.G} {A : Subgroup T.G} {f : T.R} {σ : ℂ ≃+* ℂ} {y y' : vec_2 D.n ℝ}
  {u : ℕ → sq_matrix D.n ℤ} {Ψ : T.R ≃+* T.R}
theorem existence_conjugate_mod_R (k : C.is_Galois_equivariant_pair σ y y' u) (pair_relation_def : 0 < R) (block_matrix_type : 3 ∣ M) (d : M ∣ R) (h : γ ∈ D.tag_of M) :
    ∃ β ∈ D.tag_of M, congruent_mod_n R (u R * γ.1) (β.1 * u R) := by
  obtain ⟨⟨u', wf, -⟩, w, l, -⟩ := zero_ring_subsingleton D (transfer_from_class C) σ y y' u k
  obtain ⟨z, v, n, c⟩ := (transfer_from_class C).tot R σ y y' u pair_relation_def (block_matrix_type.trans d) k _ (C.wf _ _ _ _ (l γ (set_antitone_in_M block_matrix_type h)).2).1
  obtain ⟨β, b, -, e⟩ := w γ (set_antitone_in_M block_matrix_type h) z v n
  have := relation_M_transitive (approx_cong_mul (relation_M_symmetric c) congruent_mod_N_refl) (e R pair_relation_def)
  exact ⟨β, coprime_with_N_implies_in_set b (relation_group_action_transfer (approx_cong_of_dvd d (wf.inv R pair_relation_def).2) (approx_cong_of_dvd d this) (unit_in_set_implies_coprime h)), this⟩
theorem mem_open_map_mul (h_mu_property : axiom_set_for_main_theorem) (is : Is o 1 C M m) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (k : C.is_Galois_equivariant_pair σ y y' u) (a : group_action_on_matroid C o m M σ u Ψ) (q : 0 < Q)
    (hA : ∀ g, ∀ γ ∈ D.tag_of Q, o.mat g = map_int_to_rat γ.1 → g ∈ A) (le : A ≤ m.Γ) (hγ : γ ∈ D.tag_of M) (hβ : β ∈ D.tag_of M) (e : o.mat g = parameterized_level_map γ)
    (e' : o.mat g' = parameterized_level_map β) (c : congruent_mod_n (M * Q) (u (M * Q) * γ.1) (β.1 * u (M * Q))) (r : f ∈ T.span_implies A) (r' : T.ρ g f ∈ T.span_implies A) :
    Ψ (T.ρ g f) = T.ρ g' (Ψ f) := by
  have mv := a.2.2 Q A q hA
  have twisted_eval_hom : ∀ (t : ℂˣ) x i, T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := fun t x i => (m.integer_matrix_one i t x).trans (by rw [pow_one])
  have twist_unit : ∀ {x x'}, T.projector_pair_structure σ Ψ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => z_in_gamma_invariant m i g (le a), a.2.1]
  have kappa_injective : ∀ x x' w, C.is_Galois_equivariant_pair σ (o.pr x) (o.pr x') w → congruent_mod_n (M * Q) (w (M * Q)) (u (M * Q)) →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.projector_pair_structure σ Ψ A x x' := fun x x' w a b e => by
    obtain ⟨s, q⟩ := mv x x' w a b
    obtain ⟨I, n, -⟩ := m.derivative_injectivity x'
    obtain rfl : s = 1 := Units.ext ((mul_eq_right₀ (left_ne_zero_of_mul (map_mul (T.ev x') _ _ ▸ n))).1
      ((twisted_eval_hom s x' _).symm.trans ((twist_unit q _).trans (e _).symm)))
    rwa [one_smul] at q
  have eg : ∀ g ∈ m.Γ, ∀ x i, T.ev (g • x) (m.z i) = T.ev x (m.z i) := fun g a x i => by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g (m.z i) x, z_in_gamma_invariant m i g a]
  refine sub_eq_zero.1 ((h_mu_property T).1 _ fun x' => ?_)
  obtain ⟨x', rfl⟩ := MulAction.surjective g' x'
  obtain ⟨_, w, n, b⟩ := transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.pair_surjectivity_mod zero_ring_subsingleton (T := transfer_from_class C) k (Nat.mul_pos M0 q) (block_matrix_type.mul_right _) _ (o.im.1.le ⟨x', rfl⟩)
  obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' w n b
  have integer_matrix_one : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [twisted_eval_hom, ← twist_unit q i]
  rw [(o.im.2 x _).2 ⟨Units.map σ.symm.toMonoidHom s⁻¹, rfl⟩] at n
  generalize Units.map σ.symm.toMonoidHom s⁻¹ • x = x at n integer_matrix_one
  rw [map_sub, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action, kappa_injective _ _ w n b integer_matrix_one f r, kappa_injective (g • x) _ _ (by
    rw [action_compatibility_filtration_conjugation_approximation e, action_compatibility_filtration_conjugation_approximation e']; exact scaling_preserves_relation_representation_galois_scaled_hom ((zero_ring_subsingleton _ (transfer_from_class C) _ _ _ _ n).2.2.1 γ (set_antitone_in_M block_matrix_type hγ)).2 (set_antitone_in_M block_matrix_type hβ)) (by
      rw [congruent_mod_n_iff_zmod_eq] at b c ⊢
      rw [map_mul, map_mul, b, ← mul_assoc, ← map_mul, ← c, ← map_mul, mul_assoc, γ.mul_inv, mul_one]) (fun i => by
    rw [eg _ ((indicator_nnreal_module_map_teichmuller is).2 ⟨_, hγ, e⟩), eg _ ((indicator_nnreal_module_map_teichmuller is).2 ⟨_, hβ, e'⟩), integer_matrix_one]) _ r', T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action, sub_self]

theorem main_result_filtration_conjugation_approximation (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (h_mu_property : axiom_set_for_main_theorem) (theta_log_map : m_def_3) : m_def_9 := fun D C M T o m M0 block_matrix_type is => by
  refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (monotone_sub term_soudpy D) (theta_log_map D C M T o m M0 block_matrix_type is).2.1) fun p V hp _ ⟨cm, theta_log_map⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', lambda_slope, -⟩ := theta_log_map lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ y y' u k).1
  have triangular_action_conditions := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have Q_nonneg_diagonal : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 triangular_action_conditions
  have pair_relation_def := Nat.mul_pos M0 Q_nonneg_diagonal
  have wronskian_growth_bound : ∀ {σ y y' u} R, C.is_Galois_equivariant_pair σ y y' u → 0 < R → p ^ j ∣ R → main_structure_valuation_subgroup_factorization V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => approx_cong_of_dvd d (poly_size_bound D C _ _ _ _ k z c R r)
  have period_domain_implies_product_expansion := fun {γ β g g' f} => mem_open_map_mul (γ := γ) (β := β) (g := g) (g' := g') (f := f) h_mu_property is M0 block_matrix_type k a Q_nonneg_diagonal
    (fun g γ h e => (l g).2 ⟨γ, congruence_subset h, e⟩) lambda_slope.2.1
  have fx : ∀ f, Ψ f ∈ T.span_implies A ↔ f ∈ T.span_implies A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (indicator_nnreal_module_map_teichmuller is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (indicator_nnreal_module_map_teichmuller is).1 hg'
    obtain ⟨β, hβ, c⟩ := existence_conjugate_mod_R k pair_relation_def block_matrix_type (Dvd.intro _ rfl) hγ
    obtain ⟨b, prime_bound⟩ := surjectivity_onto_congruence o hβ
    have f_preserves_bound := mul_mem (inv_mem hg') ((indicator_nnreal_module_map_teichmuller is).2 ⟨β, hβ, prime_bound⟩)
    obtain ⟨s, sc_from_ack_two, w⟩ := inst_mem_setOf (g := g'⁻¹ * b) lambda_slope.1 lambda_slope.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [rho_mul_graded_algebra_evaluation_complex, ← period_domain_implies_product_expansion hγ hβ e prime_bound c r fun s a => by
        rw [← rho_mul_graded_algebra_evaluation_complex, show s * g = g * (g⁻¹ * s * g) by group, rho_mul_graded_algebra_evaluation_complex, r (g⁻¹ * s * g) (lambda_slope.2.2.conj_mem' ⟨s, lambda_slope.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← rho_mul_graded_algebra_evaluation_complex, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (lambda_slope.2.1 sc_from_ack_two)) f_preserves_bound) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace sc_from_ack_two := (membership_equiv_congruence_level (γ := t) l (by rw [map_mul, prime_bound, hom_of_inverse_matrix, e', ← hom_of_inverse_matrix, ← map_mul, inv_mul_cancel_left])).1 sc_from_ack_two
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.galois_equivariant_pair_implies_approx_sequence _ _ pair_relation_def d).1
    replace c := relation_M_transitive (approx_cong_mul co congruent_mod_N_refl) (relation_M_transitive (approx_cong_of_dvd d c) (approx_cong_mul congruent_mod_N_refl (relation_M_symmetric co)))
    rw [e, e', show map_int_to_rat _ * parameterized_level_map γ = int_to_rat_matrix_ring_hom _ from (map_mul int_to_rat_matrix_ring_hom _ _).symm, show parameterized_level_map γ' * map_int_to_rat _ = int_to_rat_matrix_ring_hom _ from (map_mul int_to_rat_matrix_ring_hom _ _).symm]
    refine ⟨?_, approximation_relation_transitive (congruent_int_matrices_satisfy_relation (approx_cong_of_dvd (Dvd.intro_left _ rfl) c)) (approximation_preserved_under_scaling (wronskian_growth_bound _ k triangular_action_conditions (Dvd.intro_left _ rfl)) γ'.1 sc_from_ack_two.2)⟩
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using relation_M_transitive (approx_cong_of_dvd (Dvd.intro _ rfl) c) (approx_cong_mul (approx_cong_mul (congruent_mod_N_refl (A := γ'.1))
      (approx_cong_of_dvd (Dvd.intro_left _ rfl) (unit_in_set_implies_coprime sc_from_ack_two.1))) congruent_mod_N_refl)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.cocycle_ray_open f
    obtain ⟨A₂, o₂, f₂⟩ := T.cocycle_ray_open (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q Q_nonneg_diagonal
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := set_antitone_in_M (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := existence_conjugate_mod_R k (Nat.mul_pos M0 q') block_matrix_type (Dvd.intro _ rfl) hM
    obtain ⟨b, prime_bound⟩ := surjectivity_onto_congruence o hβ
    exact Ψ.injective ((mem_open_map_mul h_mu_property is M0 block_matrix_type k a q' (fun g γ h => hQ g γ (set_antitone_in_M (Dvd.intro _ rfl) h)) inf_le_left hM hβ e prime_bound c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, membership_transfer_mod_N d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (wronskian_growth_bound _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, prime_bound⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := set_antitone_in_M (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := existence_conjugate_mod_R k' pair_relation_def block_matrix_type (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := surjectivity_onto_congruence o hγ
    have := r g ((l g).2 ⟨γ, membership_transfer_mod_N (Dvd.intro_left _ rfl) (wf.inv _ pair_relation_def).1 c (wronskian_growth_bound _ k pair_relation_def ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← period_domain_implies_product_expansion hγ hM eg e (conjugation_mod_N_symmetric (wf.inv _ pair_relation_def).1 (wf.inv _ pair_relation_def).2 c) r (this.symm ▸ r), this]
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
