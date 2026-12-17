import Proofs.scaled_hom_stabilizer
import Proofs.directional_derivative_analytic
import Proofs.gauss_sum_transcendence_2
import Proofs.polynomial_growth_closure_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 norm_injective)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat map_matrix_adjoint_commutes congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton set_antitone_in_M)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data growth_param_conditions le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index multiplicative_submultiplicative)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N j n : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, transcendental_witness p → Prop}
theorem predicate_implication_power_series_valuation_galois (h : holds_for_all_large_primes_def P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : holds_for_all_large_primes_def Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem ab_iff_val_membership (h : holds_for_all_large_primes_def P) : contraction_like_map fun p v => P p v.V := predicate_implication_power_series_valuation_galois h fun _ _ _ _ a _ => a
theorem ab_monotone_implication (h : contraction_like_map R) (k : ∀ p v, p.Prime → R p v → R' p v) : contraction_like_map R' := predicate_implication_power_series_valuation_galois h fun p _ a _ b l => k p _ a (b l)
theorem dense_intersection (h : contraction_like_map R) (k : contraction_like_map R') : contraction_like_map fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem ab_bindall {ι : Type} [Finite ι] {R : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, contraction_like_map (R i)) : contraction_like_map fun p v => ∀ i, R i p v := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem dense_coprime_condition (h : 0 < N) : contraction_like_map fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem valuation_of_prime_coprime (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_nat_eq_one_when_coprime v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem dense_algebraic_membership {c : ℂ} (h : IsAlgebraic ℚ c) : contraction_like_map fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ab_monotone_implication (dense_coprime_condition (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_of_prime_coprime a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem unit_predicate_implies_finite_dim_field_lift (h : contraction_like_map R) : group_action_analytic_solution R := ⟨⊥, inferInstance, ab_monotone_implication h fun _ _ _ a _ => a⟩
theorem isUnit'_monotone (h : group_action_analytic_solution R) (k : ∀ p v, p.Prime → R p v → R' p v) : group_action_analytic_solution R' :=
  h.imp fun _ a => ⟨a.1, ab_monotone_implication a.2 fun p v b c s => k p v b (c s)⟩
theorem isUnit'_conj (h : group_action_analytic_solution R) (k : group_action_analytic_solution R') : group_action_analytic_solution fun p v => R p v ∧ R' p v := by
  obtain ⟨K, _, a⟩ := h
  obtain ⟨L, _, b⟩ := k
  exact ⟨K ⊔ L, inferInstance, ab_monotone_implication (dense_intersection a b) fun p v _ c s =>
    ⟨c.1 fun x t => s x (le_sup_left (b := L) t), c.2 fun x t => s x (le_sup_right (a := K) t)⟩⟩
theorem finite_dim_number_field_valuation (K : filtration_structure_filtration_weight_decomposition) [f : FiniteDimensional ℚ K] : group_action_analytic_solution fun p v => weight_data_structure_analytic_structural_axioms K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
end

section
variable {l : ℕ} {α β γ : sq_matrix n ℚ} {A B : sq_matrix n ℤ}
def product_dimension_structure (l : ℕ) (α : sq_matrix n ℚ) : Prop := ∃ (k : ℕ) (A : sq_matrix n ℤ), map_int_to_rat A = (l : ℚ) ^ k • α
theorem denominator_clearing_of_int (A : sq_matrix n ℤ) : product_dimension_structure l (map_int_to_rat A) := ⟨0, A, by simp⟩
theorem l_power_denominator_clearing {α : sq_matrix D.n ℚ} (h : multiplier_structure D D (l ^ j) α) : product_dimension_structure l α := ⟨j, by simpa using scaled_hom_integer_matrix_exists h⟩
theorem eqv_is_reflexive : Eqv l M α α := ⟨0, 0, by simp⟩
theorem equiv_symm_inner_product_convergence (h : Eqv l M α β) : Eqv l M β α := let ⟨k, A, e⟩ := h
  ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (Matrix.map_neg _ Int.cast_neg A).symm⟩
theorem equiv_trans_inner_product_convergence (h : Eqv l M α β) (h' : Eqv l M β γ) : Eqv l M α γ := let ⟨k, A, e⟩ := h; let ⟨k', B, e'⟩ := h'
  ⟨k + k', (l : ℤ) ^ k' • A + (l : ℤ) ^ k • B, Matrix.ext fun i j => by
    have a := congrFun₂ e i j
    have b := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at a b ⊢
    push_cast
    linear_combination l ^ k' * a + l ^ k * b⟩
theorem eqv_mul_compat_representation_galois_scaled_hom {δ δ' : sq_matrix n ℚ} (a : product_dimension_structure l δ) (b : product_dimension_structure l δ') (h : Eqv l M α β) : Eqv l M (δ * α * δ') (δ * β * δ') :=
  let ⟨k, A, e⟩ := h; let ⟨i, B, f⟩ := a; let ⟨i', B', f'⟩ := b
  ⟨i + k + i', B * A * B', by
    change _ = (M : ℚ) • map_int_to_rat _
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, ← smul_mul_assoc, ← mul_smul_comm, show (M : ℚ) • map_int_to_rat A = _ from e.symm, f, f', smul_mul_smul_comm,
      smul_mul_smul_comm, pow_add, pow_add, mul_sub, sub_mul]⟩
theorem norm_one_integral_extension_automorphism : map_int_to_rat (1 : sq_matrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem eqv_mul_left {δ : sq_matrix n ℚ} (a : product_dimension_structure l δ) (h : Eqv l M α β) : Eqv l M (δ * α) (δ * β) := by
  simpa only [norm_one_integral_extension_automorphism, mul_one] using eqv_mul_compat_representation_galois_scaled_hom a (denominator_clearing_of_int 1) h
theorem eqv_mul_right {δ : sq_matrix n ℚ} (a : product_dimension_structure l δ) (h : Eqv l M α β) : Eqv l M (α * δ) (β * δ) := by
  simpa only [norm_one_integral_extension_automorphism, one_mul] using eqv_mul_compat_representation_galois_scaled_hom (denominator_clearing_of_int 1) a h
theorem eqv_of_dvd (c : M ∣ N) (h : Eqv l N α β) : Eqv l M α β := let ⟨k, A, e⟩ := h; let ⟨c, f⟩ := c
  ⟨k, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [f, frobenius_lift_framework.map_int_to_rat, map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩
theorem mod_four_characterization (h : congruent_mod_n M A B) : ∃ W, map_int_to_rat A - map_int_to_rat B = (M : ℚ) • map_int_to_rat W := by
  choose w e using h
  exact ⟨of w, Matrix.ext fun i j => by simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)⟩
theorem equiv_implies_eqv (h : congruent_mod_n M A B) : Eqv l M (map_int_to_rat A) (map_int_to_rat B) := let ⟨W, e⟩ := mod_four_characterization h; ⟨0, W, by rw [pow_zero, one_smul]; exact e⟩
theorem eqv_implies_divisibility (c : M.Coprime l) (h : Eqv l M (map_int_to_rat A) (map_int_to_rat B)) : congruent_mod_n M A B := fun i j => let ⟨k, W, e⟩ := h
  (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨W i j, Int.cast_injective (α := ℚ) (by simpa using congrFun₂ e i j)⟩
end

def evaluation_subspace (V : ValuationSubring ℂ) (n : ℕ) : Subring (sq_matrix n ℂ) := V.subtype.mapMatrix.range
theorem matrix_valuation_subring_mem_iff {A : sq_matrix n ℂ} : A ∈ evaluation_subspace V n ↔ ∀ i j, A i j ∈ V :=
  ⟨fun ⟨B, e⟩ i j => e ▸ (B i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem int_matrix_maps_into_valuation_subring (A : sq_matrix n ℤ) : le_pow_base_bound (map_int_to_rat A) ∈ evaluation_subspace V n := matrix_valuation_subring_mem_iff.2 fun i j => by simp
theorem mul_integral_extension_automorphism_4 (A B : sq_matrix n ℚ) : le_pow_base_bound (A * B) = le_pow_base_bound A * le_pow_base_bound B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem content_sub (A B : sq_matrix n ℚ) : le_pow_base_bound (A - B) = le_pow_base_bound A - le_pow_base_bound B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem one_integral_extension_automorphism : le_pow_base_bound (1 : sq_matrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem map_q_matrix_smul (c : ℕ) (A : sq_matrix n ℚ) : le_pow_base_bound ((c : ℚ) • A) = (c : ℂ) • le_pow_base_bound A := Matrix.ext fun i j => by simp
theorem coprime_rational_matrix_in_valuation_subring {α : sq_matrix D.n ℚ} (hp : p.Prime) (c : d.Coprime p) (h : multiplier_structure D D d α) : le_pow_base_bound α ∈ evaluation_subspace v.V D.n := matrix_valuation_subring_mem_iff.2 fun i j => by
  obtain ⟨A, e⟩ := scaled_hom_integer_matrix_exists h
  have := (v.V.valuation_le_one_iff _).2 (matrix_valuation_subring_mem_iff.1 (int_matrix_maps_into_valuation_subring A) i j)
  rwa [e, map_q_matrix_smul, Matrix.smul_apply, smul_eq_mul, map_mul, valuation_of_prime_coprime hp c, one_mul, v.V.valuation_le_one_iff] at this
def data_structure_height_bounds_and_theta_series_approximation (v : transcendental_witness p) (j : ℕ) (A : sq_matrix n ℂ) : Prop := ∃ W ∈ evaluation_subspace v.V n, A = (p : ℂ) ^ j • W
section
variable {A B : sq_matrix n ℂ}
theorem data_structure_height_bounds_and_theta_series_approximation.add (h : data_structure_height_bounds_and_theta_series_approximation v j A) (k : data_structure_height_bounds_and_theta_series_approximation v j B) : data_structure_height_bounds_and_theta_series_approximation v j (A + B) :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, f⟩ := k; ⟨_, add_mem a b, by rw [e, f, smul_add]⟩
theorem data_structure_height_bounds_and_theta_series_approximation.b_matrix_equality_from_gamma (h : data_structure_height_bounds_and_theta_series_approximation v j A) (k : B ∈ evaluation_subspace v.V n) : data_structure_height_bounds_and_theta_series_approximation v j (B * A) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem k a, by rw [e, mul_smul_comm]⟩
theorem data_structure_height_bounds_and_theta_series_approximation.r (h : data_structure_height_bounds_and_theta_series_approximation v j A) (k : B ∈ evaluation_subspace v.V n) : data_structure_height_bounds_and_theta_series_approximation v j (A * B) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem a k, by rw [e, smul_mul_assoc]⟩
theorem data_structure_height_bounds_and_theta_series_approximation.neg_2 (h : data_structure_height_bounds_and_theta_series_approximation v j A) : data_structure_height_bounds_and_theta_series_approximation v j (-A) := by simpa using h.b_matrix_equality_from_gamma (neg_mem (one_mem _))
theorem data_structure_height_bounds_and_theta_series_approximation.of_exists_and_bound (h : data_structure_height_bounds_and_theta_series_approximation v j A) (e : B = A) : data_structure_height_bounds_and_theta_series_approximation v j B := e ▸ h
theorem zero_matrix_p_pow_divisibility : data_structure_height_bounds_and_theta_series_approximation v j (0 : sq_matrix n ℂ) := ⟨0, zero_mem _, by simp⟩
theorem equiv_int_matrix_implies_p_pow_divisibility {A B : sq_matrix n ℤ} (h : congruent_mod_n (p ^ j) A B) : data_structure_height_bounds_and_theta_series_approximation v j (le_pow_base_bound (map_int_to_rat A) - le_pow_base_bound (map_int_to_rat B)) := let ⟨W, e⟩ := mod_four_characterization h
  ⟨_, int_matrix_maps_into_valuation_subring W, by rw [← content_sub, e, map_q_matrix_smul, Nat.cast_pow]⟩
end
def def_null_condition (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℂ) : Prop := ∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0
structure good_pair_structure_good_pair_approximation (D : data_bundle_almost_complex_lattice_automorphic) (E : sq_matrix D.n ℂ) : Prop where
  kl : ∀ x, def_null_condition D x ↔ E *ᵥ x = x
  sq : E * E = E
  hk : ∀ d α, multiplier_structure D D d α → le_pow_base_bound α * E = E * le_pow_base_bound α
def lifting_condition_teichmuller_lift_congruence (v : transcendental_witness p) (E : sq_matrix D.n ℂ) : Prop := E ∈ evaluation_subspace v.V D.n ∧ ∀ (C : D.galois_descent_data_approximation_admissibility) σ y y' u j N, C.is_Galois_equivariant_pair σ y y' u → 0 < N → p ^ j ∣ N →
  data_structure_height_bounds_and_theta_series_approximation v j (le_pow_base_bound (map_int_to_rat (u N)) * E - E * le_pow_base_bound (map_int_to_rat (u N)))
theorem ad_intertwining_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : sq_matrix D.n R} (h : parabolic_automorphism_structure D.L g) : parabolic_automorphism_structure D.L (g.map f) :=
  LinearMap.congr_fun ((Pi.basisFun S _).ext (f₁ := LinearMap.mulLeft S (g.map f) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L S)
    (f₂ := LinearMap.mulRight S (g.map f) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L S ∘ₗ (g.map f).mulVecLin) fun i => by
      have := congrArg (·.map f) (h (Pi.single i 1))
      have e : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun s => by simp [Pi.single_apply, apply_ite f]
      have e' : f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ Pi.single i 1 := funext fun s => by simp
      simp only [Matrix.map_mul, map_matrix_adjoint_commutes, e, e'] at this
      rw [Pi.basisFun_apply]; exact this)
theorem restrict_upper {ι : Type} [Finite ι] (x : ι → ℂ) (al : ∀ s, IsAlgebraic ℚ (x s)) : ∃ (k : ℕ) (b : Fin k → ℂ) (φ : Fin k → ℂ →ₗ[ℚ] ℚ),
    (∀ i, IsAlgebraic ℚ (b i)) ∧ ∀ s, x s = ∑ i, b i * φ i (x s) := by
  obtain ⟨W, f, m, l⟩ : ∃ W : Submodule ℚ ℂ, FiniteDimensional ℚ W ∧ (∀ s, x s ∈ W) ∧ ∀ y ∈ W, IsIntegral ℚ y :=
    ⟨.span ℚ (Set.range x), .span_of_finite ℚ (Set.finite_range _), fun s => Submodule.subset_span ⟨s, rfl⟩, fun y h => by
      induction h using Submodule.span_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact (al s).isIntegral
      | zero => exact isIntegral_zero
      | add _ _ _ _ a b => exact a.add b
      | smul c _ _ a => exact a.smul c⟩
  have b := Module.finBasis ℚ W
  choose φ hφ using fun i => (b.coord i).exists_extend
  refine ⟨_, fun i => b i, φ, fun i => (l _ (b i).2).isAlgebraic, fun s =>
    (congrArg W.subtype (b.sum_repr ⟨x s, m s⟩)).symm.trans ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Rat.smul_def, mul_comm, show φ i (x s) = b.repr ⟨x s, m s⟩ i from LinearMap.congr_fun (hφ i) ⟨x s, m s⟩]
  rfl
theorem c_vertex_element {e : sq_matrix D.n ℂ} (al : ∀ i j, IsAlgebraic ℚ (e i j)) (idempotent_commutes_with_a : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (Z : Fin k → sq_matrix D.n ℤ), (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i x, Z i * ad D.L ℤ x = ad D.L ℤ x * Z i) ∧ e = ∑ i, a i • le_pow_base_bound (map_int_to_rat (Z i)) := by
  obtain ⟨k, b, φ, ad_orthogonality, hb⟩ := restrict_upper (fun i : Fin D.n × Fin D.n => e i.1 i.2) fun i => al i.1 i.2
  choose d Z _ d0 one_point_weighted_sum_probabilistic_independence_bounds _ using fun i => transfer_structure_congruence.exists_common_denominator_for_two_matrices (e.map (φ i)) (e.map (φ i))
  refine ⟨k, fun i => b i / d i, Z, fun i => mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (ad_orthogonality i)) (natCast_mem _ _)),
    fun i x => norm_injective ?_, Matrix.ext fun s t => (hb (s, t)).trans ?_⟩
  · have c := idempotent_commutes_with_a fun i => x i
    rw [show ad D.L ℂ (fun i => x i) = (ad D.L ℤ x).map Int.cast from (map_matrix_adjoint_commutes D.L (Int.castRingHom ℂ) x).symm] at c
    generalize ad D.L ℤ x = A at c ⊢
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, one_point_weighted_sum_probabilistic_independence_bounds, smul_mul_assoc, mul_smul_comm]
    refine congrArg (_ • ·) (Matrix.ext fun s t => ?_)
    have u : ∀ (z : ℤ) y, φ i (z * y) = z * φ i y := fun z y => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := congrArg (φ i) (congrFun₂ c s t)
    simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm (e s _), u] at this
    simpa only [Matrix.mul_apply, map_apply, mul_comm (φ i (e s _))] using this
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_point_weighted_sum_probabilistic_independence_bounds, map_q_matrix_smul, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 i).ne')]
    rfl
theorem existence_of_commuting_projection (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ E, good_pair_structure_good_pair_approximation D E ∧ contraction_like_map fun _ v => lifting_condition_teichmuller_lift_congruence v E := by
  obtain ⟨e, i_e_anticommutation, al, cm, -⟩ := term_soudpy D
  obtain ⟨sq, idempotent_commutes_with_a, -⟩ := e2 D e i_e_anticommutation
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have e_map_i_idempotent : ∀ y, r e *ᵥ unit_conjugate y = unit_conjugate (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace idempotent_commutes_with_a : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := idempotent_commutes_with_a
  obtain ⟨k, a, Z, a1, integer_matrix_one, total_scale⟩ := c_vertex_element (e := r e) (fun i j => (al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))
    fun x => (idempotent_commutes_with_a x).1.trans (idempotent_commutes_with_a x).2.symm
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    ab_monotone_implication (ab_bindall fun i => dense_algebraic_membership (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [total_scale]; exact sum_mem fun i _ => matrix_valuation_subring_mem_iff.2 fun s t => mul_mem (h i) (matrix_valuation_subring_mem_iff.1 (int_matrix_maps_into_valuation_subring _) s t)), fun C σ y y' u j N m triangular_action_conditions c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => ad_trivial_kernel D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← i_e_anticommutation.1 y t, ← e_map_i_idempotent, ← (idempotent_commutes_with_a _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (idempotent_commutes_with_a x).2, ← mulVec_mulVec, show (Pi.single i 1 : vec_2 D.n ℂ) = unit_conjugate (Pi.single i 1) from
      funext fun s => by simp [unit_conjugate, Pi.single_apply, apply_ite], e_map_i_idempotent, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ unit_conjugate w = 0) (fun y t => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]; exact h y t)
      (by rw [show unit_conjugate 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show unit_conjugate (w + w') = unit_conjugate w + unit_conjugate w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show unit_conjugate (c • w) = (c : ℂ) • unit_conjugate w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (i_e_anticommutation.2 _).1
  · obtain ⟨β, -, -, b⟩ := scaled_hom_has_inverse h
    have := congrArg r (cm (map_to_real_x α) ⟨⟨isUnit_det_of_right_inverse ((rat_det_mul α β).symm.trans (by rw [b]; exact coe_matrix_one)),
      ad_intertwining_map (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (map_to_real_x α) = le_pow_base_bound α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, total_scale, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (data_structure_height_bounds_and_theta_series_approximation v j) (fun _ _ => data_structure_height_bounds_and_theta_series_approximation.add) zero_matrix_p_pow_divisibility fun i _ => ((equiv_int_matrix_implies_p_pow_divisibility (approx_cong_of_dvd c (relation_M_symmetric
      (poly_size_bound D C σ y y' u m _ (integer_matrix_one i) N triangular_action_conditions)))).b_matrix_equality_from_gamma (B := a i • 1) (matrix_valuation_subring_mem_iff.2 fun s t => mul_mem (h i) (matrix_valuation_subring_mem_iff.1 (one_mem _) s t))).of_exists_and_bound ?_
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
variable {E : sq_matrix D.n ℂ} (P : good_pair_structure_good_pair_approximation D E) (i : lifting_condition_teichmuller_lift_congruence v E) {α β γ : sq_matrix D.n ℚ} {A B U : sq_matrix D.n ℤ}
include P i
theorem mask_eq_zero_iff : bounded_prime_predicate v D j α β ↔ data_structure_height_bounds_and_theta_series_approximation v j ((le_pow_base_bound α - le_pow_base_bound β) * E) := by
  rw [← content_sub]
  refine ⟨fun h => ?_, fun ⟨W, a, e⟩ x b c s => ⟨(W *ᵥ x) s, show ∑ t, W s t * x t ∈ v.V from sum_mem fun t _ => mul_mem (matrix_valuation_subring_mem_iff.1 a s t) (b t), by
    rw [← congrArg (_ *ᵥ ·) ((P.kl x).1 c), mulVec_mulVec, e, smul_mulVec]; rfl⟩⟩
  choose w a b using fun t => h (E · t) (fun s => matrix_valuation_subring_mem_iff.1 i.1 s t) ((P.kl _).2 (funext fun s => congrFun₂ P.sq s t))
  exact ⟨of fun s t => w t s, matrix_valuation_subring_mem_iff.2 fun s t => a t s, Matrix.ext fun s t => b t s⟩
theorem equiv_symm_approximation_and_galois_equivariance (h : is_vanishing_on_set v N j α β) : is_vanishing_on_set v N j β α :=
  ⟨equiv_symm_inner_product_convergence h.1, (mask_eq_zero_iff P i).2 (((mask_eq_zero_iff P i).1 h.2).neg_2.of_exists_and_bound (by noncomm_ring))⟩
theorem equiv_trans_approximation_and_galois_equivariance (h : is_vanishing_on_set v N j α β) (k : is_vanishing_on_set v N j β γ) : is_vanishing_on_set v N j α γ :=
  ⟨equiv_trans_inner_product_convergence h.1 k.1, (mask_eq_zero_iff P i).2 ((((mask_eq_zero_iff P i).1 h.2).add ((mask_eq_zero_iff P i).1 k.2)).of_exists_and_bound (by noncomm_ring))⟩
theorem relation_from_congruence (h : congruent_mod_n (N * p ^ j) A B) : is_vanishing_on_set v N j (map_int_to_rat A) (map_int_to_rat B) :=
  ⟨equiv_implies_eqv (approx_cong_of_dvd (Dvd.intro _ rfl) h), (mask_eq_zero_iff P i).2 ((equiv_int_matrix_implies_p_pow_divisibility (approx_cong_of_dvd (Dvd.intro_left _ rfl) h)).r i.1)⟩
theorem relation_left_multiplication (U : sq_matrix D.n ℤ) (h : is_vanishing_on_set v N j α β) : is_vanishing_on_set v N j (map_int_to_rat U * α) (map_int_to_rat U * β) :=
  ⟨eqv_mul_left (denominator_clearing_of_int U) h.1, (mask_eq_zero_iff P i).2 ((((mask_eq_zero_iff P i).1 h.2).b_matrix_equality_from_gamma (int_matrix_maps_into_valuation_subring U)).of_exists_and_bound (by rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4]; noncomm_ring))⟩
theorem relation_right_group_multiplication (g : gl_int D.n) (k : g ∈ D.tag_of M) (h : is_vanishing_on_set v N j α β) : is_vanishing_on_set v N j (α * map_int_to_rat g.1) (β * map_int_to_rat g.1) :=
  ⟨eqv_mul_right (denominator_clearing_of_int _) h.1, (mask_eq_zero_iff P i).2 ((((mask_eq_zero_iff P i).1 h.2).r (int_matrix_maps_into_valuation_subring g.1)).of_exists_and_bound (by
    rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← sub_mul, mul_assoc, P.hk _ _ (set_member_has_divisor k).choose_spec, mul_assoc]))⟩
theorem relation_with_commutator_hypothesis (c : data_structure_height_bounds_and_theta_series_approximation v j (le_pow_base_bound (map_int_to_rat U) * E - E * le_pow_base_bound (map_int_to_rat U))) (h : is_vanishing_on_set v N j (map_int_to_rat A) (map_int_to_rat B)) : is_vanishing_on_set v N j (map_int_to_rat (A * U)) (map_int_to_rat (B * U)) := by
  rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2]
  exact ⟨eqv_mul_right (denominator_clearing_of_int _) h.1, (mask_eq_zero_iff P i).2 (((((mask_eq_zero_iff P i).1 h.2).r (int_matrix_maps_into_valuation_subring U)).add (c.b_matrix_equality_from_gamma (sub_mem (int_matrix_maps_into_valuation_subring A) (int_matrix_maps_into_valuation_subring B)))).of_exists_and_bound (by
    rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4]; noncomm_ring))⟩
theorem relation_at_zero_level : bounded_prime_predicate v D 0 (map_int_to_rat A) (map_int_to_rat B) := (mask_eq_zero_iff P i).2 ⟨_, mul_mem (sub_mem (int_matrix_maps_into_valuation_subring A) (int_matrix_maps_into_valuation_subring B)) i.1, by simp⟩
omit P i
theorem relation_divisor_descent (c : M ∣ N) (h : is_vanishing_on_set v N j α β) : is_vanishing_on_set v M j α β := ⟨eqv_of_dvd c h.1, h.2⟩
theorem relation_group_element_to_identity {g : gl_int D.n} (h : g ∈ tower_10_pow_100 v D N j) : is_vanishing_on_set v N j (map_int_to_rat g.1) (map_int_to_rat 1) := ⟨equiv_implies_eqv (unit_in_set_implies_coprime h.1), norm_one_integral_extension_automorphism (n := D.n) ▸ h.2⟩
theorem coprime_element_membership {g : gl_int D.n} (c : N.Coprime p) (k : g ∈ D.tag_of M) (h : is_vanishing_on_set v N j (map_int_to_rat g.1) (map_int_to_rat 1)) : g ∈ tower_10_pow_100 v D N j :=
  ⟨coprime_with_N_implies_in_set k (eqv_implies_divisibility c h.1), norm_one_integral_extension_automorphism (n := D.n) ▸ h.2⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
