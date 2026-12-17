import Proofs.spectral_approximation_predicate
import Proofs.valuation_subring_galois_descent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)
open almost_complex_lattice_automorphic.derivations_valuations_frobenius
open transfer_structure_congruence (approx_sequence ad_mul_vec_swap_right mod_p_map approx_to_adic_matrix_mul of_real_implies_complex adjoint_map_commutes one_in_subgroup integral_lift_via_coprime_denominator zmod_matrix_equiv_iff equiv_iff_rational_matrix_eq rat_matrix_det_mul rat_matrix_det_one matrix_cast_injective)

section
variable {p n : ℕ} {v : transcendental_witness p} {π : ℂ} {l m o : Type}
open NumberField in
theorem valuation_lattice_decomposition (K : filtration_structure_filtration_weight_decomposition) (f : FiniteDimensional ℚ K) : group_action_analytic_solution fun p v => ∀ j, ∀ x ∈ K, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := by
  have : NumberField K := {}
  refine isUnit'_monotone (finite_index_pi fun i => single_coeff_in_valuation_ring (a := algebraMap K ℂ (RingOfIntegers.basis K i)) (Algebra.IsAlgebraic.isAlgebraic _).algebraMap)
    fun p v hp h => ?_
  let A := (integralClosure ℤ ℂ).toSubring ⊓ K.toSubalgebra.toSubring
  have : Algebra.IsIntegral ℤ A := ⟨fun a => (isIntegral_algebraMap_iff (B := ℂ)).1 a.2.1⟩
  have r : ∀ s ∈ K, IsIntegral A s → s ∈ algebraic_conditions v := fun s m i => by
    have := congrArg (fun a : 𝓞 K => algebraMap K ℂ (algebraMap _ K a)) ((RingOfIntegers.basis K).sum_repr
      ⟨⟨s, m⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 (isIntegral_trans (A := A) _ i)⟩)
    simp only [map_sum, map_zsmul] at this
    exact (show _ = s from this) ▸ sum_mem fun i _ => zsmul_mem (h i) _
  have k : ∀ x ∈ K, x ∈ v.V → x ∈ algebraic_conditions v := fun x m m' => by
    obtain ⟨f, f_i_nonzero, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (Algebra.IsAlgebraic.isAlgebraic (⟨x, m⟩ : K)).algebraMap
    have z' := Polynomial.aeval_primPart_eq_zero f_i_nonzero z
    rw [Polynomial.aeval_eq_sum_range] at z'
    obtain ⟨s, c, u, i, j⟩ := cell_lifting_data.T.unit_avoidance_subset v.V A (fun a h => cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent h.1 _ (intCast_mem _)) m' _
      (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _) (by simpa using z') (by_contra fun n =>
        (Nat.prime_iff_prime_int.1 hp).not_unit (f.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by_contra fun d =>
          n ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun e => d (e ▸ dvd_zero _)), not_dvd_implies_valuation_eq_one hp d⟩)))
    have c' : s ∈ K := (Subring.closure_le (t := K.toSubalgebra.toSubring)).2 (Set.insert_subset m fun _ h => h.2) c
    have := mul_mem (unit_valuation_element_has_inverse_in_subring hp (r s c' i) u) (r _ (mul_mem c' m) j)
    rwa [inv_mul_cancel_left₀ fun e => by simp [e] at u] at this
  intro j
  induction j with
  | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
  | succ j ih =>
    intro x m m'
    obtain ⟨a, y, b, e⟩ := k x m m'
    obtain ⟨a', y', b', e'⟩ := ih y (by
      rw [show y = (x - a) / p by rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne_zero)]]
      exact div_mem (sub_mem m (intCast_mem _ _)) (natCast_mem _ _)) b
    exact ⟨a + p * a', y', b', by rw [e, e']; push_cast; ring⟩
theorem exists_coprime_denominator_factorization_bound_matrix_iterates (hp : p.Prime) {α : sq_matrix n ℚ} (h : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound α)) : ∃ d : ℕ, 0 < d ∧ d.Coprime p ∧ ∃ A, map_int_to_rat A = (d : ℚ) • α := by
  refine ⟨∏ s : _ × _, (α s.1 s.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, Nat.Coprime.prod_left fun s _ =>
    (hp.coprime_iff_not_dvd.2 fun ⟨c, e⟩ => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (α s.1 s.2).reduced ?_ ⟨c, e⟩)).symm, den_one_iff_int_mul.1 fun i j => ?_⟩
  · refine Int.natCast_dvd.1 (divisibility_coprime_base (v := v) hp (Eq.trans_lt (congrArg _ ?_) (submatrix_2 (mul_mem (natCast_mem _ c) (h s.1 s.2)) v.lt)))
    rw [← mul_assoc, ← Nat.cast_mul, ← e]
    change _ = _ * ((α s.1 s.2 : ℚ) : ℂ)
    exact_mod_cast (Rat.den_mul_eq_num (α s.1 s.2)).symm
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun s : _ × _ => (α s.1 s.2).den) (Finset.mem_univ (i, j))
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
    exact_mod_cast Rat.den_intCast ((α i j).num * c)
def is_integer_matrix_shimura_heights_and_zariski_topology (v : transcendental_witness p) (π : ℂ) (X : Matrix l m ℂ) : Prop := matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (π⁻¹ • X)
variable {X Y : Matrix l m ℂ}
theorem is_integer_matrix_shimura_heights_and_zariski_topology.add (h : is_integer_matrix_shimura_heights_and_zariski_topology v π X) (k : is_integer_matrix_shimura_heights_and_zariski_topology v π Y) : is_integer_matrix_shimura_heights_and_zariski_topology v π (X + Y) := by rw [is_integer_matrix_shimura_heights_and_zariski_topology, smul_add]; exact matrix_entries_in_subring_factorization_bound_matrix_iterates.add h k
theorem is_integer_matrix_shimura_heights_and_zariski_topology.sub_2 (h : is_integer_matrix_shimura_heights_and_zariski_topology v π X) (k : is_integer_matrix_shimura_heights_and_zariski_topology v π Y) : is_integer_matrix_shimura_heights_and_zariski_topology v π (X - Y) := by rw [is_integer_matrix_shimura_heights_and_zariski_topology, smul_sub]; exact matrix_entries_in_subring_factorization_bound_matrix_iterates.sub_2 h k
theorem is_integer_matrix_shimura_heights_and_zariski_topology.r [Fintype m] {A : Matrix m o ℂ} (h : is_integer_matrix_shimura_heights_and_zariski_topology v π X) (k : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring A) : is_integer_matrix_shimura_heights_and_zariski_topology v π (X * A) := by
  rw [is_integer_matrix_shimura_heights_and_zariski_topology, ← Matrix.smul_mul]; exact matrix_entries_in_subring_factorization_bound_matrix_iterates.mul h k
theorem is_integer_matrix_shimura_heights_and_zariski_topology.q [Fintype l] {A : Matrix o l ℂ} (h : is_integer_matrix_shimura_heights_and_zariski_topology v π X) (k : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring A) : is_integer_matrix_shimura_heights_and_zariski_topology v π (A * X) := by
  rw [is_integer_matrix_shimura_heights_and_zariski_topology, ← Matrix.mul_smul]; exact matrix_entries_in_subring_factorization_bound_matrix_iterates.mul k h
theorem difference_of_integer_matrices_in_valuation {N : ℕ} {A B : sq_matrix n ℤ} (h : congruent_mod_n N A B) : is_integer_matrix_shimura_heights_and_zariski_topology v N (le_pow_base_bound (map_int_to_rat A) - le_pow_base_bound (map_int_to_rat B)) := fun i j => by
  obtain ⟨c, e⟩ := h i j
  rw [show ((N : ℂ)⁻¹ • (le_pow_base_bound (map_int_to_rat A) - le_pow_base_bound (map_int_to_rat B))) i j = (N : ℂ)⁻¹ * (N * c) from congrArg ((N : ℂ)⁻¹ * ·)
    (show ((A i j : ℚ) : ℂ) - (B i j : ℚ) = _ by simpa using congrArg (Int.cast : ℤ → ℂ) e)]
  by_cases z : (N : ℂ) = 0 <;> simp [z]
theorem valuation_sum_dominant_term_factorization_bound_matrix_iterates {x y : ℂ} (h : v.V.valuation x = 1) (k : v.V.valuation y < 1) : v.V.valuation (x + y) = 1 :=
  (v.V.valuation.map_add_eq_of_lt_left (h ▸ k)).trans h
theorem unit_valuation_implies_nonzero_factorization_bound_matrix_iterates {x : ℂ} (h : v.V.valuation x = 1) : x ≠ 0 := fun e => by simp [e] at h
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {p : ℕ} {v : transcendental_witness p} {θ : sq_matrix D.n ℚ} {a : vec_2 D.n ℚ}
theorem ad_intertwining_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : sq_matrix D.n R} (h : L.parabolic_automorphism_structure D.L g) : L.parabolic_automorphism_structure D.L (g.map f) := fun x => by
  have e : ∀ i, g.map f * ad_linear_map_simultaneous_diagonalization_lie D.L S (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie D.L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (map_ad_map f _).symm)).trans
      (this.trans (congrArg (· * g.map f) ((map_ad_map f _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite f]
    · simp
  rw [ad_eq_linear_map, ad_eq_linear_map, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem hom_of_invertible_with_X_condition {θ'} (m : D.y₀ ∈ real_span_lie 𝔱) (h : L.parabolic_automorphism_structure D.L θ) (i : θ * θ' = 1) (f : ∀ a ∈ 𝔱, θ *ᵥ a = a) : D.Hom D θ := ⟨h, fun y b =>
  (isPreconnected_connectedComponentIn.image (map_to_real_x θ *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn D.mem, (real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x θ).mulVecLin .id)).2
      (fun a k => (coe_matrix_vecMul_commute θ a).trans (congrArg int_to_rat_coe (f a k))) m⟩
    (Set.forall_mem_image.2 fun _ c => (ad_intertwining_map (Rat.castHom ℝ) h).special_mu_set ((rat_det_mul ..).symm.trans ((congrArg _ i).trans coe_matrix_one))
      (connectedComponentIn_subset _ _ c)) ⟨y, b, rfl⟩⟩
theorem matrix_map_subtype (A : sq_matrix D.n ℚ) (x) : unit_conjugate (int_to_rat_coe (A *ᵥ x)) = le_pow_base_bound A *ᵥ unit_conjugate (int_to_rat_coe x) := (congrArg unit_conjugate (coe_matrix_vecMul_commute A x)).symm.trans (linear_map_norm_smul A _)
theorem action_preserves_C (x : vec_2 D.n ℚ) : le_pow_base_bound (ad D.L ℚ x) = ad D.L ℂ (unit_conjugate (int_to_rat_coe x)) := map_ad_map (Rat.castHom ℂ) x
theorem span_equals {A B : sq_matrix D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = B *ᵥ a) : ∀ x ∈ cons_bit 𝔱, le_pow_base_bound A *ᵥ x = le_pow_base_bound B *ᵥ x :=
  (Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound A).mulVecLin (le_pow_base_bound B).mulVecLin)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (matrix_map_subtype A a).symm.trans ((congrArg (fun x => unit_conjugate (int_to_rat_coe x)) (h a m)).trans (matrix_map_subtype B a)))
theorem inverse_implies_property (ρ : triangular_group_structure D 𝔱) {B} (i : B * (1 - ad D.L ℚ a) = 1) : L.parabolic_automorphism_structure D.L (B * (1 + ad D.L ℚ a)) := fun x => ext_iff_mulVec.2 fun y => by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨u, rfl⟩ : ∃ u, x = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ x, by rw [mulVec_mulVec, i', one_mulVec]⟩
  obtain ⟨w, rfl⟩ : ∃ u, y = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ y, by rw [mulVec_mulVec, i', one_mulVec]⟩
  have c : B * (1 + ad D.L ℚ a) * (1 - ad D.L ℚ a) = 1 + ad D.L ℚ a := by
    linear_combination (norm := noncomm_ring) i * (1 + ad D.L ℚ a)
  have z : ad D.L ℚ a *ᵥ ad D.L ℚ (ad D.L ℚ a *ᵥ u) *ᵥ ad D.L ℚ a *ᵥ w = 0 := funext fun k => by
    have := fixed_weight_structure.jacobi_identity_triple ρ.wt (unit_conjugate (int_to_rat_coe a)) (unit_conjugate (int_to_rat_coe u)) (unit_conjugate (int_to_rat_coe w))
    rw [← action_preserves_C, ← matrix_map_subtype, ← action_preserves_C, ← matrix_map_subtype, ← matrix_map_subtype, ← matrix_map_subtype] at this
    simpa [unit_conjugate, int_to_rat_coe] using congrFun this k
  rw [← mulVec_mulVec _ (ad D.L ℚ _), mulVec_mulVec u, mulVec_mulVec w (B * _), c, ← one_mulVec (ad D.L ℚ _ *ᵥ _), ← congrArg (· *ᵥ _) i,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ ?_
  simp only [add_mulVec, sub_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, ad_subtractive_simultaneous_diagonalization_lie, mulVec_add, mulVec_sub, z]
  simp only [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, mulVec_sub]
  abel

theorem rational_approximation_from_special_roots (first_coord_increases : one_implies_rho) : coprime_denominator_approximation := fun D 𝔱 o => by
  classical
  obtain ⟨ρ⟩ := first_coord_increases D 𝔱 o
  obtain ⟨E, E', t, i, e_poly, h_matrix_inv, exponential_bound_k_bounded_field_degree_framework, dg⟩ := eigenbasis_diagonalization ρ
  obtain ⟨P, p1, p2⟩ := transfer_structure_congruence.proj 𝔱
  obtain ⟨d₀, P', -, d0, eisenstein_e2, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_matrices P P
  let s := Set.range (fun x : _ × _ => E x.1 x.2) ∪ Set.range (fun x : _ × _ => E' x.1 x.2) ∪ Set.range fun x : _ × _ => ρ.e x.1 x.2
  have mod_p_ring_hom := (matrix_entries_in_subring_factorization_bound_matrix_iterates.mul (M := Eᵀ) (fun x y => e_poly y x) lattice_matrix_times_element_integral).mul e_poly
  refine isUnit'_monotone (isUnit'_conj (valuation_lattice_decomposition (.adjoin ℚ s) (IntermediateField.finiteDimensional_adjoin ?_)) (prime_predicate_of (dense_intersection (dense_intersection (large_prime_predicate (d₀ + 2))
    (dense_intersection (matrix_subring_condition_predicate e_poly) (matrix_subring_condition_predicate h_matrix_inv))) (dense_intersection (ab_bindall fun x => ab_bindall fun y => induction_into_subalgebra (mem_algebraicClosure_iff.2 (ρ.alg x y)))
      (dense_intersection (matrix_subring_condition_predicate (rational_matrix_maps_to_subring P)) (ab_bindall fun x => ab_bindall fun y => induction_into_subalgebra (algebraic_closure_Q_in_C.inv_mem (mod_p_ring_hom x y))))))))
        fun p v hp ⟨ap, ⟨tower_one_lower_bound, a, a'⟩, V_intersect_E_trivial, modular_pair_from_lifted_values, measurable_dependent_composition_criterion⟩ u u' j w span_of_algebra_map_image => ?_
  · rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    exacts [mem_algebraicClosure_iff'.1 (e_poly _ _), mem_algebraicClosure_iff'.1 (h_matrix_inv _ _), (ρ.alg _ _).isIntegral]
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ not_dvd_implies_valuation_eq_one hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have double_submodule_via_product : v.V.valuation 2 = 1 := un 2 two_pos (by omega)
  have triangular_action_conditions := pow_pos hp.pos (j + 1)
  have pi_ne_zero_3 : ((p ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have πs : ∀ {x}, ((p ^ (j + 1) : ℕ) : ℂ)⁻¹ * x ∈ v.V → v.V.valuation x < 1 := fun {x} h => by
    have := submatrix_2 (mul_mem (pow_mem (natCast_mem _ p) j) h) v.lt
    rwa [← mul_assoc, ← pow_succ', ← Nat.cast_pow, mul_inv_cancel_left₀ pi_ne_zero_3] at this
  replace ap := ap (j + 1)
  rw [← Nat.cast_pow] at ap
  have fin := w.c _ _ triangular_action_conditions (pow_dvd_pow p j.le_succ)
  have pj : ∀ {X : sq_matrix D.n ℂ}, is_integer_matrix_shimura_heights_and_zariski_topology v (p ^ (j + 1) : ℕ) X → is_integer_matrix_shimura_heights_and_zariski_topology v (p ^ j : ℕ) X := fun h => by
    have := h.smul (natCast_mem _ p)
    rwa [smul_smul, pow_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne_zero)] at this
  generalize p ^ (j + 1) = N at *
  have i' := mul_eq_one_comm.1 i
  have paired_weight_bracket_h_e_o := fun σ => dg _ _ (ρ.wt σ)
  have real_to_complex : ∀ x ∈ cons_bit 𝔱, le_pow_base_bound P *ᵥ x = x := fun x m => (span_equals (B := 1) (by simpa using p2) x m).trans (by rw [one_integral_extension_automorphism, one_mulVec])
  have cayley_hamilton_generalized : ∀ s' : Fin ρ.r → ℂ, (∀ σ, s' σ ∈ IntermediateField.adjoin ℚ s ∧ v.V.valuation (s' σ) = 1 ∧ v.V.valuation (s' σ + 1) = 1) →
      ∃ (d : ℕ) (θ : sq_matrix D.n ℚ) (l : Fin ρ.r → ℂ), d.Coprime p ∧ multiplier_structure D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧
        (∀ k, le_pow_base_bound θ *ᵥ ρ.e k = l k.1 ^ (1 - (k.2.1 : ℤ)) • ρ.e k) ∧ ∀ σ, (N : ℂ)⁻¹ * (l σ - s' σ) ∈ v.V := fun s' h => by
    let x := ∑ σ, ((s' σ - 1) / (s' σ + 1)) • ρ.e (σ, 1)
    choose b y m e using fun k => ap (∑ σ, _ * ρ.e (σ, 1) k) (sum_mem fun σ _ => mul_mem (div_mem (sub_mem (h σ).1 (one_mem _))
      (add_mem (h σ).1 (one_mem _))) (IntermediateField.subset_adjoin _ _ (.inr ⟨(_, k), rfl⟩))) (sum_mem fun σ _ =>
        mul_mem (mul_mem (sub_mem (mem_of_valuation_le_one_2 (h σ).2.1.le) (one_mem _)) (mem_of_valuation_le_one_2 (by simp [(h σ).2.2]))) (V_intersect_E_trivial _ _))
    have ad_orthogonality := (o.1.2.1 _).1 (p1 (cast_vec_int_to_rat b))
    obtain ⟨α, z⟩ : ∃ α : Fin ρ.r → ℂ, ∀ k, le_pow_base_bound (ad D.L ℚ (P *ᵥ cast_vec_int_to_rat b)) *ᵥ ρ.e k = (α k.1 * (1 - (k.2.1 : ℂ))) • ρ.e k :=
      ⟨fun σ => ρ.e.repr (unit_conjugate (int_to_rat_coe (P *ᵥ cast_vec_int_to_rat b))) (σ, 1), fun k => action_preserves_C _ ▸ (fixed_weight_structure.tor ρ.wt fun σ => by
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← action_preserves_C, span_equals (B := 0) (by simpa using ad_orthogonality) _ (ρ.tor σ)]; simp).2 k.1 k.2⟩
    have c : ∀ σ, (N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) ∈ v.V := fun σ => by
      have q : le_pow_base_bound P *ᵥ y = (N : ℂ)⁻¹ • (x - unit_conjugate (int_to_rat_coe (P *ᵥ cast_vec_int_to_rat b))) := by
        rw [matrix_map_subtype, ← congrArg (· - _) (real_to_complex x (sum_mem fun σ _ => Submodule.smul_mem _ _ (ρ.tor σ))), ← mulVec_sub, ← mulVec_smul]
        exact congrArg _ (funext fun k => by simp [x, e, unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat, pi_ne_zero_3])
      have := matrix_entries_in_subring_factorization_bound_matrix_iterates.ad (L := D.L) (modular_pair_from_lifted_values.fin_enum_to_poly_ring m)
      rw [q, dg (ad D.L ℂ ((N : ℂ)⁻¹ • (x - unit_conjugate (int_to_rat_coe (P *ᵥ cast_vec_int_to_rat b))))) (fun k => (N : ℂ)⁻¹ * (((s' k.1 - 1) / (s' k.1 + 1) - α k.1) * (1 - (k.2.1 : ℂ)))) (fun k => by
        simp [ad_smul_linear_bilinear_symplectic_bounds, ad_subtractive_simultaneous_diagonalization_lie, ← action_preserves_C, x, ad_finset_sum, smul_mulVec, sub_mulVec, sum_mulVec, z, ρ.wt, smul_smul, ← sub_smul, sub_mul]), diagonal_subring_membership_iff i a a'] at this
      simpa using this (t.symm (σ, 0))
    have n : ∀ σ, v.V.valuation (1 - α σ) = 1 ∧ v.V.valuation (1 + α σ) = 1 := fun σ => by
      obtain ⟨-, h1, h2⟩ := h σ
      have := unit_valuation_implies_nonzero_factorization_bound_matrix_iterates h2
      exact ⟨Eq.trans (congrArg _ (by field_simp; ring)) (valuation_sum_dominant_term_factorization_bound_matrix_iterates (x := 2 / (s' σ + 1)) (by simp [h2, double_submodule_via_product]) (πs (c σ))),
        Eq.trans (congrArg _ (by field_simp; ring)) (valuation_sum_dominant_term_factorization_bound_matrix_iterates (x := 2 * s' σ / (s' σ + 1)) (by simp [h1, h2, double_submodule_via_product])
          ((v.V.valuation.map_neg _).trans_lt (πs (c σ))))⟩
    have dt : ∀ (X : sq_matrix D.n ℚ) (l : _ → ℂ), (∀ k, v.V.valuation (l k) = 1) → (∀ k, le_pow_base_bound X *ᵥ ρ.e k = l k • ρ.e k) → X⁻¹ * X = 1 ∧
        matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound X) ∧ ∀ k, le_pow_base_bound X⁻¹ *ᵥ ρ.e k = (l k)⁻¹ • ρ.e k := fun X l h q => by
      have r : X⁻¹ * X = 1 := nonsing_inv_mul X (Ne.isUnit fun z => by
        have := (Rat.castHom ℂ).map_det X
        rw [z, map_zero, show (Rat.castHom ℂ).mapMatrix X = _ from dg _ _ q, det_mul_right_comm, i', one_mul, det_diagonal] at this
        exact Finset.prod_ne_zero_iff.2 (fun k _ => unit_valuation_implies_nonzero_factorization_bound_matrix_iterates (h _)) this.symm)
      refine ⟨r, dg _ _ q ▸ (diagonal_subring_membership_iff i a a').2 fun k => mem_of_valuation_le_one_2 (h _).le, fun k => ?_⟩
      rw [eq_inv_smul_iff₀ (unit_valuation_implies_nonzero_factorization_bound_matrix_iterates (h k)), ← mulVec_smul, ← q, mulVec_mulVec, ← mul_integral_extension_automorphism_4, r, one_integral_extension_automorphism, one_mulVec]
    obtain ⟨r, -, r'⟩ := dt (1 - ad D.L ℚ (P *ᵥ cast_vec_int_to_rat b)) (fun k => 1 - α k.1 * (1 - (k.2.1 : ℂ))) (by
      rintro ⟨σ, k⟩
      fin_cases k <;> norm_num [n]) fun k => by
        rw [show le_pow_base_bound (1 - _) = le_pow_base_bound 1 - le_pow_base_bound _ from map_sub (Rat.castHom ℂ).mapMatrix _ _, one_integral_extension_automorphism, sub_mulVec, z, sub_smul, one_mulVec, one_smul]
    have g := inverse_implies_property ρ r
    have f : ∀ a ∈ 𝔱, ((1 - ad D.L ℚ (P *ᵥ cast_vec_int_to_rat b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ cast_vec_int_to_rat b))) *ᵥ a = a := fun a m => by
      simpa only [← mulVec_mulVec, add_mulVec, sub_mulVec, ad_orthogonality a m, add_zero, sub_zero, one_mulVec] using congrArg (· *ᵥ a) r
    have q : ∀ k, le_pow_base_bound ((1 - ad D.L ℚ (P *ᵥ cast_vec_int_to_rat b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ cast_vec_int_to_rat b))) *ᵥ ρ.e k =
        ((1 + α k.1) / (1 - α k.1)) ^ (1 - (k.2.1 : ℤ)) • ρ.e k := fun k => by
      rw [mul_integral_extension_automorphism_4, show le_pow_base_bound (1 + _) = le_pow_base_bound 1 + le_pow_base_bound _ from map_add (Rat.castHom ℂ).mapMatrix _ _, one_integral_extension_automorphism, ← mulVec_mulVec, add_mulVec, z,
        one_mulVec, mulVec_add, mulVec_smul, r', smul_smul, ← add_smul]
      refine congrArg (· • _) ?_
      obtain ⟨σ, k⟩ := k
      fin_cases k <;> norm_num <;> ring
    generalize (1 - ad D.L ℚ (P *ᵥ cast_vec_int_to_rat b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ cast_vec_int_to_rat b)) = θ at g f q
    obtain ⟨r, m1, r'⟩ := dt θ _ (fun k => by simp [n]) q
    obtain ⟨d, e0, e1, A, e2⟩ := exists_coprime_denominator_factorization_bound_matrix_iterates hp m1
    obtain ⟨d', g_at_base, g1, A', g2⟩ := exists_coprime_denominator_factorization_bound_matrix_iterates hp (dt _ _ (fun k => by simp [n]) r').2.1
    have r1 := mul_eq_one_comm.1 r
    refine ⟨d * d', θ, fun σ => (1 + α σ) / (1 - α σ), e1.mul_left g1, iff_integral_extension_automorphism.2 ⟨mul_pos e0 g_at_base, r1, hom_of_invertible_with_X_condition o.1.1.2.2 g r1 f, hom_of_invertible_with_X_condition o.1.1.2.2 (g.action_preserves_membership r1) r fun a m => by
      conv_lhs => rw [← f a m, mulVec_mulVec, r, one_mulVec], ⟨(d' : ℤ) • A, by rw [coe_int_smul_compat, e2, smul_smul, mul_comm d]; push_cast; rfl⟩,
        (d : ℤ) • A', by rw [coe_int_smul_compat, g2, smul_smul]; push_cast; rfl⟩, f, q, fun σ => ?_⟩
    have := unit_valuation_implies_nonzero_factorization_bound_matrix_iterates (h σ).2.2
    have := unit_valuation_implies_nonzero_factorization_bound_matrix_iterates (n σ).1
    rw [show _ * (_ - s' σ) = -((N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) * ((s' σ + 1) / (1 - α σ))) by field_simp; ring]
    exact neg_mem (mul_mem (c σ) (mem_of_valuation_le_one_2 (by simp [n, (h σ).2.2])))
  have fx : ∀ k, ad_mul_vec_swap_right u *ᵥ transfer_structure_congruence.semiconj_map (cast_vec_int_to_rat (P' *ᵥ Pi.single k 1)) = transfer_structure_congruence.semiconj_map (cast_vec_int_to_rat (P' *ᵥ Pi.single k 1)) := fun k => (transfer_structure_congruence.equiv_iff_gen_eq w.c).1 (span_of_algebra_map_image _ (by
    rw [transfer_structure_congruence.embedding_mul_vec, eisenstein_e2, smul_mulVec]; exact 𝔱.smul_mem _ (p1 _)))
  have weight_condition_commute_frobenius : le_pow_base_bound P = (d₀ : ℂ)⁻¹ • le_pow_base_bound (map_int_to_rat P') := by
    rw [show map_int_to_rat P' = _ from eisenstein_e2, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have prime_divisor_valuation_one : (d₀ : ℂ)⁻¹ ∈ v.V := mem_of_valuation_le_one_2 (by simp [un d₀ d0 (by omega)])
  have mU := int_matrix_entries_integral (S := v.V.toSubring) (u N)
  have c1 : is_integer_matrix_shimura_heights_and_zariski_topology v N ((le_pow_base_bound (map_int_to_rat (u N)) - 1) * le_pow_base_bound P) := by
    have := (difference_of_integer_matrices_in_valuation (v := v) (A := u N * P') (B := P') fun x y => by
      simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using (transfer_structure_congruence.limit_mul_eq_iff w.c).2 (fx y) N triangular_action_conditions x).smul prime_divisor_valuation_one
    rwa [smul_comm, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_4, ← sub_one_mul, ← mul_smul_comm, ← weight_condition_commute_frobenius] at this
  have c2 : ∀ σ, is_integer_matrix_shimura_heights_and_zariski_topology v N (le_pow_base_bound (map_int_to_rat (u N)) * ad D.L ℂ (ρ.e (σ, 1)) - ad D.L ℂ (ρ.e (σ, 1)) * le_pow_base_bound (map_int_to_rat (u N))) := fun σ => by
    rw [← real_to_complex _ (ρ.tor σ), weight_condition_commute_frobenius, pi_eq_sum_univ' (ρ.e _)]
    simp only [is_integer_matrix_shimura_heights_and_zariski_topology, mulVec_sum, mulVec_smul, smul_mulVec, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_comm (N : ℂ)⁻¹]
    intro x y
    rw [Matrix.sum_apply]
    refine sum_mem fun k _ => (matrix_entries_in_subring_factorization_bound_matrix_iterates.smul (matrix_entries_in_subring_factorization_bound_matrix_iterates.smul ?_ prime_divisor_valuation_one) (V_intersect_E_trivial _ _)) x y
    have e : map_int_to_rat (ad D.L ℤ (P' *ᵥ Pi.single k 1)) = ((1 : ℕ) : ℚ) • ad D.L ℚ (cast_vec_int_to_rat (P' *ᵥ Pi.single k 1)) :=
      (map_ad_map (Int.castRingHom ℚ) _).trans (one_smul ℚ _).symm
    have := difference_of_integer_matrices_in_valuation (v := v) (scaled_equiv_under_scalar_multiples w.c w.c (by rw [← transfer_structure_congruence.ad_coe_int_to_rat, w.h, fx]) e e triangular_action_conditions)
    rwa [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, e, Nat.cast_one, one_smul, action_preserves_C, show unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat (P' *ᵥ Pi.single k 1))) = le_pow_base_bound (map_int_to_rat P') *ᵥ Pi.single k 1 from
      funext fun x => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]] at this
  have abs_le_one_cases : is_integer_matrix_shimura_heights_and_zariski_topology v N ((le_pow_base_bound (map_int_to_rat (u N)))ᵀ * transpose_relation D.L ℂ * le_pow_base_bound (map_int_to_rat (u N)) - transpose_relation D.L ℂ) := by
    have := difference_of_integer_matrices_in_valuation (v := v) ((zmod_matrix_equiv_iff ((approx_sequence.mul (u := fun N => (u N)ᵀ) (fun _ _ a b x y => w.c _ _ a b y x) (.const (transpose_relation D.L ℤ))).mul w.c)
      (.const (transpose_relation D.L ℤ))).2 (by rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, show mod_p_map (transfer_structure_congruence.map_int_to_rat (transpose_relation D.L ℤ)) = _ from (transfer_structure_congruence.char_poly_int_to_rat D.L).symm]; exact w.h.transpose_relation w.i) N triangular_action_conditions)
    rwa [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, zeta_first_n_coords (transpose_relation D.L ℤ)] at this
  have alg_struct : matrix_entries_in_subring_factorization_bound_matrix_iterates (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring (E' * le_pow_base_bound (map_int_to_rat (u N)) * E) := (matrix_entries_in_subring_factorization_bound_matrix_iterates.mul (fun x y =>
    IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨(x, y), rfl⟩))) (int_matrix_entries_integral _)).mul fun x y => IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨(x, y), rfl⟩))
  have index_pair_four_zero_successor := (a'.mul mU).mul a
  obtain ⟨X, teichmuller_lift_zero_teichmuller_lift_aggregation⟩ : ∃ X, X = E' * le_pow_base_bound (map_int_to_rat (u N)) * E := ⟨_, rfl⟩
  have S_maps_basis_into_U : le_pow_base_bound (map_int_to_rat (u N)) = E * X * E' := by simp only [teichmuller_lift_zero_teichmuller_lift_aggregation, ← mul_assoc, i', one_mul]; rw [mul_assoc, i', mul_one]
  rw [← teichmuller_lift_zero_teichmuller_lift_aggregation] at alg_struct index_pair_four_zero_successor
  have lc : ∀ Y : sq_matrix D.n ℂ, E' * (E * Y) = Y := fun Y => by rw [← mul_assoc, i, one_mul]
  have x1 : ∀ x y, (t y).2 = 1 → (N : ℂ)⁻¹ * (X - 1) x y ∈ v.V := fun x y h => by
    have q : ∀ z, (le_pow_base_bound P * E) z y = E z y := fun z => by
      simp only [mul_apply, exponential_bound_k_bounded_field_degree_framework]
      exact congrFun (real_to_complex _ (h ▸ ρ.tor (t y).1 : ρ.e ((t y).1, (t y).2) ∈ _)) z
    have := ((c1.q a').r a) x y
    rw [← mul_assoc, mul_assoc _ _ E, Matrix.smul_apply, mul_apply] at this
    simp only [q] at this
    rwa [← mul_apply, mul_sub, sub_mul, ← teichmuller_lift_zero_teichmuller_lift_aggregation, mul_one, i] at this
  have c0_prime_bound : is_integer_matrix_shimura_heights_and_zariski_topology v N (X - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    · simp [n]
    by_cases h : (t y).2 = 1
    · simpa [n] using x1 x y h
    have := (((c2 (t y).1).q a').r a) x y
    rw [paired_weight_bracket_h_e_o, S_maps_basis_into_U] at this
    simp only [mul_sub, sub_mul, mul_assoc, lc, i, mul_one, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ n,
      sub_zero, Function.comp] at this ⊢
    rw [mul_comm _ (X x y), ← mul_sub, ← smul_mul_assoc] at this
    refine mem_of_valuation_le_one_2 (Eq.trans_le (Eq.symm ((map_mul ..).trans (mul_right_eq_self₀.2 (.inl ?_)))) (r_le_f_r this))
    have n' := t.injective.ne n
    generalize t x = x', t y = y' at *
    obtain ⟨τ, x'⟩ := x'
    obtain ⟨σ, y'⟩ := y'
    by_cases e : σ = τ <;> fin_cases x' <;> fin_cases y' <;> simp [e] at h n' ⊢ <;> norm_num [double_submodule_via_product]
  have vK := (matrix_entries_in_subring_factorization_bound_matrix_iterates.mul (M := Eᵀ) (fun x y => a y x) lattice_matrix_times_element_integral).mul a
  have smul_linear_map : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (diagonal fun x => X x x) := fun x y => by rw [diagonal_apply]; split_ifs; exacts [index_pair_four_zero_successor x x, zero_mem _]
  have n0_times_c0_cubed_bound := (((abs_le_one_cases.q (A := Eᵀ) fun x y => a y x).r a).sub_2 ((is_integer_matrix_shimura_heights_and_zariski_topology.r (X := (X - diagonal fun x => X x x)ᵀ) (fun x y => c0_prime_bound y x) vK).r index_pair_four_zero_successor)).sub_2
    (c0_prime_bound.q (smul_linear_map.mul vK))
  rw [show Eᵀ * (_ - transpose_relation D.L ℂ) * E = Xᵀ * (Eᵀ * transpose_relation D.L ℂ * E) * X - Eᵀ * transpose_relation D.L ℂ * E by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, S_maps_basis_into_U]; simp only [mul_assoc, i, mul_one, transpose_mul],
    transpose_sub, diagonal_transpose] at n0_times_c0_cubed_bound
  have val_D_L : ∀ σ, (Eᵀ * transpose_relation D.L ℂ * E) (t.symm (σ, 0)) (t.symm (σ, 2)) ≠ 0 := fun σ z => by
    refine mt (det_eq_zero_of_row_eq_zero (A := Eᵀ * transpose_relation D.L ℂ * E) (t.symm (σ, 0))) (by
      simp [det_ne_zero_of_left_inverse i, M_nonsingular D.mem]) (t.symm.surjective.forall.2 fun ⟨τ, k⟩ => ?_)
    have := congrArg (fun Y => (Eᵀ * Y * E) (t.symm (σ, 0)) (t.symm (τ, k))) (ad_antisymmetry_simultaneous_diagonalization_lie (L := D.L) (ρ.e (σ, 1)))
    simp only [mul_add, add_mul, ← mul_assoc, ← transpose_mul] at this
    rw [paired_weight_bracket_h_e_o, mul_assoc _ E', mul_assoc _ _ E, mul_assoc _ _ E, mul_assoc _ E', i, mul_one, transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc Eᵀ,
      ← mul_assoc _ E] at this
    generalize Eᵀ * transpose_relation D.L ℂ * E = K at *
    by_cases e : σ = τ <;> fin_cases k <;> first | simpa [e] using this | simpa [e] using z
  generalize Eᵀ * transpose_relation D.L ℂ * E = K at *
  rw [show ∀ d : sq_matrix D.n ℂ, Xᵀ * K * X - K - (Xᵀ - d) * K * X - d * K * (X - d) = d * K * d - K from fun d => by noncomm_ring] at n0_times_c0_cubed_bound
  obtain ⟨l, el⟩ : ∃ l : _ → ℂ, ∀ k, l k = X (t.symm k) (t.symm k) := ⟨_, fun _ => rfl⟩
  have delta_le_v0_times_two_pow_T : ∀ σ, (N : ℂ)⁻¹ * (l (σ, 0) * l (σ, 2) - 1) ∈ v.V := fun σ => by
    have := val_D_L σ
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (n0_times_c0_cubed_bound (t.symm (σ, 0)) (t.symm (σ, 2))) (measurable_dependent_composition_criterion (t.symm (σ, 0)) (t.symm (σ, 2))))
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, ← el, smul_eq_mul]
    field_simp
  have lv : ∀ k, l k ∈ v.V := fun k => el k ▸ index_pair_four_zero_successor _ _
  have lie_subalgebra_from_embedding : ∀ σ, v.V.valuation (l (σ, 0)) = 1 := fun σ => (r_le_f_r (lv _)).eq_of_not_lt fun h =>
    (submatrix_2 (lv (σ, 2)) h).ne (by simpa using valuation_sum_dominant_term_factorization_bound_matrix_iterates (map_one _) (πs (delta_le_v0_times_two_pow_T σ)))
  choose k matrix_right_inverse matrix_left_inverse using fun σ => show ∃ k : ℕ, (0 < k ∧ k < 3) ∧ v.V.valuation (l (σ, 0) / k + 1) = 1 by
    by_cases h : v.V.valuation (l (σ, 0) + 1) < 1
    · exact ⟨2, by omega, Eq.trans (congrArg _ (by push_cast; ring)) (valuation_sum_dominant_term_factorization_bound_matrix_iterates (x := 2⁻¹) (by simp [double_submodule_via_product]) (submatrix_2 (x := 2⁻¹) (mem_of_valuation_le_one_2 (by simp [double_submodule_via_product])) h))⟩
    · exact ⟨1, by omega, by simpa using (r_le_f_r (add_mem (lv _) (one_mem _))).eq_of_not_lt h⟩
  have metric_det_is_unit : ∀ σ, v.V.valuation (k σ) = 1 := fun σ => un _ (matrix_right_inverse σ).1 (by have := matrix_right_inverse σ; omega)
  obtain ⟨d, θ, μ, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := cayley_hamilton_generalized (k ·) fun σ => ⟨natCast_mem _ _, metric_det_is_unit σ, Nat.cast_succ (R := ℂ) _ ▸ un _ (k σ).succ_pos (by have := matrix_right_inverse σ; omega)⟩
  obtain ⟨d', θ', μ', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := cayley_hamilton_generalized (fun σ => l (σ, 0) / k σ) fun σ => ⟨div_mem (el _ ▸ alg_struct _ _) (natCast_mem _ _), by simp [lie_subalgebra_from_embedding, metric_det_is_unit], matrix_left_inverse σ⟩
  have m1 : ∀ σ, v.V.valuation (μ' σ) = 1 := fun σ => by simpa using valuation_sum_dominant_term_factorization_bound_matrix_iterates (x := l (σ, 0) / k σ) (by simp [lie_subalgebra_from_embedding, metric_det_is_unit]) (πs (integer_null_vector_existence_result σ))
  have double_poly_map : ∀ σ, (N : ℂ)⁻¹ * (μ σ * μ' σ - l (σ, 0)) ∈ v.V := fun σ => by
    have := unit_valuation_implies_nonzero_factorization_bound_matrix_iterates (metric_det_is_unit σ)
    convert add_mem (mul_mem (bounded_height_and_index_main_implication σ) (mem_of_valuation_le_one_2 (m1 σ).le)) (mul_mem (integer_null_vector_existence_result σ) (natCast_mem _ (k σ))) using 1
    field_simp; ring
  have z : is_integer_matrix_shimura_heights_and_zariski_topology v N (diagonal ((fun k => (μ k.1 * μ' k.1) ^ (1 - (k.2.1 : ℤ))) ∘ t) - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    swap
    · simp [n]
    obtain ⟨⟨σ, k⟩, rfl⟩ := t.symm.surjective y
    have ad_J_is_idempotent_cubed : v.V.valuation (μ σ * μ' σ) = 1 := by simpa using valuation_sum_dominant_term_factorization_bound_matrix_iterates (lie_subalgebra_from_embedding σ) (πs (double_poly_map σ))
    have := unit_valuation_implies_nonzero_factorization_bound_matrix_iterates ad_J_is_idempotent_cubed
    have galois_division_valuation := double_poly_map σ
    simp only [n, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp, t.apply_symm_apply, ← el, smul_eq_mul]
    generalize μ σ * μ' σ = y at *
    fin_cases k
    · simpa using galois_division_valuation
    · simpa [← el, ← mul_neg] using neg_mem (x1 (t.symm (σ, 1)) (t.symm (σ, 1)) (by simp))
    · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mul_mem (add_mem (delta_le_v0_times_two_pow_T σ) (mul_mem galois_division_valuation (lv (σ, 2)))) (mem_of_valuation_le_one_2 (x := y⁻¹) (by simp [ad_J_is_idempotent_cubed]))))
      norm_num; field_simp; ring
  have z' := ((z.sub_2 c0_prime_bound).q a).r a'
  rw [sub_sub_sub_cancel_right, mul_sub, sub_mul, ← S_maps_basis_into_U, ← dg (le_pow_base_bound (θ * θ')) _ fun k => by
    rw [mul_integral_extension_automorphism_4, ← mulVec_mulVec, analytic_zeta_polynomial_dependence_result, mulVec_smul, eventually_property_c_at_top, smul_smul, mul_zpow, mul_comm]] at z'
  obtain ⟨c, c0, cp, B, eB⟩ := exists_coprime_denominator_factorization_bound_matrix_iterates (v := v) hp (α := (p ^ j : ℚ)⁻¹ • (θ * θ' - map_int_to_rat (u (p ^ j)))) (by
    have := (pj z').sub_2 (difference_of_integer_matrices_in_valuation fin)
    rw [sub_sub_sub_cancel_right] at this
    exact fun x y => by simpa using this x y)
  refine ⟨d * d' * c, θ * θ', ((d * d' : ℕ) : ℤ) • B, (e1.mul_left g1).mul_left cp, mul_one (θ * θ') ▸ mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 e2 g2) (norm_one_is_unit c0),
    fun a m => by rw [← mulVec_mulVec, eta2_over_eta3_cubed a m, g_inverse_lipschitz a m], ?_⟩
  rw [coe_int_smul_compat, eB, smul_smul, smul_smul, smul_smul]
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  congr 1; push_cast; field_simp

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
