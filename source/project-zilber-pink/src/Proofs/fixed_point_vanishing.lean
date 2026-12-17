import Proofs.flat_polynomial_congruence
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {ρ : K → K} {s : List (Fin n)}
variable (O ϖ ρ) in
def lie_algebra_data (r : ℕ) : Type := {z : K // ρ z = z ∧ ϖ.1 ^ r * z ∈ O.toSubring}
theorem card_fixed_point_vanishing (d : discrete_valuation_ring_with_uniformizer O ϖ) (σ : poly_degree_bound_structure O.toSubring ρ) (r : ℕ) : Nat.card (lie_algebra_data O ϖ ρ r) = Nat.card (ResidueField O) ^ r := by
  obtain ⟨fiber_norm_scaling, h, e⟩ := d
  haveI : IsPrincipalIdealRing O := ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  have p0 := pow_ne_zero r ϖ.ne_zero
  have ne : maximalIdeal O ≠ ⊥ := by
    rw [e, Ne, Ideal.span_singleton_eq_bot]; exact fun z => ϖ.ne_zero (congrArg Subtype.val z)
  refine (Nat.card_eq_of_bijective (fun z : lie_algebra_data O ϖ ρ r => Ideal.Quotient.mk (maximalIdeal O ^ r) ⟨_, z.2.2⟩)
    ⟨fun z z' f => ?_, fun ξ => ?_⟩).trans (cardQuot_pow_of_prime ne)
  · have f := Ideal.Quotient.eq.1 f
    rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at f
    obtain ⟨c, hc⟩ := f
    have hc : ϖ.1 ^ r * z.1 - ϖ.1 ^ r * z'.1 = ϖ.1 ^ r * c.1 := congrArg Subtype.val hc
    rw [← mul_sub, mul_right_inj' p0] at hc
    exact Subtype.ext (z.2.1.symm.trans ((σ.eq _ _ (hc ▸ c.2)).trans z'.2.1))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    have k : ϖ.1 ^ r * ρ (b.1 / ϖ.1 ^ r) - b.1 = ϖ.1 ^ r * (ρ (b.1 / ϖ.1 ^ r) - b.1 / ϖ.1 ^ r) := by rw [mul_sub, mul_div_cancel₀ _ p0]
    refine ⟨⟨ρ (b.1 / ϖ.1 ^ r), σ.eq _ _ (σ.sub _), ?_⟩, Ideal.Quotient.eq.2 ?_⟩
    · rw [eq_add_of_sub_eq k]; exact add_mem (mul_mem (pow_mem h _) (σ.sub _)) b.2
    · rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨⟨_, σ.sub _⟩, Subtype.ext k⟩
theorem discrete_valuation_structure_root_group_frobenius.nonunit_iff_valuation_lt_one (φ : discrete_valuation_structure_root_group_frobenius O ϖ) {r : ℤ} (h : 0 < r) {z : O.toSubring} {b} (hb : b ∈ O.toSubring) (e : z.1 = (ϖ ^ r).1 * b) : ¬IsUnit z := fun u => by
  obtain ⟨t, t1, t2⟩ := unit_has_inverse_in_subring u
  have : (ϖ ^ (-r)).1 ∈ O.toSubring := by
    rw [_root_.zpow_neg, Units.inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, t2] : (ϖ ^ r).1 * (b * t) = 1)]
    exact mul_mem hb t1
  have := (φ.pow _).1 this
  omega
theorem discrete_valuation_structure_root_group_frobenius.bounded_div_instance (φ : discrete_valuation_structure_root_group_frobenius O ϖ) {z : O.toSubring} (h : ¬IsUnit z) : (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ O.toSubring := by
  by_cases z0 : z.1 = 0
  · rw [z0, mul_zero]; exact zero_mem _
  obtain ⟨a, e⟩ := isUnit_iff_ne_zero.2 z0
  obtain ⟨r, ε, p, rfl⟩ := φ.fac a
  rw [← e, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  refine mul_mem ((φ.pow _).2 (by_contra fun f => h (IsUnit.of_mul_eq_one ⟨_, mul_mem ((φ.pow (-r)).2 (by omega)) p.2⟩
    (Subtype.ext ?_)))) p.1
  show z.1 * ((ϖ ^ (-r)).1 * ε⁻¹.1) = 1
  rw [← e, ← Units.val_mul, ← Units.val_mul, _root_.zpow_neg, ← mul_inv, mul_inv_cancel, Units.val_one]
theorem matrix_injectivity {M M' : sq_matrix n A} (h : A.subtype.mapMatrix M = A.subtype.mapMatrix M') : M = M' :=
  Matrix.ext fun a b => Subtype.ext (matrix_eq_entrywise h a b)
theorem zero_level_trivial (σ : poly_degree_bound_structure O.toSubring ρ) {r} (h : r = 0) (z : lie_algebra_data O ϖ ρ r) : z.1 = 0 := by
  subst h
  obtain ⟨z, p, q⟩ := z
  exact p.symm.trans ((σ.eq z 0 (by simpa using q)).trans σ.zero)
theorem graded_hopf_algebra_structure.degree_threshold_bound [IsLocalRing A] (γ' : graded_hopf_algebra_structure H A) {ϖ : Rˣ} {ρ : R → R} (hϖ : ϖ.1 ∈ A)
    (nu : ∀ {r : ℤ}, 0 < r → ∀ {z : A} {b}, b ∈ A → z.1 = (ϖ ^ r).1 * b → ¬IsUnit z)
    (dvd_map : ∀ {z : A}, ¬IsUnit z → (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ A) (tower_one_lower_bound : lead_unit_factorization_property H A Λ) (σ : poly_degree_bound_structure A ρ)
    (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ tower_10_pow_100 Λ ν 0) {u y : sq_matrix n A} (hu : u ∈ U H ⊤ {v | v ∈ tower_10_pow_100 Λ μ 0 ∧ 0 < v ⬝ᵥ ν})
    (hy : y ∈ e7_structure H _ Λ ν) : ∃ a : vec_2 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧
      (∀ i, (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧ (∀ i, H.wt i ⬝ᵥ μ ≤ 0 → (ϖ ^ (-1 + H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧
      right_divisibility H Λ A (A.subtype.mapMatrix (u * y) * H.nat_poly_bound_growth_bound_predicates ν ϖ) (H.nat_poly_bound_growth_bound_predicates ν ϖ * F H s a) := by
  have γ := (γ'.map A.subtype).tohypothesis_structure_nonzero_weights
  obtain ⟨v, v1, v0, m, m1, v', v2, rfl⟩ := γ'.restricted_submonoid_factorization tower_one_lower_bound hy
  have u1 := mapMatrix_preserves_root_group_frobenius_2 γ'.two (mul_mem (unipotent_in_positive_group hu fun i _ q => ⟨q.1.1, q.2⟩) v1)
  have double_poly_map := G_map_ring_hom γ'.two m1
  have h1 := (((equiv_torus_element hϖ (mapMatrix_preserves_root_group_frobenius_2 γ'.two v2) fun i _ p => ⟨p.1, by have := p.2; rw [dotProduct_neg] at this; omega⟩).mul _).trans
    ⟨_, G_monotone_in_Lambda inf_le_left double_poly_map, commute_orthogonal double_poly_map (fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (membership_characterization_root_group_frobenius.1 p).2)) ϖ⟩).mul
      (A.subtype.mapMatrix (u * v))
  have pi := mul_inverse_eq_one (H := H) ν ϖ
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := T_conjugates_U (mem_T (-ν) ϖ) (subset_ring_inclusion u1)
  have W_cubed_zero : H.nat_poly_bound_growth_bound_predicates ν ϖ * W = A.subtype.mapMatrix (u * v) * H.nat_poly_bound_growth_bound_predicates ν ϖ := by
    rw [← mul_one W, ← mul_eq_one_comm.1 pi, ← mul_assoc W, ← w_of_WEx_identity, ← mul_assoc, ← mul_assoc, pi, one_mul]
  obtain ⟨a, a1, a2, z, integer_matrix_one, total_scale⟩ := residue_map_on_power_series γ nd hs σ w_of_EE_identity
  obtain ⟨M, p1, p2⟩ := induction_on_U (P := fun z => ∃ M : sq_matrix n A, (residue A).mapMatrix M = 1 ∧
    H.nat_poly_bound_growth_bound_predicates ν ϖ * z = A.subtype.mapMatrix M * H.nat_poly_bound_growth_bound_predicates ν ϖ) ⟨1, map_one _, by rw [map_one, one_mul, mul_one]⟩
    (fun i _ q b r => ⟨x H i ⟨_, mul_mem (uniformizer_power_in_A hϖ q.2.le) r⟩, by
      rw [map_x_component _ γ'.two, (residue_eq_zero_iff _).2 (nu q.2 r rfl), x_at_zero_is_one], by rw [map_x_component _ γ'.two, group_element_root_vector_commutation]; rfl⟩)
    (fun _ _ ⟨M, p, q⟩ ⟨M', p', q'⟩ => ⟨M * M', by rw [map_mul, p, p', one_mul], by
      rw [← mul_assoc, q, mul_assoc, q', map_mul, mul_assoc]⟩) integer_matrix_one
  have e1 : F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) = A.subtype.mapMatrix (u * v * M) := by
    rw [← mul_one (F H s _), ← pi, ← mul_assoc, ← unit_twist_commutes_with_F, total_scale, ← mul_assoc, W_cubed_zero, mul_assoc _ _ z, p2, map_mul _ _ M, mul_assoc, mul_assoc, pi,
      mul_one]
  have a3 := membership_transfer_from_F_entries γ γ'.tohypothesis_structure_nonzero_weights nd hs (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) (fun i q => by simp only [a1 i q, mul_zero])
    fun i j => by rw [e1]; exact ((u * v * M) i j).2
  have e2 : F H s (fun i => (⟨_, a3 i⟩ : A)) = u * v * M := matrix_injectivity (by rw [ring_hom_commutes_with_F _ γ'.two]; exact e1)
  have g_inverse_lipschitz := congrArg (residue A).mapMatrix e2
  rw [ring_hom_commutes_with_F _ γ'.two, map_mul, map_mul, v0, p1, mul_one, mul_one] at g_inverse_lipschitz
  refine ⟨a, a1, a2, a3, fun i q => ?_, (right_divisibility.of_equality (by simp only [map_mul, mul_assoc])).trans (h1.trans (right_divisibility.symm ⟨z, mem_G_of_mem_G_prime integer_matrix_one, ?_⟩ γ))⟩
  · have := dvd_map ((residue_eq_zero_iff _).1 (zero_coefficient_from_weight_bound (γ'.map (residue A)).tohypothesis_structure_nonzero_weights nd hs (fun j r => by
      rw [show (⟨_, a3 j⟩ : A) = 0 from Subtype.ext (by simp [a1 j r]), map_zero])
      (g_inverse_lipschitz ▸ unipotent_in_positive_group (ring_hom_preserves_U_membership _ γ'.two hu) fun _ _ c => c.1) q))
    rwa [_root_.zpow_add, Units.val_mul, mul_assoc]
  · rw [total_scale, ← mul_assoc, W_cubed_zero]
theorem span_equals (γ : hypothesis_structure_nonzero_weights H R) : (g * ·) '' (G H Λ A : Set (sq_matrix n R)) = (g' * ·) '' G H Λ A ↔ right_divisibility H Λ A g g' :=
  ⟨fun h => let ⟨k, p, q⟩ := h.le ⟨1, one_mem _, mul_one g⟩; ⟨k, p, q.symm⟩, fun h => Set.ext fun _ =>
    ⟨fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := right_divisibility.trans ⟨k, p, q.symm⟩ h; ⟨k', p', q'.symm⟩,
      fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := right_divisibility.trans ⟨k, p, q.symm⟩ (h.symm γ); ⟨k', p', q'.symm⟩⟩⟩

def p_adic_group_card_bound : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), discrete_valuation_ring_with_uniformizer O ϖ → base_change_data c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (sq_matrix _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.nat_poly_bound_growth_bound_predicates ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ q * m ≤ (q + c) * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
theorem bounded_coset_counting_holds (tower_one_lower_bound : prime_field_extension) : p_adic_group_card_bound := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := projection_inequality_from_dimension_bound tower_one_lower_bound σ
  refine ⟨c + n ^ n * n + 1, by omega, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.lift_mul_invariance
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  obtain ⟨ρ, τ⟩ := main_result O.toSubring
  obtain ⟨s, nd, -, hs⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.finite_transversal (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, property_embedding_monotone_in_R⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [property_embedding_monotone_in_R]
  have matrix_map_subtype : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let bounded_strip_region : (Fin n → ℕ) → Type := fun e => ∀ i, lie_algebra_data O ϖ ρ (e i)
  have inverse_jacobian_column : ∀ e, Nat.card (bounded_strip_region e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_fixed_point_vanishing d τ, hq]
  haveI spec_inclusion_to_invertible_subalgebra : ∀ e, Finite (bounded_strip_region e) := fun e => Nat.finite_of_card_ne_zero (by rw [inverse_jacobian_column]; positivity)
  let cs : sq_matrix n K → Set (sq_matrix n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let h_iso_2 : bounded_strip_region e → Set (sq_matrix n K) := fun ξ => cs (H.nat_poly_bound_growth_bound_predicates ν ϖ * F H s fun i => (ξ i).1)
  let ψ : bounded_strip_region e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, bounded_strip_region (e - Pi.single p.2.1 1)) → Set (sq_matrix n K) := Sum.elim h_iso_2 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.nat_poly_bound_growth_bound_predicates ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (sq_matrix n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.nat_poly_bound_growth_bound_predicates ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := G_over_A_lifts_to_top γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.div_nat_map r1 r2 ν p
    obtain ⟨a, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := γ'.degree_threshold_bound (monic_polynomial_eval d).mem (monic_polynomial_eval d).nonunit_iff_valuation_lt_one (monic_polynomial_eval d).bounded_div_instance (b Λ) τ nd hs hu hy
    have iterate_ack_four_le_ack_six : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← matrix_map_subtype (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, i_two_ge_one, inv_gamma_mul_eq_one, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, iterate_ack_four_le_ack_six i⟩, trivial, ((span_equals γ).2 ackermann_bound_by_A).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 i_two_ge_one⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((span_equals γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← matrix_map_subtype (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 i_two_ge_one); have := i_two_ge_one.2; omega)]
        exact a_le_t_minus_invR_times_J_with_Q i inv_gamma_mul_eq_one
      · rw [Pi.single_eq_of_ne z]; exact iterate_ack_four_le_ack_six j
    · rw [map_mul, mul_assoc]; exact ackermann_bound_by_A.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : bounded_strip_region e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => zero_level_trivial τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← inverse_jacobian_column, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn h_iso_2 (fun ξ _ => hS ▸ ⟨_, filtration_element_in_submonoid (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      root_elem_in_group_G (filtration_element_nonzero_algebraic_group_decomposition ((hs i).1 p)) ((hs i).1 p).1 (by rw [matrix_map_subtype (e1 i p)]; exact (ξ i).2.2), congrArg cs (unit_twist_commutes_with_F _ _ _ _)⟩) (fun ξ _ index_map_2 _ f => ?_) fin
    have := ((span_equals γ).1 f).mul (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (mul_inverse_eq_one ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (uniqueness_of_invariant_coefficients γ nd hs τ γ'.tohypothesis_structure_nonzero_weights (z0 index_map_2) (z0 ξ) (fun i => (index_map_2 i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, inverse_jacobian_column] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (bounded_strip_region (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [inverse_jacobian_column, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem opaque_prop_from_hypotheses (h : p_adic_group_card_bound) : property_with_bound := fun n l H σ => by
  obtain ⟨c, -, h⟩ := h n l H σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ q d ⟨b, bound_iterated, k_leq_R_bound⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, two_pow_le_ack_three⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem bound_iterated (natCast_mem _ _), by
    rw [← k_leq_R_bound, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (two_pow_le_ack_three.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
