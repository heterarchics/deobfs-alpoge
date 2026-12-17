import Proofs.mask_matrix_weight_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G approx_condition_A unit_separated_ring)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : sq_matrix n A}
variable {m : ℕ} {R : Type} [CommRing R] {φ : A →+* A} {u u' : sq_matrix n A}

theorem divisibility_height_preserved_under_ring_homomorphism {a : matrix_inverse_data n m R} {ψ : B →+* B} {x : R →+* A} (h : is_eisenstein_conjugate p H a φ x g) (f : A →+* B) (e : f.comp φ = ψ.comp f) :
    is_eisenstein_conjugate p H a ψ (f.comp x) (g.map f) := by
  obtain ⟨Y, ⟨h1, q, h2, h3⟩, rfl⟩ := h
  rw [is_eisenstein_conjugate, ← RingHom.comp_assoc x f ψ, ← e]
  refine ⟨Y.map f, ⟨fun r => Set.mem_of_eq_of_mem (map_sub f _ _).symm (pm f (h1 r)), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩, Matrix.map_mul⟩
  simpa [Matrix.sum_apply] using p_adic_quotient_completion.ring_hom_preserves_ideal_power (pm f) (h i j)
theorem right_cancel_invertible_matrix (d : IsUnit u.det) (e : g * u = g' * u) : g = g' := ((isUnit_iff_isUnit_det _).2 d).mul_right_cancel e
theorem derivative_e2_linear (d : jacobian_criterion_structure A) (x : vec_2 n A) : (ad H.L A x).map d = ad H.L A (d ∘ x) := Matrix.ext fun i j => by
  simp [ad_formula_weight_support_and_adic_conditions, mul_comm]
theorem quotient_rule_derivative (γ : unit_separated_ring H A) (a : is_good_transform H.L g) (d : jacobian_criterion_structure A) : ∃ y, g⁻¹ * g.map d = ad H.L A y := γ.tohypothesis_structure_nonzero_weights.ad_surjective fun i => by
  have v := bounded_det_F (weight_condition_top_lattice_iff_field_extension.2 a)
  have z : d ∘ (Pi.single i 1 : vec_2 n A) = 0 := funext fun j => by by_cases e : j = i <;> simp [e]
  have y : d ∘ (g *ᵥ Pi.single i 1) = g.map d *ᵥ Pi.single i 1 := funext fun j => by simp
  have := congrArg (·.map d) (a.2 (Pi.single i 1))
  simp only [mul_totalDegree_le_add, derivative_e2_linear, z, y, L.ad_zero_simultaneous_diagonalization_lie, mul_zero, add_zero] at this
  rw [← mulVec_mulVec, L.parabolic_automorphism_structure.ad_linear_expansion (action_inverse_id (weight_condition_top_lattice_iff_field_extension.2 a)).1.2 (nonsing_inv_mul _ v), mul_assoc, mul_assoc, this,
    L.parabolic_automorphism_structure.ad_linear_expansion a.2 (mul_nonsing_inv _ v), mul_add, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ v, add_sub_cancel_right]
theorem lift_is_valuation (γ : unit_separated_ring H A) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {b : matrix_inverse_data n m A} (o : b.base_change_data p H μ ⊤)
    (ch : ∀ (x : A →+* A) (d : jacobian_criterion_structure A) f, d (x f) = ∑ i, x (b.d i f) * d (x (b.t i))) (a : is_good_transform H.L g) (f : strict_weight_vanishing H μ g)
    (wn : index_type_third_coproduct p H μ ⊤ g') (e : commutes_with_all_tovs b.φ b.G g' g) : ∃ A', matrix_inverse_data.base_change_data p H μ ⊤ ⟨b.t, b.d, A', b.φ, g'⟩ ∧
      ∀ (x : A →+* A) d, derivation_compatibility_condition_p_adic_valuation_galois_2 H b ⟨b.t, b.d, A', b.φ, g'⟩ d x x (g.map x) := by
  have v := bounded_det_F (weight_condition_top_lattice_iff_field_extension.2 a)
  choose y hy using fun i => quotient_rule_derivative γ a (b.d i)
  have E : ∀ i, g.map (b.d i) + g * ad H.L A (b.A i) = ad H.L A (g *ᵥ (y i + b.A i)) * g := fun i => by
    rw [← a.2, L.ad_additive_adjoint_structure_constants, ← hy, mul_add, mul_nonsing_inv_cancel_left _ _ v]
  have symplectic_orbit_axioms_bundle : ∀ (x : A →+* A) d, derivation_compatibility_condition_p_adic_valuation_galois_2 H b ⟨b.t, b.d, fun i => g *ᵥ (y i + b.A i), b.φ, g'⟩ d x x (g.map x) := fun x d => by
    have : (g.map x).map d = ∑ j, d (x (b.t j)) • (g.map (b.d j)).map x := Matrix.ext fun r s => by
      rw [Matrix.sum_apply]; exact (ch x d _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [derivation_compatibility_condition_p_adic_valuation_galois_2, this, L.ad_finset_sum, L.ad_finset_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (·.map x) (E j)
    simp only [Matrix.map_add _ (map_add x), Matrix.map_mul, ← map_ad_map] at this
    rw [L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact congrArg _ this
  refine ⟨fun i => g *ᵥ (y i + b.A i), ⟨o.pad, o.etale_and_subring, o.dt, fun _ _ _ => trivial, fun i j => congrFun (sub_eq_zero.1 (γ.tohypothesis_structure_nonzero_weights.inj
    (y := b.d i ∘ (g *ᵥ (y j + b.A j)) - b.d j ∘ (g *ᵥ (y i + b.A i)) - _) ?_)), ?_, fun i => right_cancel_invertible_matrix v ?_, wn⟩, symplectic_orbit_axioms_bundle⟩
  · rw [L.ad_subtractive_simultaneous_diagonalization_lie, L.ad_subtractive_simultaneous_diagonalization_lie, L.ad_antisymmetry_lie_algebra_adjoint_properties, ← derivative_e2_linear, ← derivative_e2_linear, sub_eq_zero]
    refine right_cancel_invertible_matrix v (base_ideal (fun x => sub_eq_zero.1 ((Derivation.commutator_apply x).symm.trans ((ch (.id A) _ x).trans
      (Finset.sum_eq_zero fun r _ => ?_)))) (E i) (E j) ?_)
    · simp [Derivation.commutator_apply, o.dt, apply_ite (b.d i), apply_ite (b.d j)]
    · rw [derivative_e2_linear, derivative_e2_linear, ← L.ad_antisymmetry_lie_algebra_adjoint_properties, ← L.ad_subtractive_simultaneous_diagonalization_lie]; exact congrArg _ (funext (o.valuation_implies i j))
  · obtain ⟨ε, hε⟩ := o.global_lift_condition
    have submatrix_2 : ∀ (x : vec_2 n A) j, ∑ r, g (ε j) (ε r) * x (ε r) = ∑ s, g (ε j) s * x s := fun x j =>
      Fintype.sum_of_injective (fun r => (ε r).1) (Subtype.val_injective.comp ε.injective) _ _ (fun s z => by
        rw [f _ s ((ε j).2.1.trans_lt (lt_of_le_of_ne (abs_le.1 (w s)).1 fun t =>
          z ⟨ε.symm ⟨s, t.symm, trivial⟩, by simp⟩)), zero_mul]) fun _ => rfl
    have : (of fun i j => (g *ᵥ (y i + b.A i)) (ε j).1) = (of fun i j => b.A i (ε j).1) * (of fun i j => g (ε i) (ε j))ᵀ :=
      Matrix.ext fun i j => (submatrix_2 _ j).symm.trans (Finset.sum_congr rfl fun r _ => by
        have Y_sum_component : ad H.L A (y i) ∈ approx_condition_A H A (to_nat_primrec μ) := by
          rw [← hy]
          exact centralizer_iff_commutes_with_diagonals.2 (iff_nonneg.1 (relation_mul_limit_integral_valuation (product_inverse_in_S f v) fun r s z => (congrArg (b.d i) (f r s z)).trans (map_zero _)))
        rw [Pi.add_apply, γ.tohypothesis_structure_nonzero_weights.support_function_set Y_sum_component (i := ε r) fun z => absurd (le_of_le_of_eq z (ε r).2.1 : (0 : ℤ) ≤ -1) (by omega), zero_add]
        exact mul_comm _ _)
    refine ⟨ε, (congrArg (fun M => IsUnit (det M)) this).mpr ?_⟩
    rw [det_mul, det_transpose]
    refine hε.mul (isUnit_det_of_right_inverse (B := of fun i j => g⁻¹ (ε i) (ε j))
      (Matrix.ext fun i j => (submatrix_2 (g⁻¹ · (ε j)) i).trans ((congrFun₂ (mul_nonsing_inv g v) _ _).trans ?_)))
    simp [one_apply, Subtype.val_inj]
  · show (g'.map (b.d i) + g' * ad H.L A (g *ᵥ (y i + b.A i))) * g = _ * g' * g
    rw [← trans_compatibility_relation (E i), mul_assoc _ g' g, show g' * g = _ from e, trans_compatibility_relation (o.flat i), ← mul_assoc]
    exact congrArg (· * b.G) (symplectic_orbit_axioms_bundle b.φ (b.d i))

theorem weight_condition_element_commutes_with_algebraic_factor (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) : weight_condition_commute_frobenius p H μ A * g = g * weight_condition_commute_frobenius p H μ A := Matrix.ext fun i j => by
  rw [weight_condition_commute_frobenius, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : g i j = 0
  · rw [z, zero_mul, zero_mul]
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (membership_characterization_root_group_frobenius.1 (a.2 i j z)))]
theorem weight_condition_implies_strictly_upper_triangular (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) : strict_weight_vanishing H μ g := iff_nonneg.2 fun i j z => (membership_characterization_root_group_frobenius.1 (a.2 i j z)).ge
theorem existence_of_special_element_congruence_adic_lifting : strict_weight_vanishing H μ (weight_condition_commute_frobenius p H μ A) := iff_nonneg.2 (diagonal_matrix_weight_support (zero_mem _) _)
theorem preservation_under_map_congruence_adic_lifting (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : p_adic_complete_regular p A) (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u) (a' : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) u') (f : strict_weight_vanishing H μ g)
    (e : commutes_with_all_tovs φ (weight_condition_commute_frobenius p H μ A * u) (weight_condition_commute_frobenius p H μ A * u') g) : multiplicative_submultiplicative H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g := by
  have e' : weight_condition_commute_frobenius p H μ A * g = u'⁻¹ * (g.map φ * u) * weight_condition_commute_frobenius p H μ A := by
    rw [mul_assoc, mul_assoc, ← weight_condition_element_commutes_with_algebraic_factor a, ← e, weight_condition_element_commutes_with_algebraic_factor a', mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det_F a')]
  have : ∀ N, g.map (mk (span {(p : A) ^ N})) ∈ approx_condition_A H _ (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) := fun N => by
    induction N with
    | zero => exact fun _ _ _ => Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
    | succ N ih =>
      have x : (u'⁻¹ * (g.map φ * u)).map (mk (span {(p : A) ^ N})) ∈ approx_condition_A H _ (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        refine algebraic_group_decomposition.weight_support_mul (centralizer_iff_commutes_with_diagonals.2 (map_weight_support_and_adic_conditions_3 (action_inverse_id a') _).2) (algebraic_group_decomposition.weight_support_mul (S := algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) (fun i j z => ?_) (centralizer_iff_commutes_with_diagonals.2 (map_weight_support_and_adic_conditions_3 a _).2)
          fun _ x _ => add_mem x) fun _ x _ => add_mem x
        exact Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (by simpa using map_dvd φ ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (ih i j z)))
      refine fun i j z => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ?_
      rcases lt_or_gt_of_ne fun t : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ => z (membership_characterization_root_group_frobenius.2 (by rw [sub_dotProduct, t, sub_self])) with t | t
      · rw [f i j t]; exact dvd_zero _
      obtain ⟨s, hs⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (x i j z)
      obtain ⟨r, hr⟩ : ∃ r, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + r + 1 :=
        Nat.exists_eq_add_of_lt (by have := (abs_le.1 (w i)).2; omega)
      have := congrFun₂ e' i j
      rw [weight_condition_commute_frobenius, diagonal_mul, mul_diagonal, hs, hr] at this
      exact ⟨s * p ^ r, (P.1.pow _).left (this.trans (by ring))⟩
  exact centralizer_iff_commutes_with_diagonals.1 fun i j z => has_transition P fun N => this N i j z
theorem prime_in_maximal_ideal_congruence_adic_lifting (P : p_adic_complete_regular p A) {M : Ideal A} (h : M.IsMaximal) : (p : A) ∈ M := Ideal.mem_sInf.1 (twisted_discriminant P) ⟨bot_le, h⟩
theorem lifting_with_ring_hom (hp : p.Prime) (hc : c < p) (κ : minimal_idempotent_structure H c) (σ : B →+* B) (Q : p_adic_complete_regular p B) (m : (project_onto_lie_g p B).IsMaximal) (j : B →+* A) (P : p_adic_complete_regular p A)
    (q : (project_onto_lie_g p A).IsPrime) (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) (o : henselian_generic_fiber_condition H g) {z : sq_matrix n ℤ} (e : has_relatively_compact_range p (k + 1) g (z.map (Int.castRingHom A))) :
    ∃ g' ∈ galois_fixed_set H μ σ, has_relatively_compact_range p (k + 1) g (g'.map j) := by
  obtain ⟨P₀, s⟩ := eq_locus_regularity_and_adic_completeness σ Q.1 Q.2
  have γ := (κ.parameterized_level_map _ (factorial_unit_in_local_ring hp hc (twisted_discriminant P₀))).1
  let τ := j.comp (σ.eqLocus (.id B)).subtype
  have matrix_int_cast : (z.map (Int.castRingHom _)).map τ = z.map (Int.castRingHom A) := Matrix.ext fun _ _ => map_intCast τ _
  obtain ⟨x, b, e'⟩ := lift_congruent_integral_element (Λ := algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) (k := k) (g := z.map (Int.castRingHom _)) γ P₀ ((option_cascade_vanishes_iff (γ.map (mk _))).1 fun t => by
    have := (option_cascade_vanishes_iff ((γ.map τ).map (mk _))).2 (equiv_iff_matrix_eq.1 e ▸ map_weight_support_and_adic_conditions_3 a _) t
    rw [def_option_cascade_map_commutes, ← matrix_int_cast, def_option_cascade_map_commutes] at this
    rw [def_option_cascade_map_commutes]
    exact Matrix.ext fun r r' => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (s _ _ (divisibility_lift_through_ring_map (f := j) m q.ne_top P.1 _ _
      ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this r r')))))
  have e2 : has_relatively_compact_range p (k + 1) g (x.map τ) := equiv_trans_divisibility_relation_filtration e (matrix_int_cast ▸ equiv_symm_divisibility_relation_filtration (prod_X_sub_C_map e' τ))
  have : IsLocalRing B := .of_unique_max_ideal ⟨_, m, fun M h =>
    (m.eq_of_le h.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (prime_in_maximal_ideal_congruence_adic_lifting Q h))).symm⟩
  have v := factorial_unit_in_local_ring hp hc (twisted_discriminant Q)
  obtain ⟨F, _, _, f, hf⟩ := exists_shift_adjusting _ q
  have b' := map_weight_support_and_adic_conditions_3 b (σ.eqLocus (.id B)).subtype
  refine ⟨_, ⟨tag_of (κ.parameterized_level_map B v).1 (κ.parameterized_level_map B v).2 (κ.loc B v _ b'.1 F (f.comp j) ?_) b', Matrix.ext fun r r' => (x r r').2⟩, e2⟩
  have := o.2 F f
  rwa [map_eq_of_congruent_mod_p_pow e2 ((map_natCast f p).symm.trans (hf.ge (Ideal.mem_span_singleton_self _)))] at this
theorem P_idempotent (hp : p.Prime) (hc : c < p) (κ : minimal_idempotent_structure H c) (P : p_adic_complete_regular p A) (a : is_good_transform H.L g) {ε : Fin m → A}
    (o : CompleteOrthogonalIdempotents ε) (q : ∀ i, (span {(p : A), 1 - ε i}).IsPrime) : ∃ η : A, η * η = η ∧
      ∀ (F : Type) [Field F] (f : A →+* F), (f η ≠ 0 → g.map f ∈ G H ⊤ ⊤) ∧ ((p : F) = 0 → g.map f ∈ G H ⊤ ⊤ → f η ≠ 0) := by
  classical
  have v := factorial_unit_in_local_ring hp hc (twisted_discriminant P)
  let s := Finset.univ.filter fun i => ∃ (F : Type) (_ : Field F) (f : A →+* F), (p : F) = 0 ∧ f (ε i) ≠ 0 ∧ g.map f ∈ G H ⊤ ⊤
  have t : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f (ε i) ≠ 0 → f (1 - ε i) = 0 := fun f i z =>
    (mul_eq_zero.1 (by rw [← map_mul, (o.idem i).mul_one_sub_self, map_zero])).resolve_left z
  have t' : ∀ {F : Type} [Field F] (f : A →+* F) {i}, f p = 0 → f (1 - ε i) = 0 → span {(p : A), 1 - ε i} ≤ RingHom.ker f :=
    fun f i x y => Ideal.span_le.2 (Set.pair_subset x y)
  refine ⟨∑ i ∈ s, ε i, o.isIdempotentElem_sum, fun F _ f => ⟨fun z => ?_, fun z h e => ?_⟩⟩
  · obtain ⟨i, hi, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum f ε s ▸ z)
    obtain ⟨F₀, _, f₀, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime f).ne_top
    obtain ⟨F₁, _, _, f₁, rfl⟩ := exists_shift_adjusting M hM.isPrime
    exact κ.p_prime_in_ring v a (RingHom.ker_isPrime f) le (fun _ => id)
      (κ.p_prime_in_ring v a (q i) (t' f₀ ((map_natCast f₀ p).trans x1) (t f₀ c0_prime_bound)) (t' f₁ (prime_in_maximal_ideal_congruence_adic_lifting P hM) (le (t f z))) n0_times_c0_cubed_bound)
  · obtain ⟨i, -, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => f (ε i))
      (by rw [← map_sum, o.complete, map_one]; exact one_ne_zero)
    exact x (by rw [← o.mul_sum_of_mem (s := s) (Finset.mem_filter.2 ⟨Finset.mem_univ i, F, _, f, z, x, h⟩), map_mul, e, mul_zero])

end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
