import Proofs.spanning_family_axioms
import Proofs.approx_fixed_point_relation
import Proofs.poly_growth_integrality
import Proofs.rank_bound_monotonicity

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.polynomial_approximation_axioms
open almost_complex_lattice_automorphic K pair_factorization_definitions
open MvPolynomial hiding funext
variable {r m n b : ℕ}

theorem D1_lt_d {𝒯 : Finset (Finset (Fin r))} {Y : Set (Fin r → ℂ)} {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (B : growth_param_conditions b)
    (l : r + m + n ≤ b) (d : complex_invariance b (· ∈ Y)) (p : analytic_path_structure b Φ) :
    complex_invariance (A 1 b) fun z : (Fin m → ℂ) × ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin n) → ℂ) => ∃ (c c' : ℂ) (x : Fin r → ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      x ∈ Y ∧ (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * (c * z.1 a) →
        eval w Φ = 0) ∧ ∀ q i, z.2 (q, .inl i) = c' * (x q.1 * x i) := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨show r ≤ b by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) m 0 := ⟨show m ≤ b by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) n 0 := ⟨show n ≤ b by omega⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) d).comp
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) p
  exact valuation_bound_implies_coverage B
theorem ad_cubic_commute (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (de : ring_homomorphism_transfer) : axiom_of_functionality := by
  rintro D M k r θ 𝒯 - - bs wt j N m u Γ o Φ b B l d embed_to_r_vector ⟨-, -, -, -, tr⟩ ⟨real_to_complex, -⟩
  have lw : ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, θ (multiplicative_action_instance γ y) = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have scaling_factor_existence : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, pair_factorization_definitions.ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ j • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (real_to_complex y v s s0)).1
  refine P.approx_relation_monotone_approximation_and_algebraic_transfer (?_ : complex_invariance (A 1 b) _) ((sc_from_ack_two B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨v, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨c, c', _, c0, c1, ⟨y, hy, t, t0, rfl⟩, h, h'⟩ := D1_lt_d (n := 0) B (by omega) d embed_to_r_vector _ _ _ _ e
    ⟨s⁻¹, s', _, inv_ne_zero s0, s1, ⟨y, hy, 1, one_ne_zero, rfl⟩, fun w a a' => by
      refine .trans ?_ ((scaling_factor_existence y hy 1 one_ne_zero (s⁻¹ • s • u y o)).2 ⟨o, by rw [inv_smul_smul₀ s0, one_pow, one_smul]⟩
        fun a => w (.inr (some a)))
      refine congrArg (eval · Φ) (funext fun c => ?_)
      rcases c with i | _ | i
      exacts [a i, a', rfl], fun q i => by simp [evaluate_over_D]⟩
  obtain ⟨q, hq⟩ := (scaling_factor_existence y hy t t0 (c • v)).1 fun x => h (Sum.elim (t • θ y) fun o => o.elim (x ⬝ᵥ (c • v)) x) (fun _ => rfl) rfl
  obtain ⟨γ, g, f⟩ := tr q
  have mm := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (((lv D M).1 γ).1 g).1 hy
  have w : D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k ≠ 0 := fun z => bs.model.ne _ mm (by rw [lw γ g y hy, z, zero_smul])
  refine ⟨multiplicative_action_instance γ y, mm, _, _, mul_ne_zero (mul_ne_zero (inv_ne_zero c0) (pow_ne_zero j t0)) (inv_ne_zero (pow_ne_zero j w)),
    mul_ne_zero (inv_ne_zero (mul_ne_zero w w)) (mul_ne_zero c1 (mul_ne_zero t0 t0)), Prod.ext ?_ (funext fun ⟨p, i⟩ => ?_)⟩
  · show v = (_ : ℂ) • u (multiplicative_action_instance γ y) o
    rw [f y hy, pow_mul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero j w), mul_smul]
    exact (eq_inv_smul_iff₀ c0).2 hq
  rcases i with i | i
  · refine (h' p i).trans ?_
    show c' * (t * θ y p * (t * θ y i)) = _ * (θ (multiplicative_action_instance γ y) p ^ 1 * θ (multiplicative_action_instance γ y) i)
    rw [lw γ g y hy, mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w w)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact i.elim0

theorem two_pow_d_le_D {κ ι : Type} [Fintype κ] [Fintype ι] {Y : Set ((κ → ℂ) × (ι → ℂ))} {a : Fin r × Fin r → MvPolynomial κ ℂ} (B : growth_param_conditions b)
    (l : Fintype.card κ + Fintype.card ι + r + n ≤ b) (d : complex_invariance b (· ∈ Y)) (p : ∀ m, analytic_path_structure b (a m)) :
    complex_invariance (A 1 b) fun z : (Fin r → ℂ) × (ι → ℂ) => ∃ (c : ℂ) (v : κ → ℂ), c ≠ 0 ∧ (v, z.2) ∈ Y ∧
      ∀ m, eval v (a m) = c * (z.1 m.1 * z.1 m.2 ^ n) := by
  classical
  have : sc_reaches_class (iterated_ack_right_bound B) (Fintype.card κ) 0 := ⟨by change _ ≤ b; omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) (Fintype.card ι) 0 := ⟨by change _ ≤ b; omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨show r ≤ b by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound B) n 0 := ⟨show n ≤ b by omega⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) d).comp
  have := fun m => transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) (p m)
  exact valuation_bound_implies_coverage B
theorem ad_cubic_quadratic_identity : axiom_of_approximation_type := fun D κ ι _ _ r η θ' Θ k l a Z b c B n p d => by
  refine P.approx_relation_monotone_approximation_and_algebraic_transfer (?_ : complex_invariance (A 1 b) _) ((sc_from_ack_two B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨x, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have s2 := pow_ne_zero (l + 1) s0
  obtain ⟨f, v, f_i_nonzero, ⟨y, hy, s, s', s0, s1, q⟩, h⟩ := two_pow_d_le_D (Y := {w | pair_in_scaled_fiber_product D.X η Z w}) B n d p _ _ _ _ e
    ⟨_, η y, mul_ne_zero (inv_ne_zero s2) t0, ⟨y, hy, 1, s', one_ne_zero, s1, Prod.ext (one_smul _ _).symm rfl⟩, fun m => (congrFun ht m).trans (by
      show t * (Θ y m.1 * Θ y m.2 ^ l) = _ * (s * Θ y m.1 * (s * Θ y m.2) ^ l)
      rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ s2]
      ring)⟩
  obtain ⟨rfl, rfl⟩ : v = s • η y ∧ z = s' • Z y := Prod.ext_iff.1 q
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have k' : ∀ i j, s ^ k * (t * (Θ y i * Θ y j ^ l)) = f * (x i * x j ^ l) := fun i j => by
    have := h (i, j)
    rw [theta_series_lie_algebra.hom_preserves_smul (c.hom.2 _)] at this
    exact (congrArg (s ^ k * ·) (congrFun ht (i, j))).symm.trans this
  obtain ⟨j, ring_int_embedding⟩ : ∃ j, Θ y j ≠ 0 := Function.ne_iff.1 (c.inv y hy).1
  have delta_x_expansion_sum := pow_ne_zero l ring_int_embedding
  have x0 := mul_ne_zero f_i_nonzero (right_ne_zero_of_mul (right_ne_zero_of_mul
    ((k' j j).symm.trans_ne (mul_ne_zero (pow_ne_zero k s0) (mul_ne_zero t0 (mul_ne_zero ring_int_embedding delta_x_expansion_sum))))))
  refine ⟨y, hy, _, s', mul_ne_zero (inv_ne_zero x0) (mul_ne_zero (mul_ne_zero (pow_ne_zero k s0) t0) delta_x_expansion_sum), s1,
    Prod.ext (funext fun i => ?_) rfl⟩
  show x i = _ * Θ y i
  rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ x0]
  linear_combination -k' i j

theorem matrix_int_to_zmod (fl : K.bounded_set_finiteness) (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) : is_regular_zero := fun b B => by
  obtain ⟨-, -, ξ, a1, -, a2, a3, -⟩ := fl _ {z | vanishing_ideal_cone_geometry ((sc_from_ack_two B).tower_10_pow_100 3) z} ((sc_from_ack_two B).f_preserves_bound 3) fun _ h => h
  have reindex_family_via_equiv_structure_transfer_via_reindexing := tower_exp_and_integral_bounds.bound_A_monotone 9 b
  refine ⟨ξ, fun z h => a2.ge (IntermediateField.subset_adjoin _ _ (tower_exp_and_integral_bounds.denominator_monotone h (tower_exp_and_integral_bounds.bound_A_monotone 3 b))), fun n L J r θ Γ ζ h => ?_⟩
  obtain ⟨f, p0, p1, p2⟩ := h.alg
  obtain ⟨𝓔, 𝓧, e1, e2⟩ := h.eqn
  have fin_n_vector := fun G : MvPolynomial (Fin r) ℂ => main_structure_graded_algebra_evaluation_complex.fin_n_vector (c := (sc_from_ack_two B).tower_10_pow_100 4) (G := G) bounded_complex_number_property_holds_root_norm_and_integrality a3 (count_in_set (sc_from_ack_two B) _ 9) (count_in_set (sc_from_ack_two B) _ 9)
  have : ∀ f : MvPolynomial (Option (Fin r)) ℤ, spectral_gap_data b f → ∃ H : MvPolynomial (Option (Fin r)) ℤ, spectral_gap_data (A 9 b) H ∧
      ∀ x, aeval (fun o => o.elim ξ x) H = 0 ↔ aeval (fun o => o.elim ζ x) f = 0 := fun f u =>
    let ⟨G, q_bracket_bound, pm_identity⟩ := Q.H.modify_omega B h.card (analytic_homogeneous_polynomial_framework.shadowing_orbit_matrix_bounds.root_of_integer_poly_is_algebraic B p0 p1 p2) u
    (fin_n_vector G q_bracket_bound).imp fun _ v => ⟨v.1, fun x => (v.2 x).trans (by rw [pm_identity])⟩
  choose! H h1 h2 using this
  refine ⟨h.card.trans reindex_family_via_equiv_structure_transfer_via_reindexing, h.form.imp fun _ u => ⟨u.1, u.2.1.trans reindex_family_via_equiv_structure_transfer_via_reindexing, u.2.2⟩, h.ne, h.sep,
    main_structure_graded_algebra_evaluation_complex.frame_e_is_root_of_cubic (tower_exp_and_integral_bounds.denominator_monotone a1 ((sc_from_ack_two B).up (i := 4) (j := 9))), H '' 𝓔, H '' 𝓧, ?_, e2.trans (Set.ext fun x => ?_)⟩
  · rintro _ (⟨f, u, rfl⟩ | ⟨f, u, rfl⟩)
    exacts [h1 f (e1 f (Or.inl u)), h1 f (e1 f (Or.inr u))]
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, Set.exists_mem_image]
  exact and_congr (forall₂_congr fun f u => (h2 f (e1 f (Or.inl u)) x).symm)
    (exists_congr fun f => and_congr_right fun u => (h2 f (e1 f (Or.inr u)) x).not.symm)

end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.polynomial_approximation_axioms
