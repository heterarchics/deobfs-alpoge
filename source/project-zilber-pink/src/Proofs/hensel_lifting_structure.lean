import Proofs.pade_approx_presentation
import Proofs.pair_triple_doubling
import Proofs.padic_lift_structure
import Proofs.graded_hopf_algebra_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open almost_complex_lattice_automorphic.weight_decomposition_data (padic_data_structure lift_condition_for_members lift_ideal_map flat_mul_right lift_ring_homomorphism_compat span_t_le_R_one prime_span_self_condition derivative_transition_matrix frame_structure_pade_approximation_main eq_zero_of_mem_all_powers)
open frobenius_lift_framework (graded_structure)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : sq_matrix n A}
  {Z Z' : vec_2 n A}

variable (p H μ) in
structure hensel_lift_structure : Prop where
  hp : p.Prime
  o : p ≠ 2
  h_mu_property : ∀ {A : Type} [CommRing A], p_adic_complete_regular p A → hypothesis_structure_nonzero_weights H μ A
  to_onnf_abbrev : ∀ {A : Type} [CommRing A] {Λ} {g : sq_matrix n A}, p_adic_complete_regular p A → g ∈ algebraic_group_decomposition.G H Λ ⊤ → weight_condition_and_lattice_diff H Λ g
  wn : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : matrix_inverse_data n m R} {φ : A →+* A} {x G}, a.base_change_data p H μ Λ → p_adic_complete_regular p A → Lift p φ →
    is_eisenstein_conjugate p H a φ x G → index_type_third_coproduct p H μ Λ G ∧ ∀ d, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a d x (φ.comp x) G
  gl_int_to_matrix_R : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : matrix_inverse_data n m R} {Z}, a.base_change_data p H μ Λ → p_adic_complete_regular p A → main_arithmetic_geometry_results H μ Λ Z → ∀ x : R →+* A,
    ∃! x', cell_lifting_data (project_onto_lie_g p A) x x' ∧ ∃ Y, weight_decomposition_data H a (project_onto_lie_g p A) x x' Y ∧ strict_weight_vanishing H μ (Y * ex H ((p : A) • Z))
theorem main_structure_holds (s : algebraic_group_decomposition.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → hensel_lift_structure p H μ := by
  obtain ⟨c, c0, h⟩ := lift_preserves_property_probabilistic_independence_bounds s
  obtain ⟨c1, -, h1⟩ := almost_complex_lattice_automorphic.weight_decomposition_data.special_theta_set _ _ H s
  obtain ⟨c2, -, h2⟩ := almost_complex_lattice_automorphic.weight_decomposition_data.gl_int_to_matrix_R _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P p_lifts_to_ring f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P p_lifts_to_ring).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (prime_span_self_condition hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have scaled_matrix_entry_expansion : IsUnit (2 * 3 : A) := by convert E.scaled_matrix_entry_expansion using 1; norm_num
  have γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A := ⟨isUnit_of_mul_isUnit_left scaled_matrix_entry_expansion, isUnit_of_mul_isUnit_right scaled_matrix_entry_expansion, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.uniform_ball i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from algebraic_group_decomposition.ad_single_basis_image i] at this
    rw [algebraic_group_decomposition.ad_single_basis_image]; exact this⟩
  obtain ⟨g', -, e⟩ := algebraic_group_decomposition.differential_order.G_has_inverses γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), algebraic_group_decomposition.differential_order.group_elements_satisfy_homogeneous_degree_bound γ h⟩, fun i j z => by_contra fun c =>
    z (algebraic_group_decomposition.differential_order.G_subset h i j c)⟩
theorem hensel_lift_induction_scheme {Q : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop}
    (h : ∀ p n l (H : graded_structure n l) μ Λ c, hensel_lift_structure p H μ → Q p H μ Λ c) : uniform_predicate_for_all_primes Q :=
  fun n l H s => (main_structure_holds s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩

theorem hensel_lift_ring_morphism_transfer (h : is_eisenstein_conjugate p H a φ x G) (τ : A →+* B) {ψ : B →+* B} (e : ψ.comp τ = τ.comp φ) : is_eisenstein_conjugate p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  refine ⟨Y.map τ, ?_, Matrix.map_mul⟩
  rw [← RingHom.comp_assoc x τ ψ, e]; exact lift_ideal_map τ (span_t_le_R_one τ) t
theorem map_one_is_zero (d : jacobian_criterion_structure A) : (1 : sq_matrix n A).map d = 0 := by
  ext i j; simp [one_apply, apply_ite d]
theorem hensel_lift_symmetry {d : jacobian_criterion_structure A} {y : R' →+* A} (h : derivation_compatibility_condition_p_adic_valuation_galois_2 H a b d x y g) (e : g' * g = 1) : derivation_compatibility_condition_p_adic_valuation_galois_2 H b a d y x g' := by
  have z := almost_complex_lattice_automorphic.weight_decomposition_data.differential_matrix_data.derivation_matrix_product_levi d g' g
  rw [e, map_one_is_zero] at z
  rw [derivation_compatibility_condition_p_adic_valuation_galois_2, ← mul_one (_ + _), ← mul_eq_one_comm.1 e, ← mul_assoc, add_mul, mul_assoc g', ← h, mul_add, ← add_assoc, ← z, zero_add,
    ← mul_assoc, e, one_mul]
theorem det_is_regular_of_regular_scalar {c : A} (r : IsRegular c) (e : g * g' = c • 1) : IsRegular g.det :=
  (isRegular_mul_iff.1 (by rw [← det_mul, e, det_smul, det_one, mul_one]; exact r.pow _)).1
theorem right_cancel_invertible_matrix {c : A} (r : IsRegular c) (e : g * g' = c • 1) (h : G * g = G' * g) : G = G' :=
  regular_scalar_cancellation r (by rw [← mul_one G, ← mul_one G', ← mul_smul_comm, ← mul_smul_comm, ← e, ← mul_assoc, h, mul_assoc])
theorem teichmuller_unique_hausdorff {I : Ideal A} [IsHausdorff I A] (u : (p : A) ∈ I) (s : ∀ w : R, ∃ a, (p : R) ∣ w - a ^ p) (h : cell_lifting_data I x x') : x' = x := by
  have : ∀ k w, x' w - x w ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      intro w
      obtain ⟨a, b, e⟩ := s w
      obtain ⟨r, f⟩ := Polynomial.powAddExpansion (x a) (x' a - x a) p
      have : x' w - x w = (x' b - x b) * p + (x' a - x a) * (p * x a ^ (p - 1) + r * (x' a - x a)) := by
        rw [add_sub_cancel] at f
        rw [sub_eq_iff_eq_add.1 e]; simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination f
      rw [this, pow_succ]
      exact add_mem (Ideal.mul_mem_mul (ih b) u) (Ideal.mul_mem_mul (ih a) (add_mem (I.mul_mem_right _ u) (I.mul_mem_left _ (h a))))
  exact RingHom.ext fun w => sub_eq_zero.1 (eq_zero_of_mem_all_powers (I := I) fun k => Ideal.pow_le_pow_right k.le_succ (this k w))
theorem exists_pth_power_mod_p (w : growth_condition_siegel_parabolic_covering p W) (c : W) : ∃ a, (p : W) ∣ c - a ^ p := by
  have := Ideal.Quotient.nontrivial_iff.2 w.2.2.1.ne_top
  have := (Ideal.Quotient.mk (project_onto_lie_g p W)).domain_nontrivial
  obtain ⟨a, e⟩ := w.2.2.2 _ (Polynomial.monic_X_pow_sub_C c w.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C w.1.pos]; exact_mod_cast w.1.pos)
  exact ⟨a, dvd_sub_comm.1 (by simpa using e)⟩
theorem property_z_monotone_in_R (h : Lie.is_good_transform H.L g) : weight_condition_and_lattice_diff H ⊤ g := ⟨h, fun _ _ _ => trivial⟩
theorem tag_of : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g ↔ weight_condition_and_lattice_diff H ⊤ g ∧ strict_weight_vanishing H μ g ∧ strict_weight_vanishing H (-μ) g := by
  have z : ∀ i j, H.wt i - H.wt j ∈ algebraic_group_decomposition.weight_ker_subgroup ⊤ μ ↔ H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := fun i j => by
    simp [algebraic_group_decomposition.weight_ker_subgroup, sub_eq_zero]
  simp only [weight_condition_and_lattice_diff, strict_weight_vanishing, z, dotProduct_neg]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ _ => trivial⟩, fun i j c => by_contra fun e => c.ne (h.2 i j e), fun i j c =>
    by_contra fun e => c.ne (by rw [h.2 i j e])⟩, fun h => ⟨h.1.1, fun i j e => by
      have := mt (h.2.1 i j) e; have := mt (h.2.2 i j) e; omega⟩⟩
theorem commutes_with_root_element (h : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) : g * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * g := by
  ext i j
  rw [weight_condition_commute_frobenius, mul_diagonal, diagonal_mul, mul_comm]
  by_cases e : g i j = 0
  · rw [e, mul_zero, mul_zero]
  · have := mt ((tag_of.1 h).2.1 i j) e
    have := mt ((tag_of.1 h).2.2 i j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    rw [show H.wt j ⬝ᵥ μ = H.wt i ⬝ᵥ μ by omega]
theorem diagonal_satisfies_relation (d : Fin n → A) : strict_weight_vanishing H μ (diagonal d) := iff_nonneg.2 (diagonal_matrix_weight_support (to_nat_primrec μ).zero_mem d)
theorem ad_eq_implies_ex_eq (h : g * ad H.L A Z = ad H.L A Z' * g) : g * ex H Z = ex H Z' * g := by
  rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq, sq, ← mul_assoc, h,
    mul_assoc, h, mul_assoc]

namespace hensel_lift_structure
variable (K : hensel_lift_structure p H μ) (ok : a.base_change_data p H μ Λ) (P : p_adic_complete_regular p A)
include K ok P
theorem unique_transition_matrix (h : cell_lifting_data (project_onto_lie_g p A) x x') : ∃! Y, weight_decomposition_data H a (project_onto_lie_g p A) x x' Y := (lift_condition_for_members ok).unique_transition_matrix K.hp (prime_span_self_condition K.hp K.o P) h
theorem cocycle_property {x'' Y'} (t : weight_decomposition_data H a (project_onto_lie_g p A) x x' Y) (t' : weight_decomposition_data H a (project_onto_lie_g p A) x' x'' Y') : weight_decomposition_data H a (project_onto_lie_g p A) x x'' (Y' * Y) :=
  (lift_condition_for_members ok).transition_matrix_transitivity K.hp (prime_span_self_condition K.hp K.o P) t.1 t t'.1 t'
theorem implies_conditions (t : weight_decomposition_data H a (project_onto_lie_g p A) x x' Y) : weight_condition_and_lattice_diff H Λ Y ∧ ∀ i j, (p : A) ∣ (Y - 1) i j :=
  (lift_condition_for_members ok).implies_conditions K.hp (prime_span_self_condition K.hp K.o P) t.1 t
theorem identity_lift_relation (x : R →+* A) : weight_decomposition_data H a (project_onto_lie_g p A) x x 1 := by
  obtain ⟨Y, t, u⟩ := K.unique_transition_matrix ok P (x := x) fun f => (sub_self (x f)).symm ▸ zero_mem _
  exact (K.implies_conditions ok P t).1.1.1.mul_eq_left.1 (u _ (K.cocycle_property ok P t t)) ▸ t
theorem unique_G_for_lift (p_lifts_to_ring : Lift p φ) (x : R →+* A) : ∃! G, is_eisenstein_conjugate p H a φ x G := by
  obtain ⟨Y, t, u⟩ := K.unique_transition_matrix ok P (lift_ring_homomorphism_compat (x := x) p_lifts_to_ring ok.pad.2)
  exact ⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => u Y' t' ▸ e⟩
theorem compatibility_of_G_with_map (e : φ.comp x = x.comp a.φ) : is_eisenstein_conjugate p H a φ x (a.G.map x) := ⟨1, e ▸ K.identity_lift_relation ok P _, (one_mul _).symm⟩
theorem functoriality_of_witt_lift (h_out_component : b.base_change_data p H μ Λ') {η : R' →+* R} {Γ G₀ : sq_matrix n R} (fl : ∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a b (a.d i) (.id R) η Γ)
    (f : is_eisenstein_conjugate p H b a.φ η G₀) (c : commutes_with_all_tovs a.φ a.G G₀ Γ) (f1 : is_eisenstein_conjugate p H a φ x G) (f2 : is_eisenstein_conjugate p H b φ (x.comp η) G') :
    commutes_with_all_tovs φ G G' (Γ.map x) := by
  obtain ⟨covering_property_fast_growing_bounds_algebraic, t0, rfl⟩ := f
  obtain ⟨eigenvalue_condition_pullback, t1, rfl⟩ := f1
  obtain ⟨homogeneous_valuation_norm_bounds, t2, rfl⟩ := f2
  obtain ⟨Y, t, -⟩ := K.unique_transition_matrix h_out_component P (x := (x.comp a.φ).comp η) (x' := (φ.comp x).comp η) fun f => t1.1 (η f)
  have g_inverse_lipschitz : covering_property_fast_growing_bounds_algebraic.map x * b.G.map (x.comp η) * Γ.map x = Γ.map (x.comp a.φ) * a.G.map x := by
    have := congrArg (·.map x) c
    simp only [Matrix.map_mul] at this
    exact this
  rw [commutes_with_all_tovs, (K.unique_transition_matrix h_out_component P t2.1).unique t2 (K.cocycle_property h_out_component P (lift_ideal_map x (span_t_le_R_one x) t0) t), mul_assoc Y, mul_assoc Y, g_inverse_lipschitz, ← mul_assoc,
    (lift_condition_for_members ok).transition_matrix_ring_homomorphism_compat K.hp (prime_span_self_condition K.hp K.o P) t1.1 t1 (lift_condition_for_members h_out_component) fl t, mul_assoc]
  rfl
end hensel_lift_structure
theorem functoriality_of_witt_lift : congruence_compatibility := hensel_lift_induction_scheme fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ h_out_component fl f c _ _ _ _ P _ => K.functoriality_of_witt_lift ok P h_out_component fl f c

end almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
