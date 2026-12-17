import Proofs.coprime_lift_construction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
open frobenius_lift_framework (map_int_to_rat)
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L M N N' d : ℕ} {r : PerfectoidData e.toLoc} {𝔞 : local_data_structure_p_adic_valuation_galois_2 r N}
  {P P' Q Q' : triplet_structure e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : sq_matrix e.s.N A}
theorem coprime_power_membership (h3 : 3 < p) {j : ℕ} {κ} (h : ∀ M : ℕ, M.Coprime p → ∃ α, multiplier_structure D D (p ^ j) α ∧ p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p α) κ ∧ semiconj_map p α ∈ unit_approximation_set D p 3) :
    κ ∈ unit_approximation_set D p 3 := by
  choose! α u v w using h
  choose! A hA using fun M c => (iff_integral_extension_automorphism.1 (u M c)).2.2.2.2.1
  have p0 : p ^ j ≠ 0 := pow_ne_zero _ hasDerivAt_product_scaled.ne_zero
  haveI : NeZero (p ^ j * p ^ j) := ⟨mul_ne_zero p0 p0⟩
  let cl : ℕ → sq_matrix D.n (ZMod (p ^ j * p ^ j)) := fun M => (A M).map Int.cast
  obtain ⟨c, hc⟩ : ∃ c, ∀ M : ℕ, M.Coprime p → ∃ M' : ℕ, M'.Coprime p ∧ M ∣ M' ∧ cl M' = c := by
    by_contra! z
    choose m s t using z
    exact t _ _ (Nat.Coprime.prod_left fun c _ => s c) (Finset.dvd_prod_of_mem m (Finset.mem_univ _)) rfl
  have key : ∀ M M' : ℕ, M.Coprime p → M'.Coprime p → cl M = cl M' → ∃ Z, map_int_to_rat Z = ((1 : ℕ) : ℚ) • ((α M)⁻¹ * α M') := fun M M' s s' t => by
    obtain ⟨B, hB⟩ := (iff_integral_extension_automorphism.1 (u M s)).2.2.2.2.2
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun a b => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ t a b)
    have q : ((p ^ j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p0
    have : α M' = α M + ((p ^ j : ℕ) : ℚ) • map_int_to_rat (of Z) := Matrix.ext fun a b => mul_left_cancel₀ q (by
      have h1 : ((A M a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M s) a b
      have h2 : ((A M' a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M' s') a b
      have h3 := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds a b)
      rw [Int.cast_sub, h1, h2, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h3
      show _ = _ * (α M a b + _ * (Z a b : ℚ))
      linear_combination h3)
    exact ⟨1 + B * of Z, ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans (show map_int_to_rat 1 + map_int_to_rat _ = _ by
      rw [norm_one_integral_extension_automorphism, mul_integral_extension_automorphism_2, hB, this, mul_add, left_inv_2 (u M s), Nat.cast_one, one_smul, smul_mul_assoc, mul_smul_comm])⟩
  obtain ⟨M₀, c₀, -, t₀⟩ := hc 1 (Nat.coprime_one_left p)
  have i := det_inv_eq_inv_det (p := p) (u M₀ c₀) ▸ inverse_in_level_set h3 (w M₀ c₀)
  rw [← one_mul κ, ← det_mul_inv_eq_one (u M₀ c₀), mul_assoc]
  refine modular_set_mul_closed (w M₀ c₀) (unit_in_level_set h3 fun M _ s => ?_)
  obtain ⟨M', s', l, t⟩ := hc M s
  obtain ⟨-, g1, g2, eta2_over_eta3_cubed, -⟩ := iff_integral_extension_automorphism.1 (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism (u M₀ c₀)) (u M' s'))
  obtain ⟨γ, m, q⟩ := lift_to_set_member (iff_integral_extension_automorphism.2 ⟨one_pos, g1, g2, eta2_over_eta3_cubed, key _ _ c₀ s' (t₀.trans t.symm), by
    rw [Matrix.mul_inv_rev, inv_eq_left_inv (right_inv_2 (u M₀ c₀))]; exact key _ _ s' c₀ (t.trans t₀.symm)⟩) (Nat.coprime_one_left p)
    three_pos (abs_le_one_cases h3) (map_preserves_multiplication_p_adic_valuation_galois_2 (p := p) _ _ ▸ modular_set_mul_closed i (w M' s'))
  exact ⟨γ, m, equiv_iff_valuation.2 fun z => by
    rw [← q, map_preserves_multiplication_p_adic_valuation_galois_2]
    exact (integral_zero_diff (norm_nonneg _)).sandwich_mul_distrib ((equiv_iff_valuation.1 (v M' s') z).mono (norm_monotone_divisibility z l)) (norm_nonneg _) (modular_set_implies_condition i)
      ((equiv_iff_valuation.1 (v M' s') z).symm.integral_of_close_and_integral (nat_le_pow_T z _) (modular_set_implies_condition (w M' s')))⟩
theorem additive_sieve_and_relation_foundation (h : admissible_automorphism e N Γ) (h' : admissible_automorphism e N' Γ') : admissible_automorphism e (N + N') (Γ * Γ') := fun F _ _ f =>
  let ⟨g, u, t⟩ := h F f; let ⟨g', u', t'⟩ := h' F f
  ⟨g * g', mul_mem u u', by rw [Matrix.map_mul, t, t', smul_mul_smul_comm, pow_add]⟩
theorem ring_hom_map_sieve_and_relation_foundation (h : admissible_automorphism e N Γ) (τ : A →+* B) : admissible_automorphism e N (Γ.map τ) := fun F _ _ f => h F (f.comp τ)
theorem unit_two_implies_congruence_zero (t : IsUnit (2 : A)) (h : Γ ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) : admissible_automorphism e 0 Γ := fun _ _ _ f =>
  ⟨_, group_map_ring_hom_preserves_membership f t (fun _ _ => trivial) h, by rw [pow_zero, one_smul]⟩
theorem congruence_one_at_twist : admissible_automorphism e 1 (weight_condition_commute_frobenius p e.H e.μ A) := fun F _ _ f =>
  have z : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero
  ⟨_, algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T (-e.μ) (u := Units.mk0 _ z) trivial trivial), by
    rw [map_weight_support_and_adic_conditions_4, weight_condition_commute_frobenius, frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (wt_mu_dot_product_bound e.toapprox_condition_A i)
    rw [Pi.smul_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0, smul_eq_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ z,
      dotProduct_neg, Int.toNat_of_nonneg (by omega)]
    rfl⟩
theorem congruence_preserved_under_twist {φ : A →+* A} (h : admissible_automorphism e 1 Γ) (N : ℕ) : admissible_automorphism e N (iterate_map_multiply φ Γ N) := by
  induction N with
  | zero => exact fun _ _ _ f => ⟨1, one_mem _, by rw [pow_zero, one_smul]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩
  | succ N i => exact additive_sieve_and_relation_foundation (ring_hom_map_sieve_and_relation_foundation i φ) h
def valuation_subring (e : p_adic_data_structure D 𝒞 p) : Prop := ∀ k : sq_matrix e.s.N e.W, Lie.is_good_transform e.H.L k → e.C (k.map e.W.subtype) ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ → k ∈ algebraic_group_decomposition.G e.H ⊤ ⊤
theorem gcd_in_span_bound (k : set_indicator_representation hensel_lift_structure) (aut : algebraic_group_decomposition.structural_axioms) : set_indicator_representation valuation_subring := (k.tower_le_prod ((existence_of_smaller_element_for_predicate aut).tower_le_prod (existence_of_smaller_element_for_predicate algebraic_group_decomposition.approximate_derivation_structure))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := factorial_invertible_in_subring_bounded (e := e) κ.leaf_2 l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.h_mu_property κ.w_is).iterate_R_ge_two
  have w := u _ o
  have w' := u ℂ (factorial_invertible_in_subring_bounded κ.leaf_2 l j fun _ => trivial)
  rw [(v _ ⊤ (factorial_invertible_in_subring_bounded κ.leaf_2 l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (factorial_invertible_in_subring_bounded κ.leaf_2 l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (one_weight_support_and_adic_conditions (Λ := ⊤)).1
  have q : ∀ {δ : sq_matrix e.s.N ℤ} {k k₀ : sq_matrix e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (map_weight_support_and_adic_conditions_3 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, group_map_ring_hom_preserves_membership j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (group_map_ring_hom_preserves_membership j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact regular_scalar_cancellation (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀
def frame_scalar_multiplication_property (e : p_adic_data_structure D 𝒞 p) : Prop := ∀ d (α : sq_matrix D.n ℚ) y (E : symplectic_change_of_basis e), multiplier_structure D D d α → semiconj_map p α ∈ unit_approximation_set D p 3 → matrix_degree_bounded.Frame e.s y E →
  ∃ g : sq_matrix e.s.N ℂ, g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ) ∧ E * le_pow_base_bound α = g * E
theorem constant_coeff_commutes_with_twist (r : PerfectoidData e.toLoc) (G : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) (N : ℕ) :
    (G.map (r.φ₁ ^ N : _ →+* _)).map constantCoeff = (G.map constantCoeff).map (e.sigma_on_W ^ N : _ →+* _) := by
  induction N with
  | zero => rfl
  | succ N i => rw [← matrix_map_phi_iterate_succ, ← matrix_map_phi_iterate_succ, ← i]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun (local_ring_hom_commutes_with_constant_coeff r) _).symm
namespace hensel_lift_structure
variable (κ : hensel_lift_structure e)
include κ
theorem right_division_in_group {F : Type} [CommRing F] (j : e.W →+* F) {g h : sq_matrix e.s.N F} (u : g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) (v : g * h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) :
    h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [← mul_assoc, mul_eq_one_comm.1 i, one_mul] using mul_mem m v
theorem left_division_in_group {F : Type} [CommRing F] (j : e.W →+* F) {g h : sq_matrix e.s.N F} (u : g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) (v : h * g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) :
    h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [mul_assoc, i, mul_one] using mul_mem v m
theorem iterated_power_tower_bounded_height_finiteness (j : e.W →+* A) : IsUnit (2 : A) := .of_mul_eq_one_right _ ((κ.h_mu_property κ.w_is).map j).iterate_R_ge_two
theorem congruence_from_group_scaling {γ : sq_matrix e.s.N e.W} {h h'} (u : h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) (u' : h' ∈ algebraic_group_decomposition.G e.H ⊤ ⊤)
    (t : h' * γ.map e.W.subtype = (p : e.K) ^ N • h) : admissible_automorphism e N γ := fun F _ _ f => by
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun w z => infinite_divisibility_implies_zero κ.w_is fun n =>
    (ValuationRing.dvd_total _ w).resolve_right fun s => by simpa [z, hasDerivAt_product_scaled.ne_zero] using map_dvd f s
  have s := congrArg (fun M => (h'⁻¹ * M).map (IsFractionRing.lift i : e.K →+* F)) t
  simp only [← mul_assoc, (κ.unit_inverse_in_group u').2.1, one_mul, mul_smul_comm] at s
  refine ⟨_, group_map_ring_hom_preserves_membership (IsFractionRing.lift i) iterate_R_ge_two (fun _ _ => trivial) (mul_mem (κ.unit_inverse_in_group u').2.2 u), Matrix.ext fun a b => ?_⟩
  exact (IsFractionRing.lift_algebraMap i _).symm.trans ((congrFun₂ s a b).trans
    (by rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; rfl))
variable (local_ring_membership_result : local_ring_group_membership_condition e)
include local_ring_membership_result
theorem congruence_pair_from_group_element (u : 𝔞.b ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) : admissible_automorphism e N 𝔞.Γ ∧ admissible_automorphism e 1 𝔞.G := by
  obtain ⟨_, _, γ, w, w', t, -, ⟨g₀, α, α', β, β', rfl, h, -, -, s, -, s'⟩, -⟩ := 𝔞.ok
  have n : ∀ k : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W), weight_condition_and_lattice_diff e.H ⊤ k ∧ k.map constantCoeff = 1 → admissible_automorphism e 0 k := fun k h => unit_two_implies_congruence_zero (κ.iterated_power_tower_bounded_height_finiteness C) (local_ring_membership_result _ C k h.1
    fun i j z => not_isUnit_zero (congrFun₂ (show (k - 1).map constantCoeff = 0 from (constantCoeff.mapMatrix.map_sub k 1).trans
      (sub_eq_zero.2 (h.2.trans (map_one _).symm))) i j ▸ z.map constantCoeff : IsUnit ((0 : sq_matrix e.s.N e.W) i j)))
  have b := h β (by simp)
  have g : admissible_automorphism e 0 g₀ := fun F _ _ f => by
    obtain ⟨g, m, q⟩ := κ.congruence_from_group_scaling (N := 1) w.1 (mul_mem u (G_set_map_sigma_closed w.1)) (w.2.2.trans (by rw [pow_one])) F f
    obtain ⟨g', m', q'⟩ := congruence_one_at_twist (e := e) F f
    rw [Matrix.map_mul, q', smul_mul_assoc] at q
    exact ⟨_, κ.right_division_in_group f m' (smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)) q ▸ m), by rw [pow_zero, one_smul]⟩
  rw [s, s', ← inv_map_ring_hom (bounded_det_F b.1)]
  exact ⟨zero_add N ▸ additive_sieve_and_relation_foundation (n β' (h β' (by simp))) (ring_hom_map_sieve_and_relation_foundation (κ.congruence_from_group_scaling w.1 w'.1 t) C), additive_sieve_and_relation_foundation congruence_one_at_twist (additive_sieve_and_relation_foundation (additive_sieve_and_relation_foundation
    (ring_hom_map_sieve_and_relation_foundation (n _ ⟨action_inverse_id b.1, by rw [inv_map_ring_hom (bounded_det_F b.1), b.2, inv_one]⟩) _) (ring_hom_map_sieve_and_relation_foundation g C)) (n α (h α (by simp))))⟩
theorem group_membership_transfer_via_maximal_ideal {u v : sq_matrix e.s.N e.w.V} (a : weight_condition_and_lattice_diff e.H ⊤ u) (b : weight_condition_and_lattice_diff e.H ⊤ v) (c : algebraic_group_decomposition.comparison_condition (maximalIdeal _) u v)
    (h : v.map e.w.V.subtype ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) : u.map e.w.V.subtype ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
  rw [← nonsing_inv_mul_cancel_right v u (bounded_det_F b), Matrix.map_mul]
  refine mul_mem (group_map_ring_hom_preserves_membership _ (κ.iterated_power_tower_bounded_height_finiteness e.ι) (fun _ _ => trivial) (local_ring_membership_result _ e.ι _ (bounded_mul_F a (action_inverse_id b)) fun i j => ?_)) h
  rw [← mul_nonsing_inv v (bounded_det_F b), ← sub_mul, mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (c i l)
end hensel_lift_structure
theorem conjugation_identity_for (κ : hensel_lift_structure e) {g b h : sq_matrix e.s.N e.K} (u : g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) (N : ℕ) :
    e.iterated_twist (g * b * (g.map e.σ)⁻¹) N (g * h) = g * e.iterated_twist b N h := by
  induction N with
  | zero => rfl
  | succ N i => rw [Loc.iterated_twist, i, Matrix.map_mul, ← mul_assoc, mul_assoc _ _ (g.map _), (κ.unit_inverse_in_group (G_set_map_sigma_closed u)).2.1, mul_one, mul_assoc, Loc.iterated_twist]
theorem relation_transform_under_group_action {a : refined_local_solution_data e.w 𝒞 e.s L} {x h k} (w : uniformly_for_all_pairs a P x h k) (g) : uniformly_for_all_pairs a (P.apply_group_element_at_index g) x (g * h) k :=
  let ⟨E, o, t⟩ := w; ⟨E, o, show e.C g * P.E = _ by rw [t, mul_assoc, degree_bound_smul _ g, Matrix.mul_assoc]⟩
theorem existence_of_transformed_object (κ : hensel_lift_structure e) (coherence_axiom_holds : def_sieve_and_relation_foundation (rfl : coherence_axiom = set_indicator_representation _) e) (s : 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q) {g} (u : g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) :
    ∃ 𝔟 : local_data_structure_p_adic_valuation_galois_2 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.good_tuple_structure_polynomial_representation_and_determinant_solvers (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g) := by
  have w : ∀ h G, e.unit_congruence_pair ⊤ 𝔞.b h G → e.unit_congruence_pair ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (conjugation_identity_for κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, period_domain_seminorm_axiom_bundle P h 𝔞.b → period_domain_seminorm_axiom_bundle (P.apply_group_element_at_index g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (coherence_axiom_holds.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (conjugation_identity_for κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, z, k, z', k', integer_null_vector_existence_result, existence_bound_lie_auxiliary, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', eq_field_map_congruence t g, eq_field_map_congruence t' g, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, z, k, z', k', integer_null_vector_existence_result, existence_bound_lie_auxiliary, ⟨T.1, relation_transform_under_group_action T.2 g⟩,
    ⟨T'.1, (conjugation_identity_for κ u N).symm ▸ relation_transform_under_group_action T'.2 g⟩, l⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
