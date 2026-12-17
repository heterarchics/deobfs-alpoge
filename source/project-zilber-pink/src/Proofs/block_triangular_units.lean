import Proofs.loc_integral_matrix_conds
import Proofs.integral_extension_automorphism_2
import Proofs.commutator_pigeonhole
import Proofs.frobenius_stabilizing_elements

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
section
variable {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : sq_matrix n R}
theorem iff_nonneg : strict_weight_vanishing H μ g ↔ g.BlockTriangular fun i => OrderDual.toDual (H.wt i ⬝ᵥ μ) := ⟨fun h i j a => h i j a, fun h _ _ a => h a⟩
theorem strict_weight_vanishing.mul (h : strict_weight_vanishing H μ g) (h' : strict_weight_vanishing H μ g') : strict_weight_vanishing H μ (g * g') := iff_nonneg.2 ((iff_nonneg.1 h).mul (iff_nonneg.1 h'))
theorem strict_weight_vanishing.action_preserves_membership (h : strict_weight_vanishing H μ g) (u : IsUnit g) : strict_weight_vanishing H μ g⁻¹ :=
  haveI := u.invertible
  iff_nonneg.2 (blockTriangular_inv_of_blockTriangular (iff_nonneg.1 h))
theorem strict_weight_vanishing.map {R' : Type} [CommRing R'] (h : strict_weight_vanishing H μ g) (f : R →+* R') : strict_weight_vanishing H μ (g.map f) := fun i j a =>
  (congrArg f (h i j a)).trans (map_zero f)
theorem unit_mul_inv_eq_one_p_adic_valuation_galois_2 (u : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)⟩
theorem map_inv' {R' : Type} [CommRing R'] (u : IsUnit g) (f : R →+* R') : g⁻¹.map f = (g.map f)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).1, Matrix.map_one _ (map_zero f) (map_one f)])).symm
variable (H μ) in
def FullRankSubmoduleExpression (g g' : sq_matrix n R) : Prop := IsUnit g ∧ ∃ k, IsUnit k ∧ strict_weight_vanishing H μ k ∧ g' = g * k
theorem FullRankSubmoduleExpression.u (h : FullRankSubmoduleExpression H μ g g') : IsUnit g' := let ⟨a, _, b, _, e⟩ := h; e ▸ a.mul b
theorem FullRankSubmoduleExpression.symm (h : FullRankSubmoduleExpression H μ g g') : FullRankSubmoduleExpression H μ g' g := let ⟨_, k, b, c, e⟩ := h
  ⟨h.u, k⁻¹, isUnit_nonsing_inv_iff.2 b, c.action_preserves_membership b, by rw [e, Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 b).1, Matrix.mul_one]⟩
theorem FullRankSubmoduleExpression.trans {g''} (h : FullRankSubmoduleExpression H μ g g') (h' : FullRankSubmoduleExpression H μ g' g'') : FullRankSubmoduleExpression H μ g g'' :=
  let ⟨a, k, b, c, e⟩ := h
  let ⟨_, k', b', c', e'⟩ := h'
  ⟨a, k * k', b.mul b', c.mul c', by rw [e', e, Matrix.mul_assoc]⟩
theorem FullRankSubmoduleExpression.of_exists_and_bound (u : IsUnit g) (u' : IsUnit g') (h : strict_weight_vanishing H μ (g⁻¹ * g')) : FullRankSubmoduleExpression H μ g g' :=
  ⟨u, _, (isUnit_nonsing_inv_iff.2 u).mul u', h, by rw [← Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).1, Matrix.one_mul]⟩
theorem FullRankSubmoduleExpression.f (h : FullRankSubmoduleExpression H μ g g') : strict_weight_vanishing H μ (g⁻¹ * g') := by
  obtain ⟨a, k, -, c, rfl⟩ := h
  rwa [← Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 a).2, Matrix.one_mul]
theorem FullRankSubmoduleExpression.left {a} (h : FullRankSubmoduleExpression H μ g g') (u : IsUnit a) : FullRankSubmoduleExpression H μ (a * g) (a * g') :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨u.mul b, k, c, d, by rw [e, Matrix.mul_assoc]⟩
theorem FullRankSubmoduleExpression.map {R' : Type} [CommRing R'] (h : FullRankSubmoduleExpression H μ g g') (f : R →+* R') : FullRankSubmoduleExpression H μ (g.map f) (g'.map f) :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨b.map f.mapMatrix, k.map f, c.map f.mapMatrix, d.map f, by rw [e, Matrix.map_mul]⟩
theorem ad_intertwining_map {R' : Type} [CommRing R'] {Lt : structure_alt_jac n} (h : L.parabolic_automorphism_structure Lt g) (f : R →+* R') : L.parabolic_automorphism_structure Lt (g.map f) := fun y => by
  have e : ∀ x, (ad Lt R x).map f = ad Lt R' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_finset_sum, L.ad_finset_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.map f) (h (Pi.single i 1))
  have s : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun j => by simp [Pi.single_apply, apply_ite f]
  simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ f ∘ Pi.single i 1 from
    funext (RingHom.map_mulVec f g _), s] at this
  rw [mulVec_smul, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc, this]
theorem g_set_elements_are_units (σ : algebraic_group_decomposition.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : sq_matrix n F} (h : g ∈ algebraic_group_decomposition.G H Λ A) : IsUnit g :=
  IsUnit.of_mul_eq_one _ (inverse_in_group σ h).2.1
theorem t_set_preserved_under_map {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ algebraic_group_decomposition.T H ⊤) : g.map φ ∈ algebraic_group_decomposition.T H ⊤ :=
  (algebraic_group_decomposition.t_upper_bound fun ν u _ _ => Submonoid.mem_comap.2 ((algebraic_group_decomposition.phi_map_matrix_commutes φ ν u).symm ▸ algebraic_group_decomposition.unit_action_in_T ν trivial trivial) :
    algebraic_group_decomposition.T H ⊤ ≤ (algebraic_group_decomposition.T H ⊤).comap φ.mapMatrix) h
theorem assoc_twist_by_t_element (σ : algebraic_group_decomposition.Std H) {w t : sq_matrix n ℂ} (hw : w ∈ algebraic_group_decomposition.N H Λ ⊤) (ht : t ∈ algebraic_group_decomposition.T H ⊤) (τ : ℂ →+* ℂ) : FullRankSubmoduleExpression H μ w (t * w.map τ) := by
  obtain ⟨c, hc⟩ := algebraic_group_decomposition.differential_order.graded_hopp_exists_for_large_factorial σ
  obtain ⟨-, ω, m, -⟩ := (hc c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).normal_subgroup_in_torus hw
  have u := g_set_elements_are_units σ hw.1
  refine .of_exists_and_bound u ((g_set_elements_are_units σ (Λ := Λ) (algebraic_group_decomposition.torus_in_group_G ht)).mul (u.map τ.mapMatrix)) fun i j a => ?_
  exact algebraic_group_decomposition.differential_order.spanning_communicator_condition.coprimality_of_Z_up (w := ω) ((algebraic_group_decomposition.differential_order.torus_weight_shifted_refl ht).mul fun a b f => (congrArg τ (m a b f)).trans (map_zero τ)) (m.action_preserves_membership (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).1) i j
    fun e => by rw [sub_eq_zero.1 e] at a; exact a.false
theorem ex_is_unit {Z : vec_2 n ℂ} (h : main_arithmetic_geometry_results H μ Λ Z) : IsUnit (ex H Z) := by
  have h1 : ∀ i j, ad H.L ℂ Z i j ≠ 0 → H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ := fun i j e => by
    rw [ad, Matrix.sum_apply] at e
    obtain ⟨k, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    rw [H.to_onnf_abbrev k j i fun z => e (by simp [z]), add_dotProduct, (h k (left_ne_zero_of_mul e)).1]
    omega
  have h2 : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : sq_matrix n ℂ) i j := fun i j e => by
    have a : ad H.L ℂ Z i j = 0 := by_contra fun z => (h1 i j z).not_ge e
    have b : (ad H.L ℂ Z ^ 2) i j = 0 := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by_contra fun z =>
        ((h1 _ _ (left_ne_zero_of_mul z)).trans (h1 _ _ (right_ne_zero_of_mul z))).not_ge e
    simp [ex, a, b]
  have h3 : (ex H Z).BlockTriangular fun i => H.wt i ⬝ᵥ μ := fun i j a =>
    (h2 i j a.le).trans (one_apply_ne fun e => by rw [e] at a; exact a.false)
  rw [isUnit_iff_isUnit_det, h3.det, Finset.prod_eq_one fun a _ => ?_]
  · exact isUnit_one
  rw [show (ex H Z).toSquareBlock _ a = 1 from Matrix.ext fun i j => (h2 _ _ (j.2.trans i.2.symm).le).trans (by
    simp [Matrix.one_apply, Subtype.ext_iff]), det_one]
end
section
variable {p : ℕ} {e : Loc p} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} {b h h' : sq_matrix e.s.N e.K}
theorem sigma_power_preserves_subring (k : ℕ) : ∀ a ∈ e.W.toSubring, (e.σ ^ k : e.K ≃+* e.K).toRingHom a ∈ e.W.toSubring := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact fun a h => pow_succ e.σ k ▸ ih _ (e.sigma_on_W ⟨a, h⟩).2
theorem sigma_inv_preserves_subring : ∀ a ∈ e.W.toSubring, e.σ.symm.toRingHom a ∈ e.W.toSubring := fun a h => (e.valuation_power_set_bound _).2 (by
  refine ((e.v.fr _).1.symm.trans (congrArg e.v.ν (e.hK.1 (e.σ.symm a)).symm)).trans_le ?_
  rw [e.σ.apply_symm_apply]
  exact (e.valuation_power_set_bound _).1 h)
theorem ideal_fixed_by_sigma : (e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ).map e.σ = e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ := (algebraic_group_decomposition.phi_map_matrix_commutes e.σ.toRingHom e.μ e.ϖ).trans
  (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))
theorem stable_under_p_adic_valuation_galois_2 (hb : b ∈ algebraic_group_decomposition.G e.H Λ ⊤) (σb : b.map e.σ = b) (x : e.full_theorem_hypotheses_bundle Λ e.μ b h) (N : ℕ) : e.full_theorem_hypotheses_bundle Λ e.μ b (e.iterated_twist b N h) := by
  induction N with
  | zero => exact x
  | succ N ih =>
    obtain ⟨a, k, c, k', c', d⟩ := ih
    have m := fun {g} => map_preserves_group_membership (H := e.H) (Λ := Λ) (g := g) two_ne_zero.isUnit (e.σ ^ 1 : e.K ≃+* e.K).toRingHom (sigma_power_preserves_subring 1)
    rw [pow_one] at m
    refine ⟨mul_mem hb (map_preserves_group_membership two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) a), _, m c, _, m c', ?_⟩
    have := congrArg (·.map e.σ) d
    simp only [Matrix.map_mul, σb, ideal_fixed_by_sigma] at this
    rw [Loc.iterated_twist, Matrix.mul_inv_rev, Matrix.mul_assoc _ b⁻¹, (inverse_in_group e.hH.1 hb).2.2, Matrix.mul_one, Matrix.map_mul, σb,
      ← Matrix.mul_assoc]
    exact (map_inv' (g_set_elements_are_units e.hH.1 a) e.σ.toRingHom ▸ this :)
theorem exists_conjugation_decomposition (x : e.full_theorem_hypotheses_bundle Λ e.μ b h) : ∃ h' ∈ algebraic_group_decomposition.G e.H Λ ⊤, e.equivalence_mod_G h h' ∧
    ∃ k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have m := map_preserves_group_membership two_ne_zero.isUnit e.σ.symm.toRingHom sigma_inv_preserves_subring (inverse_in_group e.hH.1 c').1
  refine ⟨_, mul_mem a (monotone_of_G le_rfl le_top m), ⟨_, monotone_of_G le_top le_rfl m, rfl⟩, _, mul_mem (inverse_in_group e.hH.1 m).1 c, ?_⟩
  rw [Matrix.map_mul, show (k'⁻¹.map e.σ.symm.toRingHom).map e.σ = k'⁻¹ from Matrix.ext fun _ _ => e.σ.apply_symm_apply _,
    Matrix.mul_inv_rev, Matrix.mul_assoc _ h⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k'⁻¹, d, Matrix.mul_assoc _ k',
    (inverse_in_group e.hH.1 c').2.1, Matrix.mul_one, Matrix.mul_assoc]
theorem Loc.equivalence_mod_G.symm (x : e.equivalence_mod_G h h') : e.equivalence_mod_G h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (inverse_in_group e.hH.1 a).1, by rw [b, Matrix.mul_assoc, (inverse_in_group e.hH.1 a).2.1, Matrix.mul_one]⟩
theorem Loc.equivalence_mod_G.trans {h''} (x : e.equivalence_mod_G h h') (y : e.equivalence_mod_G h' h'') : e.equivalence_mod_G h h'' :=
  let ⟨k, a, b⟩ := x
  let ⟨k', a', b'⟩ := y
  ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem Loc.equivalence_mod_G.ultrafilter_prod {f : ℕ} (x : e.equivalence_mod_G h (h.map (e.σ ^ f : e.K ≃+* e.K))) (i : ℕ) :
    e.equivalence_mod_G h (h.map (e.σ ^ (f * i) : e.K ≃+* e.K)) := by
  induction i with
  | zero => exact ⟨1, one_mem _, (Matrix.mul_one h).symm⟩
  | succ i ih =>
    obtain ⟨k, a, b⟩ := x
    refine ih.trans ⟨_, map_preserves_group_membership two_ne_zero.isUnit _ (sigma_power_preserves_subring (f * i)) a, ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact (congrArg (·.map (e.σ ^ (f * i) : e.K ≃+* e.K)) b).trans Matrix.map_mul
theorem unit_ratio_power_in_T {ϱ : sq_matrix e.s.N ℂ} (u : IsUnit ϱ) {τ : ℂ ≃+* ℂ} (x : ϱ⁻¹ * ϱ.map τ ∈ algebraic_group_decomposition.T e.H ⊤) (i : ℕ) :
    ϱ⁻¹ * ϱ.map (τ ^ i : ℂ ≃+* ℂ) ∈ algebraic_group_decomposition.T e.H ⊤ := by
  induction i with
  | zero => exact (show ϱ⁻¹ * ϱ = 1 from (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).2).symm ▸ one_mem _
  | succ i ih =>
    have := mul_mem x (t_set_preserved_under_map τ.toRingHom ih)
    rw [Matrix.map_mul, map_inv' u, Matrix.mul_assoc, ← Matrix.mul_assoc (ϱ.map τ),
      show ϱ.map τ * (ϱ.map τ.toRingHom)⁻¹ = 1 from (unit_mul_inv_eq_one_p_adic_valuation_galois_2 (u.map τ.toRingHom.mapMatrix)).1, Matrix.one_mul] at this
    rw [pow_succ']
    exact this
theorem valuation_eigenvector_zero {ϱ : sq_matrix e.s.N ℂ} (u : IsUnit ϱ) {j : sq_matrix e.s.N e.K} (t : e.is_toroidal_homomorphism ϱ j) (s : e.S ((j - 1) ^ e.s.N)) (i) :
    e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1 := by
  obtain ⟨d, hd⟩ := algebraic_group_decomposition.torus_element_is_diagonal t.2
  let f := (matrix_conjugate (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).2 (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).1).comp e.K.subtype.mapMatrix
  have h1 : e.C ((j - 1) ^ e.s.N) * ϱ = ϱ * diagonal ((d - 1) ^ e.s.N) := by
    rw [← diagonal_pow, show diagonal (d - 1) = diagonal d - 1 from (diagonal_sub d 1).symm, ← hd,
      show ϱ⁻¹ * e.C j * ϱ = f j from rfl, ← map_one f, ← map_sub, ← map_pow, show f _ = ϱ⁻¹ * e.C _ * ϱ from rfl,
      Matrix.mul_assoc, ← Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).1, Matrix.one_mul]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (ϱ k i)) ⟨i, Finset.mem_univ i⟩
  obtain ⟨k', h0⟩ := algebraic_group_decomposition.differential_order.invertible_matrix_nonzero_column (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).1 i
  have h2 : 0 < e.w.V.valuation (ϱ k i) := ((Valuation.pos_iff _).2 h0).trans_le (hk k' (Finset.mem_univ _))
  have h3 : e.w.V.valuation ((e.C ((j - 1) ^ e.s.N) * ϱ) k i) < e.w.V.valuation (ϱ k i) := by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ h2.ne' fun l _ => ?_
    exact (e.w.V.valuation.map_mul _ _).trans_lt
      ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.lower_tail_sup.2 (s k l))))
  rw [h1, mul_diagonal, map_mul, mul_lt_iff_lt_one_right h2, Pi.pow_apply, map_pow] at h3
  rw [hd, diagonal_apply_eq]
  exact e.lower_tail_sup.1 (not_le.1 fun a => h3.not_ge (one_le_pow₀ a))
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p}
theorem shift_le_x.apply_group_element_at_index {P : triplet_structure e} {c x h} (a : shift_le_x P c x h) (g) : shift_le_x (P.apply_group_element_at_index g) c x (e.C g * h) := by
  obtain ⟨a1, a2, Q, ⟨d, c, α, hk, e1, e2, g_inverse_lipschitz⟩, k, E₀, on, eventually_property_c_at_top⟩ := a
  exact ⟨a1, a2, Q.apply_group_element_at_index g, ⟨d, c, α, hk, e1, e2, (Matrix.mul_assoc _ _ _).trans (congrArg _ g_inverse_lipschitz)⟩, k, E₀, on,
    (congrArg _ eventually_property_c_at_top).trans (Matrix.mul_assoc _ _ _).symm⟩
theorem Eq.rfl' (P : triplet_structure e) : Eq P P := ⟨1, Nat.coprime_one_left p, 1, positive_d, (hom_identity_action _).symm, by rw [map_preserves_one_p_adic_valuation_galois_2, Matrix.one_mul],
  by rw [one_integral_extension_automorphism, Matrix.mul_one]⟩
theorem trivial_power {P : triplet_structure e} {c x h} (a : shift_le_x P c x h) : compatible_data (e.v.σ ^ 0) P P := by
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨c, x, x, h, a, a, fun _ => rfl, P.y, fun _ => 1, 1, P.E, (C.one _ hy _ _).2 ⟨1, one_mem _, by simp [multiplicative_action_instance],
    fun _ _ i j => by simp⟩, fun M _ _ => equiv_iff_valuation.2 fun q => ?_, (Matrix.one_mul P.a).symm ▸ Eq.rfl' P⟩
  rw [show matrix_degree_bounded.map_int_to_rat (1 : sq_matrix D.n ℤ) = 1 from K.norm_one_integral_extension_automorphism, map_preserves_one_p_adic_valuation_galois_2]
  exact integral_zero_diff (norm_nonneg _)

omit [Fact p.Prime] in
theorem pass (good : base_data_existence_prop) (grp : ring_structure_axiom) (red : self_referential_property) (coherence_axiom_holds : coherence_axiom) (property_one_from_group_and_function : equivariant_polynomial_functor_property) (p_adic_norm_bound : extension_existence_property) (p_adic_solution_uniqueness_implies_norm_bound : norm_and_theta_exp_bound) (monomial_sum_is_homogeneous : refinement_property) : secondary_implication_prop :=
    fun D C g ite_choice => by
  obtain ⟨cG, hG, good⟩ := good g.toapprox_condition_A
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, red⟩ := red D C g ite_choice
  obtain ⟨abs_le_one_cases, -, coherence_axiom_holds⟩ := coherence_axiom_holds D C g ite_choice
  obtain ⟨main_result_step_three, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D C g ite_choice
  obtain ⟨linear_bound_coefficient, -, p_adic_norm_bound⟩ := p_adic_norm_bound D C g ite_choice
  obtain ⟨main_result_final, -, p_adic_solution_uniqueness_implies_norm_bound⟩ := p_adic_solution_uniqueness_implies_norm_bound D C g ite_choice
  obtain ⟨main_classification_result, -, monomial_sum_is_homogeneous⟩ := monomial_sum_is_homogeneous D C g ite_choice
  obtain ⟨kappa_injective, transition_matrix_existence⟩ : ∃ kappa_injective, kappa_injective = c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + cG + 3 := ⟨_, rfl⟩
  have hk : 0 < cG * kappa_injective := Nat.mul_pos hG (by omega)
  have le : kappa_injective ≤ cG * (cG * kappa_injective) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * kappa_injective), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y height_bound_from_derivations_weight_support_and_adic_conditions Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, gamma_inv_map, matrix_conjugate, _⟩ weighted_assignment_eval t1 t2 hB => ?_⟩
  have indicator_vec := binomial_coefficient_divisibility (p := p) (c := cG) hk
  generalize cG * (cG * kappa_injective) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, minimum_exponential_sum_implies_zero_derivative⟩ := red p e eg (by omega)
  obtain ⟨n1, shift_two⟩ := coherence_axiom_holds p e eg (by omega)
  replace property_one_from_group_and_function := property_one_from_group_and_function p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, f_i_nonzero, f1, f2, l_fixes_vector_c⟩, identity_germ, eqv_scaling⟩ := good p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A eg) (by omega) Λ b ϱ B weighted_assignment_eval t1 t2 hB
  have hb : b ∈ algebraic_group_decomposition.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := weighted_assignment_eval
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (monotone_of_G le_rfl le_top a) (algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T _ trivial trivial))) (monotone_of_G le_rfl le_top a')
  obtain ⟨Q, y⟩ := height_bound_from_derivations_weight_support_and_adic_conditions.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨monotone_of_G le_top le_rfl a, k, monotone_of_G le_top le_rfl c, k', monotone_of_G le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two (by omega)) (inverse_in_group σ hW).1 i k))
  obtain ⟨h'', map_int_poly_to_rat, s1⟩ := height_bound_from_derivations_weight_support_and_adic_conditions.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, mul_W_is_zero, eval_poly_mv_at⟩ := exists_conjugation_decomposition (stable_under_p_adic_valuation_galois_2 hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := p_adic_norm_bound p e eg (by omega) Λ Q h'' b h map_int_poly_to_rat (s1.symm.trans s2) hΛ ⟨k, mul_W_is_zero, eval_poly_mv_at⟩
  obtain ⟨w, hw, eqv_scaling⟩ := eqv_scaling (c * (B + 1))
  obtain ⟨z, scalar_mul_preserves_valuation, fin2_to_int_embedding, frobenius_lift_degree_bound_result⟩ := eqv_scaling _ hΛ s2 ⟨k, monotone_of_G le_top le_rfl mul_W_is_zero, eval_poly_mv_at⟩
  have g_at_base : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', h_size_bound_11, evaluation_norm_bound, on, fg⟩ := p_adic_solution_uniqueness_implies_norm_bound p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) scalar_mul_preserves_valuation (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ g_at_base.ne', Real.rpow_neg_one]; exact fin2_to_int_embedding i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ g_at_base]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ g_at_base]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have set_is_unit := g_set_elements_are_units σ t1.1
  have case_split_complex_function := g_set_elements_are_units σ on.2.2.2.2.1
  have h_gaussian_family := ((g_set_elements_are_units σ hΛ).map e.K.subtype.mapMatrix).mul (ex_is_unit scalar_mul_preserves_valuation)
  have ackermann_13 : FullRankSubmoduleExpression e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((FullRankSubmoduleExpression.of_exists_and_bound (set_is_unit.mul (g_set_elements_are_units σ hw.1)) h_gaussian_family (by rw [← Matrix.mul_assoc]; exact frobenius_lift_degree_bound_result)).trans (FullRankSubmoduleExpression.of_exists_and_bound case_split_complex_function h_gaussian_family fg).symm).trans
      ⟨case_split_complex_function, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have solve_linear_system : ∀ η ∈ e.good_p_adic_elements, ∀ c x h, shift_le_x (Z.mul_preservation η) c x h → FullRankSubmoduleExpression e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ az).2.2.2.2 η m c x h a
    FullRankSubmoduleExpression.trans ⟨isUnit_of_mul_isUnit_left (d ▸ ackermann_13.u), k, g_set_elements_are_units σ a, b, d⟩ ackermann_13.symm
  have pow_in_good_set : ∀ n : ℕ, γ ^ n ∈ e.good_p_adic_elements ∧ γ ^ n ∈ unit_approximation_set D p 3 := fun n => by
    have : γ ^ n ∈ unit_approximation_set D p 3 := Nat.rec (pow_zero γ ▸ K.one_in_modular_set) (fun n ih => pow_succ γ n ▸ K.modular_set_mul_closed ih gamma_inv_map) n
    exact ⟨approximation_subgroup_membership_from_level3 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', compatible_data (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.mul_preservation (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := map_int_poly_to_rat
      exact ⟨Q, trivial_power a, by rw [pow_zero, one_p_adic_valuation_galois_2_2]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have matrix_right_inverse := property_one_from_group_and_function 1
      rw [pow_one] at matrix_right_inverse
      obtain ⟨Q'', a3⟩ := (matrix_right_inverse Q').1 _ _ _ a2
      refine ⟨Q'', ((property_one_from_group_and_function n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← mul_p_adic_valuation_galois_2_5]
      exact height_bound_from_derivations_weight_support_and_adic_conditions.matrix_conjugate _ _ _ _ _ _ a' (((matrix_right_inverse P).2 _ matrix_conjugate).2.1 _ (pow_in_good_set n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨h_size_bound_11, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, ackermann_13.u, L.parabolic_automorphism_structure.mul ((existence_bound_constant σ ℂ).G_is_in_domain on.2.2.2.2.1).2 (ad_intertwining_map Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp coordinate_growth_bound => ?_, Nat.mul_pos f_i_nonzero hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans indicator_vec, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le g_at_base (Nat.cast_le.2 (by omega)))
  · have h1 := height_bound_from_derivations_weight_support_and_adic_conditions.uniq _ _ _ _ _ _ _ (height_bound_from_derivations_weight_support_and_adic_conditions.hk _ _ _ _ η pp.1.1 y) (height_bound_from_derivations_weight_support_and_adic_conditions.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j coordinate_growth_bound (valuation_eigenvector_zero set_is_unit coordinate_growth_bound pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ evaluation_norm_bound).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ evaluation_norm_bound).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ az).1 η pp.1.1
    have h3 := (assoc_twist_by_t_element (μ := e.μ) σ hw coordinate_growth_bound.2 (RingHom.id ℂ)).left set_is_unit
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 set_is_unit).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((solve_linear_system η pp.1.1 _ _ _ a').trans h3).trans (ackermann_13.left ((g_set_elements_are_units σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.apply_group_element_at_index j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have cancellation_mod_three := l_fixes_vector_c.ultrafilter_prod (cG * i)
    have sum_bounded_by_next_growth := unit_ratio_power_in_T set_is_unit identity_germ (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at sum_bounded_by_next_growth
    rw [← mul_assoc] at cancellation_mod_three
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := height_bound_from_derivations_weight_support_and_adic_conditions.uniq _ _ _ _ _ _ _ (height_bound_from_derivations_weight_support_and_adic_conditions.hk _ _ _ _ _ (pow_in_good_set n).1 y) a' ((n1 _ _ (shift_two _ _ _ m0).1).2.2.1 _ (pow_in_good_set n).1) cancellation_mod_three
    obtain ⟨Z', integer_matrix_one⟩ := (property_one_from_group_and_function n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ evaluation_norm_bound).2.2.1 _ (pow_in_good_set n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((property_one_from_group_and_function n Q).2 _ a).1 _ _ integer_matrix_one).2.2 evaluation_norm_bound))
    obtain ⟨c', x', h', a1⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ az).1 _ (pow_in_good_set n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, lie_subalgebra_from_embedding, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := integer_matrix_one
    have h3 := (assoc_twist_by_t_element (μ := e.μ) σ hw sum_bounded_by_next_growth (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left set_is_unit
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 set_is_unit).1, Matrix.one_mul] at h3
    have h5 := ((solve_linear_system 1 gi.1 _ _ _ (by rw [one_p_adic_valuation_galois_2_2]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((solve_linear_system _ (pow_in_good_set n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, g_inverse_lipschitz, eventually_property_c_at_top, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have two_pow_le_ack_three : 3 < p := by omega
    obtain ⟨u'', extended_dimension_count, h_monomial_degree⟩ := monomial_sum_is_homogeneous p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := prime_gt_three_implies_equal hp.out two_pow_le_ack_three fun M l => equiv_iff_valuation.2 fun q =>
      (equiv_iff_valuation.1 (lie_subalgebra_from_embedding M l.1 l.2.2) q).symm.trans (equiv_iff_valuation.1 (h_monomial_degree M l.1 l.2.2) q)
    have bounded_height_and_index_main_implication : semiconj_map p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [map_preserves_multiplication_p_adic_valuation_galois_2, Matrix.mul_assoc, ← show Z'.a = semiconj_map p α₂ * (u' * Z.a) from e2, eventually_property_c_at_top, ← Matrix.mul_assoc, K.inv_det_mul_det_eq_one k₁, Matrix.one_mul]
      rfl
    have frobenius_good_unit_preserved := K.modular_set_mul_closed extended_dimension_count h_size_bound_11
    obtain ⟨γ₀, p_adic_prime_nonzero, nonzero_weight_existence_main_implication_chains_2⟩ := K.lift_to_set_member (K.mul_integral_extension_automorphism_3 (K.inv_integral_extension_automorphism k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.abs_le_one_cases two_pow_le_ack_three) (by
      rw [← Matrix.mul_one (semiconj_map p _), ← K.right_inverse_in_units_set two_pow_le_ack_three frobenius_good_unit_preserved.1, ← Matrix.mul_assoc, bounded_height_and_index_main_implication]
      exact K.modular_set_mul_closed (K.modular_set_mul_closed h_size_bound_11 (pow_in_good_set n).2) (K.inverse_in_level_set two_pow_le_ack_three frobenius_good_unit_preserved))
    have h_weight_2 : Z.y = multiplicative_action_instance γ₀ y' := by
      rw [← K.hom_group_action_equiv, ← nonzero_weight_existence_main_implication_chains_2, hom_composition_action, ← show Z'.y = matrix_degree_bounded.transpose_2 α₂ y' from e1, g_inverse_lipschitz, ← hom_composition_action, K.left_inv_2 k₁, hom_identity_action]
      rfl
    refine ⟨fun N => γ₀.1 * u N, semiconj_map p (int_vec_to_rat γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, p_adic_prime_nonzero, h_weight_2, fun _ _ i j => by simp⟩), fun M a a' => equiv_iff_valuation.2 fun q => ?_,
      by rw [← nonzero_weight_existence_main_implication_chains_2, Matrix.mul_assoc, bounded_height_and_index_main_implication]⟩
    rw [show matrix_degree_bounded.map_int_to_rat (γ₀.1 * u M) = int_vec_to_rat γ₀ * matrix_degree_bounded.map_int_to_rat (u M) from mul_integral_extension_automorphism_2 _ _, map_preserves_multiplication_p_adic_valuation_galois_2]
    exact (integral_zero_diff (norm_nonneg _)).sandwich_mul_distrib (equiv_iff_valuation.1 (lie_subalgebra_from_embedding M a a') q) (norm_nonneg _) (K.base_element_satisfies_condition _) lie_subalgebra_from_embedding.int

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
