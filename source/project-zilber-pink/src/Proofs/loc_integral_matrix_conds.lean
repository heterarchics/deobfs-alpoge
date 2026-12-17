import Proofs.p_adic_galois_valuation
import Proofs.unit_separated_ring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
section
variable {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l}
theorem existence_bound_constant (σ : algebraic_group_decomposition.Std H) (F : Type) [Field F] [CharZero F] : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H F :=
  σ.h_mu_property le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem inverse_in_group (σ : algebraic_group_decomposition.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : sq_matrix n F} (h : g ∈ algebraic_group_decomposition.G H Λ A) :
    g⁻¹ ∈ algebraic_group_decomposition.G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  obtain ⟨g', a, b, c⟩ := (existence_bound_constant σ F).G_has_inverses h
  rw [inv_eq_right_inv b]
  exact ⟨a, b, c⟩
theorem map_preserves_group_membership {R R' : Type} [CommRing R] [CommRing R'] (h2 : IsUnit (2 : R)) (φ : R →+* R') {A : Subring R} {A' : Subring R'}
    (hA : ∀ a ∈ A, φ a ∈ A') {g : sq_matrix n R} (h : g ∈ algebraic_group_decomposition.G H Λ A) : g.map φ ∈ algebraic_group_decomposition.G H Λ A' :=
  (sup_le (algebraic_group_decomposition.t_upper_bound fun ν u a b => Submonoid.mem_comap.2 ((algebraic_group_decomposition.phi_map_matrix_commutes φ ν u).symm ▸ algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T ν (hA _ a) (hA _ b))))
    (algebraic_group_decomposition.upper_monotone_in_level fun i a b x c => Submonoid.mem_comap.2 ((algebraic_group_decomposition.map_x_component φ h2 i x).symm ▸ algebraic_group_decomposition.root_elem_in_group_G a b (hA _ c))) :
      algebraic_group_decomposition.G H Λ A ≤ (algebraic_group_decomposition.G H Λ A').comap φ.mapMatrix) h
end
section
variable {p n : ℕ} (e : Loc p)
def Loc.I (g : sq_matrix n e.K) : Prop := ∀ i j, g i j ∈ e.W
def Loc.S (g : sq_matrix n e.K) : Prop := ∀ i j, e.v.ν (g i j).1 < 1
variable {e} {g g' : sq_matrix n e.K}
theorem Loc.I.mul (h : e.I g) (h' : e.I g') : e.I (g * g') := fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem Loc.I.pow (h : e.I g) (k : ℕ) : e.I (g ^ k) := by
  induction k with
  | zero => exact fun i j => by rw [pow_zero, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  | succ k ih => exact pow_succ g k ▸ ih.mul h
theorem Loc.S.i (h : e.S g) : e.I g := fun i j => (e.valuation_power_set_bound _).2 (h i j).le
theorem Loc.S.mul (h : e.I g) (h' : e.S g') : e.S (g * g') := fun i j => e.lower_tail_sup.1 (by
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => e.lower_tail_sup.2 ?_
  rw [Subfield.coe_mul, map_mul]
  exact (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.valuation_power_set_bound _).1 (h i k))).trans_lt (h' k j))
theorem Loc.nonunit_iff_valuation_lt_one (e : Loc p) {m : ℕ} (h : m.Coprime p) : e.v.ν m = 1 := by
  obtain ⟨_, j, hj⟩ := e.cp
  rw [hj, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h.symm]
theorem Loc.iterate_R_ge_two (e : Loc p) (h : 2 < p) : IsUnit (2 : e.W.toSubring) := by
  have : e.v.ν 2 = 1 := by exact_mod_cast e.nonunit_iff_valuation_lt_one ((Nat.coprime_primes Nat.prime_two e.v.hp.1).2 h.ne)
  exact IsUnit.of_mul_eq_one ⟨2⁻¹, (e.valuation_power_set_bound _).2 (show e.v.ν 2⁻¹ ≤ 1 by rw [map_inv₀, this, inv_one])⟩
    (Subtype.ext (mul_inv_cancel₀ two_ne_zero))
theorem Loc.zmod_char_group_homomorphism (e : Loc p) (n : ℕ) : ∃ f : sq_matrix n e.K → Fin n × Fin n → Fin p, ∀ g g', e.I g → e.I g' → g.map e.σ = g →
    g'.map e.σ = g' → f g = f g' → e.S (g - g') := by
  haveI := Fact.mk e.v.hp.1
  have : ∀ a : e.K, ∃ r : Fin p, a ∈ e.W → e.σ a = a → e.w.V.valuation (a - (r : ℕ)) < 1 := fun a => by
    by_cases h : a ∈ e.W ∧ e.σ a = a
    · let π := IsLocalRing.residue e.w.V
      have z : ∀ x, π x = 0 ↔ e.w.V.valuation x < 1 := fun x =>
        (IsLocalRing.residue_eq_zero_iff x).trans (e.w.V.valuation_lt_one_iff x)
      haveI : CharP (IsLocalRing.ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero e.v.hp.1).2
        ((map_natCast π p).symm.trans ((z p).2 e.w.lt))
      have h1 : π ⟨a, h.1⟩ ^ p = π ⟨a, h.1⟩ := by
        rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, z]
        have := (e.v.fr a).2 ((e.valuation_power_set_bound _).1 h.1)
        rw [← e.hK.1, h.2] at this
        exact e.lower_tail_sup.2 this
      obtain ⟨r, hr⟩ : π ⟨a, h.1⟩ ∈ (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField e.w.V)).fieldRange :=
        (bot_le : (⊥ : Subfield _) ≤ _) ((Subfield.mem_bot_iff_pow_eq_self _ p).2 h1)
      refine ⟨⟨r.val, r.val_lt⟩, fun _ _ => (z (⟨a, h.1⟩ - r.val)).1 ?_⟩
      rw [map_sub, map_natCast, ← hr, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
    · exact ⟨⟨0, e.v.hp.1.pos⟩, fun a b => (h ⟨a, b⟩).elim⟩
  choose r hr using this
  refine ⟨fun g i => r (g i.1 i.2), fun g g' a a' b b' c i j => e.lower_tail_sup.1 ?_⟩
  have h1 := hr _ (a i j) (congrFun (congrFun b i) j)
  rw [show r (g i j) = r (g' i j) from congrFun c (i, j)] at h1
  simpa using Valuation.map_sub_lt _ h1 (hr _ (a' i j) (congrFun (congrFun b' i) j))
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P : triplet_structure e}
theorem mul_p_adic_valuation_galois_2_5 (η η') : (P.mul_preservation η).mul_preservation η' = P.mul_preservation (η * η') := congrArg (triplet_structure.mk P.y · P.E) (Matrix.mul_assoc _ _ _)
theorem one_p_adic_valuation_galois_2_2 : P.mul_preservation 1 = P := congrArg (triplet_structure.mk P.y · P.E) (Matrix.mul_one _)
theorem mul_p_adic_valuation_galois_2_6 (g g') : (P.apply_group_element_at_index g').apply_group_element_at_index g = P.apply_group_element_at_index (g * g') := congrArg (triplet_structure.mk P.y P.a) (by
  rw [Matrix.map_mul, Matrix.mul_assoc]; rfl)
theorem one_p_adic_valuation_galois_2_3 : P.apply_group_element_at_index 1 = P := congrArg (triplet_structure.mk P.y P.a) (by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])
theorem shift_le_x.equiv_extension_pointwise_iff (implies_E : E.is_constructible_curve D) {c x h} (a : shift_le_x P c x h) (u : IsUnit h) {α : sq_matrix D.n ℚ} (k : P.E * matrix_degree_bounded.le_pow_base_bound α = P.E) : α = 1 := by
  obtain ⟨-, -, Q, ⟨d, -, β, ⟨-, -, β', -, e1, -⟩, -, -, g_inverse_lipschitz⟩, -, E₀, on, eventually_property_c_at_top⟩ := a
  have h1 : E₀ * matrix_degree_bounded.le_pow_base_bound (β * α - β) = 0 := by
    rw [← Matrix.one_mul E₀, ← nonsing_inv_mul h ((isUnit_iff_isUnit_det _).1 u), Matrix.mul_assoc _ h, ← eventually_property_c_at_top, Matrix.mul_assoc,
      show matrix_degree_bounded.le_pow_base_bound (β * α - β) = matrix_degree_bounded.le_pow_base_bound (β * α) - matrix_degree_bounded.le_pow_base_bound β from map_sub (Rat.castHom ℂ).mapMatrix _ _, mul_integral_extension_automorphism_4, Matrix.mul_sub,
      ← Matrix.mul_assoc Q.E, g_inverse_lipschitz, k, sub_self, Matrix.mul_zero]
  have h2 : β * α - β = 0 := Matrix.ext fun i j => congrFun (implies_E (fun i => (β * α - β) i j) fun y hy => funext fun k => by
    have := congrFun (((c.fr _ _ _ on).2.1.2.2.1 fun i => matrix_degree_bounded.le_pow_base_bound (β * α - β) i j).1 (funext fun i => congrFun (congrFun h1 i) j) y hy) k
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    simp [embed_right_real, ad, unit_conjugate, int_to_rat_coe, mulVec, dotProduct, Matrix.sum_apply]) i
  rw [← Matrix.one_mul α, ← e1, Matrix.mul_assoc, sub_eq_zero.1 h2]

omit [Fact p.Prime] in
theorem proportional_entries_from (grp : ring_structure_axiom) (red : self_referential_property) (coherence_axiom_holds : coherence_axiom) (property_one_from_group_and_function : equivariant_polynomial_functor_property) (approximation_main_estimate : auxiliary_field_reduction) : cross_domain_galois_bound := fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, red⟩ := red D C g ite_choice
  obtain ⟨abs_le_one_cases, -, coherence_axiom_holds⟩ := coherence_axiom_holds D C g ite_choice
  obtain ⟨main_result_step_three, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D C g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, gamma_inv_map, matrix_conjugate, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := red p e eg (by omega)
  obtain ⟨n1, shift_two⟩ := coherence_axiom_holds p e eg (by omega)
  replace property_one_from_group_and_function := property_one_from_group_and_function p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at property_one_from_group_and_function
  have σ := e.hH.1
  have inv_apply_2 : ∀ a ∈ e.good_p_adic_elements, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.good_p_adic_elements, approximable_by_witness (P.mul_preservation η) P → ∃! j, j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ approx_pair_polynomial_approximation_bounds_2 (P.mul_preservation η) (P.apply_group_element_at_index j) := fun η a r =>
    let ⟨_, m, _⟩ := (shift_two _ _ _ m0).2.2.1 η a
    ((shift_two _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, good_tuple_structure_polynomial_representation_and_determinant_solvers P η j → good_tuple_structure_polynomial_representation_and_determinant_solvers P η' j' → good_tuple_structure_polynomial_representation_and_determinant_solvers P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, mul_p_adic_valuation_galois_2_5 (P := P) _ _ ▸ mul_p_adic_valuation_galois_2_6 (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, good_tuple_structure_polynomial_representation_and_determinant_solvers P η j → good_tuple_structure_polynomial_representation_and_determinant_solvers P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.param_matrix P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := matrix_conjugate
    exact ⟨gamma_inv_map.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, inv_apply_2 _ s'.1, one_p_adic_valuation_galois_2_2] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ a).1 _ m
    obtain ⟨k, -, matrix_right_inverse, matrix_left_inverse⟩ := (minimum_exponential_sum_implies_zero_derivative _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (matrix_left_inverse ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [matrix_left_inverse, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.equiv_extension_pointwise_iff (approximation_main_estimate D _ ite_choice e.tower_one_lower_bound).1 u e2, map_preserves_one_p_adic_valuation_galois_2, Matrix.one_mul, show (P.mul_preservation _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (inv_apply_2 _ s'.1), Matrix.mul_one]
  · have hγ := approximation_subgroup_membership_from_level3 (e := e) gamma_inv_map
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (shift_two _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((shift_two _ _ _ m).2.2.2.2.1 _ _ _ ((shift_two _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have E_ring_hom_W_to_O : j ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (inverse_in_group σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (inverse_in_group σ hW).1
    have w_2 : j.map e.σ = j := by
      have h1 := ((((property_one_from_group_and_function _).2 _ (((property_one_from_group_and_function P).2 _ matrix_conjugate).2.1 η s.1)).1 _ _ (((property_one_from_group_and_function P).2 _ matrix_conjugate).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, inv_apply_2 _ hγ, Matrix.mul_one,
        show ((P.mul_preservation γ).apply_group_element_at_index _).mul_preservation γ⁻¹ = ((P.mul_preservation γ).mul_preservation γ⁻¹).apply_group_element_at_index _ from rfl, mul_p_adic_valuation_galois_2_5, inv_apply_2 _ hγ, one_p_adic_valuation_galois_2_2] at h2
      exact un ⟨s.1, map_preserves_group_membership two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have nat_poly_bound_growth_bound_predicates : ∀ m : ℕ, good_tuple_structure_polynomial_representation_and_determinant_solvers P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, e.I g := fun g h => algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two (by omega)) h
    obtain ⟨f, hf⟩ := e.zmod_char_group_homomorphism e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have h_bound_45 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) w_2)
    have h3 := Loc.S.mul (I _ (inverse_in_group σ (pow_mem E_ring_hom_W_to_O i'.1)).1) (hf _ _ ((I j E_ring_hom_W_to_O).pow _) ((I j E_ring_hom_W_to_O).pow _) (h_bound_45 _) (h_bound_45 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (inverse_in_group σ (pow_mem E_ring_hom_W_to_O i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨E_ring_hom_W_to_O, w_2, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), nat_poly_bound_growth_bound_predicates m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [w_2] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (inverse_in_group σ E_ring_hom_W_to_O).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
