import Proofs.derivation_transfer_map
import Proofs.integral_closure_localization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.etale_lifting
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism IsLocalRing
open evaluation_subspace (jacobian_criterion_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {l N p M : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {v : transcendental_witness p}
  {y y' : vec_2 D.n ℝ} {a b : W.F}
theorem reindex_eq_standard {z z' : v.V} : residue v.V z = residue v.V z' ↔ v.V.valuation (z - z' : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]; rfl
theorem prime_maps_to_zero_residue : residue v.V p = 0 := (residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2 v.lt)
variable (W v) in
def approx_pair_polynomial_approximation_bounds_2 (m : y ∈ D.X) (m' : y' ∈ D.X) : Subring W.F where
  carrier := {a | ∃ z z' : v.V, W.set_indicator_representation y a z ∧ W.set_indicator_representation y' a z' ∧ residue v.V z = residue v.V z'}
  one_mem' := ⟨1, 1, cong_app_one m, cong_app_one m', rfl⟩
  zero_mem' := ⟨0, 0, cong_app_zero m, cong_app_zero m', rfl⟩
  neg_mem' := fun ⟨z, z', a, b, c⟩ => ⟨-z, -z', a.neg_2, b.neg_2, by rw [map_neg, map_neg, c]⟩
  mul_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z * w, z' * w', a.mul a', b.mul b', by rw [map_mul, map_mul, c, c']⟩
  add_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z + w, z' + w', a.add a', b.add b', by rw [map_add, map_add, c, c']⟩
theorem inverse_relation_from_unit {F : Type} [Field F] {U : Subring F} {x : F} (i : IsIntegral U x) (m : x⁻¹ ∈ U) : x ∈ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero_mem _
  obtain ⟨f, monomial_to_poly, z⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, monomial_to_poly.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  refine (congrArg (· ∈ U) (mul_right_cancel₀ (pow_ne_zero f.natDegree x0) ?_)).mpr (neg_mem (sum_mem (t := Finset.range f.natDegree)
    fun i _ => mul_mem (f.coeff i).2 (pow_mem m (f.natDegree - (i + 1)))))
  rw [neg_mul, Finset.sum_mul]
  refine (congrArg (x * ·) z.symm).trans ?_
  beta_reduce
  rw [mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i a => ?_)
  rw [inv_pow, pow_sub₀ _ x0 (Finset.mem_range.1 a), mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ x0),
    one_mul, pow_succ', mul_left_comm]
  rfl
variable (A : W.main_axioms_valuation_subring_equivalence H N) {m : y ∈ D.X} {m' : y' ∈ D.X}
include A
theorem K_analytic_inv (h : a ∈ approx_pair_polynomial_approximation_bounds_2 W v m m') (n : a ≠ 0) (i : a⁻¹ ∈ W.NonnegMulHom y v.V.toSubring) : a⁻¹ ∈ approx_pair_polynomial_approximation_bounds_2 W v m m' := by
  obtain ⟨z, z', e, e', c⟩ := h
  obtain ⟨w, u, f⟩ := (mem_integral_closure_subring_iff m).1 i
  have o : z * ⟨w, u⟩ = 1 := Subtype.ext ((e.mul f).is_lift_unique ((mul_inv_cancel₀ n).symm ▸ cong_app_one m))
  have r := (residue_ne_zero_iff_isUnit z).2 (.of_mul_eq_one _ o)
  obtain ⟨w', o'⟩ := ((residue_ne_zero_iff_isUnit z').1 (c ▸ r)).exists_right_inv
  have o₁ : (z' : ℂ) * w' = 1 := congrArg Subtype.val o'
  exact ⟨⟨w, u⟩, w', f, eq_inv_of_mul_eq_one_right o₁ ▸ A.action_preserves_membership e' (left_ne_zero_of_mul_eq_one o₁),
    mul_left_cancel₀ r (by rw [← map_mul, o, c, ← map_mul, o'])⟩
theorem base_subring_le_residue_subring : ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring ≤ approx_pair_polynomial_approximation_bounds_2 W v m m' := integral_closure_le_of_mem fun c u => ⟨⟨_, u⟩, ⟨_, u⟩, A.equiv_algebraMap m c, A.equiv_algebraMap m' c, rfl⟩
theorem lattice_le_residue_subring (V : W.valuation_subring_properties N v) {j S} (L : W.valuation_subring_data_valuation_subring_equivalence v.V M j S) {ε : S →+* v.V} (t : W.triplet_structure y (orbit_embedding v ε)) (h : multiplicative_submultiplicative v C M 0 y y') :
    S ≤ approx_pair_polynomial_approximation_bounds_2 W v m m' := by
  obtain ⟨i, c, c', q⟩ := h
  obtain ⟨lv, sl, h, h1, h0, h2, h3⟩ := L.cocycle_ray_open
  have c₀ := A.prod_pow_units (ε := ε.comp (Subring.inclusion L.le)) (t.lift_zmod_equidistribution_approximation L.le)
  have gamma_in_level3_implies := ((A.reg y m i).1 c.2.1).1
  have k : W.B v.V.toSubring M i ≤ approx_pair_polynomial_approximation_bounds_2 W v m m' := fun b u => by
    obtain ⟨g, g1, g2⟩ := V.modular_product_norm_decay_bound M i lv b u
    refine ⟨⟨_, g1.1 y c⟩, ⟨_, g1.1 y' c'⟩, g2 y m c.2.1, g2 y' m' c'.2.1, reindex_eq_standard.2 (q g (by simpa using g1) fun γ w x n z => ?_)⟩
    have e := A.relation_preserved_under_gamma_action w.1 u.1 (g2 x n z)
    have f := (((A.val 1 _ (unit_for w.1) i i).2 x n).2 z).1
    rw [A.zeta_invariant_under_gamma (set_antitone_in_M lv.2 w.1), div_self gamma_in_level3_implies, hom_group_action_equiv] at f
    exact (g2 _ e.1 fun o => by simpa [o] using f.is_lift_unique (cong_app_one n)).is_lift_unique e
  have fb := A.Z_leq_B_when_three_divides lv.2 (f_i_l_in_Z_O_i (O := v.V.toSubring) (i := i) (W.i j))
  have f_i_nonzero : W.f i (W.i j) ≠ 0 := div_ne_zero (A.zeta_one_nonzero j) gamma_in_level3_implies
  have k₀ : W.B v.V.toSubring M (W.i j) ≤ approx_pair_polynomial_approximation_bounds_2 W v m m' := fun b u => localization_le_of_inverse_in fb f_i_nonzero k (K_analytic_inv A (k fb) f_i_nonzero ((mem_integral_closure_subring_iff m).2
    ⟨_, c₀.2.2.1 i, (congrArg (W.set_indicator_representation y · _) (inv_div (W.ζ 1 (W.i j)) (W.ζ 1 i))).mpr (A.theta_ratio_membership m c₀.2.1 i)⟩)) ((epsilon_ratio_multiplicative u.2 i).imp fun n w => ⟨mul_mem (pow_mem fb.1 n) u.1, w⟩)
  have hb : h ∈ W.B v.V.toSubring M (W.i j) := ⟨h1, (h3 1 (one_mem _)).elim fun n w => .of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w :)⟩
  have smul_linear_map : approx_pair_polynomial_approximation_bounds_2 W v m m' ≤ W.NonnegMulHom y v.V.toSubring := fun _ ⟨z, _, e, _⟩ => (mem_integral_closure_subring_iff m).2 ⟨_, z.2, e⟩
  exact fun b u => localization_le_of_inverse_in hb h0 k₀ (K_analytic_inv A (k₀ hb) h0 (inverse_relation_from_unit (is_integral_mono_integral_extension_automorphism (sup_le (fun x w => (mem_integral_closure_subring_iff m).2 ⟨_, (ε ⟨x, w⟩).2, t ⟨x, w⟩⟩)
    ((base_subring_le_residue_subring A).trans smul_linear_map)) h2) ((inv_inv h).symm ▸ smul_linear_map (k₀ hb)))) ((h3 b u).elim fun n w => ⟨_, mul_mem (pow_mem h1 _) (sl u), w⟩)
theorem coprime_implies_residue_condition (V : W.valuation_subring_properties N v) {j S} (L : W.valuation_subring_data_valuation_subring_equivalence v.V M j S) (c : M.Coprime p) (h : S ≤ approx_pair_polynomial_approximation_bounds_2 W v m m') : multiplicative_submultiplicative v C M 0 y y' := by
  have k := sup_le (L.le.trans h) (L.full.trans (sup_le h (base_subring_le_residue_subring A)))
  choose z z' e e' q using k
  obtain ⟨ε, t⟩ := weierstrass_hyp_of_approximation v fun x w => ⟨_, (z w).2, e w⟩
  obtain ⟨ε', t'⟩ := weierstrass_hyp_of_approximation v fun x w => ⟨_, (z' w).2, e' w⟩
  refine ⟨_, A.prod_pow_units (ε := ε.comp (Subring.inclusion le_sup_left)) (t.lift_zmod_equidistribution_approximation _), A.prod_pow_units (ε := ε'.comp (Subring.inclusion le_sup_left)) (t'.lift_zmod_equidistribution_approximation _),
    fun f u _ => ?_⟩
  obtain ⟨n, a, b, w⟩ := V.extract_witness_from_exists_bounded_complexity_and_field_extension M j f L.cocycle_ray_open.1 c (by simpa using u)
  have := reindex_eq_standard.1 (show residue v.V (∑ i, a i * ε (b i)) = residue v.V (∑ i, a i * ε' (b i)) by
    simp only [map_sum, map_mul, fun x => show ε x = z x.2 from Subtype.ext ((t x).is_lift_unique (e x.2)),
      fun x => show ε' x = z' x.2 from Subtype.ext ((t' x).is_lift_unique (e' x.2)), q])
  rw [w y _ t, w y' _ t']
  simpa using this
omit A

theorem is_adic_complete_of_two_conditions (de : ring_homomorphism_transfer) (int_weight_to_lie : noetherian_etale_regular_tuple_property) (cl : p_adic_completion_uniqueness) (he : etale_valuation_lifting) (pt : embedding_existence_property) (co : jacobian_criterion_2) : isomorphism_extension_property_integral_extension_automorphism := by
  intro D C s K W l H N A p _ v V M R _ δ R' _ ι c
  obtain ⟨-, _, -, etale_and_subring, ex, standard_derivative_on_ratfunc, un⟩ := (cl p _ _ _ Fact.out δ.to_onnf_abbrev).2 _ ι c
  obtain ⟨d, a₀, b⟩ := lift_to_extended_index δ de co A
  choose d' hd using fun i => standard_derivative_on_ratfunc (d i)
  have dt : ∀ i j, d' i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun i j =>
    (hd i _).trans ((congrArg ι (b.du.1 i j)).trans (by simp [apply_ite ι]))
  have cn := fun i => (b.cn ι (d' i) (ι ∘ a₀ i)).2 (by simp only [dt]; simp)
  obtain ⟨-, matrix_right_inverse, matrix_left_inverse⟩ := co s _ _ _ _ (A.etale_and_subring δ.j).2.1 (transfer_residue_etale_existence (ι.comp δ.φ) (A.etale_and_subring δ.j).2.2.1) _ (map_transfer_residue_etale_existence_2 ι δ.iso.1)
  have two_pow_le_ack_three := fun ε => (pt D C s K W l H N A δ.j).2.2 v.V M δ.S ε δ.left_right_mul
  have hs := c.2.1.toIsHausdorff
  refine ⟨⟨R', c.2.1, c.1, _, etale_and_subring, d', dt, _, fun i j => congrFun (matrix_right_inverse _ _ _ _ (cn i) (cn j) fun r => sub_eq_zero.1 (DFunLike.congr_fun
      (un R' (((d' i).toLinearMap ∘ₗ (d' j).toLinearMap - (d' j).toLinearMap ∘ₗ (d' i).toLinearMap).toAddMonoidHom) hs fun r => by
        simp [hd, b.du.2 i j]) r)), matrix_left_inverse d' _ cn
      ((congrArg (fun m : sq_matrix s.m R' => IsUnit m.det) (Matrix.ext dt : (of fun i j => d' i (ι (δ.φ ((W.P δ.j).t j)))) = 1)).mpr (by simp)),
    fun x y E => δ.shift_le_x (x.comp ι) y ∧ E = δ.g.map (orbit_embedding v (x.comp ι)) * W.E δ.j y, fun x x' y E ⟨t, _⟩ e => ?_, ?_, ?_⟩,
    .refl _, c, fun i => ⟨rfl, cn i⟩, fun _ _ _ => Iff.rfl⟩
  · haveI := (orbit_embedding v x).charZero
    haveI : CharZero W.F := algebraRat.charZero _
    refine ((two_pow_le_ack_three _).1 fun r z u => (congrArg Subtype.val (e _ fun i => brumerkraemer_bound _ ?_)).trans ((t r).is_lift_unique (u ▸ A.equiv_algebraMap t.lift_zero_mem z))).imp
      fun y' t' => ⟨_, t', rfl⟩
    exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom δ.S.subtype_injective).1 (u ▸ (((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic z)).algHom (algebraMap algebraic_closure_Q_in_C W.F).toIntAlgHom) :)).algHom (ι.comp δ.lam).toIntAlgHom
  · rintro x y _ ⟨t, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr δ.j y ((orbit_embedding v (x.comp ι)).comp δ.φ) fun r => t ⟨r, δ.left_right_mul.le r.2⟩
    refine ⟨⟨_, A.prod_pow_units (ε := (x.comp ι).comp δ.φ) (t.lift_zmod_equidistribution_approximation δ.left_right_mul.le)⟩, (f1 _ (solution_map_along_ring_hom (orbit_embedding v (x.comp ι)) δ.iso)).1, fun y' E' => ⟨fun ⟨t', e⟩ =>
      (((two_pow_le_ack_three _).2 y y' t).1 t').imp fun γ u => ⟨u.1, u.2, by rw [e, u.2, Matrix.mul_assoc, f2 γ (set_antitone_in_M δ.left_right_mul.cocycle_ray_open.1.2 u.1)]⟩,
      fun ⟨γ, u, e, e'⟩ => ⟨((two_pow_le_ack_three _).2 y y' t).2 ⟨γ, u, e⟩, ?_⟩⟩⟩
    rw [← f2 γ (set_antitone_in_M δ.left_right_mul.cocycle_ray_open.1.2 u), ← e, ← Matrix.mul_assoc] at e'
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) e'
    simpa only [Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.gl_int_to_matrix_R_inv γ).1, Matrix.mul_one]
      using this
  · rintro x y _ ⟨t, -⟩ y'
    refine ⟨fun h => ?_, fun ⟨x', ⟨⟨_, t', _⟩, q⟩, _⟩ => coprime_implies_residue_condition A (m := t.lift_zero_mem) (m' := t'.lift_zero_mem) V δ.left_right_mul δ.distance_bound_for_approximants_probabilistic_independence_bounds fun r u =>
      ⟨_, _, t ⟨r, u⟩, t' ⟨r, u⟩, reindex_eq_standard.2 (q _)⟩⟩
    choose z z' e e' q using lattice_le_residue_subring A (m := t.lift_zero_mem) (m' := h.choose_spec.2.1.1) V δ.left_right_mul (ε := (x.comp ι).comp δ.lam) t h
    obtain ⟨ε, t'⟩ := weierstrass_hyp_of_approximation v fun x w => ⟨_, (z' w).2, e' w⟩
    obtain ⟨x₀, ⟨rfl, r⟩, u⟩ := (he _ _ _ (quaternion_structure.etale_and_subring int_weight_to_lie A δ).2.1).1 v.V ε ((residue v.V).comp (x.comp ι)) (RingHom.ext fun r =>
      (congrArg _ (Subtype.ext ((t r).is_lift_unique (e r.2)))).trans ((q r.2).trans (congrArg _ (Subtype.ext ((e' r.2).is_lift_unique (t' r))))))
    obtain ⟨x', rfl, u'⟩ := ex _ x₀ V.pr.2.2.1
    refine ⟨x', ⟨⟨_, t', rfl⟩, fun f => reindex_eq_standard.1 ?_⟩, fun x'' ⟨⟨_, t'', _⟩, q⟩ => u' _ (u _ ⟨RingHom.ext fun r =>
      Subtype.ext ((t'' r).is_lift_unique (t' r)), RingHom.ext fun r => (reindex_eq_standard.2 (q _)).symm⟩)⟩
    obtain ⟨f₀, w, o⟩ := c.2.2.1 f
    rw [eq_add_of_sub_eq o]
    simp only [map_add, map_mul, map_natCast x, map_natCast x', prime_maps_to_zero_residue, zero_mul]
    exact congrArg _ (DFunLike.congr_fun r f₀).symm

end almost_complex_lattice_automorphic.integral_extension_automorphism.etale_lifting
