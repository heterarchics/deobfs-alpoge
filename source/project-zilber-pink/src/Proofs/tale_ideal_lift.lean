import Proofs.valuation_residue_structure
import Proofs.algebraic_transfer_localization
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.final_height_dichotomy
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded Subring arithmetic_data_bundle_integral_extension_automorphism Filter Topology IsLocalRing
open evaluation_subspace (matroid_isomorphism subspace_data_structure differential_matrix_data submodule_extension_structure)
open fast_growing_bounds_algebraic.C (TransferData valuation_subring_compatibility_p_adic_valuation_galois_3 bounded_by_iterated valuation_matrix_data group_decomposition_property_localization_algebraic_transfer)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {j : Fin W.n} {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem tale_prime_ideal_lift (shift_deriv : ring_homomorphism_transfer) (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (imp : analytic_etale_deformation) (pt : embedding_existence_property) (conn : evaluation_subspace.jacobian_criterion_2) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} {g}
    (e : φ.Etale) (i : matroid_isomorphism (W.P j) W.𝒬 φ g) (q : Ideal R) (k : q.IsPrime) {R₀ n : ℕ} {υ : Fin n → R} {ζ : 𝓞 K} (integer_matrix_one : TransferData R₀ ζ)
    (total_scale : ∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) {ρ : Option (Fin (C.r 3)) → W.S j}
    (power_p_minus_one_in_closure : ∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) (four_vector_interleave : valuation_subring_compatibility_p_adic_valuation_galois_3 R₀ υ) (convexity_bound : ∀ i, bounded_by_iterated R₀ υ (φ (ρ i)))
    (value_preservation : ∀ b d a, (∀ k, d (φ ((W.P j).t k)) = if b = k then 1 else 0) → differential_matrix_data (W.P j) φ g d a →
      (∀ i, bounded_by_iterated R₀ υ (d (υ i))) ∧ ∀ i, bounded_by_iterated R₀ υ (a i)) :
    ∃ (a : tale_data_structure C s K N) (φ' : _) (g' : _), (W.local_data_compatibility a j φ' g' ∧ valuation_matrix_data R₀ a) ∧ ∃ q' : Ideal a.R, q'.IsPrime ∧ q'.comap φ' = q.comap φ := by
  obtain ⟨e0, ok, un, -, e1⟩ := A.etale_and_subring j
  have int_weight_to_lie := ((etale_eval2_hom_property _ _ _ e0).2.2.2.1 R φ).1.2 e
  obtain ⟨⟨d, du⟩, d1⟩ := shift_deriv _ _ _ int_weight_to_lie
  obtain ⟨c1, c2, abs_le_one_cases⟩ := conn s _ R _ φ ok (transfer_residue_etale_existence un φ) g i.1
  choose a ha using fun b => (c1 (d b) (((shift_deriv _ _ _ e0).2 _ fun i j => (ok.dt i j).1).2 R φ
    ((d b).toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom) fun x y => (congrArg (d b) (map_mul φ x y)).trans
      (((d b).leibniz _ _).trans (congrArg _ (mul_comm _ _))))).exists
  have p1 := (pt D C s K W l H N A j).2.1
  have e2 := RingHom.Etale.stableUnderComposition _ _ (e1 (W.κ.codRestrict _ A.kappa_in_S_j) fun _ => rfl) e
  rw [comp_eval₂Hom] at e2
  refine ⟨{
    R := R, dom := inferInstance, o := φ.comp (W.κ.codRestrict _ A.kappa_in_S_j), t := φ ∘ (W.P j).t, d := d, dt := du, A := a
    un := map_natCast φ N ▸ (IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, (A.s_le_t_pow.1 le_rfl).2.1⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map φ
    etale_and_subring := e2
    valuation_implies := fun b b' => congrFun (c2 _ _ _ _ (ha b) (ha b') ((d1 d du).1 b b'))
    global_lift_condition := abs_le_one_cases d a ha (by rw [show (of fun i k => d i (φ ((W.P j).t k))) = 1 from Matrix.ext du, det_one]; exact isUnit_one)
    i := W.i j, f := fun l => φ ⟨_, A.f_in_S_j l⟩, eta := inv_sq A etale_eval2_hom_property e rfl
    is_pull_family := fun x y E => W.triplet_structure y (x.comp φ) ∧ E = g.map x * W.E j y
    Z_F_family := (A.U_j_factorization j).imp fun T u => ⟨u.1, fun l m => (u.2 l (.inr m)).elim fun P q => (IsUnit.of_mul_eq_one
      (⟨_, eval2_mv_poly_in_S A.kappa_in_S_j A.f_in_S_j P⟩ * ⟨_, (A.s_le_t_pow.1 le_rfl).2.2⟩) (Subtype.ext ((mul_assoc _ _ _).symm.trans ((congrArg (· * (W.h (W.i j) j 1)⁻¹)
        (show W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P = W.h (W.i j) j 1 by rw [arithmetic_data_bundle_integral_extension_automorphism.h, q, eval₂_mul, eval₂_X] <;> rfl)).trans
        (mul_inv_cancel₀ (A.gen j).2.1))))).map φ⟩
    all := fun x => ⟨fun ⟨y, _, u, _⟩ c => (p1 _).1.1 ⟨y, u⟩ ⟨_, A.kappa_in_S_j c⟩ c rfl, fun u =>
      ((p1 (x.comp φ)).1.2 fun b c k => (Subtype.ext k : b = ⟨_, A.kappa_in_S_j c⟩) ▸ u c).imp fun _ k => ⟨_, k, rfl⟩⟩
    fr := ?_
    analytic_at_coefficient := ?_ }, φ, g, ⟨⟨⟨e, i⟩, fun b => ⟨rfl, ha b⟩, fun _ _ _ => Iff.rfl⟩, n, υ, ζ, four_vector_interleave, integer_matrix_one,
      (congrArg (fun r => bounded_by_iterated R₀ υ (φ r)) (Subtype.ext (power_p_minus_one_in_closure none))).mp (convexity_bound none),
      fun l => (congrArg (fun r => bounded_by_iterated R₀ υ (φ r)) (Subtype.ext (power_p_minus_one_in_closure (some l)))).mp (convexity_bound (some l)),
      fun b => ⟨(total_scale b).imp fun _ h => congrArg φ (Subtype.ext h), value_preservation b _ _ (du b) (ha b)⟩⟩, q, k, rfl⟩
  · rintro x y _ ⟨u, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr j y _ u
    have t := A.theta_nonzero_divisibility_equivariance u.lift_zero_mem u.le
    refine ⟨u.lift_zero_mem, (f1 _ (solution_map_along_ring_hom i x)).1, fun l => (eq_div_iff t).1 ((u ⟨_, A.f_in_S_j l⟩).is_lift_unique (A.theta_ratio_membership u.lift_zero_mem t l)), fun y' E' => ⟨?_, ?_⟩⟩
    · rintro ⟨u', rfl⟩
      obtain ⟨γ, m, rfl⟩ := ((p1 _).2 y y' u).1 u'
      exact ⟨γ, m, rfl, by rw [Matrix.mul_assoc, f2 γ m]⟩
    rintro ⟨γ, m, rfl, k⟩
    refine ⟨((p1 _).2 y _ u).2 ⟨γ, m, rfl⟩, ?_⟩
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) k
    simpa only [← f2 γ m, Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.gl_int_to_matrix_R_inv γ).1,
      Matrix.mul_one] using this
  rintro x _ _ w ⟨u, rfl⟩ r rfl
  obtain ⟨ξ, rfl, h⟩ := analytic_at_coefficient A shift_deriv imp e int_weight_to_lie du ha u r
  exact ⟨ξ, fun z => g.map (ξ z) * W.E j (w z), rfl, rfl, h.mono fun z h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
omit A

theorem group_decomposition_from_regularity_and_connectivity (block_to_move_alt : function_growth_property) (shift_deriv : ring_homomorphism_transfer) (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (imp : analytic_etale_deformation) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (pt : embedding_existence_property) (reg : ring_closure_property) (commute_conjugate_swap : galois_action_on_lattices)
    (conn : evaluation_subspace.jacobian_criterion_2) : group_decomposition_property_localization_algebraic_transfer := fun D C s K W l H N A R₀ ⟨_, ζ, integer_matrix_one, z⟩ G => by
  have k : ∀ j (𝔪 : MaximalSpectrum (W.S j)), ∃ (a : tale_data_structure C s K N) (φ : _) (g : _), (W.local_data_compatibility a j φ g ∧ valuation_matrix_data R₀ a) ∧
      ∃ q : Ideal a.R, q.IsPrime ∧ q.comap φ = 𝔪.asIdeal := fun j 𝔪 => by
    obtain ⟨total_scale, ρ, power_p_minus_one_in_closure, sl⟩ := z j
    obtain ⟨U, _, _, ι, g, n, υ, q, -, a, b, c, e, four_vector_interleave, convexity_bound, value_preservation⟩ := sl 𝔪.asIdeal 𝔪.isMaximal
      (by rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 𝔪.isMaximal.ne_top)
    exact e ▸ tale_prime_ideal_lift A shift_deriv etale_eval2_hom_property imp pt conn a b q c integer_matrix_one total_scale power_p_minus_one_in_closure four_vector_interleave convexity_bound value_preservation
  choose a φ g h1 h2 using k
  choose E hE using fun j => (block_to_move_alt _ _ (fun 𝔪 => (a j 𝔪).R) (φ j) fun 𝔪 => (h1 j 𝔪).1.etale_and_subring.1).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, h2 j _⟩
  obtain ⟨𝒢, pr, ok⟩ : ∃ 𝒢, (∀ g ∈ 𝒢, valuation_matrix_data R₀ g) ∧ W.is_complete_family N 𝒢 := ⟨⋃ j, a j '' E j, fun _ m =>
    (Set.mem_iUnion.1 m).elim fun j ⟨𝔪, _, e⟩ => e ▸ (h1 j 𝔪).2, Set.finite_iUnion fun j => (E j).finite_toSet.image _, fun _ m =>
    (Set.mem_iUnion.1 m).imp fun j ⟨𝔪, _, e⟩ => e ▸ ⟨_, _, (h1 j 𝔪).1⟩, fun j k _ _ x => by
      obtain ⟨𝔪, m, y, e⟩ := hE j k x fun _ z => (congrArg x z).trans x.map_zero
      exact ⟨_, Set.mem_iUnion.2 ⟨j, 𝔪, m, rfl⟩, _, _, y, (h1 j 𝔪).1, e⟩⟩
  clear hE E h1 h2 g φ a
  refine ⟨𝒢, ok, ⟨⟨ok.1, A.fin.1, A.fin.2.1⟩, fun y m => ?_, fun p p1 n v y ⟨i, m, t, r, T, hT, u⟩ => ?_,
    fun a ha a' ha' σ d α β x x' y y' E E' F F' u u' c f h m m' span_of_algebra_map_image one_le_I_one one_le_two_pow_nat positive_definite_preserved_by k_times_Co_le e => ?_,
    fun p p1 n v d al a ha a' ha' α x x' y E E' c h one_le_I_one one_le_two_pow_nat r r' e => ?_⟩, pr⟩
  · obtain ⟨i, t⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
    obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.Z_F_family y m
    obtain ⟨j, k⟩ := diophantine_union ⊤ A (trivial_valuation_on_complex (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) m t (fun _ => trivial) hT fun l h =>
      trivial_valuation_on_complex (div_ne_zero (Finset.prod_ne_zero_iff.1 u l h) t)
    have := exists_shift_adjusting m (show W.S j ≤ W.L y from fun _ u => ((mem_integral_closure_subring_iff m).1 (k u)).elim fun _ h => h.2.lift_zero_mem)
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j ℂ _
    exact ⟨a, ha, x, _, (b.on _ _ _).2 ⟨e ▸ this, rfl⟩⟩
  · obtain ⟨j, k⟩ := diophantine_union v.V A (valuation_of_coprime_integer_derivation_stable_subring_structure _ p1 n v.lt) m t r hT u
    obtain ⟨ε, q⟩ := weierstrass_hyp_of_approximation v fun _ u => (mem_integral_closure_subring_iff m).1 (k u)
    have := residue_field_is_alg_closed_derivation_stable_subring_structure v.V
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
    obtain ⟨x, ⟨rfl, -⟩, -⟩ := (lift_zeros_mod_nilpotent _ _ φ b.etale_and_subring.1).1 v.V ε x e
    exact ⟨a, ha, orbit_embedding v x, _, (b.on _ _ _).2 ⟨q, rfl⟩, fun r => (x r).2⟩
  all_goals
    obtain ⟨j, φ, g, b⟩ := ok.2.1 a ha
    obtain ⟨j', φ', g', b'⟩ := ok.2.1 a' ha'
    obtain ⟨w_of_EE_identity, rfl⟩ := (b.on _ _ _).1 one_le_I_one
    obtain ⟨w_of_WEx_identity, rfl⟩ := (b'.on _ _ _).1 one_le_two_pow_nat
  · rw [((b.on _ _ _).1 positive_definite_preserved_by).2, ((b'.on _ _ _).1 k_times_Co_le).2]
    exact (commute_conjugate_swap D C s K W l H N A j j' σ d α β y y' u u' f h m m' span_of_algebra_map_image).2.2.2 _ _ c w_of_EE_identity.le w_of_WEx_identity.le e
  obtain ⟨c₀, q, q'⟩ := (A.hk j j' d α h).2 y w_of_EE_identity.lift_zero_mem w_of_EE_identity.le w_of_WEx_identity.le
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  obtain ⟨g₁, g1⟩ := b.etale_and_subring.2.1.1.exists_right_inv
  rw [← mul_one c, ← map_one x.mapMatrix, ← g1, map_mul, ← mul_assoc, RingHom.mapMatrix_apply, ← eigenvalue_uniqueness_derivation_stable_subring_structure A w_of_EE_identity.lift_zero_mem w_of_EE_identity.le e]
  simp only [Matrix.mul_apply]
  have le : W.S j ⊔ W.pS α (W.S j') ⊔ ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring ≤ W.NonnegMulHom y v.V.toSubring :=
    sup_le (sup_le (fun z u => (mem_integral_closure_subring_iff w_of_EE_identity.lift_zero_mem).2 ⟨_, r _, w_of_EE_identity ⟨z, u⟩⟩) (by
      rintro _ ⟨z, u, rfl⟩
      exact (mem_integral_closure_subring_iff w_of_EE_identity.lift_zero_mem).2 ⟨_, r' _, (A.pull d α h y w_of_EE_identity.lift_zero_mem _ _).2 (w_of_WEx_identity ⟨z, u⟩)⟩))
      (integral_closure_le_of_mem fun c h => (mem_integral_closure_subring_iff w_of_EE_identity.lift_zero_mem).2 ⟨_, h, A.equiv_algebraMap w_of_EE_identity.lift_zero_mem c⟩)
  exact fun i k => sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (r' _) ((q b a).int (fun _ u => (mem_integral_closure_subring_iff w_of_EE_identity.lift_zero_mem).1 (le u))
    ((((reg D C s K W l H N A j j').2.2 d α h).2 _ (G p p1 n v d al)).1 b a).2.2)) (r _)
end almost_complex_lattice_automorphic.integral_extension_automorphism.final_height_dichotomy
