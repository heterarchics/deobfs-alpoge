import Proofs.local_ring_lift
import Proofs.hermite_normal_form_lifting
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing
variable {Λ : lie_algebra_basis_structure l} {ν μ : Fin l → ℤ}

variable (H R) in
def bounded_commuting_family : Prop := ∀ (k : Type) [Field k] (_ : R →+* k) w (s s' : sq_matrix n k), sub_equiv_inductive H w s s' → ∃ a a' : sq_matrix n R, sub_equiv_inductive H w a a'
theorem Std.sum_of_coefficients (σ : Std H) : ∃ c, 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → unit_separated_ring H R ∧ graded_hopf_algebra_structure H R ∧ isomorphism_data_affine_map_intertwining H R ∧ bounded_commuting_family H R := by
  obtain ⟨c1, c0, h1⟩ := σ.parameterized_level_map
  obtain ⟨c2, h2⟩ := factorial_invertibility_implies_unit_weights (H := H)
  have := (Set.Finite.of_injOn (s := {w : integer_vector_equiv l | ∀ b, ∃ a, H.wt a = w (H.wt b)}) (f := fun w b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun _ h => h) (fun _ _ _ _ e => σ.weight_function_extensionality_algebraic_group_decomposition (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)).to_subtype
  choose abs_le_one_cases h3 using fun w : {w : integer_vector_equiv l | ∀ b, ∃ a, H.wt a = w (H.wt b)} => σ.linear_form_in_ideal w.2
  obtain ⟨main_result_step_three, h4⟩ := Finite.exists_le abs_le_one_cases
  refine ⟨c1 + c2 + main_result_step_three, by omega, fun R _ u => ⟨(h1 _ (by omega) R u).1, (h1 _ (by omega) R u).2, h2 _ (by omega) R u, fun k i φ w s s' h => ?_⟩⟩
  obtain ⟨d, d', e⟩ := h3 ⟨w, weight_surjectivity_from_inverse h.mon h.inv⟩ _ ((h4 _).trans (le_add_self : main_result_step_three ≤ c1 + c2 + main_result_step_three))
  exact ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, s, s', h⟩ R _ u.exists_right_inv.choose_spec⟩
theorem unit_separated_ring.tag_of (γ : unit_separated_ring H R) (δ : graded_hopf_algebra_structure H R) (μ : isomorphism_data_affine_map_intertwining H R) {k : Type} [Field k] (φ : R →+* k)
    (sum_of_coefficients : ∀ w (s s' : sq_matrix n k), sub_equiv_inductive H w s s' → ∃ a a' : sq_matrix n R, sub_equiv_inductive H w a a') {g g' : sq_matrix n k} (hm : parabolic_automorphism_structure H.L g)
    (e : g * g' = 1) (p : g' ∈ peirce_condition H k Λ) (p' : g' ∈ peirce_condition H k (Λ : Set _)ᶜ) : ∃ w a a', sub_equiv_inductive H w a a' ∧ φ.mapMatrix a' * g ∈ G H Λ ⊤ := by
  have γ' := γ.map φ
  obtain ⟨u, u1, v, v1, w, h1⟩ := γ'.existence_of_decomposition_in_double_coset (fun f a b k z => map_intCast φ _ ▸ (μ f a b k z).map φ) (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) hm e p p'
  obtain ⟨u', double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -⟩ := γ'.G_has_inverses (mem_G_of_mem_G_prime u1)
  obtain ⟨r, -, r2, -⟩ := γ'.G_has_inverses (mem_G_of_mem_G_prime v1)
  choose b hb using γ.constant_direction_field.base.1
  choose a ha using fun j => differential_order.invertible_matrix_nonzero_column (differential_order.product_of_inverses (differential_order.product_of_inverses triple_product_of_t_minus_one_is_zero e) r2) (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v) (a j) (b j) * z j = 1 := ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mem_G_of_mem_G_prime v1) (torus_in_group_G (differential_order.diagonal_in_full_torus z))
  obtain ⟨t, t2, sum_bounded_by_next_growth, -⟩ := γ'.G_has_inverses t1
  have h2 : spanning_communicator_condition H w _ := h1.mul (differential_order.torus_weight_shifted_refl (differential_order.diagonal_in_full_torus z))
  have e2 := differential_order.product_of_inverses (differential_order.product_of_inverses triple_product_of_t_minus_one_is_zero e) sum_bounded_by_next_growth
  have double_poly_map := ((γ'.group_G_le_weight_submonoid (mem_G_of_mem_G_prime u1)).1.mul hm).mul (γ'.group_G_le_weight_submonoid t1).1
  rw [← mul_assoc (u * g)] at e2 double_poly_map
  have g_inverse_lipschitz := mul_eq_one_comm.1 e2
  have s : sub_equiv_inductive H w _ _ := ⟨e2, double_poly_map, h2, fun i j c p q => by
    have ring_int_embedding : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c) (p.trans (hb c).symm) ring_int_embedding
    obtain rfl : a c = i := by_contra fun f => ha c (h1.vec_single_of_vanishing ring_int_embedding q _ f)
    rw [differential_order.diagonal_torus_element_root_group_frobenius, mul_diagonal, p, differential_order.prod_pow_units_single, hz]⟩
  obtain ⟨d, d', s'⟩ := sum_of_coefficients w _ _ s
  refine ⟨w, d, d', s', (sub_equiv_inductive.is_lift_unique (δ.map φ) (weight_surjectivity_from_inverse h2 e2) s (s'.map φ)).2 ▸ ?_⟩
  have iterate_f_bound : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ peirce_condition H k Λ := fun a _ b => mulVec_composite_vanishing (γ'.group_G_le_weight_submonoid a).2 b (differential_order.cone_closed_under_addition_root_group_frobenius Λ)
  have := mul_mem (conjugation_preserves_weighted_group (δ.map φ) (double_poly_map.action_preserves_membership e2) g_inverse_lipschitz (h2.action_preserves_membership e2) (weight_surjectivity_from_inverse (h2.action_preserves_membership e2) g_inverse_lipschitz) (fun b f => by
    obtain ⟨a, ha⟩ := differential_order.invertible_matrix_nonzero_column g_inverse_lipschitz b
    exact not_not.1 (mt (h2.action_preserves_membership e2 a b) ha) ▸ by_contra fun z => ha (stabilizer_char.1 (mul_mem (iterate_f_bound t2) (mul_mem p (iterate_f_bound double_submodule_via_product))) a b z f)) double_submodule_via_product) t2
  rwa [mul_assoc (u * g), mul_assoc, mul_assoc (u * g), sum_bounded_by_next_growth, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 triple_product_of_t_minus_one_is_zero, one_mul] at this
theorem finite_transversal {X : Type} (r : Setoid X) {L F : Set X} (f : F.Finite) (h : ∀ x ∈ L, ∃ y ∈ F, r x y) :
    ∃ s : Finset X, ↑s ⊆ L ∧ ∀ x ∈ L, ∃! y, y ∈ s ∧ r x y := by
  obtain ⟨s, s1, s2⟩ := (Set.surjOn_image (Quotient.mk r) L).exists_bijOn_subset
  have := (s2.finite_iff_finite.2 ((f.image (Quotient.mk r)).subset (by
    rintro _ ⟨x, a, rfl⟩; exact (h x a).imp fun y b => ⟨b.1, (Quotient.sound b.2).symm⟩)))
  lift s to Finset X using this
  exact ⟨s, s1, fun x a => let ⟨y, b, c⟩ := s2.surjOn ⟨x, a, rfl⟩
    ⟨y, ⟨b, Quotient.exact c.symm⟩, fun z d => s2.injOn d.1 b ((Quotient.sound d.2).symm.trans c.symm)⟩⟩
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : local_ring_lift_structure p φ)
include w
theorem local_ring_lift_structure.lift_mul_invariance {m : ℕ} (h : p.Coprime m) : IsUnit (m : R) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField R) h
  refine isUnit_of_map_unit (residue R) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue R) p, w.lift_zmod_equidistribution_approximation.2 dvd_rfl, mul_zero, zero_add, ← map_natCast (residue R)] at e
theorem local_ring_lift_structure.distribution_concentration_property (j : ℕ) (a : R) (h : (p : R) ^ j ∣ φ a - a) : ∃ z < p ^ j, (p : R) ^ j ∣ a - z := by
  have := Fact.mk w.hp
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue R) p).symm.trans (w.lift_zmod_equidistribution_approximation.2 dvd_rfl))
  induction j generalizing a with
  | zero => exact ⟨0, Nat.one_pos, by rw [pow_zero]; exact one_dvd _⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) (ResidueField R)).fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p (x := residue R a)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, ← sub_sub_sub_cancel_left _ _ (φ a)]
      exact w.lift_zmod_equidistribution_approximation.2 (dvd_sub ((dvd_pow_self _ j.succ_ne_zero).trans h) (Ideal.mem_span_singleton.1 (w.fr a)))))
    obtain ⟨b, hb⟩ := w.lift_zmod_equidistribution_approximation.1 (show residue R (a - t.val) = 0 by
      rw [map_sub, map_natCast, ← ht, ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField R)), ZMod.natCast_zmod_val]; exact sub_self _)
    obtain rfl := sub_eq_iff_eq_add.1 hb
    obtain ⟨d, hd⟩ := h
    obtain ⟨z, integer_matrix_one, y, total_scale⟩ := ih b ⟨d, w.reg.left (by
      simp only [map_add, map_mul, map_natCast] at hd ⊢; linear_combination hd)⟩
    exact ⟨t.val + p * z, by have := t.val_lt; rw [pow_succ]; nlinarith, y, by push_cast; linear_combination p * total_scale⟩
end
theorem bounded_existence_with_order (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) : pade_approximation_main.idempotent_transfer_lemma := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.sum_of_coefficients
  refine (torus_integral_analyticity.existence_of_G0_under_T leaf_2 s c).imp fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := local_lift_construction leaf_2 e
  have γ := (hc e.W (w.lift_mul_invariance (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 double_submodule_via_product => ?_, finite_transversal ⟨fun x x' => ∃ g : sq_matrix e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      pade_approximation_main.diagonal_twist p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z integer_matrix_one y total_scale using fun a b => w.distribution_concentration_property (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.sigma_on_W a b - g a b)
    obtain ⟨g', -, -, eta2_over_eta3_cubed⟩ := γ.G_has_inverses g1
    have extract_witness_from_existential_bounded_field_degree_framework : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.constant_direction_field.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * pade_approximation_main.diagonal_twist p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [pade_approximation_main.diagonal_twist, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, boolean_component_weight⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (pade_approximation_main.diagonal_twist p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.lift_zmod_equidistribution_approximation.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (extract_witness_from_existential_bounded_field_degree_framework k)).1, fun k => (abs_le.1 (extract_witness_from_existential_bounded_field_degree_framework k)).2⟩, fun a b => ⟨z a b, integer_matrix_one a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [boolean_component_weight, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', eta2_over_eta3_cubed, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (total_scale a b)))
  exact co e.W (.id _) e.sigma_on_W N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (double_submodule_via_product a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)

end almost_complex_lattice_automorphic.algebraic_group_decomposition
