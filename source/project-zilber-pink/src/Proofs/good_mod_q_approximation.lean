import Proofs.derivation_flatness
import Proofs.integer_rational_matrix
import Proofs.dual_submodule_transfer
import Proofs.matrix_subspace_mapping

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.E
open Matrix almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R_mul gl_int_to_matrix_R_one gl_int_to_matrix_R_inv)

theorem hensel_lemma_style {M P A : Type} [Monoid M] [Group P] [Finite P] [Monoid A] (π : M →* P) (ρ : M →* A) (k : ∀ u, π u = 1 → ρ u = 1) :
    ∃ (G : Subgroup P) (red : G →* A), (∀ g ∈ G, ∃ u, π u = g) ∧ ∀ u, ∃ g : G, g.1 = π u ∧ red g = ρ u := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.card_pos (α := P)).ne'
  have p : ∀ u, π (u ^ e) = (π u)⁻¹ := fun u => eq_inv_of_mul_eq_one_left (by rw [map_pow, ← pow_succ, ← he, pow_card_eq_one'])
  have w : ∀ u v, π u = π v → ρ u = ρ v := fun u v h => by
    rw [← mul_one (ρ u), ← k (u ^ e * v) (by rw [map_mul, p, h, inv_mul_cancel]), ← map_mul, ← mul_assoc, map_mul,
      k (u * u ^ e) (by rw [map_mul, p, mul_inv_cancel]), one_mul]
  let G : Subgroup P := ⟨MonoidHom.mrange π, fun ⟨u, h⟩ => ⟨u ^ e, h ▸ p u⟩⟩
  choose s hs using fun g : G => show ∃ u, π u = g from g.2
  exact ⟨G, ⟨⟨fun g => ρ (s g), k _ (hs 1)⟩, fun a b => (w _ _ (by rw [map_mul, hs, hs, hs]; rfl)).trans (map_mul ρ _ _)⟩,
    fun _ => id, fun u => ⟨⟨_, u, rfl⟩, rfl, w _ _ (hs _)⟩⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {q N : ℕ} {α β α' β' : sq_matrix D.n ℚ} {w w' s s' v A B : sq_matrix D.n ℤ} {δ : gl_int D.n}
abbrev multiplicative_theta_operator_algebra (n q : ℕ) : sq_matrix n ℤ →+* sq_matrix n (ZMod q) := (Int.castRingHom (ZMod q)).mapMatrix
variable (q) in
def hypothesis_structure_nonzero_weights (s : sq_matrix D.n ℤ) : Prop := congruent_mod_n 3 s 1 ∧ IsUnit (multiplicative_theta_operator_algebra _ q s)
variable (q) in
def is_morphism_data (w : sq_matrix D.n ℤ) (α β : sq_matrix D.n ℚ) : Prop := ∃ s, hypothesis_structure_nonzero_weights q s ∧ β * matrix_int_cast _ w = matrix_int_cast _ s * α
theorem hypothesis_structure_nonzero_weights.mul (h : hypothesis_structure_nonzero_weights q s) (h' : hypothesis_structure_nonzero_weights q s') : hypothesis_structure_nonzero_weights q (s * s') :=
  ⟨by simpa only [mul_one] using approx_cong_mul h.1 h'.1, map_mul (multiplicative_theta_operator_algebra _ q) s s' ▸ h.2.mul h'.2⟩
theorem delta_satisfies_good_mod_q (h : δ ∈ D.tag_of 3) : hypothesis_structure_nonzero_weights q δ.1 := ⟨unit_in_set_implies_coprime h, δ.isUnit.map _⟩
theorem distance_bound_for_approximants_probabilistic_independence_bounds (h : IsUnit (multiplicative_theta_operator_algebra _ q s)) : IsCoprime s.det q := ((ZMod.coe_int_isUnit_iff_isCoprime _ q).1
  ((Int.castRingHom (ZMod q)).map_det s ▸ (isUnit_iff_isUnit_det _).1 h :)).symm
theorem is_morphism_data.one_2 : is_morphism_data q 1 α α := ⟨_, delta_satisfies_good_mod_q (one_mem _), by simp⟩
theorem is_morphism_data.mul (h : is_morphism_data q w' β β') (h' : is_morphism_data q w α β) : is_morphism_data q (w' * w) α β' :=
  let ⟨_, a, e⟩ := h
  let ⟨_, b, f⟩ := h'
  ⟨_, a.mul b, by rw [map_mul, map_mul, ← mul_assoc, e, mul_assoc, f, mul_assoc]⟩
theorem is_morphism_data.left (h : is_morphism_data q w α β) (a : δ ∈ D.tag_of 3) : is_morphism_data q w α (int_vec_to_rat δ * β) :=
  one_mul w ▸ is_morphism_data.mul ⟨_, delta_satisfies_good_mod_q a, by rw [map_one, mul_one]; rfl⟩ h
theorem inv_apply_2 (h : diophantine_approx_class D q α) : α⁻¹ * α = 1 := nonsing_inv_mul _ (det_unit_of h.1.1)

theorem joint_condition_transfer (h : diophantine_approx_class D q α) (h' : diophantine_approx_class D q β) (a : hypothesis_structure_nonzero_weights q s) (b : hypothesis_structure_nonzero_weights q s')
    (e : β * α⁻¹ * matrix_int_cast _ s = matrix_int_cast _ s' ∨ matrix_int_cast _ s * (β * α⁻¹) = matrix_int_cast _ s') : ∃ δ ∈ D.tag_of 3, β = int_vec_to_rat δ * α := by
  obtain ⟨x, y, k⟩ := (distance_bound_for_approximants_probabilistic_independence_bounds a.2).mul_right (distance_bound_for_approximants_probabilistic_independence_bounds a.2)
  have i := mul_mem (rat_matrix_smul_mem_integer_subring h'.1.2) (rat_matrix_smul_mem_integer_subring h.2.1.2)
  have j : s.det • (β * α⁻¹) ∈ matrix_Z_def _ := e.elim (fun e => ⟨s' * s.adjugate, by
    rw [map_mul, ← e, mul_assoc _ (matrix_int_cast _ s), ← map_mul, mul_adjugate, map_zsmul, map_one, mul_smul_comm, mul_one]⟩)
    fun e => ⟨s.adjugate * s', by
      rw [map_mul, ← e, ← mul_assoc, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mul_assoc, one_mul]⟩
  rw [smul_mul_smul_comm, ← natCast_zsmul, Nat.cast_mul] at i
  obtain ⟨d, hd⟩ := add_mem (zsmul_mem j x) (zsmul_mem i y)
  rw [smul_smul, smul_smul, ← add_smul, k, one_smul] at hd
  rw [← hd, ← map_mul, ← map_mul] at e
  obtain ⟨S, c, f⟩ := relation_group_action_transfer (relation_M_transitive (A := d) (e.elim (fun e => rank_injective_integer_matrix_properties e ▸ by
    simpa only [mul_one] using approx_cong_mul (congruent_mod_N_refl (A := d)) (relation_M_symmetric a.1)) fun e => rank_injective_integer_matrix_properties e ▸ by
      simpa only [one_mul] using approx_cong_mul (relation_M_symmetric a.1) (congruent_mod_N_refl (A := d))) b.1)
  obtain ⟨δ, g, e⟩ := lift_to_set_member (unit_mul_closed h'.1.1 h.2.1.1) c (hd.symm.trans f)
  exact ⟨δ, g, by rw [e, mul_assoc, inv_apply_2 h, mul_one]⟩
theorem is_morphism_data.prod_fst_x (r : is_morphism_data q w α β) (r' : is_morphism_data q w α' β) (h : diophantine_approx_class D q α) (h' : diophantine_approx_class D q α') : ∃ δ ∈ D.tag_of 3, α' = int_vec_to_rat δ * α :=
  let ⟨_, a, e⟩ := r
  let ⟨_, b, f⟩ := r'
  joint_condition_transfer h h' b a (.inr (by rw [← mul_assoc, ← f, e, mul_assoc, mul_eq_one_comm.1 (inv_apply_2 h), mul_one]))
variable (q0 : 0 < q)
include q0
theorem lift (h : diophantine_approx_class D q α) (a : matrix_int_cast _ A = q • α) (b : matrix_int_cast _ B = q • β) (g : hypothesis_structure_nonzero_weights q v) (c : congruent_mod_n (3 * q ^ 3) (B * w) (v * A)) :
    is_morphism_data q w α β := by
  obtain ⟨_, ⟨t, rfl⟩, e⟩ := congruent_mod_integer_matrix_subring.1 c
  obtain ⟨A', a'⟩ := rat_matrix_smul_mem_integer_subring h.2.1.2
  have k : congruent_mod_n (3 * q) (v + (3 * q) • (t * A')) v := congruent_mod_integer_matrix_subring.2 ⟨_, ⟨t * A', rfl⟩, by rw [map_add, map_nsmul]⟩
  refine ⟨_, ⟨relation_M_transitive (approx_cong_of_dvd (dvd_mul_right 3 q) k) g.1, (congrArg IsUnit (congruent_mod_N_iff_map_zmod.1 (approx_cong_of_dvd (dvd_mul_left q 3) k))).mpr g.2⟩,
    rat_matrix_smul_cancel q0 ?_⟩
  rw [← smul_mul_assoc, ← b, ← map_mul, e]
  simp only [map_mul, a, map_add, map_nsmul, a', add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc (matrix_int_cast _ t), inv_apply_2 h,
    mul_one, smul_smul]
  congr 2
  ring
theorem snd (r : is_morphism_data q w α β) (r' : is_morphism_data q w' α β') (c : congruent_mod_n (3 * q ^ 3) w w') (k : diophantine_approx_class D q α) (h : diophantine_approx_class D q β) (h' : diophantine_approx_class D q β') :
    ∃ δ ∈ D.tag_of 3, β' = int_vec_to_rat δ * β := by
  obtain ⟨A, a⟩ := rat_matrix_smul_mem_integer_subring k.1.2
  obtain ⟨B, b⟩ := rat_matrix_smul_mem_integer_subring h'.1.2
  obtain ⟨s, g, e⟩ := r'
  have E : matrix_int_cast _ (B * w') = matrix_int_cast _ (s * A) := by rw [map_mul, map_mul, a, b, smul_mul_assoc, e, mul_smul_comm]
  obtain ⟨s', g', e'⟩ := lift q0 k a b g (rank_injective_integer_matrix_properties E ▸ approx_cong_mul (congruent_mod_N_refl (A := B)) c :)
  obtain ⟨s, g, e⟩ := r
  refine joint_condition_transfer h h' g g' (.inl (((isUnit_iff_isUnit_det α).2 (det_unit_of k.1.1)).mul_right_cancel ?_))
  rw [mul_assoc, ← e, ← e', mul_assoc, ← mul_assoc β⁻¹, inv_apply_2 h, one_mul]
theorem nat_exp_growth_bound {ι : Type} (f : ι → sq_matrix D.n ℤ) (h : ∀ a b, congruent_mod_n (3 * q ^ 3) (f a) (f b) → a = b) :
    Finite ι ∧ Nat.card ι ≤ (3 * q ^ 3) ^ D.n ^ 2 := by
  have : NeZero (3 * q ^ 3) := ⟨by positivity⟩
  have i : Function.Injective fun a => multiplicative_theta_operator_algebra _ (3 * q ^ 3) (f a) := fun a b e => h a b (congruent_mod_N_iff_map_zmod.2 e)
  exact ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans_eq (by
    rw [sq_matrix, Matrix, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, pow_two])⟩
theorem finite_transversal {𝒜 : Set (sq_matrix D.n ℚ)} (h : ∀ α ∈ 𝒜, diophantine_approx_class D q α) : ∃ (k : ℕ) (a : Fin k → sq_matrix D.n ℚ), k ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧
    (∀ ω, a ω ∈ 𝒜) ∧ (∀ ω ω', (∃ δ ∈ D.tag_of 3, a ω' = int_vec_to_rat δ * a ω) → ω = ω') ∧ ∀ β ∈ 𝒜, ∃ ω, ∃ δ ∈ D.tag_of 3, a ω = int_vec_to_rat δ * β := by
  let s : Setoid 𝒜 := ⟨fun α β => is_morphism_data q 1 α.1 β.1, fun _ => .one_2, fun {α β} r =>
    let ⟨_, a, e⟩ := is_morphism_data.prod_fst_x .one_2 r (h _ β.2) (h _ α.2); e ▸ is_morphism_data.one_2.left a, fun r r' => one_mul (1 : sq_matrix D.n ℤ) ▸ r'.mul r⟩
  choose A hA using fun α : 𝒜 => rat_matrix_smul_mem_integer_subring (h _ α.2).1.2
  obtain ⟨f, l⟩ := nat_exp_growth_bound q0 (fun ω : Quotient s => A ω.out) fun a b c => Quotient.out_equiv_out.1
    (lift q0 (h _ a.out.2) (hA _) (hA _) (delta_satisfies_good_mod_q (one_mem _)) (by simpa using relation_M_symmetric c))
  let e := (Finite.equivFin (Quotient s)).symm
  exact ⟨_, fun ω => (e ω).out.1, l, fun ω => (e ω).out.2, fun ω ω' ⟨_, a, k⟩ => e.injective (Quotient.out_equiv_out.1
    ((congrArg (is_morphism_data q 1 _) k).mpr (is_morphism_data.one_2.left a))), fun β b => ⟨e.symm ⟦⟨β, b⟩⟧, is_morphism_data.prod_fst_x .one_2 (by
      simp only [Equiv.apply_symm_apply]; exact Quotient.mk_out (s := s) ⟨β, b⟩) (h β b) (h _ (e _).out.2)⟩⟩
omit q0

theorem bounded_coset_covering (M_of : step_2_commutator_property) (c2 : F.main_rank_bound) : prop_group_element_decomposition := fun D q q0 => by
  classical
  obtain ⟨k, a, a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := finite_transversal q0 (𝒜 := {α | diophantine_approx_class D q α}) fun _ => id
  obtain ⟨⟨U, -, u1, double_submodule_via_product⟩, -⟩ := M_of D
  have m : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.shifted_set U D.y₀ = D.X := Set.ext fun y => and_iff_left_of_imp fun h => sub_mem (double_submodule_via_product y h).2.1 (double_submodule_via_product _ m).2.1
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans ((Finset.card_fin k).trans_le a1), Finset.forall_mem_image.2
    fun ω _ => a2 ω, fun α h => ⟨?_, fun γ g => ⟨⟨unit_mul_closed h.1.1 (group_element_gives_hom g), rat_matrix_smul_denominator_divides q0 ?_⟩, ⟨inv_unit_closed (unit_mul_closed h.1.1 (group_element_gives_hom g)),
      rat_matrix_smul_denominator_divides q0 ?_⟩, fun z k => ?_⟩⟩⟩
  · obtain ⟨ω, δ, b, e⟩ := a_le_t_minus_invR_times_J_with_Q α h
    exact ⟨_, Finset.mem_image_of_mem a (Finset.mem_univ ω), δ⁻¹, inv_mem b, by
      rw [e, ← mul_assoc, int_vec_to_rat, int_vec_to_rat, (gl_int_to_matrix_R_inv δ).2, one_mul]⟩
  · exact smul_mul_assoc q α _ ▸ mul_mem (rat_matrix_smul_mem_integer_subring h.1.2) ⟨_, rfl⟩
  · rw [Matrix.mul_inv_rev, ← mul_smul_comm, inv_eq_right_inv (A := int_vec_to_rat γ) (gl_int_to_matrix_R_inv γ).1]
    exact mul_mem ⟨_, rfl⟩ (rat_matrix_smul_mem_integer_subring h.2.1.2)
  rw [← mulVec_mulVec, (c2 D U _ γ g (double_submodule_via_product _ m).1 (e.symm ▸ (bounded_finite_fiber_structure.gamma_in_level3_implies_L_property g).2)).2 z ((u1 z).2 k), h.2.2 z k]

theorem fixed_point_transfer : good_matrix_product_closure := fun D C σ x x' u y y' v α β q m m' l i h => by
  obtain ⟨u', w, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ x x' u m).1
  obtain ⟨v', w', -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ y y' v m').1
  rw [equiv_iff_rational_matrix_eq w.c w'.c] at l
  have z : ∀ {u v' : ℕ → sq_matrix D.n ℤ} {α β}, approx_sequence u → approx_sequence v' → ad_mul_vec_swap_right u * mod_p_map α * ad_mul_vec_swap_right v' = mod_p_map β → (∀ i j, (α i j).den ∣ q) →
      ∀ i j, (β i j).den ∣ q := fun {u v' α β} c c' e d => q.eq_zero_or_pos.elim (fun k _ _ => k ▸ dvd_zero _) fun q0 => by
    obtain ⟨A, a⟩ := rat_matrix_smul_mem_integer_subring d
    exact rat_matrix_smul_denominator_divides q0 ((integral_lift_via_coprime_denominator ((c.mul (.const A)).mul c') (by
      rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, show map_int_to_rat A = _ from a, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, e])).imp
        fun _ => Eq.symm)
  have f : ∀ {x x' u}, C.is_Galois_equivariant_pair σ x x' u → ∀ a, (∀ x ∈ D.X, spectral_sl2_analytic D x a) → ad_mul_vec_swap_right u *ᵥ semiconj_map a = semiconj_map a := fun m a k =>
    let ⟨d, A, _, p, e, _⟩ := exists_common_denominator_for_two_vectors a a
    (equiv_iff_gen_eq (C.wf _ _ _ _ m).2.2.2.1).1 ⟨d, A, A, p, e, e, fun N p => ((C.wf _ _ _ _ m).2.2.2.2 N p A).2 fun x b => by
      rw [e, show int_to_rat_coe ((d : ℚ) • a) = (d : ℝ) • int_to_rat_coe a from funext fun i => by simp [int_to_rat_coe], mulVec_smul, k x b, smul_zero]⟩
  refine ⟨⟨i, z w'.c w.symm.c (by rw [l, mul_assoc, w.i, mul_one]) h.1.2⟩, ⟨inv_unit_closed i, z w.c w'.symm.c ?_ h.2.1.2⟩,
    fun a k => embedding_rat_injective ?_⟩
  · rw [← one_mul (ad_mul_vec_swap_right u), ← rat_matrix_det_one, ← nonsing_inv_mul _ (det_unit_of i), rat_matrix_det_mul, mul_assoc (mod_p_map β⁻¹), ← l, mul_assoc (mod_p_map β⁻¹),
      mul_assoc (ad_mul_vec_swap_right v), ← rat_matrix_det_mul, mul_eq_one_comm.1 (inv_apply_2 h), rat_matrix_det_one, mul_one, mul_assoc, w'.i, mul_one]
  rw [← rat_matrix_mul_vec_embedding, ← f m a k, mulVec_mulVec, ← l, ← mulVec_mulVec, rat_matrix_mul_vec_embedding, h.2.2 a k, f m' a k, f m a k]

theorem scaled_ker_projection : main_existence_statement_transcendence_flatness_framework := fun D C ζ l q j Y 𝒜 m b h => by
  obtain ⟨q0, lq, hY⟩ := h.dvd_map
  obtain ⟨k, a, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := finite_transversal q0 fun α i => (h.den α i).1
  have d := fun ω => (h.den _ (a2 ω)).1
  have triangular_action_conditions : 0 < 3 * q ^ 3 := by positivity
  have h_adjoint_rel : q ∣ 3 * q ^ 3 := (dvd_pow_self q three_ne_zero).mul_left 3
  let M : Submonoid (sq_matrix D.n ℤ × Equiv.Perm (Fin k)) :=
    { carrier := {p | hypothesis_structure_nonzero_weights q p.1 ∧ (∀ z, congruent_mod_n q (p.1 * ad D.L ℤ z) (ad D.L ℤ (p.1 *ᵥ z) * p.1) ∧
        ((∀ x ∈ D.X, spectral_sl2_analytic D x (cast_vec_int_to_rat z)) → ∀ i, (q : ℤ) ∣ (p.1 *ᵥ z - z) i)) ∧ ∀ ω, is_morphism_data q p.1 (a ω) (a (p.2 ω))}
      one_mem' := ⟨delta_satisfies_good_mod_q (one_mem _), fun z => ⟨by simpa using congruent_mod_N_refl, fun _ i => by simp⟩, fun _ => .one_2⟩
      mul_mem' := fun {p p'} r r' => ⟨r.1.mul r'.1, fun z => ⟨by
        have := approx_cong_mul (congruent_mod_N_refl (A := p.1)) (r'.2.1 z).1
        rw [← mul_assoc, ← mul_assoc] at this
        simpa only [mul_assoc, mulVec_mulVec, Prod.fst_mul] using relation_M_transitive this (approx_cong_mul (r.2.1 _).1 congruent_mod_N_refl), fun c i => by
        have := dvd_add (bounded_finite_fiber_structure.matrix_vec_mul_divisibility p.1 ((r'.2.1 z).2 c) i) ((r.2.1 z).2 c i)
        rwa [← Pi.add_apply, mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] at this⟩, fun ω => (r.2.2 _).mul (r'.2.2 ω)⟩ }
  have h_mu_property : ∀ {σ x x' u}, C.is_Galois_equivariant_pair σ x x' u → hypothesis_structure_nonzero_weights q (u (3 * q ^ 3)) := fun m =>
    let ⟨_, _, c⟩ := C.inv _ _ _ _ m
    ⟨relation_M_transitive (relation_M_symmetric ((C.wf _ _ _ _ m).2.2.2.1 3 _ triangular_action_conditions (dvd_mul_right _ _))) (C.wf _ _ _ _ m).2.2.1, .of_mul_eq_one _
      ((map_mul (multiplicative_theta_operator_algebra _ q) _ _).symm.trans ((congruent_mod_N_iff_map_zmod.1 (approx_cong_of_dvd h_adjoint_rel (commutativity_of_invertible_product (c _ triangular_action_conditions)))).trans (map_one (multiplicative_theta_operator_algebra _ q))))⟩
  obtain ⟨G, red, g1, g2⟩ := hensel_lemma_style ((MonoidHom.snd _ _).comp M.subtype) (((multiplicative_theta_operator_algebra D.n l).toMonoidHom.comp (.fst _ _)).comp M.subtype)
    fun p e => (congruent_mod_N_iff_map_zmod.1 (h.core p.1.1 (distance_bound_for_approximants_probabilistic_independence_bounds p.2.1.2) (fun z => (p.2.2.1 z).1) (fun z => (p.2.2.1 z).2) fun α i => by
      obtain ⟨ω, δ, c, f⟩ := a_le_t_minus_invR_times_J_with_Q α i
      obtain ⟨s, -, r⟩ := p.2.2.2 ω
      rw [show p.1.2 = 1 from e, Equiv.Perm.one_apply, f] at r
      refine ⟨δ⁻¹.1 * s * δ.1, show α * matrix_int_cast _ _ = matrix_int_cast _ _ * α from ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← show _ = matrix_int_cast _ s * (matrix_int_cast _ δ.1 * α) from r, ← mul_assoc, ← mul_assoc,
        show matrix_int_cast _ δ⁻¹.1 * int_vec_to_rat δ = 1 from (gl_int_to_matrix_R_inv δ).2, one_mul])).trans (map_one (multiplicative_theta_operator_algebra _ l))
  have relation_B_unique : ∀ {w w'} {π π' : Equiv.Perm (Fin k)}, (w, π) ∈ M → (w', π') ∈ M → congruent_mod_n (3 * q ^ 3) w w' → π = π' := fun r r' c =>
    Equiv.ext fun ω => a3 _ _ (snd q0 (r.2.2 ω) (r'.2.2 ω) c (d _) (d _) (d _))
  have mk : ∀ {σ x x' u} (P : Fin k → Fin k → Prop), C.is_Galois_equivariant_pair σ x x' u → (∀ ω, ∃ ω', is_morphism_data q (u (3 * q ^ 3)) (a ω) (a ω') ∧ P ω ω') →
      ∃ g : G, (u (3 * q ^ 3), g.1) ∈ M ∧ red g = gamma_existence_2 l (u l) ∧ ∀ ω, P ω (g.1 ω) := fun {_ _ _ u} P m e => by
    choose f f1 f2 using e
    have r : (u (3 * q ^ 3), Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun ω ω' e =>
        a3 _ _ ((f1 ω).prod_fst_x (e ▸ f1 ω') (d _) (d _)))) ∈ M := ⟨h_mu_property m, fun z => ((C.wf _ _ _ _ m).2.2.2.2 _ triangular_action_conditions z).imp (approx_cong_of_dvd h_adjoint_rel)
      fun c k i => (Int.natCast_dvd_natCast.2 h_adjoint_rel).trans (c k i), f1⟩
    obtain ⟨g, e, e'⟩ := g2 ⟨_, r⟩
    exact ⟨g, e ▸ r, e'.trans (congruent_mod_N_iff_map_zmod.1 ((C.wf _ _ _ _ m).2.2.2.1 l _ triangular_action_conditions (lq.trans h_adjoint_rel))).symm, e ▸ f2⟩
  choose ι i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose using fun γ : D.tag_of 3 => mk (fun ω ω' => ∃ δ ∈ D.tag_of 3, a ω' * int_vec_to_rat γ.1 = int_vec_to_rat δ * a ω)
    ((transfer_from_class C).one' (mem_connectedComponentIn D.mem) γ.2) fun ω => by
      obtain ⟨ω', δ, c, e⟩ := a_le_t_minus_invR_times_J_with_Q _ (h.co_exp_ad_eq_xi _ (a2 ω) _ (inv_mem γ.2)).1
      replace e : a ω' * int_vec_to_rat γ.1 = int_vec_to_rat δ * a ω := by
        rw [e, mul_assoc, mul_assoc, show int_vec_to_rat γ.1⁻¹ * int_vec_to_rat γ.1 = 1 from (gl_int_to_matrix_R_inv γ.1).2, mul_one]
      exact ⟨ω', ⟨_, delta_satisfies_good_mod_q c, e⟩, δ, c, e⟩
  choose t ht using fun g : G => g1 g g.2
  obtain ⟨p, p1, p2⟩ := h.small
  refine ⟨⟨k, j, G, red, .mk' ι fun γ δ => Subtype.ext (relation_B_unique (i_two_ge_one _) (M.mul_mem (i_two_ge_one γ) (i_two_ge_one δ)) congruent_mod_N_refl), fun x p => b (a p.2) p.1 x,
    ⟨a1.trans hY, (nat_exp_growth_bound q0 (fun g => (t g).1.1) fun g g' c => Subtype.ext ((ht g).symm.trans ((relation_B_unique (t g).2 (t g').2 c).trans
      (ht g')))).2.trans hY⟩, fun p => (h.den _ (a2 _)).2 _, inv_gamma_mul_eq_one, fun γ x c z ω i => ?_, fun σ x x' u c m => ?_,
    fun i => ⟨p, p1, fun x c z s => p2 _ (a2 _) i x c z _⟩, fun x c ω ω' e => a3 _ _ (h.sep _ (a2 _) _ (a2 _) x c e)⟩⟩
  · obtain ⟨δ, f, e⟩ := iterate_three_eq_compose γ ω
    have := ((h.co_exp_ad_eq_xi _ (a2 ((ι γ).1 ω)) _ γ.2).2 z x c).2 i
    rwa [e, ((h.co_exp_ad_eq_xi _ (a2 ω) δ f).2 z x c).1] at this
  refine (mk (fun ω ω' => ∀ i z, σ (b (a ω) z x / C.θ 3 x i ^ j) = b (a ω') z x' / C.θ 3 x' i ^ j) m fun ω => ?_).imp
    fun g r => ⟨r.2.1, fun i z ω => r.2.2 ω i z⟩
  obtain ⟨β, f, ⟨y, y', v, m', e⟩, r⟩ := h.p_adic_main_theorem σ x x' u c m _ (a2 ω)
  obtain ⟨ω', δ, f', e'⟩ := a_le_t_minus_invR_times_J_with_Q β f
  obtain ⟨A, hA⟩ := rat_matrix_smul_mem_integer_subring (d ω).1.2
  obtain ⟨B, hB⟩ := rat_matrix_smul_mem_integer_subring (h.den β f).1.1.2
  have c1 := (C.wf _ _ _ _ m).2.2.2.1
  have c2 := (C.wf _ _ _ _ m').2.2.2.1
  refine ⟨ω', e' ▸ (lift q0 (d ω) hA hB (h_mu_property m') (relation_M_symmetric ((equiv_int_iff_matrix_eq c1 c2).2 ?_ _ triangular_action_conditions))).left f', fun i z => ?_⟩
  · rw [show map_int_to_rat A = _ from hA, show map_int_to_rat B = _ from hB, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, (equiv_iff_rational_matrix_eq c1 c2).1 e]
  rw [r, e', ((h.co_exp_ad_eq_xi β f δ f').2 z x' (C.wf _ _ _ _ m).2.1).1]

end almost_complex_lattice_automorphic.transcendence_flatness_framework.E
