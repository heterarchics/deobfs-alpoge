import Proofs.adjugate_intertwining
import Proofs.galois_dense_subgroup
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (parabolic_automorphism_structure)
open Lie (is_good_transform)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation ad_embed_eq_mapMatrix centralizer_elements_commute_under_action)
open IsUltrametricDist
variable {n : ℕ} {L : structure_alt_jac n}

theorem Z_satisfies_relation (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : combined_implications) (hk : (transpose_relation L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : sq_matrix n F} (a : is_good_transform L g) {r : ℝ} (height_zero_real : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using height_zero_real
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b bound_iterated k_leq_R_bound => by
    obtain ⟨l, l1, choice_q_H_pi_bound⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 bound_iterated)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div k_leq_R_bound.orderOf_pos.ne' choice_q_H_pi_bound] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := ideal_map_preservation n L F hk g a
  refine mul_mem (of_card_le_r matrix_block_embedding hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (exp_ad_in_unipotent_group e1)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, intertwining_matrix_power ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at matrix_left_inverse
  generalize ad L F e ^ k *ᵥ v = w at matrix_right_inverse matrix_left_inverse c'
  have t := matrix_intertwines_exp (A := (0 : sq_matrix 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, matrix_left_inverse, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 matrix_right_inverse
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) height_zero_real)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩

theorem integral_scaling_membership {D : data_bundle_almost_complex_lattice_automorphic} (implies_E : E.is_constructible_curve D) {α : sq_matrix D.n ℚ} {h_complexity_nn : sq_matrix D.n ℂ} (k : ∀ x, ∀ y ∈ D.X, D.embed_right_real y *ᵥ h_complexity_nn *ᵥ x = 0)
    (h : h_complexity_nn ∈ compose_single D.L ℂ ∧ h_complexity_nn * h_complexity_nn = h_complexity_nn ∧ ∃ u ∈ U D.L ℂ, (1 - h_complexity_nn) * matrix_degree_bounded.le_pow_base_bound α = (1 - h_complexity_nn) * u) : matrix_degree_bounded.le_pow_base_bound α ∈ U D.L ℂ := by
  obtain ⟨η, m, basis_product⟩ := (InvImage.wf (fun η : sq_matrix D.n ℂ => LinearMap.range η.mulVecLin) wellFounded_lt).has_min
    {η | η ∈ compose_single D.L ℂ ∧ η * η = η ∧ ∃ u ∈ U D.L ℂ, (1 - η) * matrix_degree_bounded.le_pow_base_bound α = (1 - η) * u} ⟨h_complexity_nn, h⟩
  obtain ⟨c, i, u, u1, double_submodule_via_product⟩ := m
  have le : ∀ η', (η' ∈ compose_single D.L ℂ ∧ η' * η' = η' ∧ ∃ u ∈ U D.L ℂ, (1 - η') * matrix_degree_bounded.le_pow_base_bound α = (1 - η') * u) → η' * η = η := by
    rintro η' ⟨c', i', v, v1, v2⟩
    have cm := centralizer_elements_commute_under_action D.mem c c'
    obtain ⟨u', a1, a2, a3⟩ := idempotent_unit_decomposition (sub_mem (one_mem _) c) (by rw [sub_mul, one_mul, mul_sub, mul_one, i, sub_self, sub_zero]) u1
    obtain ⟨v', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := idempotent_unit_decomposition c i v1
    rw [sub_sub_cancel] at a3
    have e := (LinearMap.range_comp_le_range η'.mulVecLin η.mulVecLin).eq_of_not_lt (mulVecLin_mul η η' ▸ basis_product (η * η')
      ⟨mul_mem c c', by rw [mul_assoc, ← mul_assoc η', ← cm, mul_assoc, i', ← mul_assoc, i], _, mul_mem a1 bound_iterated, by
        have t := central_idempotent_commutes_with_unit (sub_mem (one_mem _) c) u1
        linear_combination (norm := noncomm_ring) double_submodule_via_product - a2 * v' - t * v' - u * card_le_two_pow_T + t + η * v2 - (1 - η') * a3 * v' - (1 - η') * k_leq_R_bound
          + cm * (u' * v' - v)⟩)
    refine ext_iff_mulVec.2 fun x => ?_
    obtain ⟨y, hy⟩ := e.ge ⟨x, rfl⟩
    rw [← mulVec_mulVec, show η *ᵥ x = η *ᵥ η' *ᵥ y from hy.symm, mulVec_mulVec _ η, cm, mulVec_mulVec, ← mul_assoc, i']
  have matrix_conjugate : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix η ∈ compose_single D.L ℂ ∧ σ.mapMatrix η * η = η := fun σ => by
    have c' : σ.mapMatrix η ∈ compose_single D.L ℂ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => by
      rw [show ad D.L ℂ x = σ.mapMatrix (ad D.L ℂ (σ.symm ∘ x)) from ((map_ad_map σ.toRingHom _).trans (congrArg _
        (funext fun i => σ.apply_symm_apply _))).symm, ← map_mul, ← map_mul, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c]
    refine ⟨c', le _ ⟨c', by rw [← map_mul, i], σ.mapMatrix u, unipotent_map_ring_hom_adic_approximation_submonoids_3 σ.toRingHom u1, ?_⟩⟩
    rw [← map_one σ.mapMatrix, ← map_sub, ← map_mul, ← double_submodule_via_product, map_mul]
    exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
  choose a ha using fun j i => galois_descent_framework.galois_eigenvalue_adjoint_action.galois_fixed_by_valuation_approximation (matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) (c := η i j) fun σ => by
    have := congrArg σ.mapMatrix (matrix_conjugate σ.symm).2
    rw [map_mul, ← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply, centralizer_elements_commute_under_action D.mem c (matrix_conjugate σ).1, (matrix_conjugate σ).2] at this
    exact (congrFun₂ this i j).symm
  have z : η = 0 := Matrix.ext fun i j => by
    have e : η *ᵥ Pi.single j 1 = unit_conjugate (int_to_rat_coe (a j)) := funext fun i => by simp [unit_conjugate, int_to_rat_coe, ha]
    rw [← ha, implies_E (a j) fun y m => funext fun i => Complex.ofReal_eq_zero.1 (by
      have := k (η *ᵥ Pi.single j 1) y m
      rw [mulVec_mulVec _ h_complexity_nn, le _ h, e, data_bundle_almost_complex_lattice_automorphic.embed_right_real, almost_complex_lattice_automorphic.L.ad_complex_lifts_real, ← almost_complex_lattice_automorphic.L.mat_vec_mul_commutes_real_embedding] at this
      exact congrFun this i)]
    exact Rat.cast_zero
  rw [z, sub_zero, one_mul, one_mul] at double_submodule_via_product
  exact double_submodule_via_product ▸ u1

theorem trace_norm_lt_one_implies_x_small : eigenbasis_implies_orthogonal_complement := fun rel aut n l H σ => by
  obtain ⟨c, -, rel⟩ := rel n l H σ
  obtain ⟨c', -, aut⟩ := aut n l H σ
  have ok : ∀ c, algebraic_group_decomposition.base_change_data c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := rel ⊤ ℂ ⊤ (ok c)
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  let A : Subgroup (sq_matrix n ℂ)ˣ := ⟨⟨⟨{g | parabolic_automorphism_structure H.L g.1}, parabolic_automorphism_structure.mul⟩, algebraic_group_decomposition.one_in_subgroup⟩, fun {g} h => parabolic_automorphism_structure.action_preserves_membership h g.mul_inv⟩
  let φ : A →* sq_matrix n ℂ := (Units.coeHom _).comp A.subtype
  have nat_log_eval : Function.Injective φ := Units.val_injective.comp Subtype.val_injective
  have p_lifts_to_ring : ∀ g, is_good_transform H.L g → ∃ a, φ a = g := fun g h => ⟨⟨h.1.unit, h.2⟩, rfl⟩
  have inv_apply_2 : ∀ a, (φ a)⁻¹ = φ a⁻¹ := fun a => (coe_units_inv a.1).symm
  let B : Subgroup A := ⟨(algebraic_group_decomposition.G H ⊤ ⊤).comap φ, fun {a} h => let ⟨_, m, e⟩ := (r2 _ h).2.2
    show φ a⁻¹ ∈ algebraic_group_decomposition.G H ⊤ ⊤ by rw [← inv_apply_2, inv_eq_right_inv e]; exact m⟩
  choose δ d1 k matrix_right_inverse matrix_left_inverse using fun a : A => ((aut ℂ (ok c') (φ a)).1 ⟨a.1.isUnit, a.2⟩).exists
  rw [r1] at matrix_right_inverse
  haveI : Finite (A ⧸ B) := .of_injective (fun x => (⟨δ x.out, d1 _⟩ : 𝒟)) fun x y e => by
    rw [← x.out_eq', ← y.out_eq']
    obtain ⟨k', m, i⟩ := (r2 _ (matrix_right_inverse x.out)).2.2
    suffices z : φ (x.out⁻¹ * y.out) = k' * k y.out from QuotientGroup.eq.2 (show φ _ ∈ algebraic_group_decomposition.G H ⊤ ⊤ by
      rw [z]; exact mul_mem m (matrix_right_inverse y.out))
    refine x.out.1.isUnit.mul_left_cancel (smul_right_injective _ (Nat.cast_ne_zero.2 c'.factorial_ne_zero : (_ : ℂ) ≠ 0) ?_)
    show _ • (φ _ * _) = _ • (φ _ * _)
    rw [← map_mul, mul_inv_cancel_left, ← smul_mul_assoc, matrix_left_inverse, matrix_left_inverse, mul_assoc, ← mul_assoc (k _), i, one_mul,
      show δ x.out = δ y.out from congrArg Subtype.val e]
  haveI : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have triangular_action_conditions : B.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have nat_poly_bound_growth_bound_predicates : ∀ h ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), h ^ B.normalCore.index ∈ B.normalCore.toSubmonoid.map φ := fun h m =>
    let ⟨a, e⟩ := p_lifts_to_ring h (r2 h m).1; ⟨_, B.normalCore.pow_index_mem a, e ▸ map_pow φ a _⟩
  have le : algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ) ≤ B.normalCore.toSubmonoid.map φ := by
    generalize B.normalCore.index = N at triangular_action_conditions nat_poly_bound_growth_bound_predicates
    refine sup_le (Submonoid.closure_le.2 ?_) (Submonoid.closure_le.2 ?_)
    · rintro _ ⟨ν, z, -, -, rfl⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (Nat.pos_of_ne_zero triangular_action_conditions)
      obtain ⟨r, rfl⟩ : IsUnit r := (ne_zero_pow triangular_action_conditions (hr.trans_ne z.ne_zero)).isUnit
      obtain rfl : r ^ N = z := Units.ext hr
      exact Set.mem_of_eq_of_mem (map_pow (⟨⟨H.nat_poly_bound_growth_bound_predicates ν, algebraic_group_decomposition.one_in_span ν⟩, fun a b => (algebraic_group_decomposition.group_element_mul ν a b).symm⟩ : ℂˣ →* _) r N)
        (nat_poly_bound_growth_bound_predicates _ (Submonoid.mem_sup_left (Submonoid.subset_closure ⟨ν, r, trivial, trivial, rfl⟩)))
    · rintro _ ⟨i, o, -, a, -, rfl⟩
      have e : ∀ (b : ℂ) (k : ℕ), algebraic_group_decomposition.x H i (k * b) = algebraic_group_decomposition.x H i b ^ k := fun b k => by
        induction k with
        | zero => rw [Nat.cast_zero, zero_mul, algebraic_group_decomposition.x_at_zero_is_one, pow_zero]
        | succ k ih => rw [pow_succ, ← ih, (minimum_exponential_sum_implies_zero_derivative i o).1, Nat.cast_succ, add_one_mul]
      rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 triangular_action_conditions), e]
      exact nat_poly_bound_growth_bound_predicates _ (Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, o, trivial, _, trivial, rfl⟩))
  haveI nb : B.Normal := ⟨fun a m g => let ⟨_, m', e⟩ := le m; nat_log_eval e ▸ m' g⟩
  refine ⟨B.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g h => ?_, Function.extend φ
    (fun a => Finite.equivFin (A ⧸ B) a) fun _ => Finite.equivFin (A ⧸ B) 1, fun g g' h h' e => ?_⟩
  · obtain ⟨a, rfl⟩ := p_lifts_to_ring g h
    refine ⟨map_pow φ a _ ▸ B.pow_index_mem a, fun k m => ?_⟩
    obtain ⟨b, rfl⟩ := p_lifts_to_ring k (r2 k m).1
    rw [inv_apply_2, ← map_mul, ← map_mul]
    exact nb.conj_mem b m a
  · obtain ⟨a, rfl⟩ := p_lifts_to_ring g h
    obtain ⟨b, rfl⟩ := p_lifts_to_ring g' h'
    replace e := (nat_log_eval.extend_apply _ _ a).symm.trans (e.trans (nat_log_eval.extend_apply _ _ b))
    rw [inv_apply_2, ← map_mul]
    exact nb.mem_comm (QuotientGroup.eq.1 (Equiv.injective _ e).symm)

theorem u_bounded_between_zero_and_c (trace_norm_lt_one_implies_x_small : finite_class_number_property) {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} (σ : algebraic_group_decomposition.Std H) : U H.L ℂ ≤ algebraic_group_decomposition.G H ⊤ ⊤ := fun _ =>
  unipotent_group_induction (P := (· ∈ algebraic_group_decomposition.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, triangular_action_conditions, h, -⟩ := trace_norm_lt_one_implies_x_small n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds]; exact a.smul _
    have := (h _ (exp_ad_is_unipotent b)).1
    rwa [← exp_scalar_nilpotent b, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')] at this)
    fun _ _ _ _ => mul_mem

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
