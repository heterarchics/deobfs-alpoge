import Proofs.uniform_growth_lower_bound
import Proofs.congruence_subgroup_action
import Proofs.equivariant_homomorphism

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open Matrix almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {n M q : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {α β δ S : sq_matrix D.n ℚ} {γ : gl_int D.n} {x y : vec_2 D.n ℝ}

abbrev matrix_int_cast (n : ℕ) : sq_matrix n ℤ →+* sq_matrix n ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev matrix_Z_def (n : ℕ) : Subring (sq_matrix n ℚ) := (matrix_int_cast n).range
theorem rank_injective_integer_matrix_properties : Function.Injective (matrix_int_cast n) := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
theorem congruent_mod_integer_matrix_subring {A B : sq_matrix n ℤ} : congruent_mod_n M A B ↔ ∃ S ∈ matrix_Z_def n, matrix_int_cast n A = matrix_int_cast n B + M • S := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨S, s⟩, e⟩ i j => ?_⟩
  · choose S hS using h
    have : A = B + M • of S := Matrix.ext fun i j => (eq_add_of_sub_eq' (hS i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
    exact ⟨_, ⟨of S, rfl⟩, by rw [this, map_add, map_nsmul]⟩
  · obtain rfl : A = B + M • S := rank_injective_integer_matrix_properties (by rw [e, map_add, map_nsmul, s])
    exact ⟨S i j, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩
theorem rat_matrix_smul_mem_integer_subring {A : sq_matrix n ℚ} (h : ∀ i j, (A i j).den ∣ q) : q • A ∈ matrix_Z_def n := by
  choose c hc using h
  refine ⟨of fun i j => (A i j).num * c i j, Matrix.ext fun i j => ?_⟩
  change (((A i j).num * c i j : ℤ) : ℚ) = q • A i j
  rw [nsmul_eq_mul, hc i j]
  push_cast
  rw [← Rat.den_mul_eq_num]; ring
theorem rat_matrix_smul_denominator_divides {A : sq_matrix n ℚ} (p : 0 < q) (h : q • A ∈ matrix_Z_def n) (i j) : (A i j).den ∣ q := by
  obtain ⟨B, e⟩ := h
  have : A i j = Rat.divInt (B i j) q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 p.ne'), mul_comm, ← nsmul_eq_mul]
    exact (congrFun₂ e i j).symm
  rw [this]
  exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
theorem rat_matrix_smul_cancel {A B : sq_matrix n ℚ} (p : 0 < q) (h : q • A = q • B) : A = B :=
  (lift_factorization_existence p).1 (by rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul])
theorem det_unit_of (h : D.matroid_isomorphism D α) : IsUnit α.det := Ne.isUnit fun z =>
  ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (equiv_implies_bijective_and_image_containment h).1.2)).ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem equiv_bounded_iff (u : IsUnit α.det) (h : parabolic_automorphism_structure D.L α) (m : ∀ y ∈ D.X, map_to_real_x α *ᵥ y ∈ D.X) : D.matroid_isomorphism D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem transitivity_of (α β : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) : map_submodule_by_linear D (α * β) y = map_submodule_by_linear D α (map_submodule_by_linear D β y) :=
  (congrArg (· *ᵥ y) (rat_det_mul α β)).trans (mulVec_mulVec _ _ _).symm
theorem one_one_id (y : vec_2 D.n ℝ) : map_submodule_by_linear D 1 y = y := (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)
theorem linear_action_on_integer_vector_matches_real_embedding (γ : gl_int D.n) : map_to_real_x (int_vec_to_rat γ) = gl_int_to_matrix_R ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem of_scalar_gamma (γ : gl_int D.n) (y : vec_2 D.n ℝ) : map_submodule_by_linear D (int_vec_to_rat γ) y = multiplicative_action_instance γ y := congrArg (· *ᵥ y) (linear_action_on_integer_vector_matches_real_embedding γ)
theorem matvec_mem_S (h : D.matroid_isomorphism D α) (m : y ∈ D.X) : map_submodule_by_linear D α y ∈ D.X := h.2.2.2 y m
theorem identity_satisfies_predicate : D.matroid_isomorphism D 1 := equiv_bounded_iff (by simp) (fun x => by simp) fun y m => Set.mem_of_eq_of_mem (one_one_id y) m
theorem unit_mul_closed (h : D.matroid_isomorphism D α) (h' : D.matroid_isomorphism D β) : D.matroid_isomorphism D (α * β) :=
  equiv_bounded_iff (by rw [det_mul]; exact (det_unit_of h).mul (det_unit_of h')) (parabolic_automorphism_structure.mul h.2.2.1 h'.2.2.1) fun y m => by
    change map_submodule_by_linear D _ y ∈ _
    rw [transitivity_of]; exact matvec_mem_S h (matvec_mem_S h' m)
theorem inv_unit_closed (h : D.matroid_isomorphism D α) : D.matroid_isomorphism D α⁻¹ :=
  equiv_bounded_iff (isUnit_nonsing_inv_det _ (det_unit_of h)) (parabolic_automorphism_structure.action_preserves_membership h.2.2.1 (mul_nonsing_inv _ (det_unit_of h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (equiv_implies_bijective_and_image_containment h).2 m
    change map_submodule_by_linear D _ (map_submodule_by_linear D α z) ∈ _
    rwa [← transitivity_of, nonsing_inv_mul _ (det_unit_of h), one_one_id]
theorem transpose_conjugates_form (h : D.matroid_isomorphism D α) : αᵀ * transpose_relation D.L ℚ * α = transpose_relation D.L ℚ := parabolic_automorphism_structure.transpose_relation h.2.2.1 (mul_nonsing_inv _ (det_unit_of h))
theorem lift_to_set_member (h : D.matroid_isomorphism D δ) (s : S ∈ matrix_Z_def D.n) (e : δ = 1 + M • S) : ∃ γ ∈ D.tag_of M, int_vec_to_rat γ = δ := by
  obtain ⟨B, rfl⟩ : δ ∈ matrix_Z_def D.n := by rw [e]; exact add_mem (one_mem _) (nsmul_mem s _)
  have k := congrArg det (transpose_conjugates_form h)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (M_nonsingular D.mem), ← RingHom.map_det, ← map_mul] at k
  have k' : B.det * B.det = 1 := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  have mp : ∀ y : vec_2 D.n ℤ, matrix_int_cast _ (ad D.L ℤ y) = ad D.L ℚ (cast_vec_int_to_rat y) := fun y =>
    Matrix.ext fun _ _ => by simp [ad, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => rank_injective_integer_matrix_properties ?_, ?_⟩, congruent_mod_integer_matrix_subring.2 ⟨S, s, by rwa [map_one]⟩⟩, rfl⟩
  · rw [map_mul, map_mul, mp, mp, embedding_mul_vec]
    exact h.2.2.1 _
  · rw [← funext (of_scalar_gamma γ)]
    exact (Set.image_subset_iff.2 h.2.2.2).antisymm (equiv_implies_bijective_and_image_containment h).2
theorem group_element_gives_hom (h : γ ∈ D.tag_of M) : D.matroid_isomorphism D (int_vec_to_rat γ) := (field_property_instance D M).2 γ (((field_property_instance D M).1 γ).1 h).1
theorem unit_in_set_implies_coprime (h : γ ∈ D.tag_of M) : congruent_mod_n M γ.1 1 := (((field_property_instance D M).1 γ).1 h).2
theorem coprime_with_N_implies_in_set {N : ℕ} (h : γ ∈ D.tag_of N) (c : congruent_mod_n M γ.1 1) : γ ∈ D.tag_of M :=
  Subgroup.subset_closure ⟨(((field_property_instance D N).1 γ).1 h).1, c⟩
theorem scaled_sum_in_lattice (h : γ ∈ D.tag_of M) (m : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X := of_scalar_gamma γ y ▸ matvec_mem_S (group_element_gives_hom h) m
theorem relation_group_action_transfer {A : sq_matrix n ℤ} (h : congruent_mod_n M A 1) : ∃ S ∈ matrix_Z_def n, matrix_int_cast n A = 1 + M • S := by simpa only [map_one] using congruent_mod_integer_matrix_subring.1 h
theorem galois_image_membership (h : D.matroid_isomorphism D α) (a : q • α ∈ matrix_Z_def D.n) (a' : q • α⁻¹ ∈ matrix_Z_def D.n) (d : 3 * q ^ 2 ∣ M) {A : sq_matrix D.n ℤ} (c : congruent_mod_n M A 1) :
    ∃ S ∈ matrix_Z_def D.n, α * matrix_int_cast _ A * α⁻¹ = 1 + 3 • S := by
  obtain ⟨S, s, e⟩ := relation_group_action_transfer c
  obtain ⟨k, rfl⟩ := d
  refine ⟨_, nsmul_mem (mul_mem (mul_mem a s) a') k, ?_⟩
  rw [e, mul_add, add_mul, mul_one, mul_nonsing_inv _ (det_unit_of h)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  ring

theorem eventual_multiplication_by_coordinates_transfer : eventual_multiplication_by_coordinates := fun D q q0 => by
  obtain ⟨d, A, -, d0, hA, -⟩ := exists_common_denominator_for_two_matrices (transpose_relation D.L ℚ)⁻¹ (transpose_relation D.L ℚ)⁻¹
  have Q_nonneg_diagonal := Nat.mul_pos d0 q0
  have matrix_right_inverse : ∀ α, character_span_and_polynomial_separation D q α → (d * q) • α ∈ matrix_Z_def D.n ∧ (d * q) • α⁻¹ ∈ matrix_Z_def D.n := fun α h => by
    obtain ⟨B, e⟩ := rat_matrix_smul_mem_integer_subring h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (rat_matrix_smul_mem_integer_subring h.2) d, A * Bᵀ * transpose_relation D.L ℤ, ?_⟩
    rw [map_mul, map_mul, show matrix_int_cast _ A = d • (transpose_relation D.L ℚ)⁻¹ from hA.trans (Nat.cast_smul_eq_nsmul _ _ _),
      show matrix_int_cast _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show matrix_int_cast _ (transpose_relation D.L ℤ) = transpose_relation D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (transpose_relation D.L ℚ)⁻¹ * αᵀ * transpose_relation D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, transpose_conjugates_form h.1, nonsing_inv_mul _ (M_nonsingular D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : character_span_and_polynomial_separation D q 1 := ⟨identity_satisfies_predicate, rat_matrix_smul_denominator_divides q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at Q_nonneg_diagonal matrix_right_inverse
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (matrix_right_inverse α h).1
  choose r r1 r2 using fun t : sq_matrix D.n (ZMod (3 * Q ^ 2)) => show ∃ β, character_span_and_polynomial_separation D q β ∧ ∀ α, character_span_and_polynomial_separation D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, character_span_and_polynomial_separation D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (sq_matrix D.n (ZMod (3 * Q ^ 2)))
  have matrix_left_inverse : ∀ i, character_span_and_polynomial_separation D q ((Fin.cons 1 (r ∘ e.symm) : Fin (a + 1) → sq_matrix D.n ℚ) i) := Fin.cases o fun i => r1 _
  refine ⟨a, 3 * Q ^ 2, Fin.cons 1 (r ∘ e.symm), by positivity, rfl, fun M M0 m => ⟨M0, ⟨Q, m, fun i =>
    ⟨⟨(matrix_left_inverse i).1, rat_matrix_smul_denominator_divides Q_nonneg_diagonal (matrix_right_inverse _ (matrix_left_inverse i)).1⟩, inv_unit_closed (matrix_left_inverse i).1, rat_matrix_smul_denominator_divides Q_nonneg_diagonal (matrix_right_inverse _ (matrix_left_inverse i)).2⟩⟩, fun i γ g => ?_⟩, fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := galois_image_membership (matrix_left_inverse i).1 (matrix_right_inverse _ (matrix_left_inverse i)).1 (matrix_right_inverse _ (matrix_left_inverse i)).2 m (unit_in_set_implies_coprime g)
    obtain ⟨δ, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (unit_mul_closed (unit_mul_closed (matrix_left_inverse i).1 (group_element_gives_hom g)) (inv_unit_closed (matrix_left_inverse i).1)) s c
    exact ⟨δ, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of (matrix_left_inverse i).1)]⟩
  · obtain ⟨S, s, c⟩ := congruent_mod_integer_matrix_subring.1 (congruent_mod_N_iff_map_zmod.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, Function.comp_apply, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := rat_matrix_smul_cancel Q_nonneg_diagonal (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (M := 3) (unit_mul_closed h.1 (inv_unit_closed b.1)) (mul_mem s (matrix_right_inverse β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (det_unit_of b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    exact ⟨δ, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of b.1)]⟩

theorem normalize_proportional {κ : Type} {u v : κ → ℂ} (h : valid_params_probabilistic_independence_bounds u v) (a b : κ) : v b / v a = u b / u a := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem nonzero_equivalence {κ : Type} {u v : κ → ℂ} (h : valid_params_probabilistic_independence_bounds u v) (a : κ) : v a ≠ 0 ↔ u a ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_ne_zero_iff_left s0
theorem rel_from_commuting_products {κ : Type} {u v : κ → ℂ} {a : κ} (u0 : u a ≠ 0) (v0 : v a ≠ 0) (h : ∀ b, v b / v a = u b / u a) : valid_params_probabilistic_independence_bounds u v :=
  ⟨v a / u a, div_ne_zero v0 u0, funext fun b => ((div_eq_iff v0).1 (h b)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩
theorem theta_proportional_under_action {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) (g : γ ∈ D.tag_of M) (m : y ∈ D.X) :
    valid_params_probabilistic_independence_bounds (θ y) (θ (multiplicative_action_instance γ y)) := (h.sep _ m _ (scaled_sum_in_lattice g m)).2 ⟨γ, g, rfl⟩
theorem scaled_cardinality {a : ℕ} {𝒜 : Fin a → sq_matrix D.n ℚ} (h : filtration_pair M 𝒜) : 3 ∣ M := h.2.1.elim fun _ k => (dvd_mul_right _ _).trans k.1
theorem card_le_two_pow_T (C : D.galois_descent_data_approximation_admissibility) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1

theorem p_adic_main_theorem (hk : tensor_extension_with_matrix_compatibility) (pc : expressible_by_small_circuit) : torus_fourier_theta_series := by
  rintro D C M a 𝒜 σ x x' u L power_p_minus_one_in_closure modular_filter_def m c c₀ (j | ⟨i, s, t⟩)
  · exact (map_div₀ σ _ _).trans (normalize_proportional ((C.ex M σ L.1 (scaled_cardinality L) modular_filter_def).2 _ _ _ m c).2.2 c₀ j).symm
  obtain ⟨M0, ⟨q, ⟨k, hM⟩, hq⟩, -⟩ := L
  obtain ⟨⟨I, a1⟩, I', a2⟩ := hq i
  change σ (C.θ 3 (map_submodule_by_linear D (𝒜 i) x) t / C.θ 3 (map_submodule_by_linear D (𝒜 i) x) s) = C.θ 3 (map_submodule_by_linear D (𝒜 i) x') t / C.θ 3 (map_submodule_by_linear D (𝒜 i) x') s
  generalize 𝒜 i = α at I I' a1 a2
  have w := C.wf _ _ _ _ m
  obtain ⟨z, v, m', c'⟩ := (C.ex 3 σ three_pos dvd_rfl power_p_minus_one_in_closure).1 _ (matvec_mem_S I w.1)
  obtain ⟨β, J, ⟨d, A, B, d0, hA, hB, l⟩, rfl, -⟩ := hk D D (transfer_from_class C) (transfer_from_class C) σ α x x' z u v (pc D D C C) I m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have triangular_action_conditions := Nat.mul_pos d0 M0
  have c1 : congruent_mod_n M (u' (d * M)) 1 := by
    have := approx_cong_mul (congruent_mod_N_refl (A := u' (d * M))) (relation_M_transitive (relation_M_symmetric (w.2.2.2.1 _ _ triangular_action_conditions (dvd_mul_left M d))) c)
    rw [mul_one] at this
    exact relation_M_transitive (relation_M_symmetric this) (approx_cong_of_dvd (dvd_mul_left _ _) (e _ triangular_action_conditions))
  obtain ⟨S, s1, e1⟩ := galois_image_membership I (rat_matrix_smul_mem_integer_subring a1) (rat_matrix_smul_mem_integer_subring a2) ⟨k, hM⟩ c1
  obtain ⟨V, s2, e2⟩ := relation_group_action_transfer (relation_M_transitive (relation_M_symmetric ((C.wf _ _ _ _ m').2.2.2.1 3 _ triangular_action_conditions
    (((dvd_mul_right _ _).trans ⟨k, hM⟩).mul_left d))) c')
  obtain ⟨R', cancellation_mod_three, g_inverse_lipschitz⟩ := relation_group_action_transfer (commutativity_of_invertible_product (e _ triangular_action_conditions))
  obtain ⟨R, existence_bound_nat_param, eventually_property_c_at_top⟩ := congruent_mod_integer_matrix_subring.1 (l _ triangular_action_conditions)
  have hB' : matrix_int_cast _ B = d • β := hB.trans (Nat.cast_smul_eq_nsmul _ _ _)
  rw [map_mul] at g_inverse_lipschitz
  rw [map_mul, map_mul, show matrix_int_cast _ A = d • α from hA.trans (Nat.cast_smul_eq_nsmul _ _ _), hB', mul_smul_comm,
    smul_mul_assoc, mul_smul, ← smul_add] at eventually_property_c_at_top
  have bounded_height_and_index_main_implication : β = matrix_int_cast _ (v (d * M)) * α * matrix_int_cast _ (u' (d * M)) - M • (R * matrix_int_cast _ (u' (d * M)) + matrix_int_cast _ B * R') := by
    rw [rat_matrix_smul_cancel d0 eventually_property_c_at_top, add_mul, mul_assoc β, g_inverse_lipschitz, hB', mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨δ, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (M := 3) (unit_mul_closed J I') (sub_mem (add_mem s2 (mul_mem ⟨v (d * M), rfl⟩ s1)) (nsmul_mem (mul_mem
      (add_mem (mul_mem existence_bound_nat_param ⟨u' (d * M), rfl⟩) (mul_mem ⟨B, rfl⟩ cancellation_mod_three)) (rat_matrix_smul_mem_integer_subring a2)) (q * k))) (by
    refine (congrArg (· * α⁻¹) bounded_height_and_index_main_implication).trans ?_
    generalize R * matrix_int_cast _ (u' (d * M)) + matrix_int_cast _ B * R' = W
    beta_reduce
    rw [sub_mul, mul_assoc _ α, mul_assoc _ (α * _), e1, mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    generalize matrix_int_cast _ (v (d * M)) * S = W'
    rw [e2, hM]
    module)
  have p := theta_proportional_under_action (card_le_two_pow_T C) bound_iterated (matvec_mem_S I w.2.1)
  rw [← of_scalar_gamma, k_leq_R_bound, ← transitivity_of, nonsing_inv_mul_cancel_right _ _ (det_unit_of I)] at p
  exact (map_div₀ σ _ _).trans ((normalize_proportional ((C.ex 3 σ three_pos dvd_rfl power_p_minus_one_in_closure).2 _ _ _ m' c').2.2 s t).symm.trans (normalize_proportional p s t))

end almost_complex_lattice_automorphic.Z.OpSubgroupStructure
