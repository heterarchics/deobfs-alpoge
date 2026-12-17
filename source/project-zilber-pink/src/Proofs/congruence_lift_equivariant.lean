import Proofs.isogeny_homomorphism
import Proofs.group_action_transform

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
open Matrix
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R gl_int_to_matrix_R_inv gl_int_to_matrix_R_mul)
theorem finite_chart_cover_existence (red : self_referential_property) (twist_map : F.axiom_finite_level_set) (cn : image_density_property) (h_algebra_closure_prop : algebra_closure_property) (bp : existence_of_spanning_family_with_growth_bound) (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) (M0 : 0 < M)
    (h : D.compatible_tau_lie U y) : ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧ (∀ x ∈ D.shifted_set U y, ∃ γ ∈ D.tag_of M, multiplicative_action_instance γ '' D.shifted_set U y = D.shifted_set U y ∧
      ∃ a ∈ 𝒞, multiplicative_action_instance γ x ∈ a.set) ∧ ∀ a ∈ 𝒞, a.K ⊆ D.shifted_set U y ∧ (∀ j, cast_vec_int_to_rat (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.symplectic_change_of_basis M k f ∧ main_arithmetic_geometry_results a k f := by
  have property_N := L.eventual_algebraicity_holds
  have lv := L.field_property_instance
  have action_preserves_subspace_and_rank := L.f_property
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.tag_of 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.tag_of 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : gl_int D.n, (map_to_real_x (int_vec_to_rat γ)).mulVec = multiplicative_action_instance γ := fun γ => by
    rw [show map_to_real_x (int_vec_to_rat γ) = gl_int_to_matrix_R ℝ γ by ext; simp [map_to_real_x, int_vec_to_rat]]; rfl
  have iterated_power_tower_bounded_height_finiteness := fun γ : D.tag_of 3 => action_preserves_subspace_and_rank D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 l_fixes_vector_c using fun p : gl_int D.n × D.tag_of 3 => bp D M p.1 c _ _ M0 c0 (iterated_power_tower_bounded_height_finiteness p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, iterated_tower_bounds, irreducible_triple_structure⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : gl_int D.n × D.tag_of 3 | p.1 ∈ PP ∧ (multiplicative_action_instance p.2.1 '' D.shifted_set U y ∩ {x | D.approximable_by_witness p.1 c x}).Nonempty})
    (f := fun p => (p.1, multiplicative_action_instance p.2.1 '' D.shifted_set U y, gl_int_to_matrix_R (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => twist_map D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, transformed_data_structure property_N (ib _ p.2.2) '' 𝒞 p, iterated_tower_bounds.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := irreducible_triple_structure.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ multiplicative_action_instance p.2.1 '' D.shifted_set U y = multiplicative_action_instance γ '' D.shifted_set U y ∧ gl_int_to_matrix_R (ZMod M) p.2.1 = gl_int_to_matrix_R (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (multiplicative_action_instance γ x) (by rw [← (iterated_power_tower_bounded_height_finiteness p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, by rw [L.action_composition_group_action_height_bounds_2, ← e1, ← L.action_composition_group_action_height_bounds_2, inv_mul_cancel, L.gl_rep_one], _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := gl_int_to_matrix_R_mul (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (gl_int_to_matrix_R_inv _).2, ← L.gl_int_to_matrix_R_one] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← witt_matrix_action_mul]
      exact (congrArg (D.structure_morphism_data · _ _) (transformed_identity_analytic_inverse_branch property_N (ib _ p.2.2) a _)).mpr (transformed_positivity_and_relation property_N (ib _ p.2.2) a _ (a.annihilator_is_zero.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨bound_iterated, k_leq_R_bound, k, f, kappa_injective, hf, l⟩ := l_fixes_vector_c p a ha
    refine ⟨?_, fun j => ?_, k, _, kappa_injective, ((h_algebra_closure_prop D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      transformed_property property_N cn h_algebra_closure_prop _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (iterated_power_tower_bounded_height_finiteness p.2).2.1.ge (bound_iterated hx)
      rwa [q, witt_matrix_action_mul, inv_mul_cancel, action_identity_analytic_inverse_branch]
    · obtain ⟨x, hx, e⟩ := k_leq_R_bound j
      have : cast_vec_int_to_rat ((transformed_data_structure property_N (ib _ p.2.2) a).N j) = gl_int_to_matrix_R ℚ p.2.1⁻¹ *ᵥ cast_vec_int_to_rat (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (int_vec_to_rat p.2.1).mulVecLin x = gl_int_to_matrix_R ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (gl_int_to_matrix_R_inv _).2, one_mulVec]
end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (height_growth_structure irreducibility_and_nonzero theta_functoriality)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open galois_descent_framework.adjoint_action_invariant_subspace (is_idempotent_adjoint_compatible)

variable {H D : data_bundle_almost_complex_lattice_automorphic} {z : vec_2 D.n ℝ} {q : ℝ} {x : vec_2 H.n ℝ}
theorem intertwining_data_cone_pullback_descent.left_mult_conjugation {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : intertwining_data_cone_pullback_descent H D φ z q) (y : vec_2 H.n ℝ) : left_mult_conjugation D.L (φ *ᵥ y + z) * φ = φ * left_mult_conjugation H.L y :=
  intertwine_add intertwine_one (intertwine_smul _ (intertwine_pow_two (h.intertwining_ad_shifted y)))
theorem intertwining_data_cone_pullback_descent.neg_j_times_tau {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : intertwining_data_cone_pullback_descent H D φ z q) (y : vec_2 H.n ℝ) :
    φᵀ * neg_j_times_tau D.L (φ *ᵥ y + z) * φ = q • neg_j_times_tau H.L y := by
  rw [L.neg_j_times_tau, L.neg_j_times_tau, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, h.left_mult_conjugation, ← Matrix.mul_assoc, h.transpose_relation,
    smul_neg, smul_mul_assoc]
theorem intertwining_data_cone_pullback_descent.conjugate_sandwich_eq_id {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : intertwining_data_cone_pullback_descent H D φ z q) (q0 : 0 < q) (m : φ *ᵥ x + z ∈ D.X) : x ∈ H.X := by
  have y0_in_domain_X := X_mem_domain_of_L (h.mem _ zero_mem_V)
  obtain ⟨b, k, e⟩ := (lie_algebra_property_instance _ D.L _ y0_in_domain_X).1.surjOn ((on_X_is_X (h.mem _ zero_mem_V)).ge m)
  obtain ⟨b, rfl⟩ := (((lie_algebra_property_instance _ D.L _ y0_in_domain_X).2.2.2.2.2.2 b k).2.2 (LinearMap.range φ.mulVecLin)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, (intertwine_mat_vec (h.hom u) v).symm⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (intertwine_mat_vec (h.intertwining_ad_shifted _) v).symm⟩)).1
    ⟨x - H.y₀, by rw [e, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  rw [lie_eq_x y0_in_domain_X, mulVecLin_apply] at k
  have k' : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing H.L H.y₀ := ⟨h.inj (by rw [← intertwine_mat_vec (h.left_mult_conjugation _), mulVec_neg]; exact k.1), by
    have := (k.2.conjTranspose_mul_mul_same h.inj).smul (inv_pos.2 q0)
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, intertwine_sub intertwine_one (h.hom b), ← Matrix.mul_assoc,
      h.neg_j_times_tau, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
  refine (complexify_cone_eq_image H.mem).1.ge ⟨b, k', ((cayley_transform_equation k').2 (h.inj ?_)).symm⟩
  have := (cayley_transform_equation k).1 e.symm
  rwa [mulVec_add, mulVec_add, intertwine_mat_vec (intertwine_sub intertwine_one (h.hom b)), intertwine_mat_vec (intertwine_add intertwine_one (h.hom b)), sub_mulVec _ _ z, add_mulVec _ _ z, h.integer_cast_bound_at_level,
    sub_zero, add_zero, add_left_inj] at this
theorem top (s : irreducibility_and_nonzero H) {U : nat_le_mul_class H.n} (h : ∀ y ∈ H.X, y ∈ real_span_lie U) : U = ⊤ := by
  have a : galois_descent_framework.adjoint_action_invariant_subspace.beta_characterization_via_ring_hom H ≤ real_span_lie (sInf {U | ∀ y ∈ H.X, y ∈ real_span_lie U}) := Submodule.span_le.2 fun y m => mem_real_span_sInf.2 fun _ k => k y m
  have b : ∀ V, (∀ y ∈ H.X, y ∈ real_span_lie V) → sInf {U | ∀ y ∈ H.X, y ∈ real_span_lie U} ≤ V := fun _ k => sInf_le k
  refine top_unique ((((s.2 _ fun x => b (Submodule.comap (ad H.L ℚ x).mulVecLin _) fun y m => span_rational_comap_iff.2
    (ad_real_commutes_with_coe (L := H.L) x ▸ a (galois_descent_framework.adjoint_action_invariant_subspace.invariant_subspace_under_lie_action _ (Submodule.subset_span m)))).resolve_left fun e => s.1 ?_).ge).trans (b _ h))
  have := a (Submodule.subset_span zero_mem_V)
  rw [e] at this
  exact (real_span_le_iff (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this
theorem congruence_factorization_lift {A A' : sq_matrix H.n ℚ} {M : ℕ} (e : A * A' = 1) (a : H.Hom H A) (a' : H.Hom H A') (c : ∀ i j, ∃ m : ℤ, (A - 1) i j = M * m)
    (c' : ∀ i j, ∃ m : ℤ, (A' - 1) i j = M * m) : ∃ γ ∈ H.tag_of M, map_int_to_rat γ = A := by
  choose B b using c
  choose B' b' using c'
  let f : sq_matrix H.n ℤ →+* sq_matrix H.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have i : Function.Injective f := Matrix.map_injective Int.cast_injective
  have t : ∀ (A : sq_matrix H.n ℚ) (B : sq_matrix H.n ℤ), (∀ i j, (A - 1) i j = M * B i j) → f (1 + (M : ℤ) • B) = A := fun A B b => by
    rw [map_add, map_one]
    exact (eq_add_of_sub_eq' (Matrix.ext fun i j => (b i j).trans (Int.cast_mul (M : ℤ) _).symm)).symm
  have u := i (by rw [map_mul, t A (of B) b, t A' (of B') b', e, map_one] : f ((1 + (M : ℤ) • of B) * (1 + (M : ℤ) • of B')) = f 1)
  let γ : gl_int H.n := ⟨_, _, u, mul_eq_one_comm.1 u⟩
  have g : map_int_to_rat γ = A := t A B b
  have g' : ∀ y, multiplicative_action_instance γ y = map_to_real_x A *ᵥ y := fun y => by rw [← g, zeta_first_n_coords]; rfl
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => i ?_, Set.Subset.antisymm (Set.image_subset_iff.2 fun y m => Set.mem_preimage.2 (Set.mem_of_eq_of_mem (g' y) (a.2 y m)))
    fun y m => ⟨_, a'.2 y m, (g' _).trans (show map_to_real_x A *ᵥ map_to_real_x A' *ᵥ y = y by
      rw [mulVec_mulVec, ← rat_det_mul, e, coe_matrix_one, one_mulVec])⟩⟩, fun i j => ⟨B i j, by
        rw [show γ.1 = 1 + (M : ℤ) • of B from rfl, add_sub_cancel_left]; rfl⟩⟩, g⟩
  rw [map_mul, map_mul, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map, show f γ.1 = A from g, a.1, ← g]
  exact congrArg (ad H.L ℚ · * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) _ x i).symm)
theorem main_lie_theorem {a b : ℕ} (φ : Matrix (Fin a) (Fin b) ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i j, (d : ℚ) * φ i j ∈ (⊥ : Subring ℚ) :=
  (transfer_data_structure_weight_decomposition_proximity.integer_matrix_iff_scalar_multiple.1 ⟨∏ p : Fin a × Fin b, (φ p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.pos _, le_rfl, fun i j =>
    Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (φ p.1 p.2).den) (Finset.mem_univ (i, j))⟩).imp fun _ h => ⟨h.1, h.2.2⟩
variable {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem analytic_subset (s : irreducibility_and_nonzero H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) : ∃ K, 0 < K ∧ ∀ γ ∈ D.tag_of K,
    multiplicative_action_instance γ '' ((map_to_real_x φ).mulVec '' H.X) = (map_to_real_x φ).mulVec '' H.X → ∃ γ' ∈ H.tag_of 3, map_int_to_rat γ * φ = φ * map_int_to_rat γ' := by
  obtain ⟨ψ, i⟩ := height_inv_inv_le r
  obtain ⟨⟨d, d0, hd⟩, d', d1, hd'⟩ := main_lie_theorem ψ, main_lie_theorem φ
  have c : ∀ A B : sq_matrix H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ γ ∈ D.tag_of (3 * (d * d')), multiplicative_action_instance γ '' ((map_to_real_x φ).mulVec '' H.X) = (map_to_real_x φ).mulVec '' H.X → map_int_to_rat γ * φ = φ * (ψ * (map_int_to_rat γ * φ)) ∧
      H.Hom H (ψ * (map_int_to_rat γ * φ)) ∧ ∀ i j, ∃ m : ℤ, (ψ * (map_int_to_rat γ * φ) - 1 : sq_matrix H.n ℚ) i j = (3 : ℕ) * m := fun γ m e => by
    obtain ⟨m1, double_poly_map⟩ := ((field_property_instance D _).1 γ).1 m
    replace e : ∀ y ∈ H.X, ∃ x ∈ H.X, map_to_real_x φ *ᵥ x = map_to_real_x (map_int_to_rat γ * φ) *ᵥ y := fun y p => by
      rw [rat_det_mul, zeta_first_n_coords, ← mulVec_mulVec]; exact e.le ⟨_, ⟨y, p, rfl⟩, rfl⟩
    have w : map_int_to_rat γ * φ = φ * (ψ * (map_int_to_rat γ * φ)) := mulVec_injective (funext fun v => by
      obtain ⟨u, -, p⟩ := (top s (U := ((⊤ : nat_le_mul_class H.n).map φ.mulVecLin).comap (map_int_to_rat γ * φ).mulVecLin) fun y p => span_rational_comap_iff.2
        (span_map_eq_map_span φ ▸ (e y p).imp fun _ t => ⟨mem_real_span_top, t.2⟩)).ge (Submodule.mem_top (x := v))
      rw [← mulVec_mulVec _ φ, ← mulVec_mulVec _ ψ, ← show φ *ᵥ u = (map_int_to_rat γ * φ) *ᵥ v from p, mulVec_mulVec u ψ, i, one_mulVec])
    refine ⟨w, ⟨fun x => c _ _ ?_, fun y p => ?_⟩, fun i j => ?_⟩
    · rw [← intertwine_mul w (a x).symm, ← intertwine_mul (a _).symm w, ← intertwine_mat_vec w]
      exact congrArg (· * φ) (ad_int_equivariance m1 _)
    · obtain ⟨x, hx, t⟩ := e y p
      change map_to_real_x _ *ᵥ y ∈ _
      rwa [rat_det_mul, ← mulVec_mulVec, ← t, mulVec_mulVec, ← rat_det_mul, ‹ψ * φ = 1›, coe_matrix_one, one_mulVec]
    choose B b using double_poly_map
    obtain ⟨m, t⟩ := Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hd i u) (sum_mem (t := Finset.univ) fun v _ =>
      mul_mem (intCast_mem _ (B u v)) (hd' v j)))
    refine ⟨m, ?_⟩
    rw [t, ← ‹ψ * φ = 1›, ← Matrix.mul_sub, ← Matrix.one_mul φ, ← Matrix.mul_assoc, mul_one, ← Matrix.sub_mul, Matrix.one_mul]
    simp only [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show (map_int_to_rat γ - 1) u v = ((γ.1 - 1) u v : ℤ) by simp [map_int_to_rat, one_apply], b]
    push_cast; ring
  refine ⟨3 * (d * d'), by positivity, fun γ m e => ?_⟩
  obtain ⟨⟨p1, p2, two_pow_le_ack_three⟩, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := k γ m e, k γ⁻¹ (inv_mem m) (by rw [← congrArg (multiplicative_action_instance γ⁻¹ '' ·) e, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one])
  obtain ⟨γ', g, t⟩ := congruence_factorization_lift (c _ _ (by rw [← intertwine_mul p1 r1, show map_int_to_rat γ * map_int_to_rat γ⁻¹ = 1 from (gl_int_to_matrix_R_inv γ).1, intertwine_one])) p2 r2 two_pow_le_ack_three minimum_exponential_sum_implies_zero_derivative
  exact ⟨γ', g, t ▸ p1⟩
variable {N X : ℕ} (s' : irreducibility_and_nonzero H) (s : irreducibility_and_nonzero D) (b : theta_functoriality H D φ N X)
include s' s b
theorem scaled_factorization : intertwining_data_cone_pullback_descent H D (map_to_real_x φ) 0 (D.n / H.n : ℕ) ∧ 0 < D.n / H.n ∧ ∀ A : sq_matrix D.n ℝ, (∀ T, is_idempotent_adjoint_compatible D T → A * T = T * A) → A * map_to_real_x φ = 0 → A = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, k⟩ := main_application_U s' s b
  have n0 := transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s
  have : NeZero D.n := ⟨n0.ne'⟩
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne one_ne_zero)
  have d : H.n ∣ D.n := ⟨_, (k _ (S i).pm).symm.trans (mul_comm _ _)⟩
  have h := fun x => (hom_equivariance_of_ad (α := φ) ⟨b.2.2.1, b.2.2.2.1⟩ x).symm
  obtain ⟨ψ, l⟩ := height_inv_inv_le b.2.1
  refine ⟨⟨h, by rw [ad_zero_simultaneous_diagonalization_lie, Matrix.zero_mul], fun y m => (add_zero (map_to_real_x φ *ᵥ y)).symm ▸ b.2.2.2.1 y m, Function.LeftInverse.injective
    (g := (map_to_real_x ψ).mulVec) fun v => by rw [mulVec_mulVec, ← rat_det_mul, l, coe_matrix_one, one_mulVec], matrix_bilinear_form_injective fun u v => ?_⟩,
    Nat.div_pos (Nat.le_of_dvd n0 d) (transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s'), fun A c z => ?_⟩
  · have n1 : (H.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s').ne'
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, ad_trace_bilinear_form, ad_trace_bilinear_form,
      Nat.cast_div d n1, smul_eq_mul, div_mul_eq_mul_div, ← transfer_data_structure_weight_decomposition_proximity.trace_scaling_relation s' s b (intertwine_mul (h u) (h v)) fun P c => by
        rw [← mul_assoc, ← c, mul_assoc, ← c, mul_assoc], mul_div_cancel_left₀ _ n1]
  · rw [← mul_one A, ← e1, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← (S j).embed_to_r_vector, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c _ (p j).1, Matrix.mul_assoc _ A, z]; simp
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
