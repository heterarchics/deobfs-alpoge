import Proofs.lie_torus_eigenvalue
import Proofs.galois_descent_valuation_6
import Proofs.rational_span_characterization
import Proofs.weighted_nilpotent_decomposition
import Proofs.diagonalized_matrix_kernels

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open frobenius_lift_framework (graded_structure)

variable {n l : ℕ} {L : structure_alt_jac n} {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ}
theorem low_map_injective (h : (transpose_relation L ℚ).det ≠ 0) : alternating_bilinear_trace_nondegenerate L.c := ⟨fun _ _ => ad_antisymmetric_simultaneous_diagonalization_lie, fun _ _ => ad_antisymmetry_lie_algebra_adjoint_properties, fun K _ _ y e => eq_zero_of_mulVec_eq_zero (M := transpose_relation L K) (by
  rw [show transpose_relation L K = (algebraMap ℚ K).mapMatrix (transpose_relation L ℚ) by ext; simp [transpose_relation], ← RingHom.map_det]
  exact (map_ne_zero _).2 h) (funext fun i => by simpa using (ad_trace_bilinear_form _ y).trans (e (Pi.single i 1)))⟩
theorem scaled_y0 (h : x ∈ D.X) : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
theorem mem_X_implies_closedness (h : x ∈ D.X) : alternating_bilinear_trace_nondegenerate D.L.c := low_map_injective (M_nonsingular (scaled_y0 h))
theorem ad_intertwining_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : sq_matrix n R} (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (g.map φ) := fun y => by
  rw [pi_eq_sum_univ' y]
  simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := congrArg (Matrix.map · φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul] at this
  rw [show Pi.single i 1 = φ ∘ Pi.single i 1 from funext fun a => by simp [Pi.single_apply, apply_ite φ], ← map_matrix_mul_vec_commute]
  exact (congrArg _ (map_ad_map (c := L.c) φ _).symm).trans (this.trans (congrArg (· * _) (map_ad_map (c := L.c) φ _)))
theorem ad_orthogonality (h : is_maximal_toroidal_subalgebra D 𝔱 x) : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, D_action_on_c_via_phi D.L.c ℚ a *ᵥ b = 0 := fun a p b q => (h.2 b).1 q a p
theorem top_divides_y0 (h : is_maximal_toroidal_subalgebra D 𝔱 x) (z) (e : ∀ a ∈ 𝔱, D_action_on_c_via_phi D.L.c ℚ a *ᵥ z ∈ 𝔱) : z ∈ 𝔱 := (h.2 z).2 fun a p => by_contra fun q => by
  have m : ad D.L ℚ a *ᵥ z ∈ 𝔱 := e a p
  have kappa_injective : (ad D.L ℚ a *ᵥ z) ⬝ᵥ transpose_relation D.L ℚ *ᵥ ad D.L ℚ a *ᵥ z = 0 := by
    rw [ad_skew_orthogonality, (h.2 _).1 m a p, mulVec_zero, dotProduct_zero, neg_zero]
  generalize ad D.L ℚ a *ᵥ z = w at q m kappa_injective
  have matrix_right_inverse : ad D.L ℝ x *ᵥ int_to_rat_coe w = 0 := by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    exact ad_real_span_closure (W := ⊥) (fun b r => by rw [ad_real_mulVec_coe, (h.2 b).1 r w m]; exact funext fun _ => Rat.cast_zero) x h.1.2.2
  have := (scaled_y0 h.1.1).2.dotProduct_mulVec_pos (x := int_to_rat_coe w) fun t => q (funext fun i => Rat.cast_eq_zero.1 (congrFun t i))
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, matrix_right_inverse, mulVec_zero, smul_zero, add_zero,
    one_mulVec, star_trivial, dotProduct_neg, show int_to_rat_coe w ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe w = (w ⬝ᵥ transpose_relation D.L ℚ *ᵥ w : ℚ) by
      simp [int_to_rat_coe, transpose_relation, mulVec, dotProduct], kappa_injective] at this
  simp at this
theorem property_downward {F : Type} [Field F] [CharZero F] {g : sq_matrix n F} (h : alternating_bilinear_trace_nondegenerate L.c) (a : nilpotent_exponential_membership L g) :
    g.map (algebraMap F (AlgebraicClosure F)) ∈ analytic_connection_data _ L.c :=
  Submonoid.closure_le.2 (by rintro _ ⟨x, b, rfl⟩; exact h.exp_nilpotent_mem_group b) a
theorem commuting_element_fixed_by_delta (h : is_maximal_toroidal_subalgebra D 𝔱 x) {δ} (hm : parabolic_automorphism_structure D.L δ) (u : δ.det ≠ 0) (fx : ∀ a ∈ 𝔱, δ *ᵥ a = a)
    (t_is_divisible_by_p : ∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) (F : Type) [Field F] [CharZero F] (g : sq_matrix D.n F) (i : nilpotent_exponential_membership D.L g)
    (r : g * δ.map (algebraMap ℚ F) = δ.map (algebraMap ℚ F) * g) (a) (m : a ∈ 𝔱) : g *ᵥ (algebraMap ℚ F ∘ a) = algebraMap ℚ F ∘ a := by
  have q := mem_X_implies_closedness h.1.1
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := q.inst_mem_setOf 𝔱 (ad_orthogonality h) (top_divides_y0 h)
  replace i := property_downward q i
  obtain ⟨k, _, _, _, ψ, i⟩ : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (ψ : F →+* k), g.map ψ ∈ analytic_connection_data k D.L.c :=
    ⟨_, _, inferInstance, inferInstance, _, i⟩
  have e : ψ.comp (algebraMap ℚ F) = algebraMap ℚ k := Subsingleton.elim _ _
  have := q.central_element_fixed_point_property (t := algebraMap ℚ k ∘ t) (δ := δ.map (algebraMap ℚ k)) (v := algebraMap ℚ k ∘ a) (by rw [← map_ad_map]; exact sum_bounded_by_next_growth.map _)
    (fun u v a b => q.exists_implies_eventually_at_top (ad_orthogonality h) u (kernel_maps_into_ex t2 (by rwa [map_ad_map])) v (kernel_maps_into_ex t2 (by rwa [map_ad_map]))) (ad_intertwining_map _ hm)
    ((algebraMap ℚ k).map_det δ ▸ (map_ne_zero _).2 u :)
    (fun v a => by rw [← eigenvalue_condition_iff, ← map_subtracts_identity]; exact quarter_min (fun v b => eigenvalue_condition_iff.2 (fx v (t2 v b))) v (by rwa [map_ad_map]))
    (fun j ring_int_embedding v a => by
      rw [← map_ad_map]
      exact quarter_min (fun v b => ad_orthogonality h t t1 v (t_is_divisible_by_p j ring_int_embedding v (eigenvalue_condition_iff.1 b))) v (by rwa [map_subtracts_identity, Matrix.map_pow])) i
    (by rw [← e]; exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · ψ) r.symm).trans Matrix.map_mul))
    (by rw [← map_ad_map, bounded_of_succ, ad_orthogonality h t t1 a m])
  rw [← e, ← eigenvalue_condition_iff, ← map_subtracts_identity] at this
  exact eigenvalue_condition_iff.1 ((bounded_of_succ ψ).1 this)
theorem central_element_fixed_point_property : central_element_fixed_point := fun D 𝔱 x h => ⟨fun δ a b => commuting_element_fixed_by_delta h a.1.1 a.2.1 a.2.2 b, by
  have q := mem_X_implies_closedness h.1.1
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := q.inst_mem_setOf 𝔱 (ad_orthogonality h) (top_divides_y0 h)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose z hz using hb
  have index_three : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have e : cast_vec_int_to_rat z = ((b : ℤ) : ℚ) • t := funext fun i => (hz i).trans (zsmul_eq_mul _ _)
  refine ⟨z, e ▸ 𝔱.smul_mem _ t1, ?_⟩
  rw [e, ad_smul_linear_bilinear_symplectic_bounds]
  refine (Fintype.card_fin _).ge.trans ((sum_bounded_by_next_growth.smul index_three).degree_2 (fun v p => t2 v ?_) ((eq_or_ne t 0).imp (fun p => ?_) fun p => ⟨t, p, ?_⟩))
  · rwa [smul_mulVec, smul_eq_zero_iff_right index_three] at p
  · rw [p, linear_combination_eq_map, map_zero, smul_zero]
  · rw [smul_mulVec, q.b_self_zero, smul_zero]⟩
theorem lie_element_in_adjoin_of_torus : lie_element_in_adjoin_property := fun D 𝔱 x h => by
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := (mem_X_implies_closedness h.1.1).inst_mem_setOf 𝔱 (ad_orthogonality h) (top_divides_y0 h)
  refine ⟨t, t1, fun F _ _ g a b => multiplicative_submultiplicative.to_mvpolynomial (A := D_action_on_c_via_phi D.L.c F (algebraMap ℚ F ∘ t)) (by rw [← map_ad_map]; exact sum_bounded_by_next_growth.map _) ?_ fun v p =>
    eigenvalue_condition_iff.1 (mulvec_zero_extends_to_ex (fun y r => eigenvalue_condition_iff.2 (b y r)) (kernel_maps_into_ex t2 (by rwa [map_ad_map])))⟩
  have := a.2 (cast_vec_to_field F t)
  rw [b t t1] at this
  exact this.symm
theorem separable_order_and_nullspace_property (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : galois_fixing_property := fun D y hy d δ F _ _ hk tr i c => by
  obtain ⟨-, ⟨hm, -⟩, β, -, -, e, -⟩ := hk
  have u : δ.det ≠ 0 := left_ne_zero_of_mul ((det_mul δ β).symm.trans_ne (by rw [e, det_one]; exact one_ne_zero))
  obtain ⟨s, M, M0, f, z⟩ := (mem_X_implies_closedness hy).separable_order_and_nullspace_property hm u (property_N D y hy δ hm u tr).2.1
  have nat_poly_bound_growth_bound_predicates : ∀ {R : Type} [CommRing R] {g : sq_matrix D.n R} {a} (m : ℕ), g *ᵥ a = a → g ^ m *ᵥ a = a := fun m p => by
    induction m with
    | zero => rw [pow_zero, one_mulVec]
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, p, ih]
  have hp : ∀ m : ℕ, parabolic_automorphism_structure D.L (δ ^ m) := fun m => by
    induction m with
    | zero => exact fun x => by simp
    | succ m ih => rw [pow_succ]; exact ih.mul hm
  have c' : ∀ a ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ∀ b ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ad D.L ℚ a *ᵥ b = 0 :=
    fun a p b q => c M M0 a b (eigenvalue_condition_iff.1 p) (eigenvalue_condition_iff.1 q)
  have h : is_maximal_toroidal_subalgebra D (LinearMap.ker (δ ^ M - 1).mulVecLin) y := ⟨⟨hy, fun a p b q => c' a p b q ▸ zero_mem _,
    toR_mem_span_toR.2 fun φ => eigenvalue_condition_iff.2 (nat_poly_bound_growth_bound_predicates M ((qlinear_map_matrix_vecMul_commute φ δ y).symm.trans (congrArg _ tr)))⟩, fun b => ⟨fun q a p => c' a p b q, z b⟩⟩
  have k := fun a p => commuting_element_fixed_by_delta h (hp M) (by rw [det_pow]; exact pow_ne_zero _ u) (fun a => eigenvalue_condition_iff.1)
    (fun m m0 a p => f (M * m) (mul_pos M0 m0) a (eigenvalue_condition_iff.2 (by rwa [pow_mul]))) F (δ.map (algebraMap ℚ F)) i
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, ← pow_succ, ← pow_succ']) a p
  refine ⟨_, h, fun m m0 => ⟨fun a => ⟨fun p => f m m0 a (eigenvalue_condition_iff.2 p), fun p => nat_poly_bound_growth_bound_predicates m ?_⟩, fun x => ?_⟩⟩
  · exact eigenvalue_condition_iff.1 ((bounded_of_succ (algebraMap ℚ F)).1 (by rw [map_subtracts_identity, eigenvalue_condition_iff]; exact k a p))
  · obtain ⟨a, w, p, q⟩ := M_of (s m) x
    exact ⟨a, f m m0 a p, w, q⟩

open algebraic_group_decomposition
variable {H : graded_structure n l} {F : Type} [Field F] [CharZero F] {g : sq_matrix n F}
theorem parameterized_level_map (σ : Std H) (R : Type) [CommRing R] [Algebra ℚ R] : unit_separated_ring H R ∧ differential_order.graded_hopf_algebra_structure H R ∧ isomorphism_data_affine_map_intertwining H R :=
  have u : ∀ c : ℕ, IsUnit (c.factorial : R) := fun c =>
    map_natCast (algebraMap ℚ R) _ ▸ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit.map (algebraMap ℚ R)
  let ⟨c, _, a⟩ := σ.parameterized_level_map; let ⟨d, b⟩ := factorial_invertibility_implies_unit_weights (H := H)
  ⟨(a c le_rfl R (u c)).1, (a c le_rfl R (u c)).2, b d le_rfl R (u d)⟩
theorem G_H_top_subring_le (σ : Std H) : G H ⊤ (⊤ : Subring F) ≤ analytic_connection_data F H.L.c := by
  have γ := (parameterized_level_map σ (galois_root_adjoin F)).1
  have p : ∀ {η g}, η ∈ G H ⊤ (⊤ : Subring (galois_root_adjoin F)) → (origin_point F).toRingHom.mapMatrix η = 1 → (single_index F).toRingHom.mapMatrix η = g →
    g ∈ analytic_connection_data F H.L.c := fun a b c => ⟨_, (γ.G_is_in_domain a).1, (γ.G_is_in_domain a).2, b, c⟩
  obtain ⟨s, h0, h1⟩ : ∃ s, origin_point F s = 0 ∧ single_index F s = 1 := ⟨_, (eval_zero_alg_hom_on_algebra_map .X).trans Polynomial.eval_X, (alg_map_eval_one_eq_eval .X).trans Polynomial.eval_X⟩
  refine sup_le (t_upper_bound fun ν u _ _ => ?_) (upper_monotone_in_level fun i a b z _ => p (root_elem_in_group_G a b (a := s * algebraMap F _ z) trivial) ?_ ?_)
  · obtain ⟨v, boolean_component_weight⟩ := is_unit_of_two_maps_nonzero (1 + s * (algebraMap F _ u - 1)) (by simp [h0]) (by simp [h1])
    exact p (torus_in_group_G (unit_action_in_T ν (u := v) trivial trivial))
      (by rw [phi_map_matrix_commutes, ← one_in_span (H := H) ν]; exact congrArg _ (Units.ext (by simp [boolean_component_weight, h0])))
      (by rw [phi_map_matrix_commutes]; exact congrArg _ (Units.ext (by simp [boolean_component_weight, h1])))
  · rw [map_x_component _ γ.two, ← x_at_zero_is_one (H := H) i]; exact congrArg _ (by simp [h0])
  · rw [map_x_component _ γ.two]; exact congrArg _ (by simp [h1])
theorem weight_condition_implies_T_membership (σ : Std H) {A : Type} [AddCommGroup A] (χ : (Fin l → ℤ) →+ A) (twisted_coeval_term : ∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → m • χ (H.wt i) ≠ 0)
    (h : g ∈ G H ⊤ (⊤ : Subring F)) (e : ∀ a b, g a b ≠ 0 → χ (H.wt a) = χ (H.wt b)) : g ∈ T H ⊤ := by
  obtain ⟨γ, δ, -⟩ := parameterized_level_map σ F
  obtain ⟨g', -, u, -⟩ := γ.G_has_inverses h
  have o : ∀ i, (1 : sq_matrix n F)ᵀ i = Pi.single i 1 := fun i => funext fun a => (Pi.single_apply i 1 a).symm
  have := zero_eigenspace_fixed_by_conjugated_element (low_map_injective σ.transpose_relation).inj (P := 1) (P' := 1) (mul_one _) (fun i => χ (H.wt i))
    (fun i p => twisted_coeval_term i fun q => p (by rw [q, map_zero])) (fun i a b p => by
      rw [one_mul, mul_one, o] at p
      have q : H.L.c i a b ≠ 0 := fun q => p ((congrFun₂ (ad_single_basis_image (H := H) i) a b).trans (by simp [q]))
      exact ⟨by rw [H.to_onnf_abbrev i b a q, map_add], fun z => (differential_order.wt_zero_entry_forces_equal_nonzero (by_contra fun w => twisted_coeval_term i w 1 one_pos (by rwa [one_smul])) q).1⟩)
    (G_H_top_subring_le σ h) fun a b p => by rw [one_mul, mul_one]; exact by_contra fun q => p (e a b q)
  refine δ.tor (γ.G_is_in_domain h).2 u (δ.span_implies (γ.G_is_in_domain h).2 (Matrix.ext fun a b => ?_)) fun _ => trivial
  rw [differential_order.good_pair_structure_good_pair_approximation, mul_diagonal]
  split_ifs with p
  · have := congrFun (this b (by rw [p, map_zero])) a
    rw [o, mulVec_single_one] at this
    rw [mul_one, diagonal_apply]
    refine this.trans ((Pi.single_apply _ _ _).trans ?_)
    split_ifs with q r
    exacts [rfl, (r (q ▸ p)).elim, rfl]
  · rw [mul_zero, diagonal_apply]
    split_ifs with q r
    exacts [(p (q ▸ r)).elim, rfl, rfl]
theorem commute_D_recovered_from_ev : centralizer_is_torus_property := fun n l H σ F _ _ t ht twisted_coeval_term g hg e => by
  obtain ⟨u, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 ht
  refine weight_condition_implies_T_membership σ (AddMonoidHom.mk' (fun v => Additive.ofMul (differential_order.prod_pow_units u v)) (differential_order.prod_pow_units_add u)) (fun i p m m0 q => twisted_coeval_term i p m m0 ?_) hg
    fun a b p => Units.ext (mul_left_cancel₀ p ?_)
  · rw [differential_order.diagonal_torus_element_root_group_frobenius, diagonal_apply_eq]; exact congrArg Units.val q
  · have := congrFun₂ e a b
    rw [differential_order.diagonal_torus_element_root_group_frobenius, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm

end almost_complex_lattice_automorphic.zmod_two
