import Proofs.modular_forms_vanishing
import Proofs.separation_degree_bound
import Proofs.vanishing_set_valuation
import Proofs.galois_analytic_approximation
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open MvPolynomial hiding funext
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.galois_descent_framework.K
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R gl_int_to_matrix_R_mul lie_algebra_property_instance lie_instance field_property_instance rat_det_mul)
open almost_complex_lattice_automorphic.transfer_structure_congruence (set_antitone_in_M action_inv_right approx_cong_mul congruent_mod_N_refl congruent_mod_N_iff_map_zmod)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property uniformly_expressible_family)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition action_composition_group_action_height_bounds_2 gl_rep_one)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.galois_descent_framework (fiber_set_bounded_dependence_structure)
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ Γ' : Subgroup (gl_int D.n)} {M N k j : ℕ} {f : vec_2 D.n ℝ → ℂ} {g g' : sq_matrix D.n ℝ} {β γ δ : gl_int D.n}
  {x y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {B : Set (vec_2 D.n ℝ)}

theorem to_onnf_abbrev (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) : fast_growing_structure (F_S_inverse D Γ) :=
  ⟨fun c => ⟨(symplectic_family_condition D).algebraMap_mem c, fun _ _ _ _ => by rw [pow_zero, one_mul]⟩,
    fun k => ⟨(symplectic_family_condition D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩,
    fun k f a g b => ⟨(symplectic_family_condition D).add_mem a.1 b.1, fun γ c y m => by rw [Pi.add_apply, Pi.add_apply, a.2 γ c y m, b.2 γ c y m, mul_add]⟩,
    fun j k f a g b => ⟨(symplectic_family_condition D).mul_mem a.1 b.1, fun γ c y m => by
      rw [Pi.mul_apply, Pi.mul_apply, a.2 γ c y m, b.2 γ c y m]; ring⟩⟩
theorem subset_reverses_with_subgroup_order (h : Γ ≤ Γ') : F_S_inverse D Γ' k ⊆ F_S_inverse D Γ k := fun f a => ⟨a.1, fun γ c => a.2 γ (h c)⟩
theorem existence_of_k_zero_for_base {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) : ∃ k₀, homogeneous_eval_condition D.X θ 𝒯 (F_S_inverse D (D.tag_of M)) k₀ :=
  h.full.imp fun k a => ⟨to_onnf_abbrev _ _, ⟨h.model, a.1, fun i => by
    have := (a.2 1 fun y => θ y i).2 ⟨_, isHomogeneous_X ℂ i, fun y _ => (eval_X _).symm⟩
    rw [mul_one] at this
    exact this⟩, fun j f b => (a.2 j f).1 b⟩
theorem from_nonempty (h : D.irreducible_set_property B) (n : B.Nonempty) : integral_domain_on_Z (F_S_inverse D Γ) B := ⟨n, fun _ _ f a g b => h f g a.1.1 b.1.1⟩
theorem element_in_closure (h : y ∈ B) : y ∈ jet_universe_contains_special_set Γ B := ⟨1, one_mem _, y, h, (gl_rep_one y).symm⟩
theorem element_in_universe_set (h : y ∈ D.X) : y ∈ D.shifted_set U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem vanishing_extends_to_saturation (h : f ∈ F_S_inverse D Γ k) (b : B ⊆ D.X) (z : ∀ y ∈ B, f y = 0) : ∀ y ∈ jet_universe_contains_special_set Γ B, f y = 0 := by
  rintro _ ⟨γ, a, y, m, rfl⟩
  rw [h.2 γ a y (b m), z y m, mul_zero]
theorem membership_in_trivial_construction (h : γ ∈ D.tag_of M) : γ ∈ D.tag_of 1 := set_antitone_in_M (one_dvd M) h
theorem conjugate_stays_in_group (b : β ∈ D.tag_of N) (h : γ ∈ D.tag_of M) : β * γ * β⁻¹ ∈ D.tag_of M :=
  (mem_set_iff_norm_and_coprime (mul_mem (membership_in_trivial_construction b) (membership_in_trivial_construction h)) (membership_in_trivial_construction b)).2 (by simpa only [mul_one, Units.val_mul] using approx_cong_mul (congruent_mod_N_refl (A := β.1)) (unit_in_set_implies_coprime h))
theorem action_separates_elements (h : γ ∈ D.tag_of 3) (h' : δ ∈ D.tag_of 3) (m : y ∈ D.X) (e : multiplicative_action_instance γ y = multiplicative_action_instance δ y) : γ = δ :=
  inv_mul_eq_one.1 (congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r field_property_instance dvd_rfl m ⟨γ⁻¹ * δ, mul_mem (inv_mem h) h'⟩
    (by rw [action_composition_group_action_height_bounds_2, ← e, action_inv_right])))
theorem exists_separated_finite_subset (M0 : 0 < M) (h : D.tag_of M ≤ Γ) (h' : Γ' ≤ D.tag_of N) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → gl_int D.n),
    (∀ q, r q ∈ Γ') ∧ (∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) ∧ ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q' := by
  haveI : NeZero M := ⟨M0.ne'⟩
  have k : ∀ q q' : Γ' ⧸ Γ.subgroupOf Γ', q.out.1⁻¹ * q'.out.1⁻¹⁻¹ ∈ Γ → q = q' := fun q q' a => by
    rw [inv_inv] at a
    exact q.out_eq'.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 a)).trans q'.out_eq')
  haveI := Finite.of_injective (fun q : Γ' ⧸ Γ.subgroupOf Γ' => (q.out.1⁻¹).1.map (Int.castRingHom (ZMod M))) fun q q' e =>
    k q q' (h ((mem_set_iff_norm_and_coprime (h' (inv_mem q.out.2)) (h' (inv_mem q'.out.2))).2 (congruent_mod_N_iff_map_zmod.2 e)))
  refine ⟨_, Fintype.ofFinite _, fun q => q.out.1⁻¹, fun q => inv_mem q.out.2, fun γ c =>
    ⟨QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ'), ?_⟩, k⟩
  have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1
    (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ') : Γ' ⧸ Γ.subgroupOf Γ')).symm)
  rw [inv_inv] at this ⊢
  exact this
theorem exists_function_vanishing_on_support (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (h : D.compatible_tau_lie U x) (m : y ∈ D.X) (n : y ∉ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U x)) :
    ∃ j, ∃ f ∈ F_S_inverse D (D.tag_of M) j, (∀ z ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U x), f z = 0) ∧ f y ≠ 0 := by
  obtain ⟨r, θ, 𝒯, b⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base b
  obtain ⟨_, ⟨d, P, p, -, rfl⟩, a⟩ := (separation_property_iff.1 (al D M _ θ 𝒯 M0 block_matrix_type b U x h).1.1).2 y m n
  exact ⟨_, _, poly_eval_comp G.to_onnf_abbrev G.product_height.2.2 p, a⟩
theorem iterated_power_tower_bounded_height_finiteness (b : β ∈ D.tag_of N) (h : D.compatible_tau_lie U x) : ∃ U', D.compatible_tau_lie U' (multiplicative_action_instance β x) ∧ multiplicative_action_instance β '' D.shifted_set U x = D.shifted_set U' (multiplicative_action_instance β x) := by
  have := L.f_property D D _ U x (group_element_gives_hom b) h
  rw [show map_to_real_x (int_vec_to_rat β) *ᵥ x = multiplicative_action_instance β x from of_scalar_gamma β x, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at this
  exact ⟨_, this.1, this.2.1⟩

theorem alg_indep_from_vanishing (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (le_H_plus_one_times_pi : F.gram_matrix_determinant) : interpolation_property := by
  intro D M w r z Δ U x E h
  obtain ⟨-, M0, block_matrix_type, w_is_grade_zero, -⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base b
  obtain ⟨s, d⟩ := al D M _ θ 𝒯 M0 block_matrix_type b U x h
  obtain ⟨c₀, n⟩ := Function.ne_iff.1 (b.model.ne x h.1)
  have hx_lower_bound : x ∈ D.shifted_set U x := element_in_universe_set h.1
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := ((matrix_right_inverse _ _ (((matrix_left_inverse _ _ _ θ 𝒯 b.model).2 c₀).1 _ s ⟨x, element_in_closure hx_lower_bound, n⟩).1).1 _).1
    (d.symm.trans ((proj_second_component _ _ _ θ 𝒯 b.model).2 _ c₀ s ⟨x, element_in_closure hx_lower_bound, n⟩)).le
  have ir := (le_H_plus_one_times_pi D U x h).2.2.2.2.2.2.2.1
  have left_gap_positive_part_langlands_T_sequence_bounds : D.shifted_set U x ⊆ D.X := fun _ a => a.1
  generalize D.shifted_set U x = B at *
  generalize D.product_height U x = e at *
  obtain ⟨ε, hε⟩ : ∃ ε : vec_2 D.n ℝ → symplectic_family_condition D →ₐ[ℂ] ℂ, ∀ y f, ε y f = f.1 y :=
    ⟨fun y => (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (symplectic_family_condition D).val, fun _ _ => rfl⟩
  have pr : (⨅ y ∈ B, RingHom.ker (ε y)).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun a => one_ne_zero
    ((map_one _).symm.trans (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 a x) hx_lower_bound)), fun {f g} a => by
      simp only [Ideal.mem_iInf, RingHom.mem_ker, hε] at a ⊢
      exact ir _ _ f.2.1 g.2.1 a⟩
  obtain ⟨R, _, _, _, π, hπ⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (π : symplectic_family_condition D →ₐ[ℂ] R),
      ∀ f, π f = 0 ↔ ∀ y ∈ B, ε y f = 0 := ⟨_, _, Ideal.Quotient.isDomain _, _, Ideal.Quotient.mkₐ ℂ (⨅ y ∈ B, RingHom.ker (ε y)),
        fun f => Ideal.Quotient.eq_zero_iff_mem.trans (by simp only [Ideal.mem_iInf, RingHom.mem_ker])⟩
  have e1 : ∀ {σ : Type} (u : σ → symplectic_family_condition D) y P, ε y (aeval u P) = eval (fun i => (u i).1 y) P := fun u y P =>
    (comp_aeval_apply u (ε y) P).trans (congrArg (aeval · P) (funext fun i => hε y _))
  have e2 : ∀ {σ : Type} (u : σ → symplectic_family_condition D) P, aeval (π ∘ u) P = π (aeval u P) := fun u P => (comp_aeval_apply u π P).symm
  obtain ⟨I, hI⟩ := algebraic_independence_transfer_zariski_closure_group_action (π ∘ fun i => ⟨_, (E.theta_specialization i).1⟩) (π ∘ fun i : Fin (e + 1) => ⟨_, b.jet_implies (Fin.cons (α := fun _ => _) c₀ J i)⟩)
    w_is_grade_zero G.product_height.2.1 (fun m P p a => by
      simp only [e2, hπ, e1] at a
      have q : ∀ u : Fin (e + 1) → ℂ, u 0 ≠ 0 → eval (fun i => u (Fin.succ i) / u 0) (aeval (Fin.cons 1 MvPolynomial.X) P :
          MvPolynomial (Fin e) ℂ) = (u 0)⁻¹ ^ m * eval u P := fun u n =>
        (comp_aeval_apply _ (aeval _) P).trans ((congrArg (aeval · P) (funext (Fin.cases
          ((map_one _).trans (inv_mul_cancel₀ n).symm) fun i => (aeval_X _ i).trans (div_eq_inv_mul _ _)))).trans (scaled_matrix p _ u))
      have z := left_kernel_of_one_minus_eps (aeval (Fin.cons 1 MvPolynomial.X) P) (by
        rintro _ ⟨y, ⟨m, n⟩, rfl⟩
        exact (eval_rename _ _ _).trans ((q (fun i => θ y (Fin.cons (α := fun _ => _) c₀ J i)) n).trans (mul_eq_zero_of_right _
          (vanishing_extends_to_saturation (poly_eval_comp G.to_onnf_abbrev (fun i => G.product_height.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) p) left_gap_positive_part_langlands_T_sequence_bounds a y m))))
      refine (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_ : MvPolynomial.X 0 * P = 0)).resolve_left (X_ne_zero _)
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
      exact fun n => (mul_eq_zero.1 ((q u n).symm.trans (by rw [z, map_zero]))).resolve_left (pow_ne_zero _ (inv_ne_zero n)))
    fun i => by
      obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := E.int M K _ M0 (mul_comm K w ▸ nat_poly_bound_growth_bound_predicates G.to_onnf_abbrev (G.product_height.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) w)
      refine ⟨P, p1, fun m => (p2 m).1, ?_⟩
      rw [Function.comp_apply, ← map_pow, show (aeval (π ∘ _)).toRingHom = π.toRingHom.comp (aeval _).toRingHom from
        RingHom.ext (e2 _)]
      refine (Polynomial.hom_eval₂ P _ π.toRingHom _).symm.trans ((hπ _).2 fun y m =>
        (Polynomial.hom_eval₂ P _ (ε y).toRingHom _).trans (Eq.trans ?_ (two_pow_le_ack_three y (left_gap_positive_part_langlands_T_sequence_bounds m))))
      exact congrArg₂ (P.eval₂ · ·) (RingHom.ext (e1 _ y)) (hε y _)
  exact ⟨I, fun m P p a => hI m P p ((e2 (fun i => ⟨_, (E.theta_specialization (I i)).1⟩) P).trans ((hπ _).2 fun y m => (e1 _ y P).trans (a y m)))⟩

variable (cn : image_density_property)
include cn
theorem transform_function_equivariance (a : uniformly_expressible_family D g) (a' : uniformly_expressible_family D g') (c : γ ∈ D.tag_of N) (e : g * gl_int_to_matrix_R ℝ γ = gl_int_to_matrix_R ℝ δ * g')
    (h : ∀ y ∈ D.X, f (multiplicative_action_instance δ y) = D.twisted_determinant (δ.1.map Int.cast) y ^ k * f y) (m : y ∈ D.X) :
    fiber_set_bounded_dependence_structure D g k f (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map Int.cast) y ^ k * fiber_set_bounded_dependence_structure D g' k f y := by
  have z : ∀ γ : gl_int D.n, (gl_int_to_matrix_R ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => A.map ofRealHom) e
  simp only [Matrix.map_mul] at e0
  have e1 := ((cocycle_property cn (congruence_element_maps_to_group cn c) m).2 _).symm.trans ((congrArg (D.twisted_determinant · y) e0).trans ((cocycle_property cn a' m).2 _))
  have e2 : D.twisted_determinant (g.map ofReal) (multiplicative_action_instance γ y) * D.twisted_determinant (γ.1.map Int.cast) y =
      D.twisted_determinant (δ.1.map Int.cast) (g' *ᵥ y) * D.twisted_determinant (g'.map ofReal) y := by rw [← z, ← z]; exact e1
  have g_inverse_lipschitz : g *ᵥ multiplicative_action_instance γ y = multiplicative_action_instance δ (g' *ᵥ y) :=
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm)
  unfold fiber_set_bounded_dependence_structure
  rw [g_inverse_lipschitz, h _ (a'.2 y m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (cocycle_property cn a (scaled_sum_in_lattice c m)).1)
    (pow_ne_zero _ (cocycle_property cn a' m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem transform_vanishing_characterization (a : uniformly_expressible_family D g) (m : y ∈ D.X) : fiber_set_bounded_dependence_structure D g k f y = 0 ↔ f (g *ᵥ y) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (cocycle_property cn a m).1))
theorem implies_zariski_closure_group_action_2 (ch : group_action_analytic_solution.domain_topology_conditions) : modular_forms_axiom := fun D => ⟨to_onnf_abbrev D, fun M κ _ θ 𝒯 => existence_of_k_zero_for_base, fun α Γ Γ' k f i _ l h a => by
  obtain ⟨c, -⟩ := ch D
  rw [show matrix_determinant_diophantine_approximation.map_ofReal_formula α = (map_to_real_x α).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine ⟨preserves_function_space cn lie_algebra_property_instance lie_instance c (rational_matrix_to_real_group i) a.1, fun γ b y m => ?_⟩
  obtain ⟨δ, d, e⟩ := h γ b
  exact transform_function_equivariance cn (rational_matrix_to_real_group i) (rational_matrix_to_real_group i) (l b) (show map_to_real_x α * _ = _ * map_to_real_x α by
    rw [← linear_action_on_integer_vector_matches_real_embedding, ← linear_action_on_integer_vector_matches_real_embedding, ← rat_det_mul, ← rat_det_mul]; exact congrArg map_to_real_x e.symm) (a.2 δ d) m⟩
variable (c : chart_data_structure D)
include c
theorem action_preserves_module (b : β ∈ D.tag_of N) (h : f ∈ F_S_inverse D (D.tag_of M) k) : fiber_set_bounded_dependence_structure D (gl_int_to_matrix_R ℝ β) k f ∈ F_S_inverse D (D.tag_of M) k :=
  ⟨preserves_function_space cn lie_algebra_property_instance lie_instance c (congruence_element_maps_to_group cn b) h.1, fun γ a y m => transform_function_equivariance cn (congruence_element_maps_to_group cn b) (congruence_element_maps_to_group cn b) a
    (by rw [← gl_int_to_matrix_R_mul, ← gl_int_to_matrix_R_mul, inv_mul_cancel_right]) (h.2 _ (conjugate_stays_in_group b a)) m⟩
theorem trace {Q : Type} [Fintype Q] {r : Q → gl_int D.n} (l : Γ' ≤ D.tag_of N) (r1 : ∀ q, r q ∈ Γ')
    (r2 : ∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) (minimum_exponential_sum_implies_zero_derivative : ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q') (h : f ∈ F_S_inverse D Γ k) :
    (fun y => ∑ q, fiber_set_bounded_dependence_structure D (gl_int_to_matrix_R ℝ (r q)) k f y) ∈ F_S_inverse D Γ' k := by
  refine ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sum_preserves_S _ fun q => preserves_function_space cn lie_algebra_property_instance lie_instance c (congruence_element_maps_to_group cn (l (r1 q))) h.1, fun γ a y m => ?_⟩
  choose π hπ using fun q => r2 _ (mul_mem (r1 q) a)
  have inj : Function.Injective π := fun q q' e => minimum_exponential_sum_implies_zero_derivative q q' (by
    convert mul_mem (hπ q) (inv_mem (hπ q')) using 1
    rw [e]; group)
  beta_reduce
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective π (Finite.injective_iff_bijective.1 inj) _ _ fun q => transform_function_equivariance cn (congruence_element_maps_to_group cn (l (r1 q)))
    (congruence_element_maps_to_group cn (l (r1 _))) (l a) (by rw [← gl_int_to_matrix_R_mul, ← gl_int_to_matrix_R_mul, inv_mul_cancel_right]) (h.2 _ (hπ q)) m
omit c

theorem main_growth_bound_zariski_closure_group_action (ch : group_action_analytic_solution.domain_topology_conditions) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) (mul_e2_eq_self : divisibility_base_property) : ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ Γ' M B Z y₀ (s : Finset (gl_int D.n)), filtration_pair D Γ M → filtration_pair D Γ' M →
    B ⊆ D.X → integral_domain_on_Z (F_S_inverse D (D.tag_of M)) B → y₀ ∈ B → transfer_structure_congruence.compatible_subring_structure D M Z → jet_universe_contains_special_set Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ multiplicative_action_instance a y₀ ∉ Z) →
    (∀ γ ∈ Γ', multiplicative_action_instance γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, dependent_on_Z (F_S_inverse D Γ' (k + C)) B m →
      dependent_on_Z (F_S_inverse D Γ k) (⋃ a ∈ s, multiplicative_action_instance a '' B) (s.card * m) := by
  rintro D Γ Γ' M B Z y₀ s ⟨M0, block_matrix_type, l1, choice_q_H_pi_bound⟩ ⟨-, -, -, m_divisible_by_three⟩ left_gap_positive_part_langlands_T_sequence_bounds ir y0_in_domain_X cl inv hs block_to_move_alt
  classical
  obtain ⟨c, -⟩ := ch D
  obtain ⟨Q, _, r, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := exists_separated_finite_subset M0 l1 m_divisible_by_three
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := embed_to_r_vector D Γ fun _ a => membership_in_trivial_construction (choice_q_H_pi_bound a)
  obtain ⟨_, θ, 𝒯, b⟩ := mul_e2_eq_self D 3 three_pos dvd_rfl
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base b
  have extended_sum_with_sigma := fun q => scaled_sum_in_lattice (m_divisible_by_three (r1 q)) (left_gap_positive_part_langlands_T_sequence_bounds y0_in_domain_X)
  have submonoid_element_is_nonsingular := fun q => congruence_element_maps_to_group cn (m_divisible_by_three (r1 q))
  have gamma_in_level3_implies : ∀ γ ∈ Γ, ∀ y, multiplicative_action_instance γ y ∈ Z → y ∈ Z := fun γ a y m => inv.le ⟨γ⁻¹, inv_mem a, _, m, (action_inv_right γ y).symm⟩
  obtain ⟨p, hp⟩ : ∃ p : Q → Prop, ∀ q, p q ↔ ¬ multiplicative_action_instance (r q) '' B ⊆ Z := ⟨_, fun _ => Iff.rfl⟩
  choose a a1 a2 using fun q : {q // p q} => (block_to_move_alt _ (r1 q)).resolve_left ((hp _).1 q.2)
  have cd : Fintype.card {q // p q} ≤ s.card := Finset.card_le_card_of_injOn a (fun q _ => a1 q)
    fun q _ q' _ e => Subtype.ext (minimum_exponential_sum_implies_zero_derivative _ _ (by
      convert mul_mem (a2 q) (inv_mem (a2 q')) using 1
      rw [e]; group))
  have kappa_injective : ∀ i : {q // p q}, ∃ j, 0 < j ∧ ∃ χ ∈ F_S_inverse D Γ j, (∀ y ∈ Z, χ y = 0) ∧ χ (multiplicative_action_instance (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (multiplicative_action_instance (r q) y₀) = 0 := fun i => by
    obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := (separation_property_iff.1 ((p2 Z).2 ⟨cl.1, inv⟩)).2 _ (extended_sum_with_sigma i) fun m => (hs _ (a1 i)).2
      (gamma_in_level3_implies _ (a2 i) _ (by rwa [← action_composition_group_action_height_bounds_2, inv_mul_cancel_right]))
    obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := two_pow_le_ack_three _ (extended_sum_with_sigma i) ((fun q => multiplicative_action_instance (r q) y₀) '' {q | q ≠ i.1}) (Set.image_subset_iff.2 fun q _ => extended_sum_with_sigma q)
      (Set.toFinite _) (by
        rintro ⟨γ, u, _, ⟨q, v, rfl⟩, e⟩
        refine v (minimum_exponential_sum_implies_zero_derivative _ _ ?_).symm
        rwa [action_separates_elements (m_divisible_by_three (r1 i)) (mul_mem (choice_q_H_pi_bound u) (m_divisible_by_three (r1 q))) (left_gap_positive_part_langlands_T_sequence_bounds y0_in_domain_X) (e.trans (action_composition_group_action_height_bounds_2 _ _ _).symm), mul_inv_cancel_right])
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (b.model.ne _ (extended_sum_with_sigma i))
    exact ⟨_, Nat.add_pos_right _ G.product_height.2.1, _, mul (to_onnf_abbrev D Γ) (mul (to_onnf_abbrev D Γ) ⟨p1 f1, f1.choose_spec.2.1⟩ ⟨p1 g1, g1.choose_spec.2.1⟩
      rfl) (subset_reverses_with_subgroup_order choice_q_H_pi_bound (G.product_height.2.2 t)) rfl, fun y m => by rw [f2 y m, zero_mul, zero_mul], mul_ne_zero (mul_ne_zero l_fixes_vector_c g2) ht,
      fun q v => by rw [eta2_over_eta3_cubed _ ⟨q, v, rfl⟩, mul_zero, zero_mul]⟩
  choose j ring_int_embedding χ₀ bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly using kappa_injective
  have matrix_right_inverse : ∀ i : {q // p q}, ∃ χ ∈ F_S_inverse D Γ (∏ i, j i), (∀ y ∈ Z, χ y = 0) ∧ χ (multiplicative_action_instance (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (multiplicative_action_instance (r q) y₀) = 0 := fun i => by
    have := (Finset.prod_pos fun l (_ : l ∈ Finset.univ.erase i) => ring_int_embedding l).ne'
    exact ⟨_, Finset.mul_prod_erase _ j (Finset.mem_univ i) ▸ nat_poly_bound_growth_bound_predicates (to_onnf_abbrev D Γ) (bound_iterated i) _, fun y m => by rw [k_leq_R_bound i y m, zero_pow this],
      pow_ne_zero _ (card_le_two_pow_T i), fun q v => by rw [block_matrix_assembly i q v, zero_pow this]⟩
  generalize ∏ i, j i = C at matrix_right_inverse
  choose χ c1 c2 abs_le_one_cases main_result_step_three using matrix_right_inverse
  refine ⟨C, fun k m h f hf => ?_⟩
  obtain ⟨u, u0, hu⟩ := nonzero_nullvector_exists h _ (fun i t => trace cn c m_divisible_by_three r1 r2 minimum_exponential_sum_implies_zero_derivative (mul (to_onnf_abbrev D Γ) (hf t) (c1 i) rfl))
    ((Nat.lt_succ_of_le (Nat.mul_le_mul_right m cd)).trans_eq (Fintype.card_fin _).symm)
  have hF := multiset_product_of_family (to_onnf_abbrev D Γ) Finset.univ u fun t _ => hf t
  refine ⟨u, u0, fun x m => ?_⟩
  obtain ⟨a₀, m0, y', m', rfl⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨q₀, hq⟩ := r2 a₀ (hs _ m0).1
  have e := hF.2 _ hq _ (scaled_sum_in_lattice (m_divisible_by_three (r1 q₀)) (left_gap_positive_part_langlands_T_sequence_bounds m'))
  rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel_right] at e
  refine e.trans (mul_eq_zero_of_right _ ((transform_vanishing_characterization cn (submonoid_element_is_nonsingular q₀) (left_gap_positive_part_langlands_T_sequence_bounds m')).1 ((ir.2 _ _ _ (det (to_onnf_abbrev D _) fun i q : {q // p q} =>
    action_preserves_module cn c (m_divisible_by_three (r1 q)) (subset_reverses_with_subgroup_order l1 (c1 i))) _ (action_preserves_module cn c (m_divisible_by_three (r1 q₀)) (subset_reverses_with_subgroup_order l1 hF)) fun y m => mul_eq_zero.2
      (or_iff_not_imp_left.2 fun d => ?_)).resolve_left (fun z => ?_) y' m')))
  · exact congrFun (eq_zero_of_mulVec_eq_zero d (v := fun q => fiber_set_bounded_dependence_structure D (gl_int_to_matrix_R ℝ (r q)) k (fun y => ∑ t, u t * f t y) y)
      (funext fun i => (Fintype.sum_of_injective _ Subtype.val_injective _ (fun q => fiber_set_bounded_dependence_structure D (gl_int_to_matrix_R ℝ (r q)) C (χ i) y *
        fiber_set_bounded_dependence_structure D (gl_int_to_matrix_R ℝ (r q)) k (fun y => ∑ t, u t * f t y) y) (fun q v => mul_eq_zero_of_left ((transform_vanishing_characterization cn (submonoid_element_is_nonsingular q) (left_gap_positive_part_langlands_T_sequence_bounds m)).2
          (c2 i _ (by_contra fun n => v ⟨⟨q, (hp q).2 fun x => n (x ⟨y, m, rfl⟩)⟩, rfl⟩))) _) fun _ => rfl).trans (Eq.trans (by
            simp only [fiber_set_bounded_dependence_structure, Finset.mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => by ring) (hu i y m))))
      ⟨q₀, (hp _).2 fun x => (hs _ m0).2 (inv.le ⟨_, hq, _, x ⟨y₀, y0_in_domain_X, rfl⟩, by rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩)⟩
  · have := z y₀ y0_in_domain_X
    rw [show (of fun i q : {q // p q} => fiber_set_bounded_dependence_structure D (gl_int_to_matrix_R ℝ (r q)) C (χ i) y₀) = diagonal fun i =>
      fiber_set_bounded_dependence_structure D (gl_int_to_matrix_R ℝ (r i.1)) C (χ i) y₀ from Matrix.ext fun i q => (eq_or_ne i q).elim (fun e => by rw [e, diagonal_apply_eq]; rfl)
        fun e => ((transform_vanishing_characterization cn (submonoid_element_is_nonsingular q) (left_gap_positive_part_langlands_T_sequence_bounds y0_in_domain_X)).2 (main_result_step_three i q (Subtype.val_injective.ne e.symm))).trans (diagonal_apply_ne _ e).symm,
      det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mt (transform_vanishing_characterization cn (submonoid_element_is_nonsingular i.1) (left_gap_positive_part_langlands_T_sequence_bounds y0_in_domain_X)).1 (abs_le_one_cases i)) this
theorem quadratic_form_reverse_bound (ch : group_action_analytic_solution.domain_topology_conditions) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) (mul_e2_eq_self : divisibility_base_property) : level_raising_bound := fun D Γ Γ' M B Z y₀ s l l' _ left_gap_positive_part_langlands_T_sequence_bounds ir y0_in_domain_X cl inv hs n0 block_to_move_alt => by
  obtain ⟨a, a1, a2⟩ := (block_to_move_alt 1 (one_mem _)).resolve_left fun x => n0 (x ⟨y₀, y0_in_domain_X, gl_rep_one y₀⟩)
  rw [one_mul] at a2
  refine (main_growth_bound_zariski_closure_group_action cn ch embed_to_r_vector mul_e2_eq_self D Γ Γ' M B Z y₀ s l l' left_gap_positive_part_langlands_T_sequence_bounds ir y0_in_domain_X cl inv hs block_to_move_alt).imp fun C h k m b f hf =>
    (h k m b f hf).imp fun u e => ⟨e.1, fun y n => ?_⟩
  have := (multiset_product_of_family (to_onnf_abbrev D Γ) Finset.univ u fun t _ => hf t).2 _ a2 _ (scaled_sum_in_lattice (l'.2.2.2 (hs a a1).1) (left_gap_positive_part_langlands_T_sequence_bounds n))
  rw [action_inv_right] at this
  exact this.trans (mul_eq_zero_of_right _ (e.2 _ (Set.mem_biUnion a1 ⟨y, n, rfl⟩)))

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
