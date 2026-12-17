import Proofs.algebra_map_adjoin_compat
import Proofs.equivariant_homomorphism
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.adjoin_generator_algebraic_structure
open Matrix Filter Topology almost_complex_lattice_automorphic.L Polynomial
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : Type} [CommRing K] {g h p r r' η : sq_matrix D.n K}

theorem topological_monoid_bounded_product {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M] (m : ℕ) : ∀ O₁ ∈ 𝓝 (1 : M), ∃ O ∈ 𝓝 (1 : M),
    ∀ w : List M, (∀ x ∈ w, x ∈ O) → w.length ≤ m → w.prod ∈ O₁ := by
  induction m with
  | zero => exact fun O h => ⟨O, h, fun w _ l => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 l)]; exact mem_of_mem_nhds h⟩
  | succ m ih =>
    intro O₁ h
    obtain ⟨V, v1, v2⟩ := exists_nhds_one_split h
    obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := ih V v1
    refine ⟨V ∩ O, inter_mem v1 one_le_I_one, fun w a l => ?_⟩
    cases w with
    | nil => exact mem_of_mem_nhds h
    | cons x w => exact v2 _ (a x List.mem_cons_self).1 _ (one_le_two_pow_nat w (fun y hy => (a y (List.mem_cons_of_mem _ hy)).2) (Nat.le_of_succ_le_succ l))
theorem drop_prefix_x (a : sq_matrix D.n ℝ) : Tendsto (fun b => a * b) (𝓝 1) (𝓝 a) := (continuous_const.mul continuous_id).tendsto' 1 _ (mul_one _)
theorem norm_is_unit (a : N.is_good_transform D g) : IsUnit g := (isUnit_iff_isUnit_det _).2 a.1
theorem map_mul_distrib (a : N.is_good_transform D g) (b : N.is_good_transform D h) : N.is_good_transform D (g * h) := ⟨by rw [det_mul]; exact a.1.mul b.1, parabolic_automorphism_structure.mul a.2 b.2⟩
theorem inverse_preserves_normality (a : N.is_good_transform D g) : N.is_good_transform D g⁻¹ := ⟨isUnit_nonsing_inv_det _ a.1, fun x => (norm_is_unit a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, a.2, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec,
    mul_nonsing_inv_cancel_right _ _ a.1])⟩
theorem inversion_preserves_space (a : N.is_good_transform D g) (e : g * p = p * g) : g⁻¹ * p = p * g⁻¹ := (norm_is_unit a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, e, mul_nonsing_inv_cancel_right _ _ a.1])
theorem a_commutes_with_map {S : Type} [CommRing S] (f : K →+* S) (a : N.is_good_transform D g) : N.is_good_transform D (f.mapMatrix g) :=
  ⟨(isUnit_iff_isUnit_det _).1 ((norm_is_unit a).map _), top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L S)
    (LinearMap.mulRight S _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L S ∘ₗ mulVecLin _)) f fun x => by
      show f.mapMatrix g * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix g *ᵥ (f ∘ x)) * f.mapMatrix g
      rw [ring_hom_map_matVec_mul, ← map_ad_map, ← map_ad_map, ← map_mul, a.2, map_mul]⟩
theorem rational_normality_lift (el : group_action_closure_axioms) {g : sq_matrix D.n ℚ} (a : degree_bound_transfer D g) : N.is_good_transform D g := ⟨Ne.isUnit fun z => ((el D).2.1 g a).2.1.1.1.ne_zero
  (((Rat.castHom ℝ).map_det g).symm.trans (by rw [z, map_zero])), a.1.2.2.1⟩
variable [Algebra ℚ K] {α : sq_matrix D.n ℚ} {x : vec_2 D.n ℚ} {x' : vec_2 D.n K}
theorem eta_conjugates_aeval (h0 : η * p = p * η) (pp : p * p = p) (c : p * r = r * p) (c' : p * r' = r' * p) (h : η * (p * r) = p * r' * η) (P : ℚ[X]) :
    η * (p * aeval r P) = p * aeval r' P * η := to_mvpolynomial (LinearMap.mulLeft K η) (LinearMap.mulRight K η) (fun m => by
  have k : ∀ {r : sq_matrix D.n K} d, p * r = r * p → p * (r * d) = p * r * (p * d) := fun d c => by
    rw [← mul_assoc (p * _), mul_assoc p _ p, ← c, ← mul_assoc p p, pp, mul_assoc]
  show η * _ = _ * η
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h0]
  | succ m ih => rw [pow_succ', pow_succ', k _ c, k _ c', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]) P
def compatible_subring_structure (p : sq_matrix D.n K) (α : sq_matrix D.n ℚ) (x : vec_2 D.n ℚ) (r : sq_matrix D.n K) (x' : vec_2 D.n K) : Prop := ∀ P : ℚ[X],
  (α = aeval (ad D.L ℚ x) P → r = p * aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = aeval α P → p * ad D.L K x' = p * aeval r P)
theorem compatible_subring_structure.conj (ce : is_idempotent_adjoint_compatible p) (a : N.is_good_transform D η) (h0 : η * p = p * η) (c : p * r = r * p) (c' : p * r' = r' * p) (e : r' * η = η * r)
    (h : compatible_subring_structure p α x r x') : compatible_subring_structure p α x r' (η *ᵥ x') := fun P =>
  have k : η * (p * ad D.L K x') = p * ad D.L K (η *ᵥ x') * η := by rw [← mul_assoc, h0, mul_assoc, a.2, mul_assoc]
  ⟨fun q => (norm_is_unit a).mul_right_cancel (by
    rw [e, (h P).1 q, eta_conjugates_aeval h0 ce.id (ce.mapped_G_satisfies_condition (ad_mem_adjoin_range_ad _)) (ce.mapped_G_satisfies_condition (ad_mem_adjoin_range_ad _)) k]), fun q => (norm_is_unit a).mul_right_cancel (by
    rw [← k, (h P).2 q, eta_conjugates_aeval h0 ce.id c c' (by rw [← mul_assoc, h0, mul_assoc, ← e, mul_assoc])])⟩
theorem compatible_subring_structure.self (ce : is_idempotent_adjoint_compatible p) (c : p * map_int_poly_to_rat K α = map_int_poly_to_rat K α * p) : compatible_subring_structure p α x (p * map_int_poly_to_rat K α) (algebraMap ℚ K ∘ x) := fun P =>
  ⟨fun q => by rw [← matrix_map_commutes_with_ad, aeval_algHom_apply, ← q], fun q => by
    have := eta_conjugates_aeval (η := 1) (r' := p * map_int_poly_to_rat K α) (by simp) ce.id c (by rw [mul_assoc, ← c]) (by
      rw [one_mul, mul_one, ← mul_assoc, ce.id]) P
    rwa [one_mul, mul_one, aeval_algHom_apply, ← q, matrix_map_commutes_with_ad] at this⟩

theorem commutator_map_identity (el : group_action_closure_axioms) (iterated_power_tower_bounded_height_finiteness : idempotent_commutation_property_galois_descent_framework) (fx : unique_fixed_point_nearby) {F : Type} [Field F] [Algebra ℚ F] [Algebra F K] {π : sq_matrix D.n F} {V c U}
    (t : D.stewart_theorem_identity V D.y₀) (s : D.shifted_set V D.y₀ = D.X) (ce : is_idempotent_adjoint_compatible π)
    (t_is_divisible_by_p : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (V : Set (vec_2 D.n ℚ)))) (cm : D.matrix_entrywise_bounded_analytic c) (hU : U ∈ 𝓝[D.X] c)
    (hp : p = π.map (algebraMap F K)) (gp : ∀ g, degree_bound_transfer D g → map_int_poly_to_rat K g * p = p * map_int_poly_to_rat K g) (ℰ : Set (sq_matrix D.n F))
    (nd : ∀ b ∈ Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x)), (∀ ε ∈ ℰ, ∀ b' ∈ Algebra.adjoin F
      (Set.range fun x => ad D.L F (π *ᵥ x)), (ε * π * b' * b).trace = 0) → π * b = 0) (ρ : sq_matrix D.n ℚ → sq_matrix D.n K)
    (h : ∀ g, degree_bound_transfer D g → map_to_real_x g *ᵥ c ∈ U → N.is_good_transform D (ρ g) ∧ ρ g * p = p * ρ g ∧
      (∀ g', degree_bound_transfer D g' → map_to_real_x g' *ᵥ c ∈ U → map_to_real_x (g * g') *ᵥ c ∈ U → ρ (g * g') * p = ρ g * ρ g' * p) ∧ ∀ q ∈ U, map_to_real_x g *ᵥ q = q →
        (∀ ε ∈ ℰ, (ε.map (algebraMap F K) * (ρ g * p)).trace = algebraMap F K (ε * π * map_int_poly_to_rat F g).trace) ∧
        ∀ x, bounded_by_iterated D g q x → ∃ x', compatible_subring_structure p g x (p * ρ g) x') :
    ∃ u, N.is_good_transform D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, degree_bound_transfer D g → U ∈ 𝓝[D.X] (map_to_real_x g *ᵥ c) → ρ g * u * p = u * map_int_poly_to_rat K g * p := by
  subst hp
  have T := iterated_power_tower_bounded_height_finiteness D V F K π t s ce.id (fun x => ⟨ce.l x, ce.r x, t_is_divisible_by_p x⟩) c cm.1
  have large_bound_formula := ce.map (algebraMap F K)
  set p := π.map (algebraMap F K)
  have pp : p * p = p := large_bound_formula.id
  have submonoid_element_is_nonsingular : ∀ g, degree_bound_transfer D g → matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (map_to_real_x g) := fun g a => ((el D).2.1 g a).2.1
  have gl_int_to_matrix_R : ∀ {g g'}, degree_bound_transfer D g → degree_bound_transfer D g' → degree_bound_transfer D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have g1 : degree_bound_transfer D 1 := by
    have := (el D).2.2.1 1 (one_mem _)
    rwa [show int_vec_to_rat (1 : gl_int D.n) = 1 from gl_int_to_matrix_R_one] at this
  have nb : ∀ a : sq_matrix D.n ℝ, U ∈ 𝓝[D.X] (a *ᵥ c) → ∀ᶠ b in 𝓝 a, b *ᵥ c ∈ D.X → b *ᵥ c ∈ U := fun a m =>
    ((continuous_id.matrix_mulVec continuous_const).tendsto a).eventually (eventually_nhdsWithin_iff.1 m)
  obtain ⟨_, -, f⟩ := fx D c cm.1 1 fun e => by
    have := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact (_root_.Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' this
  obtain ⟨_, d1, δ, ⟨x₀, m₀, d2, d3, D4_vec_mul_injective⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 c cm).2.2 1) _ (f U hU).eventually_nhds
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := topological_monoid_bounded_product (3 * D.n ^ 2 + 1) _ (((drop_prefix_x (map_to_real_x δ)).eventually
    (d1.and (nb _ (d3.symm ▸ hU)))).and (nb 1 ((one_mulVec c).symm ▸ hU)))
  have param_bound : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have W : ∀ w : List (sq_matrix D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, bounded_by_iterated D α y x) ∧ map_to_real_x α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 → degree_bound_transfer D w.prod ∧
      map_to_real_x w.prod *ᵥ c ∈ U ∧ map_to_real_x (δ * w.prod) *ᵥ c ∈ U ∧ ∃ q ∈ U, map_to_real_x (δ * w.prod) *ᵥ q = q := fun w a l => by
    have b : degree_bound_transfer D w.prod := List.prod_induction (degree_bound_transfer D) (fun _ _ => gl_int_to_matrix_R) g1 fun α m => (a α m).1.elim fun _ k => k.2.elim fun _ k => k.1
    have := one_le_two_pow_nat (w.map map_to_real_x) (List.forall_mem_map.2 fun α m => (a α m).2) (by rwa [List.length_map])
    rw [show (w.map map_to_real_x).prod = map_to_real_x w.prod from (map_list_prod (Rat.castHom ℝ).mapMatrix w).symm, Set.mem_setOf_eq, ← rat_det_mul] at this
    exact ⟨b, this.2 ((submonoid_element_is_nonsingular _ b).2 c cm.1), this.1.2 ((submonoid_element_is_nonsingular _ (gl_int_to_matrix_R d2 b)).2 c cm.1),
      (this.1.1 (submonoid_element_is_nonsingular _ (gl_int_to_matrix_R d2 b)).1).imp fun _ k => ⟨k.1, k.2.1⟩⟩
  have ax_schining_main : ∀ α, (∃ y ∈ U, ∃ x, bounded_by_iterated D α y x) ∧ map_to_real_x α ∈ O → degree_bound_transfer D α ∧ map_to_real_x α *ᵥ c ∈ U := fun α a => by
    have := W [α] (by simpa using a) (Nat.le_add_left _ _)
    rw [List.prod_singleton] at this
    exact ⟨this.1, this.2.1⟩
  have matrix_determinant_diophantine_approximation : ∀ w : List (sq_matrix D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, bounded_by_iterated D α y x) ∧ map_to_real_x α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 →
      p * (w.map fun α => p * ρ α).prod = ρ w.prod * p := fun w => by
    induction w with
    | nil =>
      intro a l
      have k := (W [] a l).2.1
      have := (h 1 g1 k).2.2.1 1 g1 k ((mul_one (1 : sq_matrix D.n ℚ)).symm ▸ k)
      rw [mul_one, mul_assoc] at this
      exact (mul_one p).trans ((norm_is_unit (h 1 g1 k).1).mul_left_cancel this)
    | cons α w ih =>
      intro a l
      have a' := fun y hy => a y (List.mem_cons_of_mem _ hy)
      have l' := Nat.le_of_succ_le l
      obtain ⟨b, b'⟩ := ax_schining_main α (a α List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, List.prod_cons, (h α b b').2.2.1 _ (W w a' l').1 (W w a' l').2.1 (W _ a l).2.1,
        ← mul_assoc, ← mul_assoc, pp, ← (h α b b').2.1, mul_assoc, ih a' l', mul_assoc]
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := (T U hU O one_le_I_one).2 ℰ δ (ρ δ) (fun α => p * ρ α) (norm_is_unit (rational_normality_lift el d2))
    (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (((el D).2.2.2.2 V t s c cm.1).1 m₀))) D4_vec_mul_injective) nd
    (fun α a y hy x e => ((h α (ax_schining_main α a).1 (ax_schining_main α a).2).2.2.2 y hy e.2.2.1).2 x e) fun ε m w a l => by
      obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, q, block_matrix_assembly, le_two_pow_T⟩ := W w a (l.trans (Nat.le_succ _))
      rw [mul_assoc, matrix_determinant_diophantine_approximation w a (l.trans (Nat.le_succ _)), mul_assoc, ← mul_assoc (ρ δ), ← (h δ d2 (d3.symm ▸ param_bound)).2.2.1 _ bound_iterated k_leq_R_bound card_le_two_pow_T]
      exact ((h _ (gl_int_to_matrix_R d2 bound_iterated) card_le_two_pow_T).2.2.2 q block_matrix_assembly le_two_pow_T).1 ε m
  refine ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, fun g a m => ?_⟩
  have prob_ind_bounds := mem_of_mem_nhdsWithin ((submonoid_element_is_nonsingular g a).2 c cm.1) m
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative, -⟩ := h g a prob_ind_bounds
  have component_x := rational_normality_lift el a
  have v := map_mul_distrib u1 (a_commutes_with_map (algebraMap ℚ K) component_x)
  change N.is_good_transform D (u * map_int_poly_to_rat K g) at v
  have vp : u * map_int_poly_to_rat K g * p = p * (u * map_int_poly_to_rat K g) := by rw [mul_assoc, gp g a, ← mul_assoc, double_submodule_via_product, mul_assoc]
  have := (T (U ∩ (map_to_real_x g).mulVec ⁻¹' U) (inter_mem hU (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (submonoid_element_is_nonsingular g a).2) m)) _ (inter_mem one_le_I_one ((((drop_prefix_x (map_to_real_x g)).mul_const (map_to_real_x g⁻¹)).eventually (p := (· ∈ O)) (by
        rwa [← rat_det_mul, mul_nonsing_inv _ component_x.1, coe_matrix_one])).and ((drop_prefix_x (map_to_real_x g)).eventually (nb _ m))))).1 ((u * map_int_poly_to_rat K g)⁻¹ * (ρ g * u))
    (map_mul_distrib (inverse_preserves_normality v) (map_mul_distrib r1 u1)) (fun α ⟨⟨y, ⟨one_le_y_x, y2⟩, x, e⟩, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ => (norm_is_unit v).mul_left_cancel (by
      have m1 : (∃ y ∈ U, ∃ x, bounded_by_iterated D α y x) ∧ map_to_real_x α ∈ O := ⟨⟨y, one_le_y_x, x, e⟩, matrix_right_inverse⟩
      have double_poly_map : (∃ y ∈ U, ∃ x, bounded_by_iterated D (g * α * g⁻¹) y x) ∧ map_to_real_x (g * α * g⁻¹) ∈ O :=
        ⟨⟨_, y2, _, ((el D).2.1 g a).2.2.2 α y x e⟩, by rwa [rat_det_mul, rat_det_mul]⟩
      have e0 := nonsing_inv_mul_cancel_right g (g * α) component_x.1
      rw [← rat_det_mul] at unit_shift_lemma
      replace unit_shift_lemma := unit_shift_lemma ((submonoid_element_is_nonsingular _ (gl_int_to_matrix_R a e.1)).2 c cm.1)
      have e1 : p * ρ α * u = u * p * map_int_poly_to_rat K α := u4 α m1
      have e2 : p * ρ (g * α * g⁻¹) * u = u * p * map_int_poly_to_rat K (g * α * g⁻¹) := u4 _ double_poly_map
      obtain ⟨-, s2, cancellation_mod_three, -⟩ := h _ (ax_schining_main _ double_poly_map).1 (ax_schining_main _ double_poly_map).2
      have g_inverse_lipschitz := cancellation_mod_three g a prob_ind_bounds (e0.symm ▸ unit_shift_lemma)
      rw [e0, minimum_exponential_sum_implies_zero_derivative α e.1 (ax_schining_main α m1).2 unit_shift_lemma] at g_inverse_lipschitz
      have eventually_property_c_at_top : u * map_int_poly_to_rat K g * (p * map_int_poly_to_rat K α) = p * ρ (g * α * g⁻¹) * (u * map_int_poly_to_rat K g) := by
        rw [← mul_assoc _ u, e2, mul_assoc (u * p), ← map_mul, e0, map_mul, ← mul_assoc, mul_assoc u, gp g a, ← mul_assoc, mul_assoc]
      show _ * (_ * (p * map_int_poly_to_rat K α)) = _ * (p * map_int_poly_to_rat K α * _)
      rw [mul_assoc (_⁻¹), mul_nonsing_inv_cancel_left _ _ v.1, ← mul_assoc (u * map_int_poly_to_rat K g), eventually_property_c_at_top, mul_assoc (p * _),
        mul_nonsing_inv_cancel_left _ _ v.1, mul_assoc, ← mul_assoc u, ← e1, ← s2, ← (h α e.1 (ax_schining_main α m1).2).2.1, ← mul_assoc,
        ← mul_assoc, g_inverse_lipschitz, mul_assoc _ (ρ g) p, r2]
      simp only [mul_assoc])) (by
      rw [mul_assoc, mul_assoc, double_submodule_via_product, ← mul_assoc (ρ g), r2, mul_assoc, ← mul_assoc, inversion_preserves_space v vp, mul_assoc])
  rw [← this, ← mul_assoc (u * map_int_poly_to_rat K g), mul_nonsing_inv_cancel_left _ _ v.1, this]

end almost_complex_lattice_automorphic.galois_descent_framework.adjoin_generator_algebraic_structure
