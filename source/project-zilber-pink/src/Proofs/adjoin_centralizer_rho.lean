import Proofs.rational_linear_map_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix Finset almost_complex_lattice_automorphic.L
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair denominators_bounded_by theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (map_int_to_rat admissible_automorphism quaternion_structure algebra_homomorphism_data map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs good_action_structure)
open matrix_determinant_diophantine_approximation.A descent_approximation_framework descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4 hiding M
variable {D H H' : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a f : sq_matrix m ℚ} {z : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c y₀ : vec_2 D.n ℝ} {y : vec_2 H.n ℝ} {l α : sq_matrix D.n ℚ}
theorem one_power_is_identity (i : Fin D.n) : rational_linear_combination_map ρ (Pi.single i 1) = ρ i := by simp [rational_linear_combination_map]
theorem adjoin_eq_insert_range : quadratic_form_bound_span (H := D) ρ a 1 = insert a (Set.range ρ) := by simp only [quadratic_form_bound_span, one_mulVec, one_power_is_identity]
theorem rho_commutes_with_matrix_mul (x : vec_2 H.n ℚ) : complex_matrix_linear_combination ρ (map_ofReal_formula φ *ᵥ fun i => (x i : ℂ)) = up ℂ (rational_linear_combination_map ρ (φ *ᵥ x)) := (matrix_int_to_zmod _).trans (by
  rw [show rational_linear_combination_map ρ (φ *ᵥ x) = _ from matrix_int_to_zmod (Z := ℚ) (ρ := ρ) (φ := φ) x]
  simp only [map_sum, map_smul, Rat.cast_smul_eq_qsmul, up_rational_id])
theorem iff_stab_step {X : sq_matrix m ℂ} : X ∈ commutes_with_all_tovs ρ a φ ↔ ∀ s ∈ quadratic_form_bound_span ρ a φ, Commute (up ℂ s) X :=
  ⟨fun h => Set.forall_mem_insert.2 ⟨h.1.symm, Set.forall_mem_range.2 fun _ => rho_commutes_with_matrix_mul (ρ := ρ) (φ := φ) _ ▸ (h.2 _).symm⟩,
    fun h => ⟨(h _ (.inl rfl)).symm, matrix_vec_sum_lift_mem_submodule (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ X) (LinearMap.mulRight ℂ X))
      fun i => (h _ (.inr ⟨i, rfl⟩)).symm⟩⟩
theorem rho_image_in_adjoin (x : vec_2 H.n ℚ) : rational_linear_combination_map ρ (φ *ᵥ x) ∈ Algebra.adjoin ℚ (quadratic_form_bound_span ρ a φ) :=
  matrix_vec_sum_lift_mem_submodule (Z := ℚ) (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℚ (quadratic_form_bound_span ρ a φ)).toSubmodule) (fun j => Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) x
theorem evaluate_symmetric_form (h : f ∈ Subalgebra.centralizer ℚ (quadratic_form_bound_span ρ a φ)) (x : vec_2 H.n ℚ) : Commute f (rational_linear_combination_map ρ (φ *ᵥ x)) :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute (rho_image_in_adjoin x) fun s k => (h s k).symm
theorem rho_image_in_ball (p : Pair D m ρ ψ a z t e) (x : vec_2 D.n ℚ) : rational_linear_combination_map ρ x ∈ B a :=
  Commute.sum_right univ (fun k => x k • ρ k) a fun k _ => Commute.smul_right (p.lie k k).2.2 _
theorem successor_x (d : quaternion_structure ρ ψ a y₀ z t e) (k : transcendence_setup_transcendence_approximation_main ρ ψ z y₀) (u : lie_algebra_map_structure H D φ c) (hy : map_to_real_x φ *ᵥ y + c ∈ D.X)
    (h : ∀ b ∈ commutes_with_all_tovs ρ a φ, b * map_ofReal_formula f = map_ofReal_formula f * b) (U : good_action_structure ρ ψ a (map_to_real_x φ *ᵥ y + c) (φ * φ') f) :
    (∃ Ψ, descent_data_centralizer_adjoin_approximation ψ a f (Algebra.adjoin ℚ (quadratic_form_bound_span ρ a φ)) (Subalgebra.centralizer ℚ (quadratic_form_bound_span ρ a (φ * φ'))) ![LinearMap.range (rational_linear_combination_map ρ),
      LinearMap.range (rational_linear_combination_map ρ ∘ₗ (φ * φ').mulVecLin)] Ψ) ∧ B a = Algebra.adjoin ℚ (insert a (Set.range ρ)) ∧
    (∀ b ∈ Subalgebra.centralizer ℚ (quadratic_form_bound_span ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ y + c))) ∧
    ∀ x, rational_linear_combination_map ρ ((φ * φ') *ᵥ x) * f = 0 → x = 0 := by
  have p := d.pair.1
  have sk := prove_x p
  have matrix_right_inverse := relation_transfer_on_X p d.cut.exists_decomposition.2.2.2 k hy
  have le : ∀ {H : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, Algebra.adjoin ℚ (quadratic_form_bound_span ρ a φ) ≤ B a :=
    @fun _ _ => Algebra.adjoin_le (Set.insert_subset (Commute.refl a) (Set.range_subset_iff.2 fun _ => rho_image_in_ball p _))
  have n1 := membership_in_adjoin_submodule p (intertwining_data_trivial d.cut.exists_decomposition.1) (y := y₀) (by simpa [coe_matrix_one] using d.cut.exists_decomposition.2.2.2) (by simpa [coe_matrix_one] using k)
  have eventually_bounded_equiv : ∀ b, (∀ x ∈ Algebra.adjoin ℚ (quadratic_form_bound_span (H := D) ρ a 1), Commute x b) → b ∈ Algebra.adjoin ℚ {a} := fun b r => d.eventually_bounded_equiv b
    (r a (Algebra.subset_adjoin (.inl rfl))).symm fun i => (r _ (Algebra.subset_adjoin (adjoin_eq_insert_range.ge (.inr ⟨i, rfl⟩)))).symm
  have hS : B a = Algebra.adjoin ℚ (quadratic_form_bound_span (H := D) ρ a 1) := le_antisymm (fun x r => centralizer_is_subalgebra n1 fun b s => commute_with_adjoin_element (Commute.symm r) (eventually_bounded_equiv b s)) le
  have cm : ∀ {H : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (quadratic_form_bound_span ρ a φ) ↔ map_ofReal_formula b ∈ commutes_with_all_tovs ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map up_injective_centralizer_adjoin_approximation⟩).trans iff_stab_step.symm
  have auxiliary_complex_matrix_G_result : ∀ {b}, f * b * f = b → map_ofReal_formula f * map_ofReal_formula b * map_ofReal_formula f = map_ofReal_formula b := fun r => by simpa only [map_mul] using! congrArg (up ℂ) r
  have iso : ∀ b ∈ Subalgebra.centralizer ℚ (quadratic_form_bound_span ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ y + c)) := fun b r s => by
    refine Commute.of_map (f := Complex.ofRealHom.mapMatrix) (Matrix.map_injective Complex.ofReal_injective) ?_
    have := U.iso _ (cm.1 r)
    rwa [auxiliary_complex_matrix_G_result s, show ∀ v, complex_matrix_linear_combination ρ (unit_conjugate v) = Complex.ofRealHom.mapMatrix (continuous_linear_map_pi_proj ρ v) from fun v => Matrix.ext fun _ _ => by
      simp [complex_matrix_linear_combination, continuous_linear_map_pi_proj, Fintype.linearCombination_apply, Matrix.sum_apply, unit_conjugate, over_morphism_component_properties, map_ofReal_formula], ← show _ = map_ofReal_formula b from up_map_a_eq_up Complex.ofRealHom b] at this
  obtain ⟨Ψ, hΨ⟩ := U.ext
  have const_in_poly_filtration := cm.2 U.auxiliary_implication_spectral_bounds_and_nilpotency.2.2.1
  refine ⟨⟨Ψ, ⟨sk, psi_negation_on_scalars p, d.pair.2, fun b r => ⟨eventually_bounded_equiv b (hS ▸ r), pair_action_identity p.cm.2.2.2.1 (eventually_bounded_equiv b (hS ▸ r))⟩, hS ▸ n1⟩, ⟨le, fun x r =>
    r a (.inl rfl), fun s r => Commute.symm (le (Algebra.subset_adjoin r)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, membership_in_adjoin_submodule p u hy matrix_right_inverse, fun b r => ⟨?_,
    (Commute.of_map up_injective_centralizer_adjoin_approximation (h _ (cm.1 fun s k => r s (Algebra.subset_adjoin k)))).symm⟩, ⟨U.auxiliary_implication_spectral_bounds_and_nilpotency.1, sk.iff.2 U.auxiliary_implication_spectral_bounds_and_nilpotency.2.1, const_in_poly_filtration⟩, fun b r s k =>
    sk.mapped_G_satisfies_condition ?_ (r s k), fun b r s index_three => ?_, fun g g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result => ?_⟩, adjoin_eq_insert_range (ρ := ρ) ▸ hS, iso, fun x r => funext fun i =>
    Rat.cast_eq_zero.1 (congrFun (U.auxiliary_implication_spectral_bounds_and_nilpotency.2.2.2 (fun i => x i) (by simpa only [rho_commutes_with_matrix_mul, map_mul, map_zero] using! congrArg (up ℂ) r)) i)⟩
  · rintro _ ⟨x, rfl⟩; exact rho_image_in_ball p _
  · rintro _ ⟨x, rfl⟩; exact rho_image_in_ball p _
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [r _ (Algebra.subset_adjoin (.inl rfl)), r _ (mulVec_mulVec _ φ φ' ▸ rho_image_in_adjoin (φ' *ᵥ Pi.single i 1) :)]
  · obtain rfl | ⟨i, rfl⟩ := k
    exacts [psi_negation_on_scalars p, psi_negation_on_rational_lift p _]
  · have := embed_to_r_vector p matrix_right_inverse _ (commute_with_z_from_a_and_rho p (Commute.map (r a (.inl rfl)) (up ℝ)).symm (iso b r s)).symm
    rw [twisted_transpose_commutes_with_rational_up, ← map_mul, up_trace_eq_algebraMap] at this
    exact Rat.cast_pos.1 (this.1.lt_of_ne' fun z => index_three (up_injective_centralizer_adjoin_approximation ((this.2 z).trans (map_zero _).symm)))
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := hΨ g _ rfl (sk.teichm_ller_lift.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (map_ofReal_formula f, map_ofReal_formula f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (map_ofReal_formula f, map_ofReal_formula f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (eta2_over_eta3_cubed _ (mul_mem (mul_mem const_in_poly_filtration r) const_in_poly_filtration) (by simp only [← mul_assoc, U.auxiliary_implication_spectral_bounds_and_nilpotency.1, mul_assoc _ f f])).eq)
    (commuting_matrix_in_span_centralizer (iff_stab_step.1 r))) analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
  refine ⟨h1, h2, sk.teichm_ller_lift.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (map_ofReal_formula 1 *ᵥ fun i => x i)
    rw [rho_commutes_with_matrix_mul, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, one_power_is_identity i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := reduction_coordinate_height_dichotomy fun i => x i
  rw [rho_commutes_with_matrix_mul] at r
  exact ⟨_, matrix_vec_sum_lift_mem_submodule (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem lift_is_two_sided_inverse (p : Pair D m ρ ψ a z t e) {h : sq_matrix D.n ℝ} {A : sq_matrix m ℝ} (u : Lift ρ ψ a h A) :
    digit_weighted_with_piecewise_gamma ψ A * A = 1 ∧ A * digit_weighted_with_piecewise_gamma ψ A = 1 ∧ ∀ v, A * continuous_linear_map_pi_proj ρ v * digit_weighted_with_piecewise_gamma ψ A = continuous_linear_map_pi_proj ρ (h *ᵥ v) :=
  have i := mul_eq_one_comm.1 ((prove_x p).teichm_ller_lift.1 u.1)
  ⟨(prove_x p).teichm_ller_lift.1 u.1, i, fun v => (congrArg (· * _) (u.2.2 v)).trans (by rw [mul_assoc, i, mul_one]; rfl)⟩
theorem commute_conjugate_swap {A A' x y : sq_matrix m ℝ} (i : A' * A = 1) : Commute (A * x * A') (A * y * A') ↔ Commute x y := by
  simp only [Commute, SemiconjBy, mul_assoc, ← mul_assoc A' A, i, one_mul, (IsUnit.of_mul_eq_one_right _ i).mul_right_inj]
  simp only [← mul_assoc, (IsUnit.of_mul_eq_one _ i).mul_left_inj]
theorem fixed_point_iff_commute_lift (p : Pair D m ρ ψ a z t e) {i : Fin 2} (b : D.matroid_isomorphism D α) (h : l * α = α * t i) {A : sq_matrix m ℝ} (u : Lift ρ ψ a (over_morphism_component_properties α) A)
    (v : vec_2 D.n ℝ) : map_to_real_x l *ᵥ v = v ↔ Commute (A * up ℝ (e i) * digit_weighted_with_piecewise_gamma ψ A) (continuous_linear_map_pi_proj ρ v) := by
  obtain ⟨v, rfl⟩ : ∃ w, over_morphism_component_properties α *ᵥ w = v := ⟨_, (is_fixed_by_l b).symm.b_matrix_equality_from_gamma v⟩
  have k := (p.inv i).2.2.2.2.2.2
  rw [← (lift_is_two_sided_inverse p u).2.2, commute_conjugate_swap (lift_is_two_sided_inverse p u).1, map_submodule_by_linear (show map_to_real_x l * over_morphism_component_properties α = over_morphism_component_properties α * map_to_real_x (t i) from (rat_det_mul l α).symm.trans (h ▸ rat_det_mul _ _))]
  refine (Function.LeftInverse.injective (is_fixed_by_l b).b_matrix_equality_from_gamma).eq_iff.trans ⟨fun r => (real_span_le_iff (U := LinearMap.eqLocus (t i).mulVecLin .id)
    (W := (real_span_of_B _).toSubmodule.comap (continuous_linear_map_pi_proj ρ))).2 (fun x s => show Commute _ (continuous_linear_map_pi_proj ρ (int_to_rat_coe x)) from choice_bound_r_component (ρ := ρ) x ▸
      (Commute.map ((k x).1 s) (up ℝ)).symm) (toR_mem_span_toR.2 fun g => (qlinear_map_matrix_vecMul_commute g _ v).symm.trans (congrArg (g ∘ ·) r)), fun r =>
    commuting_lift_mem_submodule (S := {e i}) (W := LinearMap.eqLocus (map_to_real_x (t i)).mulVecLin .id) (by rintro _ rfl; exact r) fun x s =>
      (coe_matrix_vecMul_commute _ x).trans (congrArg int_to_rat_coe ((k x).2 (s _ rfl).symm))⟩
theorem involution_commutes_with_fixed_element {g g' L : sq_matrix D.n ℝ} (h : parabolic_automorphism_structure D.L g) (i : g * g' = 1) (k : parabolic_automorphism_structure D.L L) (j : L * L = 1)
    (s : ∀ v, L *ᵥ g *ᵥ v = g *ᵥ v ↔ L *ᵥ v = v) : g * L = L * g := by
  have o : ∀ v, L *ᵥ (1 + L) *ᵥ v = (1 + L) *ᵥ v := fun v => by rw [mulVec_mulVec, mul_add, mul_one, j, add_comm]
  have u : L * (g * (1 + L)) = g * (1 + L) := mulVec_injective (funext fun v => by simpa only [mulVec_mulVec] using (s _).2 (o v))
  have w := congrArg transpose (show L * (g' * (1 + L)) = g' * (1 + L) from mulVec_injective (funext fun v => by
    simpa only [mulVec_mulVec] using (s (g' *ᵥ (1 + L) *ᵥ v)).1 (by rw [map_submodule_by_linear (A' := 1) (B' := 1) (i.trans (one_mul 1).symm), one_mulVec,
      one_mulVec, o])))
  have matrix_right_inverse : Lᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * L := by rw [← congrArg (· * L) (k.transpose_relation j), mul_assoc, j, mul_one]
  have matrix_left_inverse : g'ᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * g := by
    rw [← congrArg (· * g) ((h.action_preserves_membership i).transpose_relation (mul_eq_one_comm.1 i)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  simp only [transpose_mul, transpose_add, transpose_one] at w
  refine rat_matrix_smul_cancel two_pos (((isUnit_iff_isUnit_det _).2 (M_nonsingular (R := ℝ) D.mem).isUnit).mul_left_cancel ?_)
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) w * transpose_relation D.L ℝ - transpose_relation D.L ℝ * u - (1 + Lᵀ) * g'ᵀ * matrix_right_inverse - (1 + Lᵀ) * matrix_left_inverse * (L - 1) - matrix_right_inverse * g * (L - 1)
theorem lie_algebra_map_structure.lift_zmod_equidistribution_approximation (u : lie_algebra_map_structure H D φ c) {g : sq_matrix D.n ℝ} (h : parabolic_automorphism_structure D.L g) (i : Function.Injective g.mulVec) (k : ∀ v, ∃ w, map_to_real_x φ *ᵥ w = g *ᵥ map_to_real_x φ *ᵥ v)
    (gc : g *ᵥ c = c) {x x' : vec_2 H.n ℝ} (p : x ∈ H.X) (p' : x' ∈ H.X) (e : g *ᵥ (map_to_real_x φ *ᵥ x + c) = map_to_real_x φ *ᵥ x' + c) :
    (g *ᵥ ·) '' ((map_to_real_x φ *ᵥ · + c) '' H.X) = (map_to_real_x φ *ᵥ · + c) '' H.X := by
  choose w hw using fun j => k (Pi.single j 1)
  have s := map_submodule_by_linear (show map_to_real_x φ * (of w)ᵀ = g * map_to_real_x φ from Matrix.ext fun i j => by
    simpa only [mulVec_mulVec, mulVec_single_one] using! congrFun (hw j) i)
  generalize (of w)ᵀ = g' at s
  have m : parabolic_automorphism_structure H.L g' := fun x => mulVec_injective (funext fun v => u.inj (by simp only [← mulVec_mulVec, ← u.hom, s, h.commutator_x]))
  obtain ⟨g'', j⟩ := (mulVec_injective_iff_isUnit.1 fun x y (r : g' *ᵥ x = g' *ᵥ y) => u.inj (i (by rw [← s, ← s, r]))).exists_right_inv
  rw [mulVec_add, gc, ← s] at e
  obtain rfl := u.inj (add_right_cancel e)
  simp only [Set.image_image, mulVec_add, gc, ← s]
  rw [← Set.image_image (map_to_real_x φ *ᵥ · + c), Set.Subset.antisymm (b := H.X) (Set.image_subset_iff.2 fun _ => galois_descent_framework.adjoint_action_invariant_subspace.valuation_comap_le m j p p') fun v r => ⟨g'' *ᵥ v,
    galois_descent_framework.adjoint_action_invariant_subspace.valuation_comap_le (m.action_preserves_membership j) (mul_eq_one_comm.1 j) p' (by rwa [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec]) r, by
      simp only [mulVec_mulVec, j, one_mulVec]⟩]
theorem sandwich_mul_distrib {ι : Type} [Fintype ι] (r : ι → ℕ) {T : ℕ} (h : ∀ i, 0 < r i ∧ r i ≤ T) : ∃ q, 0 < q ∧ q ≤ T ^ Fintype.card ι ∧ ∀ i, r i ∣ q :=
  ⟨∏ i, r i, prod_pos fun i _ => (h i).1, prod_le_pow_card _ _ _ fun i _ => (h i).2, fun i => dvd_prod_of_mem r (mem_univ i)⟩
theorem mk_derivative_from_leibniz {i j N : ℕ} {x : Matrix (Fin i) (Fin j) ℚ} (h : denominators_bounded_by N x) : ∃ r : ℕ, (0 < r ∧ r ≤ N) ∧ ∀ q, r ∣ q →
    ∃ y : Matrix (Fin i) (Fin j) ℤ, y.map Int.cast = q • x := by
  obtain ⟨r, height_zero_real, r1, k⟩ := integer_matrix_iff_scalar_multiple.1 h
  choose y hy using fun i j => Subring.mem_bot.1 (k i j)
  exact ⟨r, ⟨height_zero_real, r1⟩, fun _ ⟨s, e⟩ => ⟨s • of y, Matrix.ext fun _ _ => by simp [hy, e, mul_comm r, mul_assoc]⟩⟩
theorem zeta_eval_triple {q : ℕ} (h : ∃ y : sq_matrix m ℤ, y.map Int.cast = q • f) : q • up ℝ f ∈ Λ m :=
  h.imp fun _ k => ((map_nsmul (up ℝ) q f).symm.trans (k ▸ Matrix.ext fun _ _ => Rat.cast_intCast _)).symm
theorem int_to_real_matrix_map {q : ℕ} (k : ∀ i, q • up ℝ (ρ i) ∈ Λ m) (h : ∃ y : Matrix _ _ ℤ, y.map Int.cast = q • φ) (i : Fin H.n) :
    q ^ 2 • up ℝ (rational_linear_combination_map ρ (φ *ᵥ Pi.single i 1)) ∈ Λ m := by
  obtain ⟨y, h⟩ := h
  rw [sq, mul_smul, ← map_nsmul (up ℝ) q, ← map_nsmul (rational_linear_combination_map ρ), ← smul_mulVec, ← h]
  simpa only [rational_linear_combination_map, Fintype.linearCombination_apply, mulVec_single_one, map_sum, smul_sum, col_apply, map_apply, Int.cast_smul_eq_zsmul,
    map_zsmul, smul_comm q] using (Λ m).sum_mem (t := univ) fun j _ => zsmul_mem (k j) (y j i)

variable {J J' E g k u : sq_matrix m ℝ} (h : is_symplectic_form ψ)
include h
theorem trace_inequality_with_projection_centralizer_adjoin_approximation (p : analytic_path_structure ψ J) (e1 : E * E = E) (e2 : digit_weighted_with_piecewise_gamma ψ E = E) (a : Commute J k) (b : Commute J E) (c : Commute k E) :
    (digit_weighted_with_piecewise_gamma ψ (k * E) * (k * E)).trace ≤ (digit_weighted_with_piecewise_gamma ψ k * k).trace := by
  have := (p _ (a.sub_right (a.mul_right b))).1
  simp only [map_sub, h.mul, e2, mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm E, e1] at this ⊢
  linarith
variable (g1 : digit_weighted_with_piecewise_gamma ψ g * g = 1) (g2 : g * (1 - E) = 1 - E) (e2 : digit_weighted_with_piecewise_gamma ψ E = E)
include g1 g2 e2
theorem mem_pow_mul_E : g * E = E * g := by
  have := congrArg (digit_weighted_with_piecewise_gamma ψ) (show digit_weighted_with_piecewise_gamma ψ g * (1 - E) = 1 - E by rw [← g2, ← mul_assoc, g1, one_mul, g2])
  rw [h.mul, h.indicator_vec, map_sub, h.one_2, e2] at this
  linear_combination (norm := noncomm_ring) this - g2
variable (b : Commute J E) (eta2_over_eta3_cubed : g * (J * E) = J' * E * g) (matrix_right_inverse : k * E = k) (matrix_left_inverse : E * k = k) (c' : Commute J' k)
include b eta2_over_eta3_cubed matrix_right_inverse matrix_left_inverse c'
theorem b_jacobi_identity : Commute J (digit_weighted_with_piecewise_gamma ψ g * k * g) := by
  have i := mul_eq_one_comm.1 g1
  have s := mem_pow_mul_E h g1 g2 e2
  refine (IsUnit.of_mul_eq_one _ i).mul_left_cancel ?_
  have e1 : digit_weighted_with_piecewise_gamma ψ g * k = E * digit_weighted_with_piecewise_gamma ψ g * k := by rw [← one_mul E, ← g1, mul_assoc _ g, s, ← mul_assoc, mul_assoc _ g, i, mul_one, mul_assoc, matrix_left_inverse]
  linear_combination (norm := noncomm_ring) g * J * e1 * g + eta2_over_eta3_cubed * digit_weighted_with_piecewise_gamma ψ g * k * g + J' * E * i * k * g + J' * matrix_left_inverse * g - J' * matrix_right_inverse * g +
    c'.eq * E * g - k * eta2_over_eta3_cubed + k * g * b.eq + k * s * J + matrix_right_inverse * g * J - i * k * g * J
theorem commute_adjoin_element (p : analytic_path_structure ψ J) (c : Commute J k) {q N : ℕ} (triangular_action_conditions : 0 < N) (combine_tori : ∀ x ∈ Λ m, q • digit_weighted_with_piecewise_gamma ψ x ∈ Λ m) (eg : g = 1 + (q ^ 13 * N) • u)
    (hu : u ∈ Λ m) (hk : q • k ∈ Λ m) (l : 2 * (digit_weighted_with_piecewise_gamma ψ k * k).trace < q) : Commute k g := by
  have i := mul_eq_one_comm.1 g1
  have g_in_lam : g ∈ Λ m := eg ▸ add_mem (one_mem _) (nsmul_mem hu _)
  have := equiv_fixed_point_identity h p c (b_jacobi_identity h g1 g2 e2 b eta2_over_eta3_cubed matrix_right_inverse matrix_left_inverse c') (N := q ^ 9 * N) (by
    simp only [h.mul, h.indicator_vec, mul_assoc, trace_mul_comm (digit_weighted_with_piecewise_gamma ψ g), i, mul_one, ← mul_assoc g, one_mul])
    (?_ : _ = _ • -(q • digit_weighted_with_piecewise_gamma ψ (q • k) * (q • digit_weighted_with_piecewise_gamma ψ u * q • k * g + q • (q • k * u))))
    (neg_mem (mul_mem (combine_tori _ hk) (add_mem (mul_mem (mul_mem (combine_tori _ hu) hk) g_in_lam) (nsmul_mem (mul_mem hk hu) q))))
    (l.trans_le (Nat.cast_le.2 ((Nat.le_self_pow (by norm_num) q).trans (Nat.le_mul_of_pos_right _ triangular_action_conditions))))
  · simpa only [← mul_assoc, i, one_mul] using! (congrArg (g * ·) this).symm
  rw [congrArg (digit_weighted_with_piecewise_gamma ψ) eg, map_add, h.one_2, add_mul, add_mul, one_mul, congrArg (k * ·) eg]
  simp only [map_nsmul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm]
  module

end almost_complex_lattice_automorphic.centralizer_adjoin_approximation
