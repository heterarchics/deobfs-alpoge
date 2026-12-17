import Proofs.orbit_decomposition_hypotheses
import Proofs.subspace_bilinear_bounds
import Proofs.bounded_integer_solution

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.H.lie_submodule_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.L automorphic_transfer_framework.augmented_filter_structure Matrix
open almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure (vec_concat matrix_sum_linear_map sumElimReindex_surjective block_diag_int_cast)
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result (mono lift_equiv)
open almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups (threshold_count good_config_implies_basis coord_int_to_rat intEmbed_injective)
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure iterate_99 bounded_integral_element_bounded_integrality)
open matrix_quadratic_form_bounds (matrix_over fin_g_coproduct omega_is_good compatible_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r R : ℕ} {B : augmented_filter_structure g} {F : ℕ → ℕ}

theorem inverse_right_mul_eq_one {n : ℕ} (γ : gl_int n) (U : nat_le_mul_class n) : (U.map (int_vec_to_rat γ).mulVecLin).map (int_vec_to_rat γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem inj {n : ℕ} (γ : gl_int n) : Function.Injective (int_vec_to_rat γ).mulVecLin := LinearMap.ker_eq_bot.1
  ((inverse_right_mul_eq_one γ _).symm.trans (by rw [LinearMap.le_ker_iff_map.1 le_rfl, Submodule.map_bot]))

theorem lie_submodule_span_bound {G : ℕ} (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative G) {𝔩 coset_elem : matrix_quadratic_form_bounds.Lie G} (c : compatible_data (omega_is_good γ.1) 𝔩 coset_elem) (h : 𝔩.toSubmodule ≤ Submodule.span ℚ
    {A ∈ 𝔩 | ∃ C : matrix_over G ℤ, (∀ i j, |C i j| ≤ R) ∧ omega_is_good C = omega_is_good γ.1 * A * omega_is_good γ⁻¹.1}) :
    coset_elem.toSubmodule ≤ Submodule.span ℚ {A ∈ coset_elem | ∃ C : matrix_over G ℤ, (∀ i j, |C i j| ≤ R) ∧ A = omega_is_good C} := fun A hA => by
  have e : omega_is_good γ.1 * omega_is_good γ⁻¹.1 = 1 := by
    rw [← theta_series_lie_algebra.int_to_rat_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have h1 := h ((theta_series_lie_algebra.divisibility_symmetry γ c A).1 hA)
  rw [← theta_series_lie_algebra.norm_inv_unit, inv_inv] at h1
  have e' : A = omega_is_good γ.1 * (omega_is_good γ⁻¹.1 * A * omega_is_good γ.1) * omega_is_good γ⁻¹.1 := by
    simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [e']
  generalize omega_is_good γ⁻¹.1 * A * omega_is_good γ.1 = X at h1
  induction h1 using Submodule.span_induction with
  | mem X h =>
    obtain ⟨h1, C, c1, c2⟩ := h
    exact Submodule.subset_span ⟨by rw [theta_series_lie_algebra.norm_inv_unit]; exact (c X).1 h1, C, c1, c2.symm⟩
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul t X _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ t hx

theorem rational_num_bound {n : ℕ} (f_preserves_bound : growth_param_conditions R) (hg : g ≤ R) (hn : n ≤ R) : n.factorial * ((g + g) * (g + g) * (R * R)) ^ n ≤ A 9 R :=
  have a := fast_growing_bounds_algebraic.gl_scaling_invariance.ad (j := 0) f_preserves_bound hg hg
  fast_growing_bounds_algebraic.gl_scaling_invariance.up (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (j := 4) f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer hn)) (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound a a)
    (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer hn)))

theorem lie_algebra_bound_result (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (s : basis_good_condition B R) (l : g ≤ R) {𝔩 : matrix_quadratic_form_bounds.Lie (g + r)} (p : ∀ A ∈ 𝔩, theta_series_lie_algebra.is_block_upper_triangular A)
    (h : 𝔩.toSubmodule ≤ Submodule.span ℚ {A ∈ 𝔩 | ∃ C : matrix_over (g + r) ℤ, (∀ i j, |C i j| ≤ R) ∧ A = omega_is_good C}) :
    transfer_structure_congruence.bounded_rational_submodule (p_is_unit B 𝔩) (A 9 R) := by
  obtain ⟨b, ρ, m⟩ := good_config_implies_basis B.pi_single_one_degree_bound
  intro w hw
  obtain ⟨C, c1, c2⟩ := (mem_project_lie_iff_image a p).1 hw
  have abs_le_one_cases := h c1
  have k : theta_series_lie_algebra.submatrix_top_left_sum_type C ∈ (Submodule.span ℚ {x ∈ p_is_unit B 𝔩 | ∃ a, x = cast_vec_int_to_rat a ∧ ∀ i, |a i| ≤ (A 9 R : ℕ)}).map B.ρ := by
    clear c1 c2
    induction abs_le_one_cases using Submodule.span_induction with
    | mem C h =>
      obtain ⟨h1, Z, integer_matrix_one, rfl⟩ := h
      obtain ⟨u, hu⟩ := (B.pi_single_one_degree_bound.2.1 _).1 (implies_projection a (p _ h1))
      obtain ⟨t, rfl⟩ := (B.pi_single_one_degree_bound.2.2.1 u).2 ⟨theta_series_lie_algebra.submatrix_top_left_sum_type Z, hu⟩
      refine ⟨_, Submodule.subset_span ⟨(mem_project_lie_iff_image a p).2 ⟨_, h1, hu.symm⟩, t, rfl, fun j => ?_⟩, hu⟩
      have e : threshold_count ℤ b t = theta_series_lie_algebra.submatrix_top_left_sum_type Z := intEmbed_injective (by rw [coord_int_to_rat, ← ρ]; exact hu)
      have q (t : vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n ℤ) (p : fin_g_coproduct g × fin_g_coproduct g) : (of (fun (p : fin_g_coproduct g × fin_g_coproduct g) j => b j p.1 p.2) *ᵥ t) p = threshold_count ℤ b t p.1 p.2 :=
        (Finset.sum_congr rfl fun j _ => mul_comm (b j p.1 p.2) (t j)).trans (T.bilinear_form_as_sum b t p.1 p.2).symm
      refine (T.axiom_of_nonvanishing_instance (X := R) (M := of fun (p : fin_g_coproduct g × fin_g_coproduct g) j => b j p.1 p.2) (fun t z => m.inj ((Matrix.ext fun p p' =>
        (q t (p, p')).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => T.basis_entry_bound s ρ j p.1 p.2)
        (fun p => by rw [q, e]; exact integer_matrix_one _ _) j).trans (Int.ofNat_le.2 ?_)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      exact rational_num_bound s.1.1 l s.2.1.2.1.1
    | zero => exact zero_mem _
    | add X Y _ _ hx hy => exact add_mem hx hy
    | smul t X _ hx => exact Submodule.smul_mem _ t hx
  obtain ⟨w', h1, h2⟩ := k
  exact B.pi_single_one_degree_bound.1 (h2.trans c2) ▸ h1

theorem property_preserved_under_inl_embedding {D D' E : data_bundle_almost_complex_lattice_automorphic} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {V : nat_le_mul_class D.n} {X : ℕ} (o : 1 ≤ X) (h : transfer_structure_congruence.bounded_rational_submodule V X) :
    transfer_structure_congruence.bounded_rational_submodule (make_tuple (e ∘ .inl) V) X := fun z u => by
  obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e z
  have m : ∀ a b, vec_concat e a b ∈ make_tuple (e ∘ .inl) V ↔ a ∈ V := fun a b => by
    show transfer_structure_congruence.probability_x e a b ∘ (e ∘ .inl) ∈ V ↔ _
    rw [projection_recovery]
  let W := (Submodule.span ℚ {x ∈ make_tuple (e ∘ .inl) V | ∃ a, x = cast_vec_int_to_rat a ∧ ∀ i, |a i| ≤ X}).comap (matrix_sum_linear_map ℚ e)
  have k : ∀ (a : vec_2 D.n ℤ) (b : vec_2 D'.n ℤ), cast_vec_int_to_rat a ∈ V → (∀ i, |a i| ≤ X) → (∀ i, |b i| ≤ X) → (cast_vec_int_to_rat a, cast_vec_int_to_rat b) ∈ W :=
    fun a b matrix_right_inverse matrix_left_inverse unit_shift_lemma => Submodule.subset_span ⟨(m _ _).2 matrix_right_inverse, vec_concat e a b, by rw [block_diag_int_cast]; rfl, (T.pred_sum_equiv_iff (|·| ≤ (X : ℤ))).2 ⟨matrix_left_inverse, unit_shift_lemma⟩⟩
  have z0 : ∀ n, cast_vec_int_to_rat (0 : vec_2 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
  have matrix_right_inverse : (a, 0) ∈ W := lift_equiv (W := W.comap (LinearMap.inl ℚ _ _)) h (fun a p r => by
    have := k a 0 p r (by simp)
    rw [z0] at this
    exact this) ((m _ _).1 u)
  have unit_shift_lemma : (0, b) ∈ W := (Submodule.span_le (p := W.comap (LinearMap.inr ℚ _ _))).2 (by
    rintro _ ⟨i, rfl⟩
    have := k 0 (Pi.single i 1) (by simp [z0]) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o])
    rw [z0, show cast_vec_int_to_rat (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [cast_vec_int_to_rat, Pi.single_apply]] at this
    simpa using this) ((Pi.basisFun ℚ _).mem_span b)
  have := add_mem matrix_right_inverse unit_shift_lemma
  simp only [Prod.mk_add_mk, add_zero, zero_add] at this
  exact this

theorem intersection_bound_from_individual_bounds (x : full_theorem_hypotheses) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (g : fast_growing_structure F) (re : fast_growing_bounds_algebraic.self_referential_property F) {E : data_bundle_almost_complex_lattice_automorphic} (s : bounded_integral_element_bounded_integrality E R) {U V : nat_le_mul_class E.n} {y} (n : E.compatible_tau_lie U y)
    (n' : E.compatible_tau_lie V y) {N N' : ℕ} (d : E.valuation_divisibility_property_bounded_integer_matrix_constructions U N) (d' : E.valuation_divisibility_property_bounded_integer_matrix_constructions V N') (l : N ≤ F^[5] R) (l' : N' ≤ F^[5] R) :
    ∃ m ≤ F^[7 + 1] R, E.valuation_divisibility_property_bounded_integer_matrix_constructions (U ⊓ V) m := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have property_N := (((x.lv E 3).1 γ).1 hγ).1
  have b : growth_param_conditions (F^[5] R) := le_trans s.1 (iterate_F_monotone_diophantine_approximation_bounds_8 g (Nat.zero_le 5) R)
  have k : ∀ U N, E.compatible_tau_lie U y → E.valuation_divisibility_property_bounded_integer_matrix_constructions U N → N ≤ F^[5] R → transfer_structure_congruence.bounded_rational_submodule (U.map (int_vec_to_rat γ).mulVecLin) (F^[6] R) := fun U N n d l => by
    have n' := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank property_N n).1
    obtain ⟨v, boolean_component_weight⟩ := ((x.le_H_plus_one_times_pi E _ _ n').2.1 N).1 (bounded_lattice_approximation.map_preserves_dependence property_N d)
    have v0 : F (F R) * N ^ 2 ≤ F^[6] R := polynomial_analytic_approximation.approx_star g s.1 (j := 5) (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step b (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (iterate_F_monotone_diophantine_approximation_bounds_8 g (m := 2) (by decide) R))
      (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) b l (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide))))
    exact transfer_structure_congruence.bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 boolean_component_weight n' fun i => Submodule.subset_span ⟨(boolean_component_weight.2 _).1, _, rfl, fun j => by
      rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
      exact ((re E _ (polynomial_analytic_approximation.monotone_in_rank_bound s (F_strictly_exceeds_identity g R).le)).2.1 _ _ N v r n' boolean_component_weight j i).trans (by exact_mod_cast v0)⟩
  have s1 := ((polynomial_analytic_approximation.subspace_rank_closure submatrix_2 g s (j := 6) (by decide) (k U N n d l)).2 _ (k V N' n' d' l')).1
  obtain ⟨m, m1, double_poly_map⟩ := (polynomial_analytic_approximation.subspace_rank_closure submatrix_2 g s (j := 7) (by decide) s1).1 _ (inter_simultaneous_diagonalization_lie (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank property_N n).1 (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank property_N n').1)
  refine ⟨m, m1, ?_⟩
  have := bounded_lattice_approximation.map_preserves_dependence (((x.lv E 3).1 _).1 (inv_mem hγ)).1 double_poly_map
  rwa [← Submodule.map_inf _ (inj γ), inverse_right_mul_eq_one] at this

theorem meet_action_commutes_with_map (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (tr : local_contractibility) {γ} (i : theta_series_lie_algebra.fixes_low_vectors γ) {x : B.P r} (m : x ∈ B.X r) {𝔩 coset_elem} (n : theta_series_lie_algebra.compatible_tau_lie 𝔩 x.1) (c : compatible_data (omega_is_good γ.1) 𝔩 coset_elem) :
    theta_series_lie_algebra.product_height (coset_elem ⊓ q_nonneg g r) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 x.1) = theta_series_lie_algebra.product_height (𝔩 ⊓ q_nonneg g r) x.1 := by
  obtain ⟨η, -, -, -, h⟩ := (tr g r B).1 γ i 1 (one_mem _)
  obtain ⟨l', c', e, -, h⟩ := h (𝔩, ⊥)
  obtain ⟨n', -, -, h, -⟩ := h x ⟨n, trivial_submodule_point_properties (maps_into_E_X m)⟩
  obtain rfl : coset_elem = l'.1 := LieSubalgebra.ext _ _ fun A => (theta_series_lie_algebra.divisibility_symmetry γ c A).trans (theta_series_lie_algebra.divisibility_symmetry γ c' A).symm
  have e : l'.2 = ⊥ := e.trans (Submodule.map_bot _)
  rw [rank_formula_two_times_dim a n'.1.2.1, rank_formula_two_times_dim a (l := (𝔩, ⊥)) n.2.1] at h
  simp only [p_lifts_to_ring, e, bot_inf_eq, bot_eq_zero_coproduct_maps_and_lie_subalgebra_structure, add_zero] at h
  exact h

theorem image_in_range_of_map (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (d : submodule_correspondence_property) {l : B.L r} {x} (h : good_sequence_properties l x) : B.shifted_value x ∈ real_span_lie (p_lifts_to_ring l) := by
  refine real_span_inf.ge ⟨h.2.2.2, mem_comap_iff_comp.2 ?_⟩
  have s : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds (⊥ : theta_series_lie_algebra.Sub r) := fun S u => by rw [(Submodule.mem_bot _).1 u]; exact isSymm_zero
  have k : theta_series_lie_algebra.combined_lie_algebra ⊥ x.1 ≤ l.1 := sup_le (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ h.1.1).2.1 _ h.1.2.2) (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot _).1 u]
    simp))
  rw [compose_inl_eq_pi]
  exact real_span_mono.2 ((section_eq_pi a d s h.1.1).ge.trans (monotone_coproduct_maps_and_lie_subalgebra_structure_3 k)) (projection_satisfies_relation (pi_in_X h.1.1)).2.2

theorem existence_of_delta_theta_evaluation_matrix_construction (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) (tr : local_contractibility) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) : h_extension_hypothesis := fun F to_onnf_abbrev re g r B R l x s shifted_finsupp_construction ad sz => by
  obtain ⟨⟨γ₀, i₀, sp⟩, N, height_bound_implications, N2⟩ := sz
  have n : compatible_tau_lie l x := ⟨ad.1.top_divides_y0 a.l, strong_implies_weak_condition ad.2⟩
  have m : x ∈ B.X r := membership_X_r_iff ad.1.1 ad.2.1
  obtain ⟨h_complexity_nn, property_N, -, t1, t2⟩ := (tr g r B).1 γ₀ i₀ 1 (one_mem _)
  obtain ⟨l', c, e, -, t2⟩ := t2 l
  obtain ⟨n', mem_A_j_div_mem_A_j, w', md', -⟩ := t2 x n
  have epsilon_closure_mem : almost_complex_lattice_automorphic.preserves_structure B.E.L B.E.y₀ h_complexity_nn⁻¹ :=
    (((y.lv B.E 1).1 _).1 (inv_mem (((y.lv B.E 1).1 _).2 ⟨property_N, fun i j => by simp⟩))).1
  obtain ⟨f1, f2, -⟩ := E_fiber_correspondence a d n'
  have fx : ∀ z ∈ B.X r, multiplicative_action_instance h_complexity_nn⁻¹ (B.shifted_value (map_submodule_by_linear γ₀ 1 z)) = B.shifted_value z := fun z u => by rw [(t1 z u).2, polynomial_analytic_approximation.inverse_map_roundtrip]
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := bounded_lattice_approximation.transpose_2 y.lv y.action_preserves_subspace_and_rank epsilon_closure_mem f1
  have u4 := bounded_lattice_approximation.span_membership_under_map (γ := h_complexity_nn⁻¹) (image_in_range_of_map a d (mem_A_j_div_mem_A_j ad))
  rw [fx x m] at u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero u4
  have ul : (p_lifts_to_ring l').map (int_vec_to_rat h_complexity_nn⁻¹).mulVecLin ≤ l.2 := (Submodule.map_mono (inf_le_left.trans e.le)).trans (inverse_right_mul_eq_one h_complexity_nn _).le
  have property_embedding_monotone_in_R := s.2.2.1
  have approx_norm := (left_inclusion_is_embedding B.prod_card_bound).top_divides_y0 n'.2.1 (V := p_is_unit B l'.1) (by rw [compose_inl_eq_pi]; exact (split_pi_fiber a d n'.1).1)
  obtain ⟨N', good_point_struct, M2⟩ := (polynomial_analytic_approximation.subspace_rank_closure submatrix_2 to_onnf_abbrev property_embedding_monotone_in_R le_rfl (property_preserved_under_inl_embedding B.e (le_trans (by decide) (le_trans property_embedding_monotone_in_R.1 (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (Nat.zero_le 4) R)))
    (mono (lie_algebra_bound_result a s (Nat.le_of_add_right_le shifted_finsupp_construction) n'.1.2.1 (lie_submodule_span_bound γ₀ c sp)) ((to_onnf_abbrev.le R).trans (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 1) (by decide) R))))).1 _ approx_norm
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := intersection_bound_from_individual_bounds y submatrix_2 to_onnf_abbrev re property_embedding_monotone_in_R n'.2 approx_norm (e ▸ bounded_lattice_approximation.map_preserves_dependence property_N N2) M2 (height_bound_implications.trans (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (Nat.zero_le 5) R)) good_point_struct
  refine ⟨(p_lifts_to_ring l').map (int_vec_to_rat h_complexity_nn⁻¹).mulVecLin, ⟨ad.1, u1.1, u1.2.1, u4⟩, Set.ext fun z => ⟨fun h => ⟨h.1, lie_ideal_kernel_subset ul h.2⟩, fun h => ⟨h.1,
    double_submodule_via_product.le ⟨_, f2 _ (w'.le ⟨z, h, rfl⟩), fx z (membership_X_r_iff h.1.1 h.2.1)⟩⟩⟩,
    ⟨k, matrix_right_inverse.trans (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (n := 99) (by decide) R), bounded_lattice_approximation.map_preserves_dependence epsilon_closure_mem matrix_left_inverse⟩, fun γ i η o z matrix_int_cast integer_matrix_one total_scale => ?_⟩
  obtain ⟨𝔩, c₁⟩ := theta_series_lie_algebra.exists_equivariant_conjugate a.G γ l.1
  obtain ⟨p1, -, p2, -⟩ := (theta_series_lie_algebra.approx_trace_zero a.G a.l i c₁).2.2 x.1 m.1
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := bounded_lattice_approximation.transpose_2 y.lv y.action_preserves_subspace_and_rank (((y.lv B.E 3).1 η).1 o).1 u1
  rw [p2] at integer_matrix_one ⊢
  rw [pm_identity] at total_scale ⊢
  obtain ⟨r1, r2, -⟩ := (a.l.orbit_topology g r _ _ (p1 n.1)).2.1 _ integer_matrix_one
  obtain ⟨minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := (y.galois_gl_finite_fiber_3 _ _ _ q_bracket_bound).1 _ total_scale
  refine ⟨(𝔩, _), ⟨r1, minimum_exponential_sum_implies_zero_derivative⟩, ?_, Set.ext fun w => ?_⟩
  · rw [rank_formula_two_times_dim a (l := (𝔩, _)) r1.2.1, ← md', rank_formula_two_times_dim a n'.1.2.1]
    exact add_le_add ((constant_on_fiber_coproduct_maps_and_lie_subalgebra_structure a (p1 n.1) integer_matrix_one).trans ((meet_action_commutes_with_map a tr i m n.1 c₁).trans (meet_action_commutes_with_map a tr i₀ m n.1 c).symm)).le
      ((lie_ideal_monotone inf_le_left).trans (fin24_to_fin4_integer_table.trans (ev_negation_identity.trans triple_product_of_t_minus_one_is_zero)).le)
  · have etale_lifting_2 := bounded_lattice_approximation.equivalence_of_members (D := B.E) total_scale.2
    exact ⟨fun h => ⟨membership_X_r_iff h.1.1 h.2.1, r2.le h.1, etale_lifting_2.le h.2⟩, fun h => ⟨r2.ge h.2.1, etale_lifting_2.ge h.2.2⟩⟩
end diophantine_approximation_bounds_7.H.lie_submodule_bounds
