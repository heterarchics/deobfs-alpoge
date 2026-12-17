import Proofs.lattice_shift_uniform_bound
import Proofs.bounded_function_subalgebra
import Proofs.modular_form_growth_bounds
import Proofs.weighted_decomposition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt unit_product stability_inverse analytic_at_iff_subalgebra_membership)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property fiber_set_bounded_dependence_structure inner_product_of_Z_up)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V gamma_decomposition_galois_analytic_approximation)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {ψ : vec_2 D.n ℝ → ℂ} {k : ℕ} {x : vec_2 D.n ℝ} {Z Z' n : vec_2 D.n ℂ} {P : ℕ} {𝒲 : Submodule ℂ (vec_2 D.n ℂ)}
open almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open W (irreducibility_and_nonzero commutant_of_lie_element)

def implies_E (a : D.cone_data_approximation_admissibility) (j : Fin a.m) : vec_2 D.n ℂ := fun i => (a.N j i : ℂ)
def closure_transfer_across_spans (a : D.cone_data_approximation_admissibility) : Submodule ℂ (vec_2 D.n ℂ) := Submodule.span ℂ {Z | ∃ ω ∈ compose_single D.L ℂ, ∃ j, Z = ω *ᵥ implies_E a j}
variable (a : D.cone_data_approximation_admissibility)
theorem column_in_eigenspace (j : Fin a.m) : implies_E a j ∈ closure_transfer_across_spans a := Submodule.subset_span ⟨1, one_mem _, j, (one_mulVec _).symm⟩
theorem ad_orthogonality : Ab (closure_transfer_across_spans a) := by
  have ind : ∀ A B A' B' : sq_matrix D.n ℂ, (∀ ω ∈ compose_single D.L ℂ, ω * A = A * ω ∧ ω * A' = A' * ω) →
      (∀ j, A * ad D.L ℂ (implies_E a j) * B = A' * ad D.L ℂ (implies_E a j) * B') → ∀ Z ∈ closure_transfer_across_spans a, A * ad D.L ℂ Z * B = A' * ad D.L ℂ Z * B' :=
    fun A B A' B' c h Z m => by
      induction m using Submodule.span_induction with
      | mem Z m =>
        obtain ⟨ω, o, j, rfl⟩ := m
        rw [ad_embed_eq_mapMatrix o, ← mul_assoc A, ← mul_assoc A', ← (c ω o).1, ← (c ω o).2, mul_assoc ω, mul_assoc ω, mul_assoc ω, mul_assoc ω, h]
      | zero => rw [ad_zero_simultaneous_diagonalization_lie, mul_zero, zero_mul, mul_zero, zero_mul]
      | add _ _ _ _ i i' => rw [ad_additive_adjoint_structure_constants, mul_add, add_mul, mul_add, add_mul, i, i']
      | smul _ _ _ i => rw [ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, i]
  have c : ∀ {ω}, ω ∈ compose_single D.L ℂ → ∀ x, Commute ω (ad D.L ℂ x) := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1
  have e : ∀ j, ad D.L ℂ (implies_E a j) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun j => ad_int_cast_ring_hom_map ℂ _
  have i_two_ge_one : ∀ x, (∀ j, ad D.L ℂ x * ad D.L ℂ (implies_E a j) = ad D.L ℂ (implies_E a j) * ad D.L ℂ x) → ∀ Z ∈ closure_transfer_across_spans a,
      ad D.L ℂ Z * ad D.L ℂ x = ad D.L ℂ x * ad D.L ℂ Z := fun x h Z m => by
    simpa only [mul_one, one_mul] using ind 1 (ad D.L ℂ x) (ad D.L ℂ x) 1 (fun ω o => ⟨Commute.one_right ω, c o x⟩)
      (fun j => by rw [mul_one, one_mul, h]) Z m
  have i0 : ∀ A B : sq_matrix D.n ℂ, (∀ ω ∈ compose_single D.L ℂ, ω * A = A * ω) → (∀ j, A * ad D.L ℂ (implies_E a j) * B = 0) → ∀ Z ∈ closure_transfer_across_spans a,
      A * ad D.L ℂ Z * B = 0 := fun A B o h Z m =>
    (ind A B 0 0 (fun ω m => ⟨o ω m, Commute.zero_right ω⟩) (fun j => (h j).trans (mul_zero _).symm) Z m).trans (mul_zero _)
  refine fun Z m Z' m' => ⟨i_two_ge_one Z' (fun j => i_two_ge_one _ (fun i => ?_) Z' m') Z m, fun Z'' m'' => (mul_one _).symm.trans (i0 _ 1
    (fun ω o => (c o Z).mul_right (c o Z')) (fun l => (mul_one _).trans (i0 _ _ (fun ω o => c o Z) (fun j => ?_) Z' m')) Z'' m'')⟩
  · have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (a.N j) (a.N i)
    rw [(a.mapped_G_satisfies_condition j i i).1, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at this
    rw [e, e, ← map_mul, ← map_mul, this]
  · rw [mul_assoc, ← one_mul (ad D.L ℂ Z)]
    exact i0 1 _ (fun ω _ => Commute.one_right ω) (fun i => by
      rw [one_mul, ← mul_assoc, e, e, e, ← map_mul, ← map_mul, (a.mapped_G_satisfies_condition i j l).2, map_zero]) Z m
theorem integer_matrix_one (j : Fin a.m) (ζ : ℂ) : a.cone_vector (Pi.single j ζ) = ζ • implies_E a j := by
  rw [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rfl
theorem total_scale (j : Fin a.m) {ζ : ℂ} (h : 0 ≤ ζ.im) (i : Fin a.m) : 0 ≤ ((Pi.single j ζ : Fin a.m → ℂ) i).im := by
  rw [Pi.single_apply]; split_ifs; exacts [h, le_rfl]
theorem scaled_column_in_set_X (j : Fin a.m) (hx : x ∈ D.X) {ζ : ℂ} (h : 0 ≤ ζ.im) : base_change_data x (ζ • implies_E a j) := by
  rw [← integer_matrix_one]; exact a.pos _ (total_scale a j h) x hx
variable (ψ k P) in
def product_dimension_structure : Prop := ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, ψ (multiplicative_action_instance (γ ^ P) y) = D.twisted_determinant (integer_cast_bound_at_level D (γ ^ P)) y ^ k * ψ y
variable (cn : image_density_property)
include cn
theorem val_of_scaled_column_equals_psi (l : product_dimension_structure ψ k P) (j : Fin a.m) (hx : x ∈ D.X) (m : ℤ) : val ψ k x ((2 * (3 * P : ℕ) * m : ℂ) • implies_E a j) = ψ x := by
  obtain ⟨γ, g1, -, eta2_over_eta3_cubed⟩ := indicator_nnreal_module_map_teichmuller eventual_algebraicity_holds a 3 (Pi.single j m)
  rw [show (fun i => (2 * (3 : ℕ) * (Pi.single j m : Fin a.m → ℤ) i : ℂ)) = Pi.single j (2 * (3 : ℕ) * m : ℂ) from funext fun i => by
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp, integer_matrix_one] at eta2_over_eta3_cubed
  have e : ∀ P : ℕ, D.e2 ((2 * (3 * P : ℕ) * m : ℂ) • implies_E a j) = integer_cast_bound_at_level D (γ ^ P) := fun P => by
    induction P with
    | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_smul, e2_at_zero_is_one, pow_zero]; exact (gl_int_to_matrix_R_one (R := ℂ)).symm
    | succ P ih => rw [Nat.mul_succ, Nat.cast_add, mul_add, add_mul, add_smul, (ad_orthogonality a).add (Submodule.smul_mem _ _ (column_in_eigenspace a j))
        (Submodule.smul_mem _ _ (column_in_eigenspace a j)), ih, ← eta2_over_eta3_cubed, pow_succ, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.int_matrix_mul_compat_complex]
  have b := gamma_decomposition_galois_analytic_approximation (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (pow_mem g1 P))
  rw [val, e, trace_via_single_entries eventual_algebraicity_holds hx b.1 (b.2.2 x hx), l γ g1 x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ ((cn D).1 _ b.1 x hx _ (b.2.2 x hx)).1)]
variable (c : chart_data_structure D) (P0 : 0 < P) {k' : ℕ} {f g : vec_2 D.n ℝ → ℂ} (hψ : D.smooth_decay_condition ψ) (hf : f ∈ D.tempered_analytic_functions) (hg : g ∈ D.tempered_analytic_functions) (h_indep_pair_22 : product_dimension_structure ψ k P)
  (p_lifts_to_ring : product_dimension_structure f (k + k') P) (theta_log_map : product_dimension_structure g k' P) (e : ∀ y ∈ D.X, f y = ψ y * g y) (n0 : ∃ y ∈ D.X, g y ≠ 0)
include c P0 hψ hf hg h_indep_pair_22 p_lifts_to_ring theta_log_map e n0
theorem one_point_from_gamma (j : Fin a.m) : ∃ C : ℝ, 0 ≤ C ∧ equal_distance_configuration ψ k (implies_E a j) (2 * (3 * P : ℕ)) C := by
  have ms := fun ζ : ℂ => (closure_transfer_across_spans a).smul_mem ζ (column_in_eigenspace a j)
  have up : ∀ u w, D.smooth_decay_condition u → product_dimension_structure u w P → p_adic_field_data c.Ω (3 * P) fun q => val u w (c.pt q.2) (q.1 • implies_E a j) := fun u w h l ζ z v boolean_component_weight => by
    have hx := (c.bij.1 v boolean_component_weight).1
    have o := scaled_column_in_set_X a j hx z
    refine ⟨analytic_at_product_point cn h c (F := fun ζ : ℂ => ζ • implies_E a j) (analyticAt_id.smul analyticAt_const) (fun q => (ad_orthogonality a).gamma_in_level3_implies_L_property (ms q)) boolean_component_weight o, fun m => ?_⟩
    show val u w (c.pt v) ((2 * (3 * P : ℕ) * m + ζ) • implies_E a j) = val u w (c.pt v) (ζ • implies_E a j)
    rw [add_smul, (cocycle_property cn (ad_orthogonality a) hx (ms _) (ms _) o (scaled_column_in_set_X a j (inverse_branch_satisfies_equation o).1 (by simp))).2, val_of_scaled_column_equals_psi a cn l j (inverse_branch_satisfies_equation o).1]
    rfl
  have eqv_scaling : ∀ u w, u ∈ D.tempered_analytic_functions → diophantine_approximation_condition_form_preservation_diophantine c.Ω fun q => val u w (c.pt q.2) (q.1 • implies_E a j) := fun u w h v boolean_component_weight => by
    obtain ⟨C, b, C0, hC⟩ := grow_function eventual_algebraicity_holds a cn h w (‖c.pt v‖ + 1)
    refine ⟨C, b, C0, ?_⟩
    filter_upwards [c.op.1.mem_nhds boolean_component_weight, (c.analytic.1 v boolean_component_weight).continuousAt.tendsto.norm.eventually_le_const (lt_add_one _)] with v' m1 double_poly_map ζ z
    have := hC _ (c.bij.1 v' m1).1 double_poly_map _ _ (total_scale a j z) (by rw [integer_matrix_one]; exact inverse_branch_satisfies_equation (scaled_column_in_set_X a j (c.bij.1 v' m1).1 z) :
      D.structure_morphism_data _ _ (inverse_branch_def (c.pt v') (D.e2 (ζ • implies_E a j))))
    rwa [integer_matrix_one, Pi.norm_single] at this
  obtain ⟨y, hy, n1⟩ := n0
  obtain ⟨C, C0, hC⟩ := approximation_by_tau (mul_pos three_pos P0) c.op.1 c.op.2.1.isPreconnected (up ψ k hψ h_indep_pair_22) (up f _ hf.1 p_lifts_to_ring) (up g _ hg.1 theta_log_map)
    (eqv_scaling f _ hf) (eqv_scaling g _ hg) (fun ζ z v boolean_component_weight => by
      simp only [val]
      rw [e _ (inverse_branch_satisfies_equation (scaled_column_in_set_X a j (c.bij.1 v boolean_component_weight).1 z)).1, pow_add, mul_div_mul_comm]) (c.bij.2 y hy).1 (by
      have := val_of_scaled_column_equals_psi a cn theta_log_map j hy 0
      rw [Int.cast_zero, mul_zero] at this
      show val g k' (c.pt (c.cd y)) ((0 : ℂ) • implies_E a j) ≠ 0
      rwa [(c.bij.2 y hy).2.1, this])
  refine ⟨C, C0, fun x hx ζ z => scaled_column_in_set_X a j hx z, fun x hx m => ?_, fun x hx => ?_⟩
  · rw [← val_of_scaled_column_equals_psi a cn h_indep_pair_22 j hx m, ofReal_mul, ofReal_mul, ofReal_natCast, ofReal_intCast, ofReal_ofNat]
  · have := hC _ (c.bij.2 x hx).1
    simp only [(c.bij.2 x hx).2.1] at this
    exact this

theorem uniform_bound_product_norm (s : irreducibility_and_nonzero D) (b : growth_param_conditions D) (to_onnf_abbrev : H.growth_data_exponential_sum_lattice_energy a) : ∃ S : ℝ, ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.cone_vector fun j => I * t j)‖ ≤ S := by
  choose C C0 d using one_point_from_gamma a cn c P0 hψ hf hg h_indep_pair_22 p_lifts_to_ring theta_log_map e n0
  replace d := fun j => (d j).mono (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have C1 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  generalize ∑ j, C j = A at d C1
  obtain ⟨V, hV⟩ : ∃ V, V = AddSubmonoid.closure {Z | ∃ r : ℝ, ∃ ω ∈ commutant_of_lie_element D, ∃ j, Z = (r : ℂ) • (map_ofReal_formula ω *ᵥ implies_E a j)} := ⟨_, rfl⟩
  have w : ∀ s ∈ V, s ∈ closure_transfer_across_spans a := hV ▸ (AddSubmonoid.closure_le (S := (closure_transfer_across_spans a).toAddSubmonoid)).2 (by
    rintro _ ⟨r, ω, o, j, rfl⟩
    exact (closure_transfer_across_spans a).smul_mem _ (Submodule.subset_span ⟨_, rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 o), j, rfl⟩))
  have height_bind_le : ∀ δ : ℝ, 0 < δ → ∃ (ι : Type) (_ : Fintype ι) (v : ι → vec_2 D.n ℂ),
      (∀ i, equal_distance_configuration ψ k (v i) (2 * (3 * P : ℕ)) A ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ V) ∧ (∀ s ∈ V, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i) ∧
      ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i ≤ δ * ∑ j, t j ∧
        ∑ i, (I * τ i) • v i = a.cone_vector fun j => I * t j := fun δ δ0 => by
    obtain ⟨ι, _, γ, η, q, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := approximate_decomposition_existence s b to_onnf_abbrev P0 δ0
    have cast : ∀ (B : sq_matrix D.n ℚ) j, map_ofReal_formula B *ᵥ implies_E a j = fun i => ((B *ᵥ cast_vec_int_to_rat (a.N j)) i : ℂ) := fun B j => funext fun i => by
      simp [map_ofReal_formula, implies_E, cast_vec_int_to_rat, mulVec, dotProduct]
    have lin : ∀ (r : ι → ℚ) (t : Fin a.m → ℝ), ∑ p : ι × Fin a.m, ((r p.1 * t p.2 : ℝ) : ℂ) • (map_ofReal_formula (η p.1) *ᵥ implies_E a p.2) =
        ∑ j, (t j : ℂ) • (map_ofReal_formula (∑ i, r i • η i) *ᵥ implies_E a j) := fun r t => by
      have : map_ofReal_formula (∑ i, r i • η i) = ∑ i, (r i : ℂ) • map_ofReal_formula (η i) := Matrix.ext fun _ _ => by simp [map_ofReal_formula, Matrix.sum_apply]
      simp only [this, Fintype.sum_prod_type_right, sum_mulVec, smul_mulVec, Finset.smul_sum, smul_smul, ofReal_mul, ofReal_ratCast,
        mul_comm]
    refine ⟨ι × Fin a.m, inferInstance, fun p => map_ofReal_formula (η p.1) *ᵥ implies_E a p.2, fun p => ⟨?_, fun r => hV ▸ AddSubmonoid.subset_closure
      ⟨r, _, (u1 p.1).2.2.1, _, rfl⟩⟩, fun s hs => ?_, fun t t0 => ⟨fun p => q p.1 * t p.2, fun p => mul_nonneg
        (Rat.cast_nonneg.2 (u1 p.1).2.1) (t0 p.2), ?_, ?_⟩⟩
    · have := (d p.2).conj cn (ad_orthogonality a) (column_in_eigenspace a _) (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (pow_mem (u1 p.1).1 P)) (h_indep_pair_22 _ (u1 p.1).1)
      rwa [show integer_cast_bound_at_level D (γ p.1 ^ P) = map_ofReal_formula (int_vec_to_rat (γ p.1 ^ P)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, cast, (u1 p.1).2.2.2,
        ← cast] at this
    · rw [hV] at hs
      induction hs using AddSubmonoid.closure_induction with
      | mem _ m =>
        obtain ⟨r, ω, o, j, rfl⟩ := m
        obtain ⟨r', rfl⟩ := u4 ω o
        refine ⟨_, Eq.trans ?_ (lin r' (Pi.single j r)).symm⟩
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ofReal_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i i' =>
        obtain ⟨r, rfl⟩ := i
        obtain ⟨r', rfl⟩ := i'
        exact ⟨r + r', by simp only [Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]⟩
    · rw [Fintype.sum_prod_type' fun i j => (q i : ℝ) * t j, ← Finset.sum_mul_sum]
      exact mul_le_mul_of_nonneg_right double_submodule_via_product (Finset.sum_nonneg fun j _ => t0 j)
    · simp only [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, mul_smul I, ← Finset.smul_sum]
      rw [lin, triple_product_of_t_minus_one_is_zero, show map_ofReal_formula (1 : sq_matrix D.n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one]
      simp only [one_mulVec]
      rfl
  obtain ⟨ι, _, v, v1, v2, -⟩ := height_bind_le 1 one_pos
  obtain ⟨S, hS⟩ := lift_to_extended_index cn (ad_orthogonality a) w v1 hψ c (by positivity) v2 a.annihilator_is_zero
  refine ⟨S, fun x hx t t0 => ge_of_tendsto (f := fun δ : ℝ => Real.exp (A * (δ * ∑ j, t j)) * S) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) 0 S (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ δ0 => ?_)⟩
  obtain ⟨ι, _, v, v1, -, v3⟩ := height_bind_le δ δ0
  obtain ⟨τ, h_intro_56, sc_inv_lam_pow_le_one, h_tau_pow⟩ := v3 t t0
  have := ((hS x hx).height_sum_le_bounded_arithmetic_instances_3 cn (ad_orthogonality a) w v1 (a.annihilator_is_zero.2 hx) h_intro_56 Finset.univ 0 (zero_mem _)).2
  rw [zero_add, h_tau_pow] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left sc_inv_lam_pow_le_one C1))
    ((norm_nonneg _).trans (hS x hx 0 (zero_mem _)).2))

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
