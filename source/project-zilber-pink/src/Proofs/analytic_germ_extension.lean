import Proofs.analytic_inverse_twist
import Proofs.germ_extension_topology

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.Ab
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open MvPolynomial (eval isHomogeneous_one isHomogeneous_zero)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (over_matrix_identity : jet_bundle_axioms) {d : compatible_data D} {ι : Type}

theorem analytic_product_vanishing {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → E → ℂ} {v : E} (a : ∀ i, AnalyticAt ℂ (F i) v)
    (s : Finset ι) (h : ∀ᶠ w in 𝓝 v, ∏ i ∈ s, F i w = 0) : ∃ i, F i =ᶠ[𝓝 v] 0 := by
  induction s using Finset.cons_induction with
  | empty => exact (one_ne_zero h.self_of_nhds).elim
  | cons i s m ih =>
    simp only [Finset.prod_cons] at h
    exact (affine_set (a i) (Finset.analyticAt_fun_prod s fun i _ => a i) h).elim (⟨i, ·⟩) ih
theorem perturbation_weight {S : Set (vec_2 D.n ℝ)} (o : growth_bound_structure D S) {x : vec_2 D.n ℝ} (h : x ∈ S) : 𝓝[S] x = 𝓝[D.X] x :=
  le_antisymm (nhdsWithin_mono _ fun z e => (o z e).1) (nhdsWithin_le_of_mem (o x h).2)
theorem locally_path_connected_space (c : group_action_analytic_solution.chart_data_structure D) {S : Set (vec_2 D.n ℝ)} (o : growth_bound_structure D S) : LocallyPathConnectedSpace S :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (f := fun x : S => c.cd x) (c.analytic.2.mono fun z e => (o z e).1).restrict
    (fun x z e => Subtype.ext ((c.bij.2 _ (o x x.2).1).2.1.symm.trans ((congrArg c.pt e).trans (c.bij.2 _ (o z z.2).1).2.1)))
    (.of_nhds_le fun x W m => (((eigenvalue_iff_charpoly_root c (o x x.2).1).1 (perturbation_weight o x.2 ▸ (aeval_sub_2 x (p := fun z => c.cd z ∈ W)).2 m)).and
      (c.op.1.eventually_mem (c.bij.2 _ (o x x.2).1).1)).mono fun v e => (c.bij.1 v e.2).2 ▸ e.1)).locallyPathConnectedSpace

include over_matrix_identity
theorem integral_prod_bound {k : ι → ℕ} {f f' : ι → function_fin_to_complex D} (h : ∀ i, K.J d (k i) (f i) (f' i)) (s : Finset ι) :
    K.J d (∑ i ∈ s, k i) (fun y => ∏ i ∈ s, f i y) fun y => ∏ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_one, mul_zero, Finset.sum_empty, Finset.prod_empty] using
      (over_matrix_identity D K d).2.2.2.2.1 Empty 0 0 0 0 1 (fun i => i.elim) (isHomogeneous_one _ _)
  | cons i s m ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (((over_matrix_identity D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).1
theorem sum_judgment_rule {k : ℕ} {f f' : ι → function_fin_to_complex D} (h : ∀ i, K.J d k (f i) (f' i)) (s : Finset ι) :
    K.J d k (fun y => ∑ i ∈ s, f i y) fun y => ∑ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_zero, one_mul, Finset.sum_empty] using
      (over_matrix_identity D K d).2.2.2.2.1 Empty 1 k 0 0 0 (fun i => i.elim) (isHomogeneous_zero _ _ _)
  | cons i s m ih =>
    have := (((over_matrix_identity D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).2 rfl
    rw [map_one, one_smul, one_smul] at this
    simp only [Finset.sum_cons]
    exact this

omit over_matrix_identity in
theorem zmod_char_group_homomorphism (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) [Fintype ι] {k : ι → ℕ} {f : ι → function_fin_to_complex D} (h : ∀ i, finite_generation_bound D (k i) (f i)) :
    ∃ (B : Type) (_ : Fintype B) (ρ : B → gl_int D.n), (∀ b, ρ b ∈ D.tag_of 3 ∧ ∀ i, finite_generation_bound D (k i) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k i) (f i))) ∧
      (∀ γ ∈ D.tag_of 3, ∃ b, ∀ i, ∀ y ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k i) (f i) y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k i) (f i) y) ∧
      (∀ b b', (∀ i, ∀ y ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k i) (f i) y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b') (k i) (f i) y) → b = b') ∧
      ∀ w : B ⊕ B → ι, D.symplectic_change_of_basis 3 (∑ t, k (w t)) fun y => ∑ b, ∏ t, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k (w t)) (f (w t)) y := by
  let Ψ := fun γ i (y : D.X) => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k i) (f i) y
  have proper_subgroup_existence : (Ψ '' D.tag_of 3).Finite := (Set.Finite.pi' fun i => (h i).2).subset (by rintro _ ⟨γ, a, rfl⟩ i; exact ⟨γ, a, rfl⟩)
  have := proper_subgroup_existence.fintype
  choose ρ product_triple_le rho_eq_s_on_G2 using fun b : Ψ '' D.tag_of 3 => b.2
  have product_height := fun b i => ((property_B_monotone_in_R D).2.2 _ (k i) _ (membership_implies_condition (product_triple_le b))).1 (h i).1
  have c1 : ∀ γ ∈ D.tag_of 3, ∃ b, ∀ i, ∀ y ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k i) (f i) y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k i) (f i) y := fun γ a =>
    ⟨⟨_, γ, a, rfl⟩, fun i y hy => (congrFun (congrFun (rho_eq_s_on_G2 ⟨_, γ, a, rfl⟩) i) ⟨y, hy⟩).symm⟩
  have c2 : ∀ b b', (∀ i, ∀ y ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k i) (f i) y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b') (k i) (f i) y) → b = b' := fun b b' e =>
    Subtype.ext ((rho_eq_s_on_G2 b).symm.trans ((funext fun i => funext fun y : D.X => e i y y.2).trans (rho_eq_s_on_G2 b')))
  refine ⟨_, this, ρ, fun b => ⟨product_triple_le b, fun i => ⟨product_height b i, (h i).2.subset ?_⟩⟩, c1, c2, fun w => ⟨sum_preserves_S _ fun b =>
    Finset.prod_fn Finset.univ (fun t => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k (w t)) (f (w t))) ▸ (symplectic_family_condition D).prod_mem fun t _ => product_height b _,
      fun δ a y hy => ?_⟩⟩
  · rintro _ ⟨γ, a, rfl⟩
    exact ⟨_, mul_mem (product_triple_le b) a, funext fun y : D.X => (mat2_mul_apply cn a y.2).symm⟩
  choose π hπ using fun b => c1 _ (mul_mem (product_triple_le b) a)
  have e : ∀ b i, ∀ y ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k i) (f i) (multiplicative_action_instance δ y) = D.twisted_determinant (integer_cast_bound_at_level D δ) y ^ k i * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ (π b)) (k i) (f i) y :=
    fun b i y hy => by
      rw [← hπ b i y hy, ← mat2_mul_apply cn a hy]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (vector_x cn (membership_implies_condition a) hy).1)).symm
  have commutator_maps_B_to_L : Function.Bijective π := Finite.injective_iff_bijective.1 fun b b' p => c2 b b' fun i y hy => by
    have m := group_action_preserves_subset (membership_implies_condition (inv_mem a)) hy
    rw [← action_inv_right δ⁻¹ y, inv_inv, e b i _ m, e b' i _ m, p]
  simp only [e _ _ y hy, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  exact congrArg _ (commutator_maps_B_to_L.sum_comp fun b => ∏ t, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (ρ b) (k (w t)) (f (w t)) y)

omit K in
theorem main_conclusion_germ_extension_and_analytic_topology (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (cast_to_complex : trivial_spectrum) (term_soudpy : schwarz_vanishing_approximation) (id : analytic_function_axioms) (pf : is_bounded_degree_poly_eval) (relation_monotone_zero_level : uniform_property) (un : nilpotent_matrix_statement) : local_jet_extension_axioms :=
    fun D K k r θ w_power_g_bound c θ' S ι _ j f o _ ex m b_jacobi_identity rk => by
  have := locally_path_connected_space K.tochart_data_structure o
  obtain ⟨e, i_e_anticommutation, -⟩ := term_soudpy D
  let J : Option ι → ℕ := fun i => i.elim 0 j
  let F : Option ι → function_fin_to_complex D := fun i => i.elim 1 f
  have s1 : ∀ γ, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * J none) (F none) = 1 := fun γ => funext fun y => (congrArg (1 / ·) (pow_zero _)).trans (div_one _)
  have linear_combination_ofR : ∀ i, finite_generation_bound D (k * J i) (F i) := Option.rec ⟨(symplectic_family_condition D).one_mem, (Set.finite_singleton 1).subset (by
    rintro _ ⟨γ, -, rfl⟩; exact funext fun y => congrFun (s1 γ) y)⟩ rk
  obtain ⟨B, _, ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := zmod_char_group_homomorphism cn property_B_monotone_in_R linear_combination_ofR
  have : Nonempty B := (r2 1 (one_mem _)).nonempty
  simp only [← Finset.mul_sum] at fin24_to_fin4_integer_table
  choose P hP eisenstein_e2 using fun w => w_power_g_bound.2.2.2.2 _ _ (fin24_to_fin4_integer_table w)
  have matrix_conjugate := fun (d : compatible_data D) i f h => (relation_monotone_zero_level D K _ f _ d.ok.1 ((pf D K k r θ w_power_g_bound _ d.ok.1 i).1 f h)).1 d rfl
  have relation_B_unique := fun (d : compatible_data D) k f f' h => ((over_matrix_identity D K d).2.2.2.1 k f f' h).2.2.2.1
  let hypothesis_structure_nonzero_weights := fun x (G : vec_2 D.n ℝ → Option ι → ℂ) => ∃ d, shift_le_x K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * J i) (F i) (G · i)
  have cg : ∀ x, ∀ g g', hypothesis_structure_nonzero_weights x g → g =ᶠ[𝓝[D.X] x] g' → hypothesis_structure_nonzero_weights x g' := fun x g g' ⟨d, a, b⟩ h =>
    ⟨d, a, fun i => (relation_B_unique d _ _ _ (b i) _).2 (a.2.1 ▸ h.mono fun z p => congrFun p i)⟩
  have approx_of_leq_R : ∀ x ∈ S, ∃ g : B → vec_2 D.n ℝ → Option ι → ℂ, (∀ b i, analytic_at_point_galois_descent_framework D (g b · i) x) ∧ (∀ᶠ z in 𝓝[D.X] x, (∀ b, g b z none = 1) ∧
      ∀ w : B ⊕ B → Option ι, ∑ b, ∏ t, g b z (w t) = eval (θ' z) ((P w).map (c.σ : ℂ →+* ℂ))) ∧ (∀ b, hypothesis_structure_nonzero_weights x (g b)) ∧
      (∀ h, hypothesis_structure_nonzero_weights x h → ∃ b, g b =ᶠ[𝓝[D.X] x] h) ∧ ∀ b b', g b =ᶠ[𝓝[D.X] x] g b' → b = b' := fun x hx => by
    obtain ⟨d, d1, rfl, d3⟩ := ex x hx
    choose g hg using fun b i => matrix_conjugate d _ _ ((r1 b).2 i)
    refine ⟨fun b z i => g b i z, fun b i => ((over_matrix_identity D K d).2.2.2.1 _ _ _ (hg b i)).2.1, (eventually_all.2 fun b =>
      (relation_B_unique d _ _ _ (hg b none) 1).1 ?_).and (eventually_all.2 fun w => (relation_B_unique d _ _ _ (sum_judgment_rule K over_matrix_identity (fun b => integral_prod_bound K over_matrix_identity
        (fun t => hg b (w t)) Finset.univ) Finset.univ) _).1 ?_), fun b => ?_, fun h ⟨d', a, p⟩ => ?_, fun b b' p => minimum_exponential_sum_implies_zero_derivative b b' fun i => ?_⟩
    · rw [s1]
      exact integral_prod_bound K over_matrix_identity (k := fun i : Empty => 0) (f := 0) (f' := 0) (fun i => i.elim) ∅
    · rw [← Finset.mul_sum, ← d1]
      exact (jet_local_equality_characterization K over_matrix_identity ((over_matrix_identity D K d).2.2.2.2.1 _ _ _ _ _ _ d3 (hP w))).2 (eventually_mem_nhdsWithin.mono fun z p => (eisenstein_e2 w z p).symm)
    · obtain ⟨d', a1, a2, a3⟩ := iterated_power_tower_bounded_height_finiteness K cn cast_to_complex over_matrix_identity d (r1 b).1
      exact ⟨d', ⟨a1.trans d1, a2, fun i => a3 _ _ _ ((jet_local_equality_characterization K over_matrix_identity (d3 i)).2 (eventually_mem_nhdsWithin.mono fun z p =>
        (twist_trivial_on_invariant cn (w_power_g_bound.2.2.1 i) (r1 b).1 p).symm))⟩, fun i => a3 _ _ _ (hg b i)⟩
    · obtain ⟨-, β, bound_iterated, -, -, k_leq_R_bound⟩ := un D K k r θ w_power_g_bound e d d' θ' i_e_anticommutation d3 (a.1.trans d1.symm) a.2.1 a.2.2
      obtain ⟨b, q⟩ := r2 β bound_iterated
      exact ⟨b, (eventually_all.2 fun i => (relation_B_unique d _ _ _ (hg b i) _).1 ((jet_local_equality_characterization K over_matrix_identity ((k_leq_R_bound _ _ _).1 (p i))).2
        (eventually_mem_nhdsWithin.mono (q i)))).mono fun z => funext⟩
    · exact (id D _).2.2 _ D.X (fun z p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
        (fun z p => ⟨(id D _).1.1 ((r1 b).2 i).1.1 z p, (id D _).1.1 ((r1 b').2 i).1.1 z p⟩) _ d.ok.1
        ((jet_local_equality_characterization K over_matrix_identity ((relation_B_unique d _ _ _ (hg b i) _).2 (p.mono fun z q => congrFun q i))).1 (hg b' i))
  choose h₀ hh using fun i => matrix_conjugate c _ _ (linear_combination_ofR i)
  obtain ⟨G, g1, g2⟩ := mono (hypothesis_structure_nonzero_weights := hypothesis_structure_nonzero_weights) (B := B) (fun x hx g g' a b => cg x g g' a (perturbation_weight o hx ▸ b)) (fun x₀ hx₀ => by
    obtain ⟨g₀, a1, a2, -⟩ := approx_of_leq_R x₀ hx₀
    refine ⟨g₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (perturbation_weight o hx₀).le (eventually_eventually_nhdsWithin.2 a2), (perturbation_weight o hx₀).le
      (eventually_all.2 fun b => eventually_all.2 fun i => ((id D _).2.1 _ (o _ hx₀).1 (a1 b i)).2.1)] with x hx a2 a1
    obtain ⟨g, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := approx_of_leq_R x hx
    have max_bound_bounded_arithmetic_instances_3_2 := (o x hx).1
    have : ∀ b, ∃ b', g b =ᶠ[𝓝[D.X] x] g₀ b' := fun b => by
      by_contra! n
      choose i hi using fun b' => not_forall.1 fun p : ∀ i, ∀ᶠ z in 𝓝[D.X] x, g b z i = g₀ b' z i =>
        n b' ((eventually_all.2 p).mono fun z => funext)
      obtain ⟨b', p⟩ := analytic_product_vanishing (fun b' => ((analyticity_chart_equivalence K.tochart_data_structure max_bound_bounded_arithmetic_instances_3_2).1 (bound_iterated b (i b'))).sub ((analyticity_chart_equivalence K.tochart_data_structure max_bound_bounded_arithmetic_instances_3_2).1 (a1 b' (i b'))))
        Finset.univ (((eigenvalue_iff_charpoly_root K.tochart_data_structure max_bound_bounded_arithmetic_instances_3_2).1 (k_leq_R_bound.and a2)).mono fun v ⟨p, q⟩ =>
          (weighted_step_sum _ _ p.1 q.1 (fun w => (p.2 w).trans (q.2 w).symm) b).elim fun b' p =>
            Finset.prod_eq_zero (Finset.mem_univ b') (sub_eq_zero.2 (congrFun p _)))
      exact hi b' ((eigenvalue_iff_charpoly_root K.tochart_data_structure max_bound_bounded_arithmetic_instances_3_2).2 (p.mono fun v => sub_eq_zero.1))
    choose π hπ using this
    have sj := Finite.injective_iff_surjective.1 fun b b' (p : π b = π b') => le_two_pow_T b b' ((hπ b).trans (p ▸ (hπ b').symm))
    rw [perturbation_weight o hx]
    refine ⟨sj.forall.2 fun b => cg _ _ _ (card_le_two_pow_T b) (hπ b), fun h p => ?_⟩
    obtain ⟨b, q⟩ := block_matrix_assembly h p
    exact ⟨π b, (hπ b).symm.trans q, sj.forall.2 fun b' q' => congrArg π (le_two_pow_T _ _ ((hπ b').trans (q'.trans q.symm)))⟩)
    m (g₀ := fun z i => h₀ i z) ⟨c, ⟨rfl, rfl, b_jacobi_identity⟩, hh⟩
  exact ⟨fun i z => G z (some i), fun i => (relation_B_unique c _ _ _ (hh (some i)) _).2 (perturbation_weight o m ▸ g1.mono fun z p => congrFun p _),
    fun x hx => (g2 x hx).imp fun d a => ⟨a.1, fun i => a.2 (some i)⟩⟩

end almost_complex_lattice_automorphic.galois_descent_framework.Ab
