import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace dense_box_approximation_property
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem enumerate_inl_index (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) (i : Fin n) :
    eqv_and_measurable_structure (fun A : product_finite_type → ZMod (p ^ n) => epsilon_bound_lo η l • (L.G (n - i)).up n A) ∧
      Le (fun A : product_finite_type → ZMod (p ^ n) => epsilon_bound_lo η l • (L.G (n - i)).up n A) fun A => epsilon_bound_lo η l • kernel_quotient_path_construction W A := by
  obtain ⟨Z_equiv, -, le, -⟩ := good_function_structure_probabilistic_independence_bounds.G_up_n_properties h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, Z_equiv.eqv g E hE], fun E hE => (Z_equiv.phi_satisfies_property E hE).smul _⟩, le.smul _⟩

theorem interpolation_equivalence_under_sieve_conditions (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) : Eqv (g_interpolation_def L n) := fun g E hE => by
  rw [g_interpolation_def, g_interpolation_def, smul_finsum_x]
  exact finsum_congr_probabilistic_independence_bounds fun i _ => (enumerate_inl_index h L i).1.eqv g _ (((indep_pi_family_iff (E := fun i ω => E ω i)).1 hE).1 i)

theorem le_of_construction (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) : Le (g_interpolation_def L n) fun E => epsilon_bound_lo η l • kernel_quotient_path_construction W E :=
    fun E E' hE => by
  have rule_pair_list : uniform_random_variable fun ω (i : Fin n) => (E ω i, E' ω i) :=
    independent_family_measure.measurable_comp_equiv hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨pair_AD_satisfies, ind⟩ := (indep_pi_family_iff (E := fun i ω => (E ω i, E' ω i))).1 rule_pair_list
  have one := fun i => indep_pair_iff_probabilistic_independence_bounds_2.1 (pair_AD_satisfies i)
  have indicator_weighted_sum_circuit_complexity_encoding := fun i => sieve_projection_bounds.shift (one i).1 (one i).2.2 (sieve_projection_bounds.measurable_self (fun ω => E' ω i))
  beta_reduce
  rw [conditional_expectation_factorization (W := W) (e := fun i ω => E' ω i) (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : product_finite_type → Fin n → ZMod (p ^ n), (∀ i, uniform_random_variable (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      measurable_wrt (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      g_interpolation_def L n A ⊞₂ epsilon_bound_lo η l • box_finset_sum Finset.univ (fun i => kernel_quotient_path_construction W fun ω => E' ω i) =
        box_finset_sum Finset.univ fun i : Fin n => epsilon_bound_lo η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ epsilon_bound_lo η l • kernel_quotient_path_construction W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (enumerate_inl_index h L i).1.eqv.holds_operator_norm_indicator_properties (hA i).1
    have hV := fun i => satisfies_probabilistic_independence_bounds_2 (W := W) (one i).2.1.1
    refine bilinear_distributivity_over_sum ind (fun i => ⟨(enumerate_inl_index h L i).1.phi_satisfies_property _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨loc_implies_of_map (one i).2.1.1, (hV i).mono (sieve_projection_bounds.relation_right_projection _ _)⟩) (fun i => ?_) _
    exact (norm_and_null_independent_shift (hA i).2.1 ((enumerate_inl_index h L i).1.phi_satisfies_property _ (hA i).1) (hx i) (hV i)).2 (loc_implies_of_map (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(indicator_weighted_sum_circuit_complexity_encoding i).1, (indicator_weighted_sum_circuit_complexity_encoding i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, sieve_projection_bounds.relation_left_projection _ _⟩]
  exact finsum_congr_probabilistic_independence_bounds fun i _ => equiv_independent_smoothing_identity (enumerate_inl_index h L i).1.eqv (enumerate_inl_index h L i).2 (one i).1 (one i).2.2 id

end dense_box_approximation_property

theorem dense_box_approximation_main_result : dense_box_approximation_property := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : measurable_wrt (fun ω (i : Fin n) => ch.X i ω) (coordinate_projection_probabilistic_independence_bounds I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact equiv_independent_smoothing_identity (dense_box_approximation_property.interpolation_equivalence_under_sieve_conditions h L) (dense_box_approximation_property.le_of_construction h L) hE (hind.mono (sieve_projection_bounds.measurable_self E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end bounded_height_framework.E.lattice_approximation_construction
