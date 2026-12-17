module
public import Proofs.sieve_component_reduction
public import Proofs.crt_gauss_sum_decompose
public import Proofs.entropy_distance_bounds
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_bounds
public import Proofs.rational_approx_construction
import Proofs.independent_family_isomorphism
import Proofs.coordinate_dependence_reindex
import Proofs.independent_family_props
import Proofs.uniform_random_var_equiv
import Proofs.kernel_equivariance_local
import Proofs.projection_norm_lipschitz
import Proofs.rat_approximation_projection
import Proofs.step_function_norm_bounds
import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

attribute [-instance] measure_minkowski_constructions.instNeZeroNatHPowValPrime_proofs

private theorem property_preserved_under_unit_reindexing {Γ : Type} [Fintype Γ] {E : product_finite_type → Γ} (h : uniform_random_variable E) : uniform_random_variable fun o (_ : Unit) => E o := by
  have h' := independent_family_measure.indep_equiv_map h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

private theorem implies_unit {m : ℕ} [NeZero m] {τ : ℝ} {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : exceptional_set_density_prop τ E V) :
    valid_modular_assignment τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨property_preserved_under_unit_reindexing h.1, fun _ => h.2⟩

private theorem main_construction_data_additive_combinatorics_sieve.type_n_sum_unit_collapse (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → product_finite_type → ZMod ((P : ℕ) ^ n)) : w.cone_module_from_family P n (fun _ : Unit => a) E = w.parallel_set P n a (E ()) := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family span_of_finset_pairwise
  simp [Finset.univ_unique, op_zero_right]

private theorem transform_inverse {m : ℕ} [NeZero m] {τ : ℝ} {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix)
    (h : exceptional_set_density_prop τ E (loc_action g V)) : exceptional_set_density_prop τ (loc_action g⁻¹ E) V := by
  refine ⟨h.1.loc_action g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ slice_by_fixed_q m (loc_action g V) o := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hV.loc_action g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : loc_action g V o = loc_action g V o' :=
      left_kernel_of_one_minus_eps fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [slice_by_fixed_q, h1, h2]
  have e : (fun o => loc_action g⁻¹ E o ≠ slice_by_fixed_q m V o) = loc_action g⁻¹ (fun o => E o ≠ slice_by_fixed_q m (loc_action g V) o) := by
    conv_lhs => rw [← independent_family_measure.rename_involutive g⁻¹ V, inv_inv]
    rfl
  rw [e, prob_action_invariant g⁻¹ hA]
  exact h.2

private theorem main_construction_data_additive_combinatorics_sieve.group_action_equivariance_additive_combinatorics_sieve (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, decreasing_truncated_sequence_prop n a) {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {x : w.A.M.F}
    {e τ ε : ℝ} (h : w.permutation_encoding_structure ω n a X x e τ ε) (g : equiv_relabeling_as_monodromy_matrix) : w.permutation_encoding_structure ω n a (loc_action g X) (g • x) e τ ε := by
  have hV : Loc (lift_vec_to_O X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      unfold lift_vec_to_O
      rw [h']⟩
  refine prime_weight_structure.weight_exception_sum_bound.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have h_k_exists_2 : exceptional_set_density_prop τ (loc_action g⁻¹ E) (lift_vec_to_O X) := transform_inverse hV g hE
  have hU : uniform_random_variable fun o (_ : Unit) => loc_action g⁻¹ E o := property_preserved_under_unit_reindexing h_k_exists_2.1
  have hm := w.group_action_rational_approximation_construction P h7 (fun _ : Unit => ha P hP) g hU
  rw [w.type_n_sum_unit_collapse, w.type_n_sum_unit_collapse] at hm
  simp only [independent_family_measure.rename_involutive] at hm
  rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, ← hm, _root_.dist_smul]
  exact hQ _ h_k_exists_2

private theorem unit_indexed_equality (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : product_finite_type → ZMod ((P : ℕ) ^ n)) : w.cone_module_from_family P n (fun _ : Unit => a) (fun _ => E) = w.parallel_set P n a E := by
  simp [main_construction_data_additive_combinatorics_sieve.cone_module_from_family, span_of_finset_pairwise, op_zero_right]

private theorem monotone_additive_combinatorics_sieve_3 {τ₁ τ₂ h₁ h₂ : ℝ} (h_tau0_nonneg : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hh₀ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    sqrt_three_tau_power_plus_tau_h τ₁ h₁ ≤ sqrt_three_tau_power_plus_tau_h τ₂ h₂ := by
  unfold sqrt_three_tau_power_plus_tau_h
  apply Real.sqrt_le_sqrt
  have h1 : τ₁ ^ ((3 : ℝ) / 4) ≤ τ₂ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_tau0_nonneg hτ (by norm_num)
  have h2 : τ₁ * h₁ ≤ τ₂ * h₂ := mul_le_mul hτ hh hh₀ (h_tau0_nonneg.trans hτ)
  linarith

private theorem rat_bound_le_R (w : main_construction_data_additive_combinatorics_sieve) {y : w.A.M.F} {R B : ℝ} (hy : IsRat w.d y R B) : norm_from_origin y ≤ R :=
  lattice_element_bounds_and_evaluations.bound_implies_norm_leq w.A.mass (field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hy) hy.range

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.exit {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) (fun _ : Unit => q) B e) :
    Nonempty (w.approximation_structure_field_sieve_construction ω q n a (S ^ 3 + 1) (B + S ^ 30) (Real.sqrt (e + 1 / S) + 1 / S) (delta_i S)
      (Real.sqrt (e + 1 / S) + 1 / S)) := by
  classical
  have hS : 100 ≤ S := hreg.1
  have h_s_upper_bound : S ^ 50 ≤ G := hreg.2.1
  by_cases h_x_nonneg : ∃ X₀ : product_finite_type → ZMod q, uniform_random_variable X₀
  swap
  · have h_shift_eq_x_div_k : ∀ X₀ : product_finite_type → ZMod q, ¬ uniform_random_variable X₀ := fun X₀ hX => h_x_nonneg ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (h_shift_eq_x_div_k E), fun X hX => absurd hX (h_shift_eq_x_div_k X),
      fun X hX => absurd hX (h_shift_eq_x_div_k X), fun X hX => absurd hX (h_shift_eq_x_div_k X), fun X hX => absurd hX (h_shift_eq_x_div_k X)⟩⟩
  obtain ⟨X₀, h_x_nonneg⟩ := h_x_nonneg
  have hS0 : (0 : ℝ) < S := by linarith
  have h_min_spec : 0 ≤ G := le_trans (by positivity) h_s_upper_bound
  have hU₀ : uniform_random_variable fun o (_ : Unit) => X₀ o := property_preserved_under_unit_reindexing h_x_nonneg
  have hat := h (fun _ => X₀) hU₀
  have ht : chain_and_tails_property ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) fun _ => lift_vec_to_O X₀ :=
    energy_form_bound (by linarith) ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hfd⟩ := hat.single_component_sieve_yields_rational_approximant hreg ht (by linarith) (by linarith)
  set Z₀ : product_finite_type → Unit → ℤ := fun o _ => lift_vec_to_O X₀ o with zero_set_exists
  set z := preserves_truncation Z₀ y with hz
  have h_fixes_z : stabilizer_of_coloring Z₀ z := by
    exact field_lifting_and_implicit_function.holds_for_shifted Z₀ y
  have h_sum_elim_eq : measurable_wrt Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [zero_set_exists, lift_vec_to_O, ho]
  have hfix : stabilizer_of_coloring X₀ z := h_fixes_z.mono h_sum_elim_eq
  have det_nonzero : dist y z ≤ 1 / S := hyz
  set s := Real.sqrt (e + 1 / S) with hs
  have transcendence_linear_dependence_from_unique_derivation : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 transcendence_linear_dependence_from_unique_derivation
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt transcendence_linear_dependence_from_unique_derivation.le
  have main_conjunction_third_group_holds : ω.weight_exception_sum_bound s fun P => f P ≤ s := by
    unfold prime_weight_structure.weight_exception_sum_bound
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (rational_in_zmultiples_implies_zero P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have h_matrix_eq_2 : w.permutation_encoding_structure ω n a X₀ z (s + 1 / S) (delta_i S) (s + 1 / S) := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω main_conjunction_third_group_holds (by linarith [one_div_pos.2 hS0]) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (implies_unit hE)
    rw [w.type_n_sum_unit_collapse] at hd
    calc dist (w.A.field_map P z) (w.parallel_set P n a E)
        ≤ dist (w.A.field_map P z) (w.A.field_map P y) + dist (w.A.field_map P y) (w.parallel_set P n a E) := dist_triangle _ _ _
      _ ≤ dist z y + f P := add_le_add (restriction_is_contraction P z y) hd
      _ ≤ 1 / S + s := by rw [dist_comm]; linarith
      _ = s + 1 / S := add_comm _ _
  have homogeneous_form_eval_diophantine_approximation_main_2 := section_action_is_equiv_and_identity h_x_nonneg hfix
  refine ⟨⟨transport_y_along_coloring X₀ z, homogeneous_form_eval_diophantine_approximation_main_2.1, fun X hX => ?_, fun X hX => homogeneous_form_eval_diophantine_approximation_main_2.1.span_implies hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := uniform_random_variable.conj h_x_nonneg hX
    rw [section_action_gives_group_action hfix g, (group_action_preserves_components g z).2]
    exact field_lifting_and_implicit_function.zero_component_preserved Z₀ hy.mean
  · obtain ⟨g, rfl⟩ := uniform_random_variable.conj h_x_nonneg hX
    rw [section_action_gives_group_action hfix g]
    refine ⟨g • y, IsRat.g w.f_prime_additive hy g, ?_⟩
    rw [_root_.dist_smul]
    linarith [hs0.le]
  · obtain ⟨g, rfl⟩ := uniform_random_variable.conj h_x_nonneg hX
    rw [section_action_gives_group_action hfix g]
    exact w.group_action_equivariance_additive_combinatorics_sieve (fun P hP => (ha.1 P hP).1 ()) h_x_nonneg h_matrix_eq_2 g

theorem main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.error_increment_step {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : decreasing_truncated_sequence_prop n a) {ϱ : ℝ≥0} (h_kernel_cond : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (apply_extension : ∀ X : product_finite_type → ZMod q, uniform_random_variable X → ∀ P ∈ ω.S, ∃ E : product_finite_type → ZMod ((P : ℕ) ^ n), exceptional_set_density_prop τ E (lift_vec_to_O X))
    (h : Nonempty (w.approximation_structure_field_sieve_construction ω q n a R B e τ ε)) :
    Nonempty (w.approximation_structure_field_sieve_construction ω q n a R B (e + 4 * ϱ * sqrt_three_tau_power_plus_tau_h (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have h_nonneg_expression : 0 ≤ 4 * (ϱ : ℝ) * sqrt_three_tau_power_plus_tau_h (2 * τ') S := by
    unfold sqrt_three_tau_power_plus_tau_h
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix,
    fun X hX => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure at hN ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hN le_rfl ?_
  intro P hP hQ E' h_k_exists_2
  obtain ⟨E, hE⟩ := apply_extension X hX P hP
  have d1 := hQ E hE
  have hpr := exceptional_set_density_prop.disagreement_bound_field_sieve_construction hE h_k_exists_2
  have hp0 : 0 ≤ τ := (independent_family_measure.nonneg_modular_update_probability _).trans hE.2
  have nonvanishing_log_representation : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := main_construction_data_additive_combinatorics_sieve.distance_bound_via_agreement w P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast h_kernel_cond m μ) (property_preserved_under_unit_reindexing hE.1) (property_preserved_under_unit_reindexing h_k_exists_2.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [unit_indexed_equality, unit_indexed_equality] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : sqrt_three_tau_power_plus_tau_h (τ + τ') (n * Real.log P) ≤ sqrt_three_tau_power_plus_tau_h (2 * τ') S :=
    monotone_additive_combinatorics_sieve_3 (by linarith) (by linarith) nonvanishing_log_representation (hn P hP)
  have rho_pos_3 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.A.field_map P (ζ.Y X)) (w.parallel_set P n a E')
      ≤ dist (w.A.field_map P (ζ.Y X)) (w.parallel_set P n a E) + dist (w.parallel_set P n a E) (w.parallel_set P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * sqrt_three_tau_power_plus_tau_h (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * sqrt_three_tau_power_plus_tau_h (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * sqrt_three_tau_power_plus_tau_h (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end additive_combinatorics_sieve
