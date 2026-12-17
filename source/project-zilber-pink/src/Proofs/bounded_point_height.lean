import Proofs.poly_growth_bounds_2
import Proofs.parameter_relation_monotone
import Proofs.symmetric_alg_coefficients
import Proofs.frobenius_norm_quadratic_form
set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace good_triples_height
open matrix_quadratic_form_bounds theta_series_lie_algebra NumberField
open approximation_growth_bounds (growth_param_conditions E E_geq_R_monotone_lower_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions seminorm_structure scaling_factor_existence)
def bounded_degree_polynomial_existence_good_triples_height : Prop := ∀ g M c 𝒯, theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ (r : ℕ) (𝔲 : theta_series_lie_algebra.Sub r) R, growth_param_conditions R → g ≤ R → r ≤ R → M ≤ R →
  (∀ S ∈ 𝔲, S.IsSymm) → bounded_rational_submodule 𝔲 R → ∃ D : cell_lifting_data g r M 𝔲, D.n ≤ E 4 R ∧ ∀ i, (D.α i).degree ≤ E 4 R
def bounded_coefficient_degree_property : Prop := universal_property_scheme_good_triples_height 6 fun g r M 𝔲 D R => ∀ p ∈ extended_siegel_domain g r, ∃ T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p, seminorm_structure M 𝔲 T ∧
  ∀ (k : vector_field_and_frame_conditions) [NumberField k], height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → (∀ i, scaling_factor_existence (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) ∧ (height_bounds_and_theta_series_approximation.compatible_data k (scaling_factor_existence (theta_series_lie_algebra.co M T))).ncard ≤ E 9 R
def lie_ideal_nilpotent_extension : Prop := ∀ (g r : ℕ) (𝔲 : theta_series_lie_algebra.Sub r) R, bounded_rational_submodule 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, is_block_upper_triangular A) → spectral_gap_data 𝔩 N →
  spectral_gap_data (pair_well_formed g 𝔲 ⊔ 𝔩) (N + R)
theorem size_bound_condition_good_triples_height.tower_one_lower_bound {k g r M R : ℕ} (l : OpSubgroupStructure k g M) (h : size_bound_condition_good_triples_height g r M R) : growth_param_conditions R ∧ g ≤ R ∧ r ≤ R ∧ M ≤ R :=
  ⟨(l.product_with_multiplier.E 95).mono h.1, by have := h.2; omega, by have := h.2; omega, (E_geq_R_monotone_lower_bound 95 M).trans h.1⟩
end good_triples_height

namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds
open approximation_growth_bounds (E growth_param_conditions Le)
variable {g r : ℕ}
theorem lie_submodule_nilpotent_transfer {𝔩 : Lie (g + r)} {N : ℕ} (h : bounded_rational_submodule 𝔩.toSubmodule N) : spectral_gap_data 𝔩 N :=
  ⟨1, fun _ => one_mulVec _, h.trans (Submodule.span_mono fun A ⟨a, B, b, e⟩ => ⟨a, B, b, by
    rw [_root_.inv_one, show omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.one_mul, Matrix.mul_one]; exact e⟩)⟩
theorem submodule_nilpotent_lift_to_submodule (m1 : seminorm_axioms) {𝔲 : Sub r} {X : ℕ} (h : bounded_rational_submodule 𝔲 X) : bounded_rational_submodule (pair_well_formed g 𝔲).toSubmodule X := fun A hA => by
  obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  refine push (s := {A ∈ (pair_well_formed g 𝔲).toSubmodule | bounded_rational_matrix_lie_algebra_height_and_submodule X A}) h
    (tuple_to_linear_map ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _)
    (fun B b m => ⟨((m1 g r).2.2.1 𝔲 _).2 ⟨_, m, rfl⟩, bounded_integer_lift_iff_entrywise.2 fun i j => ?_⟩) S hS
  change ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = submodule_of_sub 0 0 0 (conditional_vector_map ℚ B) i j
  obtain ⟨x | x | x, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨y | y | y, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
    first | (refine ⟨0, by simp, ?_⟩; simp [submodule_of_sub, fromBlocks_2]; done) | exact ⟨B x y, b x y, by simp [submodule_of_sub, fromBlocks_2]⟩
theorem bounded_integral_point_in_subgroup {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)}
    {N : ℕ} (h : bounded_rational_submodule U N) (H : AddSubgroup (Matrix m n ℤ)) (hH : ∀ z, conditional_vector_map ℚ z ∈ U →
      (∀ i j, |z i j| ≤ (2 * (Fintype.card (m × n) * bound_composed (m × n) N) : ℕ)) → z ∈ H) (a) (ha : conditional_vector_map ℚ a ∈ U) : a ∈ H := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i j, |a i j| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : m × n => (a p.1 p.2).natAbs).bddAbove
    exact ⟨B, fun i j => by rw [← Int.natCast_natAbs]; exact_mod_cast hB ⟨(i, j), rfl⟩⟩
  induction B generalizing a with
  | zero => exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 (Nat.zero_le _))
  | succ B ih =>
    by_cases c : B + 1 ≤ 2 * (Fintype.card (m × n) * bound_composed (m × n) N)
    · exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 c)
    obtain ⟨z, integer_matrix_one, total_scale⟩ := quantize_step h ((extend_scalars_submodule_theta_series_lie_algebra ℝ U).smul_mem 2⁻¹ (scalar_mult_mem_closure ha))
    generalize Fintype.card (m × n) * bound_composed (m × n) N = K at c total_scale
    have k : ∀ i j, |z i j| ≤ B ∧ |(a - z) i j| ≤ B := fun i j => by
      have h1 := abs_le.1 (total_scale i j)
      rw [show ((2⁻¹ : ℝ) • map_to_real_x (conditional_vector_map ℚ a)) i j = 2⁻¹ * (a i j : ℝ) by simp [map_to_real_x]] at h1
      have h2 : a i j - 2 * z i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.2] : (a i j : ℝ) - 2 * z i j ≤ 2 * K)
      have h3 : 2 * z i j - a i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.1] : 2 * (z i j : ℝ) - a i j ≤ 2 * K)
      have h4 := abs_le.1 (hB i j)
      rw [Matrix.sub_apply, abs_le, abs_le]
      omega
    rw [← add_sub_cancel z a]
    exact add_mem (ih z integer_matrix_one fun i j => (k i j).1)
      (ih _ (Set.mem_of_eq_of_mem ((int_matrix_to_ring_linear_map ℚ).map_sub a z) (U.sub_mem ha integer_matrix_one)) fun i j => (k i j).2)
def theta_linear_map (o : optional_ordered_pair r) : neighborhood_structure r ℚ →ₗ[ℚ] ℚ where
  toFun S := fin_enum_to_poly_ring o ⬝ᵥ S *ᵥ fin_enum_to_poly_ring o
  map_add' a b := by simp [add_mulVec]
  map_smul' c a := by simp [smul_mulVec]
theorem quadratic_form_satisfies_condition_at_one (o : optional_ordered_pair r) : derivation_frame_existence 1 (theta_linear_map o) := bounded_integer_lift_iff_entrywise.2 fun i j => by
  have e : theta_linear_map o (single i j 1) = fin_enum_to_poly_ring o i * fin_enum_to_poly_ring o j := by
    change fin_enum_to_poly_ring o ⬝ᵥ single i j 1 *ᵥ fin_enum_to_poly_ring o = _
    rw [single_mulVec, one_mul]; exact dotProduct_single _ _ _
  have v : ∀ j, fin_enum_to_poly_ring o j = 0 ∨ fin_enum_to_poly_ring o j = 1 := fun j => by
    rcases o with _ | p
    · exact .inl rfl
    · simp only [fin_enum_to_poly_ring, Option.elim_some]; split_ifs <;> simp
  rw [of_apply, e]
  rcases v i with a | a <;> rcases v j with b | b <;> rw [a, b]
  exacts [⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
theorem card_index_set_at_most_r_squared (r : ℕ) : Fintype.card (height_bounds_and_theta_series_approximation.algebraic_structure_data_centralizer_adjoin_approximation r) ≤ r * r := (Fintype.card_subtype_le _).trans (by simp)
theorem card_vector_set_at_most_r_squared_plus_one (r : ℕ) : Fintype.card (optional_ordered_pair r) ≤ r * r + 1 := by
  rw [Fintype.card_option]; exact Nat.add_le_add_right (card_index_set_at_most_r_squared r) 1
theorem minimal_ideal_existence {𝔲 : Sub r} {R : ℕ} (hB : growth_param_conditions R) (hr : r ≤ R) (h : bounded_rational_submodule 𝔲 R) : ∃ (K : ℕ) (t : Set (optional_ordered_pair r → ℤ)),
    K ≤ E 2 R ∧ (∀ a ∈ t, ∀ o, (a o).natAbs ≤ K) ∧
      ∀ a, a ∈ AddSubgroup.closure t ↔ ∀ v ∈ C.exists_renaming_subgroup 𝔲, ∑ o, (a o : ℚ) * v o = 0 := by
  let lv : (optional_ordered_pair r → ℚ) → Matrix Unit (optional_ordered_pair r) ℚ →ₗ[ℚ] ℚ := fun v => ∑ o, v o • entryLinearMap ℚ ℚ () o
  have e : ∀ v x, lv v x = ∑ o, x () o * v o := fun v x => by
    simp only [lv, LinearMap.sum_apply, LinearMap.smul_apply, entryLinearMap_apply, smul_eq_mul, mul_comm]
  let U : Submodule ℚ (Matrix Unit (optional_ordered_pair r) ℚ) := ⨅ v ∈ C.exists_renaming_subgroup 𝔲, LinearMap.ker (lv v)
  have hU : ∀ x, x ∈ U ↔ ∀ v ∈ C.exists_renaming_subgroup 𝔲, ∑ o, x () o * v o = 0 := fun x => by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, e]
  have q : bezout_coprime_data U (Fintype.card (Fin r × Fin r) * (1 * R) + 1) := ⟨lv '' {v ∈ C.exists_renaming_subgroup 𝔲 | ∀ o, ∃ z : ℤ,
      |z| ≤ (Fintype.card (Fin r × Fin r) * (1 * R) + 1 : ℕ) ∧ (z : ℚ) = v o}, by
      rintro _ ⟨v, boolean_component_weight, rfl⟩
      refine bounded_integer_lift_iff_entrywise.2 fun i o => (boolean_component_weight.2 o).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
      rw [of_apply, e]; simp [single], fun x => (hU x).trans ⟨by
      rintro hx _ ⟨v, boolean_component_weight, rfl⟩
      exact (e v x).trans (hx v boolean_component_weight.1), by
      rintro hx _ (rfl | ⟨S, hS, rfl⟩)
      · exact (e _ x).symm.trans (hx _ ⟨1, ⟨.inl rfl, fun o => ⟨1, by rw [abs_one]; omega, Int.cast_one⟩⟩, rfl⟩)
      · have f : ∀ S, (∑ o, x () o • theta_linear_map o) S = ∑ o, x () o * C.int_to_rat_coe S o := fun S => by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
        have := push (s := {0}) h (∑ o, x () o • theta_linear_map o) (fun B b m => (f _).trans ((e _ x).symm.trans (hx _
          ⟨_, ⟨.inr ⟨_, m, rfl⟩, fun o => ((quadratic_form_satisfies_condition_at_one o).val ⟨B, b, rfl⟩).imp fun z hz =>
            ⟨hz.1.trans (Nat.cast_le.2 (Nat.le_succ _)), hz.2⟩⟩, rfl⟩))) S hS
        rwa [Submodule.span_zero_singleton, Submodule.mem_bot, f] at this⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (Fintype.card (Unit × optional_ordered_pair r) * bound_composed (Unit × optional_ordered_pair r) (bound_composed (Unit × optional_ordered_pair r)
    (Fintype.card (Fin r × Fin r) * (1 * R) + 1))) := ⟨_, rfl⟩
  refine ⟨K, {a | (∀ v ∈ C.exists_renaming_subgroup 𝔲, ∑ o, (a o : ℚ) * v o = 0) ∧ ∀ o, (a o).natAbs ≤ K}, ?_, fun a h => h.2,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 : Fintype.card (Unit × optional_ordered_pair r) ≤ E 1 R := by
      rw [Fintype.card_prod, Fintype.card_unit, one_mul]
      exact (card_vector_set_at_most_r_squared_plus_one r).trans (approximation_growth_bounds.le_one_of_le_enum hB (((Le.le_of_le_R hr).mul (Le.le_of_le_R hr)).add Le.rational_num_bound))
    have h2 := (fintype_card_bound_from_params hB (Nat.zero_le R) hr le_rfl).2.2.2.1
    rw [hK]
    exact approximation_growth_bounds.approximate_function hB (Le.mono (Le.mul Le.rational_num_bound (Le.mul (Le.le_of_le_R h1) (((poly_growth_bound_fintype_card_alt _ _ h1).mono (j := 10)).val
      ((poly_growth_bound_fintype_card_alt _ _ h1).val (((Le.le_of_le_R h2).mul (Le.mul Le.rational_num_bound (Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R)))).add Le.rational_num_bound))))))
  · exact (hU _).1 ((AddSubgroup.closure_le (U.toAddSubgroup.comap ((int_matrix_to_ring_linear_map ℚ).toAddMonoidHom.comp
      (Pi.constAddMonoidHom Unit (optional_ordered_pair r → ℤ))))).2 (fun a h => (hU _).2 h.1) ha)
  · exact AddSubgroup.mem_closure.2 fun H hH => bounded_integral_point_in_subgroup (bounded_dual_implies_rational_submodule q)
      (H.comap (Pi.evalAddMonoidHom (fun _ : Unit => optional_ordered_pair r → ℤ) ())) (fun z integer_matrix_one total_scale => hH (a := z ()) ⟨(hU _).1 integer_matrix_one, fun o => by
        have := total_scale () o
        rw [← hK, ← Int.natCast_natAbs] at this
        exact Nat.cast_le.1 this⟩) (of fun _ => a) ((hU _).2 ha)
theorem coordinate_denominator_bound {𝔲 : Sub r} {R : ℕ} (hB : growth_param_conditions R) (hr : r ≤ R) (h : bounded_rational_submodule 𝔲 R) {s : Finset (height_bounds_and_theta_series_approximation.algebraic_structure_data_centralizer_adjoin_approximation r)}
    (hs : Function.Injective fun (S : 𝔲) (m : s) => height_bounds_and_theta_series_approximation.mod_p_map S.1 m.1) (e : 𝔲) (m : s) (h1 : height_bounds_and_theta_series_approximation.mod_p_map e.1 m.1 = 1)
    (h0 : ∀ m' : s, m' ≠ m → height_bounds_and_theta_series_approximation.mod_p_map e.1 m'.1 = 0) (m' : height_bounds_and_theta_series_approximation.algebraic_structure_data_centralizer_adjoin_approximation r) : (height_bounds_and_theta_series_approximation.mod_p_map e.1 m').den ≤ E 2 R := by
  let W : Sub r := ⨅ a : {a : s // a ≠ m}, LinearMap.ker (theta_linear_map (some a.1.1))
  have q : bezout_coprime_data W 1 := ⟨Set.range fun a : {a : s // a ≠ m} => theta_linear_map (some a.1.1), by rintro _ ⟨a, rfl⟩; exact quadratic_form_satisfies_condition_at_one _,
    fun x => by simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Set.forall_mem_range]⟩
  have sp := bounded_dual_implies_rational_submodule ((rational_submodule_has_bounded_dual h).good_map_inter q)
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ : ∃ x ∈ 𝔲 ⊓ W, bounded_rational_matrix_lie_algebra_height_and_submodule (bound_composed (Fin r × Fin r) (bound_composed (Fin r × Fin r) R + 1)) x ∧ theta_linear_map (some m.1) x ≠ 0 := by
    by_contra! c
    have := push (s := {0}) sp (theta_linear_map (some m.1)) (fun B b mm => c _ mm ⟨B, b, rfl⟩) e.1
      ⟨e.2, (Submodule.mem_iInf _).2 fun a => h0 a.1 a.2⟩
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact one_ne_zero (h1.symm.trans this)
  obtain ⟨z, integer_matrix_one, total_scale⟩ := (quadratic_form_satisfies_condition_at_one (some m.1)).val c0_prime_bound
  obtain ⟨w, -, w_of_WEx_identity⟩ := (quadratic_form_satisfies_condition_at_one (some m')).val c0_prime_bound
  have ex : (⟨x, x1.1⟩ : 𝔲) = (z : ℚ) • e := hs (funext fun a => by
    change theta_linear_map (some a.1) x = theta_linear_map (some a.1) ((z : ℚ) • e.1)
    rw [map_smul, smul_eq_mul]
    by_cases c : a = m
    · rw [c, ← total_scale, show theta_linear_map (some m.1) e.1 = 1 from h1, mul_one]
    · rw [show theta_linear_map (some a.1) e.1 = 0 from h0 a c, mul_zero]; exact (Submodule.mem_iInf _).1 x1.2 ⟨a, c⟩)
  rw [← total_scale] at n0_times_c0_cubed_bound
  have e2 : height_bounds_and_theta_series_approximation.mod_p_map e.1 m' = Rat.divInt w z := by
    rw [Rat.divInt_eq_div, eq_div_iff n0_times_c0_cubed_bound, w_of_WEx_identity, show x = (z : ℚ) • e.1 from congrArg Subtype.val ex, map_smul, mul_comm]
    rfl
  have h2 := (fintype_card_bound_from_params hB (Nat.zero_le R) hr le_rfl).2.2.2.1
  rw [← Int.natCast_natAbs] at integer_matrix_one
  rw [e2]
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Int.cast_ne_zero.1 n0_times_c0_cubed_bound)) (Int.natCast_dvd.1 (Rat.den_dvd w z))).trans
    ((Nat.cast_le.1 integer_matrix_one).trans (approximation_growth_bounds.approximate_function hB (Le.mono ((Le.le_of_le_R h2).mul (Le.mul Le.rational_num_bound (((poly_growth_bound_fintype_card_alt _ _ h2).mono (j := 11)).val
      (((poly_growth_bound_fintype_card_alt _ _ h2).val (Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R))).add Le.rational_num_bound)))))))
theorem diophantine_approximation_from_size_bounds (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {M R : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) (hB : growth_param_conditions R) (hg : g ≤ R) (hr : r ≤ R) :
    D.bound_predicate (extended_siegel_domain g r) (E 9 R) := by
  obtain ⟨𝔭, T, a, e, p⟩ := C.lie_subalgebra_existence_symmetric_algebra_coefficients G l (g := g) (r := r)
  obtain ⟨f, pf, hf⟩ := existence_of_bound_function_for_submodule l.seminorm_axioms_2 _ (fintype_card_bound_from_params hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) fun A => ⟨a.2.1 A, p A⟩
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  refine ⟨𝔭, T, a, lie_submodule_nilpotent_transfer (bound_matrix_monotone this (approximation_growth_bounds.up (approximation_growth_bounds.approximate_function hB (pf.val Le.rational_num_bound).mono))), ?_⟩
  rw [e]
  refine Set.Subset.antisymm (fun _ h => element_in_closure _ h) ?_
  rintro _ ⟨γ, h, T', h', rfl⟩
  exact group_action_preserves_subset G l (bounded_element_satisfies_condition l h) h'
end theta_series_lie_algebra.pade_approximation_main

namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
open Finsupp (degree mapDomain linearCombination)
open approximation_growth_bounds (Le)
theorem main_result_with_opaque_parameters (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (cl : prop_canonical_bound) : good_triples_height.bounded_degree_polynomial_existence_good_triples_height := by
  intro g M c₁ 𝒯 hg r 𝔲 R hB hg' hr hM witt_trunc_lift sp
  obtain ⟨K, t, hK', hK, hφ⟩ := pade_approximation_main.minimal_ideal_existence hB hr sp
  classical
  have b := graded_alg_hom_iterated g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := lie_subalgebra_existence_symmetric_algebra_coefficients G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let A : Set (coefficient_sum_type g r M →₀ ℕ) := {β | ∀ v ∈ exists_renaming_subgroup 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (optional_ordered_pair r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [wt_one_eq_degree, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have triangular_action_conditions : 0 < Fintype.card (optional_ordered_pair r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  have height_bound_implications : Fintype.card (optional_ordered_pair r) * (K + 1) ≤ approximation_growth_bounds.E 3 R := approximation_growth_bounds.approximate_function hB (Le.mul (Le.Le_antitone (pade_approximation_main.card_vector_set_at_most_r_squared_plus_one r)
    (((Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 2 hr)).mul (Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 2 hr))).add Le.rational_num_bound)) ((Le.le_of_le_R hK').add Le.rational_num_bound))
  generalize Fintype.card (optional_ordered_pair r) * (K + 1) = N at dA triangular_action_conditions height_bound_implications
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have n1 : n ≤ approximation_growth_bounds.E 4 R := by
    have := Fintype.card_le_of_injective (fun (i : Fin n) (k : coefficient_sum_type g r M) => (⟨(e.symm i).1 k,
      Nat.lt_succ_of_le ((Finsupp.le_degree k _).trans (dA _ (e.symm i).2).le)⟩ : Fin (N + 1))) fun i j h =>
        e.symm.injective (Subtype.ext (Finsupp.ext fun k => Fin.mk.inj (congrFun h k)))
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at this
    exact this.trans (approximation_growth_bounds.approximate_function hB (((Le.le_of_le_R height_bound_implications).add Le.rational_num_bound).pow (Le.le_of_le_R (approximation_growth_bounds.up (good_triples_height.R.card_triple_param_bounded_by_E hB hg' hr hM)))))
  obtain ⟨α, hα, fintype_index⟩ : ∃ α : Fin n → coefficient_sum_type g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', equivalent_quadratic_forms 𝔲 (α i) (α i') := fun i i' => equiv_iff_separating_set.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : optional_ordered_pair r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => fintype_index (p_is_unit c fun _ => K + 1) fun v _ => by rw [wt_apply, finsupp_pi_inverse]
  choose ι hι using fun c (k : coefficient_sum_type g r M) => fintype_index (p_is_unit c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [wt_apply, map_add, finsupp_pi_inverse, finsupp_to_pi_single, up]
  choose fin_sum_inclusion hp using fun c i => fintype_index (p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework (α i))) fun v h => by rw [← hα i v h, wt_apply, finsupp_pi_inverse, wt_apply]
  have jacobi_identity_triple : ∀ c β, β + degree β • α (i₀ c) = p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, finsupp_to_pi_single, pi_to_finsupp_single]
      conv_lhs => rw [← up k.1]
      simp only [map_add, pi_to_finsupp_single, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (optional_ordered_pair r → ℤ)), ∃ (m : ℕ) (d : optional_ordered_pair r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ p_is_unit c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (optional_ordered_pair r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : optional_ordered_pair r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ p_is_unit c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := fintype_index (p_is_unit c fun o => (K + 1 + a o).toNat) fun v boolean_component_weight => by
        rw [wt_apply, finsupp_pi_inverse, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v boolean_component_weight, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_coeff_eq_15, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_coeff_eq_15]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have p_mul_v_basis_j_nonzero : ∀ {x : coefficient_sum_type g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, monomial_to_poly x (p_is_unit c d) ≠ 0 := fun h d => by
    rw [multiset_prod_eval_eq_prod_pow]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ extended_siegel_domain g r, ∀ s : Finset (coefficient_sum_type g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, equivalent_quadratic_forms 𝔲 β β') →
      ∃ (γ : coefficient_sum_type g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : optional_ordered_pair r → ℕ), ∀ o, extract_witness_from_existential_bounded_field_degree_framework β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (extract_witness_from_existential_bounded_field_degree_framework β₀), fun o => _ - extract_witness_from_existential_bounded_field_degree_framework β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (p_is_unit c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (extract_witness_from_existential_bounded_field_degree_framework β o : ℤ) - extract_witness_from_existential_bounded_field_degree_framework β₀ o) ((hφ _).2 fun v boolean_component_weight => by
        have := equiv_iff_separating_set.1 (hs β hβ β₀ hβ₀) v boolean_component_weight
        rw [wt_apply, wt_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + p_is_unit c d₀ + m • α (i₀ c) = p_is_unit c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + p_is_unit c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = p_is_unit c (extract_witness_from_existential_bounded_field_degree_framework β) + p_is_unit c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [jacobi_identity_triple]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨p_is_unit c d₀ + m • α (i₀ c), degree z₀, monomial_eval_ne_zero_iff.1 (by
      rw [S_multiplicative, monomial_eval_nsmul, h₀]; exact mul_ne_zero (p_mul_v_basis_j_nonzero hc _) (pow_ne_zero _ (p_mul_v_basis_j_nonzero hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right triangular_action_conditions ?_)
    rw [← degree_linear_combination_eq_degree_mul_N dg, ← degree_linear_combination_eq_degree_mul_N dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : optional_ordered_pair r → separating_model_data g M, ∀ i, (∀ x : coefficient_sum_type g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → monomial_to_poly x (α i) ≠ 0) → i ∈ V, witt_trunc_lift,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, construction_exists⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, product_triple_homomorphism, hρ⟩ => ?_, ?_⟩,
    fun π i => fintype_index _ fun v h => ?_, hom, gen⟩, n1, fun i => (dg i).trans_le (approximation_growth_bounds.up height_bound_implications)⟩
  · choose c hc using (b.off T hT).2
    exact p_mul_v_basis_j_nonzero hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => monomial_to_poly (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 construction_exists i (hc i h)
    have sign_type_int_pair : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → monomial_to_poly y z = monomial_to_poly y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right triangular_action_conditions (by rw [← degree_linear_combination_eq_degree_mul_N dg, ← degree_linear_combination_eq_degree_mul_N dg, e])))) fun T _ => by
          rw [map_sub, eval_monomial_symmetric_algebra_coefficients, eval_monomial_symmetric_algebra_coefficients, coeff_linear_combination_symmetric_algebra_coefficients, coeff_linear_combination_symmetric_algebra_coefficients, e, sub_self]
      rwa [map_sub, eval_monomial_symmetric_algebra_coefficients, eval_monomial_symmetric_algebra_coefficients, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, embed_torsion⟩ := rational_independence_exponentiation (Set.range fun o i => (extract_witness_from_existential_bounded_field_degree_framework (α i) o : ℚ)) (fun i => y (fin_sum_inclusion c i))
      (fun i => hc _ fun x _ h => hp c i ▸ p_mul_v_basis_j_nonzero h _) fun p q h => by
        have := sign_type_int_pair (∑ i, Finsupp.single (fin_sum_inclusion c i) (p i)) (∑ i, Finsupp.single (fin_sum_inclusion c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (p_is_unit c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (extract_witness_from_existential_bounded_field_degree_framework (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [monomial_eval_finset_sum, monomial_eval_single] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have y0_in_domain_X : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ p_mul_v_basis_j_nonzero h _
    have one_le_y_x : ∀ k, (∀ x : coefficient_sum_type g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _) (hc _ fun x a a' => by
      rw [hι, S_multiplicative, monomial_eval_single, pow_one]; exact mul_ne_zero (p_mul_v_basis_j_nonzero a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      one_le_y_x _ fun x a _ => a u h⟩, fun o => ⟨c o, one_le_y_x _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_bind_eval]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change monomial_to_poly _ _ = 0
              rw [h₀, multiset_prod_eval_eq_prod_pow]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := scaling (M := M) l bound_iterated hT fun o => mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series (τ o))
              (p_mul_v_basis_j_nonzero this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← hom_preserves_smul hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change monomial_to_poly _ _ = _; rw [hι, S_multiplicative, monomial_eval_single, pow_one])
        rw [map_mul, eval_X, eval_bind_eval] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left y0_in_domain_X
    refine ⟨T, hT, relation_trans_bounded_dependence_structure (weighted_degree_preservation dg par) (frac_ring_poly_relation_is_symmetric ⟨y (i₀ c) ^ N, pow_ne_zero _ y0_in_domain_X, funext fun i => ?_⟩)⟩
    have := sign_type_int_pair (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (fin_sum_inclusion c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← jacobi_identity_triple, dg])
    simp only [S_multiplicative, monomial_eval_single, pow_one, monomial_eval_map_domain] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, embed_torsion]
    refine (monomial_eval_mul_symmetric_algebra_coefficients _ _ _).trans ?_
    rw [exp_wt_commutes, wt_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', equivalent_quadratic_forms 𝔲 β β' → monomial_to_poly (co M T') β * monomial_to_poly (co M T) β' = monomial_to_poly (co M T') β' * monomial_to_poly (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := pair_representation_set (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, monomial_two_var α (co M T') (j i) = ρ ^ e * ∏ i, monomial_two_var α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (monomial_to_poly (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (same_support_implies_equiv (by simp))
    obtain ⟨w, hw, embed_torsion⟩ := rational_independence_exponentiation (exists_renaming_subgroup 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← multiset_prod_eval_eq_prod_pow]
        rw [div_eq_div_iff (p_mul_v_basis_j_nonzero hc _) (p_mul_v_basis_j_nonzero hc _)]
        exact cr _ _ (equiv_iff_separating_set.2 fun v boolean_component_weight => by rw [wt_apply, wt_apply, finsupp_pi_inverse, finsupp_pi_inverse, h v boolean_component_weight])
    obtain ⟨a, S, m, e2⟩ := span_decomposition_characterization hw
    obtain ⟨m', g_inverse_lipschitz⟩ := shift_by_symmetric_scales_coefficient l bound_iterated hT (symm_from_span_membership witt_trunc_lift m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, complex_exp_ne_zero_torus_fourier_theta_series a, funext fun k => by
      rw [e1, Pi.smul_apply, g_inverse_lipschitz, embed_torsion, e2, exp_addition_formula, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (orbit_under_symmetric_subspace l witt_trunc_lift hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine relation_trans_bounded_dependence_structure ?_ (weighted_degree_preservation dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (orbit_under_symmetric_subspace l witt_trunc_lift hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, complex_exp_ne_zero_torus_fourier_theta_series (linear_map_from_multiset (α (i₀ c)) S), funext fun i =>
      (weight_function_shift_multiplicative l bound_iterated hT (symm_from_span_membership witt_trunc_lift m) (α i)).trans (by rw [linear_map_invariant_under_equivalence (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp
end theta_series_lie_algebra.C

namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField
open approximation_growth_bounds (Le)
variable {g r : ℕ}
theorem growth_bound_from_function (l : symplectic_orbit_axioms_bundle) : good_triples_height.lie_ideal_nilpotent_extension := by
  intro g r 𝔲 c sp
  have fix : ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∀ A ∈ pair_well_formed g 𝔲, omega_is_good γ.1 * A * omega_is_good γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.seminorm_axioms_2 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).1 ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ hγ).1
    have := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [anti_commutes_with_J])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← int_to_rat_mul, mul_inv_cancel, show omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [make_tuple]
  obtain ⟨γ₀, h0, hc⟩ := pade_approximation_main.lie_submodule_nilpotent_transfer (pade_approximation_main.submodule_nilpotent_lift_to_submodule (g := g) l.seminorm_axioms_2 sp)
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have fiber_norm_scaling := predicate_implies_normalizer l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (pair_well_formed g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((pair_well_formed g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (fiber_norm_scaling hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (fiber_norm_scaling hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : pair_well_formed g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := pair_well_formed g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
theorem bounded_degree_algebraic_conjugates (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯)
    {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {R : ℕ} (hB : approximation_growth_bounds.growth_param_conditions R) (hr : r ≤ R) (sp : bounded_rational_submodule 𝔲 R) :
    ∃ n : ℕ, n ≤ approximation_growth_bounds.E 3 R ∧ ∀ p ∈ extended_siegel_domain g r, ∃ T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p, seminorm_structure M 𝔲 T ∧
      ∀ (k : vector_field_and_frame_conditions) [NumberField k], height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → (∀ i, scaling_factor_existence (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) ∧ (compatible_data k (scaling_factor_existence (theta_series_lie_algebra.co M T))).ncard ≤ n := by
  classical
  have hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲 := D.symm
  have graded_alg_hom_iterated := b.ps_val_galois g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := bijective_eval_on_finite_set hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, ∀ m', evaluate_symmetric_form S (some m') = ∑ m : s, evaluate_symmetric_form S (some m.1) * mod_p_map (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', mod_p_map (∑ m : s, mod_p_map A m.1 • e m).1 m' = ∑ m : s, mod_p_map A m.1 * mod_p_map (e m).1 m' := fun m' => by
        simp [mod_p_map, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, mod_p_map A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, mod_p_map (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [map_rat_cast_eval_eq]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [evaluate_symmetric_form]
    | add x y _ _ a b => simp only [eval_additive_height_bounds_and_theta_series_approximation, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [evaluate_symmetric_form_smul, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × algebraic_structure_data_centralizer_adjoin_approximation r, (mod_p_map (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : optional_ordered_pair r => Polynomial.nthRootsFinset q (1 : ℂ)
  have r2 : Le 1 (approximation_growth_bounds.E 2 R) (r * r) := (Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 2 hr)).mul (Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 2 hr))
  have q_bracket_bound : Le 4 (approximation_growth_bounds.E 2 R) q := Le.Le_antitone (Finset.prod_le_pow_card _ _ (approximation_growth_bounds.E 2 R) fun x _ =>
    pade_approximation_main.coordinate_denominator_bound hB hr sp hs.1 (e x.1) x.1 ((congrFun (he x.1) x.1).trans (Pi.single_eq_same _ _))
      (fun a c => (congrFun (he x.1) a).trans (Pi.single_eq_of_ne c _)) x.2)
    ((Le.le_of_le_R le_rfl).pow (Le.Le_antitone (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul ((Finset.card_le_univ s).trans (pade_approximation_main.card_index_set_at_most_r_squared r)) (pade_approximation_main.card_index_set_at_most_r_squared r)) (r2.mul r2)))
  refine ⟨Ω.card, approximation_growth_bounds.approximate_function hB (Le.Le_antitone ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ q fun _ _ =>
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots q 1)))
      (q_bracket_bound.pow (Le.Le_antitone (pade_approximation_main.card_vector_set_at_most_r_squared_plus_one r) (r2.add Le.rational_num_bound)).mono).mono), fun p hp => ?_⟩
  choose cc hc using (graded_alg_hom_iterated.off p hp).2
  let t : s → ℂ := fun m => Complex.log (theta_series_lie_algebra.co M p (none, cc none) / theta_series_lie_algebra.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : triplet_structure r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T = _ := fun T h => (((l.orbit_stabilizer_axioms_2 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have image_in_domain : p + corner_pair g S ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have projection_existence : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : theta_series_lie_algebra.co M (p + corner_pair g S) (none, cc none) ≠ 0 := by
    rw [co_add_symmetric_offset l b.hB1 M hu hp hS, evaluate_symmetric_form_none_zero, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, theta_series_lie_algebra.co M (p + corner_pair g S) (some m, cc (some m)) = theta_series_lie_algebra.co M (p + corner_pair g S) (none, cc none) := fun m hm => by
    have : evaluate_symmetric_form S (some m) = t ⟨m, hm⟩ := by
      have : evaluate_symmetric_form S (some m) = ∑ a : s, t a * evaluate_symmetric_form ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, evaluate_symmetric_form, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, map_rat_cast_eval_eq, show ∀ a : s, mod_p_map (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [co_add_symmetric_offset l b.hB1 M hu hp hS, co_add_symmetric_offset l b.hB1 M hu hp hS, evaluate_symmetric_form_none_zero, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ projection_existence,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, image_in_domain, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := image_in_domain.1
  generalize p + corner_pair g S = T at n0 n1 hk hT ⊢
  have sub : compatible_data k (scaling_factor_existence (theta_series_lie_algebra.co M T)) ⊆ (fun ω : optional_ordered_pair r → ℂ => scaling_factor_existence fun i : coefficient_sum_type g r M => theta_series_lie_algebra.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, matrix_conjugate⟩ := b.galois_equivariance g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ (hσ _ (by rw [matrix_quadratic_form_bounds.epsilon_M, ex_power_identity hg.compatible_structure_canonical_family.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' matrix_conjugate.2.1).1 (same_norm_implies_conj (D.spectrum_ncard hT)
      ((frobenius_twist_norm (frobenius_extension_to_submodule D matrix_conjugate)).trans (funext fun i => hσ _ (hk i))))
    have e2 := frobenius_twist_norm matrix_conjugate
    rw [e1, conj_implies_same_norm (((graded_alg_hom_iterated.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (co_add_symmetric_offset l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (evaluate_symmetric_form S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [evaluate_symmetric_form_none_zero, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (evaluate_symmetric_form S' (some m.1) * mod_p_map (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [scaling_factor_existence, n1 _ m.2, evaluate_symmetric_form_none_zero, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (mod_p_map (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × algebraic_structure_data_centralizer_adjoin_approximation r => (mod_p_map (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : evaluate_symmetric_form S' (some m.1) = 2 * n := mul_left_cancel₀ projection_existence (by linear_combination hn)
      have d : ((mod_p_map (e m).1 m' : ℚ) : ℂ) * (mod_p_map (e m).1 m').den = (mod_p_map (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (mod_p_map (e m).1 m')
      exact ⟨n * w * (mod_p_map (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * evaluate_symmetric_form S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (scaling_factor_existence (theta_series_lie_algebra.co M T) i) := (G.f.galois_irred_dim k.toSubfield (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.countable_subfield_of_algebraic_elements _ fun a h => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
theorem extension_preserving_valuation (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (gl_int_to_matrix_R : good_triples_height.main_prop_statement_good_triples_height) : good_triples_height.bounded_coefficient_degree_property := fun g M lv r 𝔲 D R amf_construction p hp => by
  obtain ⟨hB, -, hr, -⟩ := amf_construction.1.tower_one_lower_bound lv
  obtain ⟨n, n1, h⟩ := bounded_degree_algebraic_conjugates G l b (gl_int_to_matrix_R g M lv).good D hB hr amf_construction.2.2.2
  obtain ⟨T, h1, h2, h3⟩ := h p hp
  exact ⟨T, h1, h2, fun k _ a b => ⟨(h3 k a b).1, (h3 k a b).2.trans (approximation_growth_bounds.up n1)⟩⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
