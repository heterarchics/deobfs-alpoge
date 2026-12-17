import Proofs.lie_algebra_bounded_trace
import Proofs.homogeneous_poly_degree_bounds
import Proofs.diagonalization_degree_one
import Proofs.matrix_cover_decomp

set_option autoImplicit false
noncomputable section
namespace good_triples_height.ideal_saturation_main_theorems
open Matrix Complex MvPolynomial Filter Topology
open matrix_quadratic_form_bounds theta_series_lie_algebra matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem weighted_homogeneous_det_bound_shimura_heights_and_zariski_topology {μ κ : Type} {n e : ℕ} (j : Fin n → κ → μ) (β : Fin (n + 1) → κ →₀ ℕ) (h : ∀ l, (β l).degree = e) :
    ∃ F : MvPolynomial (μ ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) e ∧
      (∀ (t : μ ⊕ κ → ℂ) (ρ : ℝ), (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t F‖ ≤ (n + 1).factorial * ρ ^ (e * (n + 1))) ∧
      ∀ ρ : μ → ℂ, ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous e ∧ ∀ x, aeval (Sum.elim ρ x) F = eval x P ∧ eval x P =
        (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) x (fun a => ρ ∘ j a) a) (monomial (β l) 1)).det := by
  let v : Fin (n + 1) → κ → μ ⊕ κ := Fin.cons Sum.inr fun a => Sum.inl ∘ j a
  have e1 : ∀ t : μ ⊕ κ → ℂ, aeval t (of fun a l => rename (v a) (monomial (β l) (1 : ℤ))).det =
      (of fun a l => eval (t ∘ v a) (monomial (β l) 1)).det := fun t => by
    rw [AlgHom.map_det]
    congr 1
    ext a l
    simp [aeval_rename, aeval_monomial, eval_monomial]
  refine ⟨(of fun a l => rename (v a) (monomial (β l) 1)).det, ?_, fun t ρ ht => ?_, fun ρ => ⟨∑ l : Fin (n + 1), C ((-1) ^ (l : ℕ) *
    (of fun a k => eval (ρ ∘ j a) (monomial (β (l.succAbove k)) 1)).det) * monomial (β l) 1, IsHomogeneous.sum _ _ _
      fun l _ => (isHomogeneous_monomial 1 (h l)).C_mul _, fun x => ?_⟩⟩
  · rw [← det_transpose, det_apply']
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    convert (IsWeightedHomogeneous.prod Finset.univ _ (Fin.cons e 0) fun a _ => ?_).C_mul (Equiv.Perm.sign σ : ℤ)
    · simp
    · simp [Fin.sum_univ_succ]
    · rw [transpose_apply, of_apply, rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      cases a using Fin.cases <;> simp [v, ← h (σ 0), Finsupp.degree_apply, Finsupp.sum]
  · rw [e1, pow_mul]
    refine (det_le (abv := NormedField.toAbsoluteValue ℂ) (x := ρ ^ e) fun a l => ?_).trans_eq (by simp)
    show ‖eval (t ∘ v a) (monomial (β l) 1)‖ ≤ _
    rw [eval_monomial, one_mul, Finsupp.prod, norm_prod, ← h l, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (ht _) _)
  · refine (and_iff_right_of_imp fun h => ?_).2 ?_
    · rw [h, e1]
      congr 1
      ext a l
      cases a using Fin.cases <;> rfl
    · rw [det_succ_row_zero, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, mul_right_comm]; rfl

theorem e7_existence (c1 : bilinear_form_shift_operator.zero_sum_existence) {M n e d η R : ℕ} {V : Set (triplet_structure (g + r))} (hV : approximation_growth_bounds.definable_set_via_polynomials (extended_siegel_domain g r) (theta_series_lie_algebra.co M) Set.univ e V)
    {p : Fin n → triplet_structure (g + r)} (hp : ∀ j, p j ∈ V) (h0 : ∀ k ≤ e, ∀ P : MvPolynomial (coefficient_sum_type g r M) ℂ, P.IsHomogeneous k →
      (∀ j, eval (theta_series_lie_algebra.co M (p j)) P = 0) → ∀ T ∈ V, eval (theta_series_lie_algebra.co M T) P = 0)
    (ar : ∀ j, ∃ (k : gaussian_sum_period_domain.vector_field_and_frame_conditions) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ d) ∧ s ≠ 0 ∧ ∀ i, s * theta_series_lie_algebra.co M (p j) i ∈ k ∧
      IsIntegral ℤ (s * theta_series_lie_algebra.co M (p j) i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * theta_series_lie_algebra.co M (p j) i)‖ ≤ Real.exp η)
    (b : n * Fintype.card (coefficient_sum_type g r M) * (η + 1) + (d ^ n + ((n + 1).factorial + e * (n + 1))) ≤ R) :
    ∃ μ ≤ R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ coefficient_sum_type g r M) ℤ)), valuation_matrix_data R 𝒢 ∧ is_compatible_galois_descent_and_valuation_bounds ρ R R ∧
      V = approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) (theta_series_lie_algebra.co M) 𝒢 ρ := by
  choose k s matrix_right_inverse s0 matrix_left_inverse using ar
  obtain ⟨𝒢, g1, g2⟩ := hV
  obtain ⟨μ, hμ, ⟨E⟩⟩ : ∃ μ, μ = n * Fintype.card (coefficient_sum_type g r M) ∧ Nonempty (Fin n × coefficient_sum_type g r M ≃ Fin μ) :=
    ⟨_, rfl, ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])⟩⟩
  rw [← hμ, mul_add_one] at b
  let ρ : Fin μ → ℂ := fun i => s (E.symm i).1 * theta_series_lie_algebra.co M (p (E.symm i).1) (E.symm i).2
  refine ⟨μ, by omega, ρ, {F | valuation_matrix_data R {F} ∧ ∀ T ∈ V, aeval (Sum.elim ρ (theta_series_lie_algebra.co M T)) F = 0}, fun F h => h.1 F rfl, ?_,
    Set.Subset.antisymm (fun T h => ⟨(g2.le h).1, fun F a => a.2 T h⟩) fun T h => g2.ge ⟨h.1, fun P a => by_contra fun x => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := sup_subspace_bound k matrix_right_inverse Finset.univ
    have m : ∀ i, ρ i ∈ Finset.univ.sup k := fun i => Finset.le_sup (f := k) (Finset.mem_univ _) (matrix_left_inverse _ _).1
    generalize Finset.univ.sup k = K at a1 a2 m
    have : NumberField K := {}
    rw [Finset.card_fin] at a2
    refine ⟨K, this, fun i => ⟨_, m i⟩, by omega, fun _ => rfl, (div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => weight_entry_bound (η := η) ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom
        Subtype.val_injective).1 (matrix_left_inverse _ _).2.1) η.cast_nonneg fun φ => ?_).trans ?_)⟩
    · obtain ⟨σ, hσ⟩ := bilinear_form_shift_operator.field_automorphism_extension_bilinear_form_shift_operator c1 K φ.toRatAlgHom
      exact (congrArg _ (hσ _).symm).trans_le ((matrix_left_inverse _ _).2.2 σ)
    · rw [Finset.card_fin, nsmul_eq_mul, mul_left_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (Nat.cast_nonneg _)
  obtain ⟨⟨m, m1, double_poly_map⟩, -⟩ := g1 P a
  obtain ⟨c, j, β, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := next_lead_determinant (fun j => s j • theta_series_lie_algebra.co M (p j)) _ double_poly_map (fun j => by
    rw [val_eval_in_subring double_poly_map, (g2.le (hp j)).2 P a, mul_zero]) x
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := weighted_homogeneous_det_bound_shimura_heights_and_zariski_topology (fun a i => E (j a, i)) β a2
  obtain ⟨P', l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := l_fixes_vector_c ρ
  have e : (fun a => ρ ∘ fun i => E (j a, i)) = (fun j => s j • theta_series_lie_algebra.co M (p j)) ∘ j := by ext; simp [ρ]
  rw [e] at bracket_mul_vec_commute_phi
  rw [Fintype.card_fin] at a1
  refine a_le_t_minus_invR_times_J_with_Q ((bracket_mul_vec_commute_phi _).2.symm.trans ((bracket_mul_vec_commute_phi _).1.symm.trans (h.2 F ⟨?_, fun T' h' => (bracket_mul_vec_commute_phi _).1.trans (h0 m m1 P' l_fixes_vector_c (fun i =>
    (mul_eq_zero.1 ((val_eval_in_subring l_fixes_vector_c _ _).symm.trans ((bracket_mul_vec_commute_phi _).2.trans (a3 i)))).resolve_left (pow_ne_zero _ (s0 i))) T' h')⟩)))
  rintro _ rfl
  have := Nat.factorial_le (Nat.succ_le_succ a1)
  have := Nat.mul_le_mul m1 (Nat.succ_le_succ a1)
  exact ⟨fun t y one_le_y_x y2 => (f2 t y y2).trans (mul_le_mul (approximation_growth_bounds.nat_lt_two_pow_approximation_growth_bounds (Nat.cast_le.2 (by
    simp only [Nat.succ_eq_add_one] at *; omega))).le (pow_le_pow_right₀ one_le_y_x (by
    simp only [Nat.succ_eq_add_one] at *; omega)) (by positivity) (by positivity)), m, f1⟩

theorem height_one_spectrum_of_maximal (fx : approximation_growth_bounds.symplectic_structure) (f : gaussian_sum_period_domain.Frame) (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (fb : frobenius_lift_theta_axioms_bundle) (curve_existence : approximation_growth_bounds.analytic_curve_existence_approximation_growth_bounds) (ms : lie_algebra_integral_approximation) (al : spectral_and_dimension_conditions 6)
    (go : main_prop_statement_good_triples_height) (cn : analytic_continuation_principle_good_triples_height) (dg : bounded_counting_condition) : existence_of_polynomial_representation := by
  intro g M lv r R amf_construction 𝔥 T h sz
  have lo : ∀ k ≤ 8, OpSubgroupStructure k g M := fun k e => ⟨lv.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left e _)).trans lv.2⟩
  have choice_H_plus_one_le_2_b := lo 6 (by norm_num)
  have gl_int_to_matrix_R := go g M choice_H_plus_one_le_2_b
  have A := gl_int_to_matrix_R.pure.1.1.mono amf_construction.1
  have graded_alg_hom_iterated := fb.ps_val_galois g r M _ _ gl_int_to_matrix_R.good
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties A
  have hr := (Nat.le_add_left r g).trans amf_construction.2
  have pair_relation_def := approximation_growth_bounds.E_geq_R_monotone_lower_bound 0 R
  have scalar_coefficient_map : Fintype.card (coefficient_sum_type g r M) ≤ approximation_growth_bounds.E 1 R := by
    rw [Fintype.card_prod, Fintype.card_option, show Fintype.card (separating_model_data g M) = M ^ (2 * g) by simp [two_mul]]
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)).trans (approximation_growth_bounds.le_one_of_le_enum hR ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := A.le.2
    repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound
  obtain ⟨e, e1, cut⟩ : ∃ e ≤ approximation_growth_bounds.E 33 R, approximation_growth_bounds.definable_set_via_polynomials (extended_siegel_domain g r) (theta_series_lie_algebra.co M) Set.univ e (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔥 T)) := by
    obtain ⟨_, product_height⟩ := (fb.exists_reduction_family_2 g r M _ _ gl_int_to_matrix_R.good).1
    obtain ⟨D, ε, d1, d2⟩ := siegel_parabolic_covering.diagonalization_with_degree_one l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated product_height
    have n1 : D.n ≤ approximation_growth_bounds.E 1 R := (Fintype.card_fin _).ge.trans ((Fintype.card_congr ε).trans_le scalar_coefficient_map)
    have sp : D.is_toric_image_set (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔥 T)) := ⟨𝔥, T, h, LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, rfl, rfl⟩; simp), rfl⟩
    obtain ⟨𝒢, g1, g2⟩ := good_triples_height.A.from_degree_bound fx D.model ((al g M choice_H_plus_one_le_2_b r ⊥ D).1.sub _ sp).1 (ω := approximation_growth_bounds.E 32 R)
      (approximation_growth_bounds.approximate_function (k := 31) hR (by rw [Fintype.card_fin]; have := approximation_growth_bounds.up (k := 31) n1; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)) fun c => ((dg g M (lo 7 (by norm_num)) r ⊥ D _
        ⟨⟨approximation_growth_bounds.le_R_implies_le_E 1 amf_construction.1, approximation_growth_bounds.le_R_implies_le_E 1 amf_construction.2⟩, n1, fun i => (d1 i).trans_le (le_trans (by norm_num) (hR.E 1)), bot_le⟩ R).2 _ sp
        ⟨𝔥, T, h, sz, rfl⟩ c).imp fun P ⟨a, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, b⟩, d⟩ => ⟨a, ⟨⟨k, matrix_right_inverse.trans (approximation_growth_bounds.approximate_function (k := 31) hR (by
          have := (approximation_growth_bounds.E_add_cancel 30 1 R).le; have := approximation_growth_bounds.up (k := 31) pair_relation_def; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)), matrix_left_inverse⟩, b⟩, d⟩
    refine ⟨_, ?_, rename ε '' 𝒢, Set.forall_mem_image.2 fun P a => ⟨(g1 P a).1.imp fun k b =>
      ⟨b.1, b.2.rename_isHomogeneous⟩, fun _ => trivial⟩, g2.trans ?_⟩
    · exact approximation_growth_bounds.approximate_function (k := 32) hR (by rw [good_triples_height.A.ceil_t_pow, Fintype.card_fin]; have := le_refl (approximation_growth_bounds.E 32 R); have := approximation_growth_bounds.up (k := 32) n1; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
    · simp only [Set.forall_mem_image, eval_rename, Function.comp_def, ← d2]
      rfl
  obtain ⟨c, -, -, -, c0, hcR, -, red, -⟩ := approximation_growth_bounds.graph_spectral_bound A
  obtain ⟨a, a1, ms⟩ := ms g r c c0 R hR hκ hr hcR
  have a2 : (R + 2) ^ a ≤ approximation_growth_bounds.E 11 R := approximation_growth_bounds.approximate_function (k := 10) hR (by have := approximation_growth_bounds.up (k := 10) pair_relation_def; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
  have submatrix_2 : ∀ {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ}, bounded_rational_submodule U N → N ≤ N' → bounded_rational_submodule U N' := fun h e =>
    h.trans (Submodule.span_mono fun A ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (Nat.cast_le.2 e), z⟩)
  have mv : ∀ (𝔨 : Lie (g + r)) T, theta_series_lie_algebra.good_sequence_properties 𝔨 T → spectral_gap_data 𝔨 R → ∃ γ 𝔩, fixes_low_vectors γ ∧ bounded_element_condition c (multiplicative_action_instance γ.1 T) ∧ spectral_gap_data 𝔩 R ∧
      theta_series_lie_algebra.good_sequence_properties 𝔩 (multiplicative_action_instance γ.1 T) ∧ multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set 𝔨 T = theta_series_lie_algebra.shifted_set 𝔩 (multiplicative_action_instance γ.1 T) := fun 𝔨 T h sz => by
    obtain ⟨γ, i, m⟩ := (l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 c red T h.1
    obtain ⟨𝔩, matrix_conjugate⟩ := exists_equivariant_conjugate G γ 𝔨
    obtain ⟨t1, -, t2⟩ := approx_trace_zero G l i matrix_conjugate
    exact ⟨γ, 𝔩, i, m, t1 _ sz, (t2 T h.1).2.1 h, (t2 T h.1).2.2.1⟩
  obtain ⟨T₁, h₁, hx⟩ : ∃ T₁, theta_series_lie_algebra.good_sequence_properties 𝔥 T₁ ∧ ∀ γ, fixes_low_vectors γ → bounded_element_condition c (multiplicative_action_instance γ.1 T₁) → ∀ i j,
      |cast_to_complex (delta_i (multiplicative_action_instance γ.1 T₁)) i j| ≤ approximation_growth_bounds.E 33 R := by
    obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T h sz
    obtain ⟨q, v₀, s₀, coset_elem, -, -, u1, -, -, matrix_conjugate, -, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -⟩ := ms 𝔩 _ R m (x.top_divides_y0 l) s
    obtain ⟨-, d1, d2⟩ := true_case_iff_decomposition f l ((u1.map _).smul _) matrix_conjugate (double_submodule_via_product x) x
    obtain ⟨τ, v, S, -, z, z'⟩ := d1 _ x
    have top_level_sigma_equals_base : ∀ (τ : triplet_structure g) (v : is_product_function g r ℝ) s, delta_i (scaled_y0 τ v s) = τ := fun _ _ _ => by ext; simp [delta_i, scaled_y0]
    obtain ⟨τ₁, w_of_EE_identity, w_of_WEx_identity⟩ := lift_to_extended_index f c0 (hR.E 11) (approximation_growth_bounds.le_R_implies_le_E 11 hκ) (approximation_growth_bounds.le_R_implies_le_E_real 11 hcR) z.1 (top_level_sigma_equals_base τ _ _ ▸ z' ▸ m.2.1)
      fun A hA => Submodule.span_mono (by
        rintro A ⟨x, B, y, z⟩
        exact ⟨x, B, z.symm, fun i j => by exact_mod_cast y i j⟩) (submatrix_2 triple_product_of_t_minus_one_is_zero a2 hA)
    obtain ⟨T₁, one_le_I_one, one_le_two_pow_nat⟩ := y.ge (x.kernel_membership_iff_stability.2 (d2 τ₁ 0 0 isSymm_zero ⟨w_of_EE_identity, zero_mem _, zero_mem _⟩))
    refine ⟨T₁, h.kernel_membership_iff_stability.1 one_le_I_one, fun δ i' m' => ?_⟩
    obtain ⟨P, hP⟩ := (l.symplectic_embedding_axioms_2 g r).2.1
    have inv_gamma_mul_eq_one := (hP _).1 (P.mul_mem ((hP _).2 i') ((hP _).2 (units_inv l i)))
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.symplectic_embedding_axioms_2 g r).2.2.1 _ inv_gamma_mul_eq_one
    have := (action_preserves_structure f l.orbit_decomposition_axioms_2 (decomposition_implies_symmetry l.symplectic_embedding_axioms_2 inv_gamma_mul_eq_one e) e (group_action_preserves_subset G l i one_le_I_one.1)).2.1
    rw [← action_composition_group_action_height_bounds_2 G l i inv_gamma_mul_eq_one one_le_I_one.1, inv_mul_cancel_right, one_le_two_pow_nat, top_level_sigma_equals_base] at this
    rw [approximation_growth_bounds.E_add_cancel] at w_of_WEx_identity
    exact fun a b => approximation_growth_bounds.le_E_up_real (this ▸ w_of_WEx_identity γ₀ (this ▸ m'.2.1) a b)
  obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T₁ h₁ sz
  obtain ⟨q, v₀, s₀, coset_elem, q0, q_bracket_bound, u1, v1, v2, matrix_conjugate, -, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := ms 𝔩 _ R m (x.top_divides_y0 l) s
  replace a2 := approximation_growth_bounds.up (k := 33) a2
  obtain ⟨n, q', n1, shift_two, degree_triple, p, p1, p2⟩ := scaled_product_sum f fb.hB1 curve_existence G l cn choice_H_plus_one_le_2_b ⟨approximation_growth_bounds.le_R_implies_le_E 33 amf_construction.1, approximation_growth_bounds.le_R_implies_le_E 33 amf_construction.2⟩
    (A.mono (approximation_growth_bounds.E_geq_R_monotone_lower_bound 33 R)) graded_alg_hom_iterated q0 (q_bracket_bound.trans a2) u1 (fun i j => (v1 i j).trans (by exact_mod_cast a2))
    (fun i j => (v2 i j).trans (by exact_mod_cast a2)) matrix_conjugate (double_submodule_via_product x) (submatrix_2 triple_product_of_t_minus_one_is_zero a2) (submatrix_2 u4 a2) (submatrix_2 h_snd_bound a2) x (hx γ i m)
  rw [approximation_growth_bounds.E_add_cancel] at n1 degree_triple p1
  choose p' one_le_I_one one_le_two_pow_nat using fun j => y.ge (x.kernel_membership_iff_stability.2 (p1 j).1)
  rw [h.equivalence_of_members h₁] at one_le_I_one y
  have int_vec_to_rat := (go g (M * (2 * q')) ⟨Nat.mul_pos lv.1 (by omega), choice_H_plus_one_le_2_b.2.mul_right _⟩).pure
  have square_cubic_bound : approximation_growth_bounds.E 95 (M * (2 * q')) ≤ approximation_growth_bounds.E 146 R := (approximation_growth_bounds.E_monotone 95 (approximation_growth_bounds.approximate_function (k := 50) hR (by
    have := approximation_growth_bounds.le_R_implies_le_E 50 A.le.1; have := approximation_growth_bounds.up (k := 50) degree_triple; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))).trans_eq (approximation_growth_bounds.E_add_cancel 95 51 R)
  refine e7_existence gaussian_sum_period_domain.recursive_finset.spectrum_map_comp_3 cut (fun j => element_in_closure _ (one_le_I_one j)) (fun k matrix_right_inverse P hP H => ?_) (fun j => good_torus_condition.ratio_of_values_A1 f fb.hB1
    (int_vec_to_rat.1.1.mono square_cubic_bound) (int_vec_to_rat.2.mono square_cubic_bound) ?_) (approximation_growth_bounds.approximate_function (k := 179) hR (by
      have := approximation_growth_bounds.up (k := 179) n1; have := approximation_growth_bounds.up (k := 179) scalar_coefficient_map; have := approximation_growth_bounds.up (k := 179) e1; have := approximation_growth_bounds.up (k := 179) (approximation_growth_bounds.E_add_cancel 9 146 R).le; have := approximation_growth_bounds.up (k := 179) (approximation_growth_bounds.E_add_cancel 17 146 R).le; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  · rintro _ ⟨δ, hδ, T', h', rfl⟩
    obtain ⟨P', r1, r2⟩ := homogeneous_poly_zero_transfer graded_alg_hom_iterated i hP
    obtain ⟨t, -, ht⟩ := ((graded_alg_hom_iterated.mem δ).1 hδ).2 T' h'.1
    rw [ht, val_eval_in_subring hP, (r2 T' h'.1 (group_action_preserves_subset G l i h'.1)).1 (p2 k (matrix_right_inverse.trans e1) P' r1 (fun j => one_le_two_pow_nat j ▸
      (r2 _ (one_le_I_one j).1 (group_action_preserves_subset G l i (one_le_I_one j).1)).2 (H j)) _ (x.kernel_membership_iff_stability.1 (y.le ⟨_, h', rfl⟩))), mul_zero]
  · have := (p1 j).2.multiplicative_action_instance f l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 (units_inv l i)
    rw [← one_le_two_pow_nat, action_inv_right G l i (one_le_I_one j).1] at this
    exact ⟨this.1, this.2.1.imp fun t a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 (approximation_growth_bounds.E_mono_left (by norm_num) R))⟩,
      this.2.2⟩

end good_triples_height.ideal_saturation_main_theorems
