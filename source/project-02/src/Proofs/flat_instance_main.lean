import Proofs.height_one_valuation_witness
import Proofs.cubic_weighted_sum_bound

open scoped BigOperators
open Classical
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

open flat_main_implication_chain entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions in
theorem flat_one_instance : flat_main_implication_chain := by
  intro h2 hloc hcc hfin hinf hsum h_bound_97 reduce_polynomial_identity_to_S hmono F _ _ x θ a b r hr hb hθ h_approx_bound_16 hineq
  have norm_inv_two_real_le_one : 2 ≤ r := by omega
  have habc : a * b * (a + b) ≠ 0 := hb.eq.2
  have hS : ∀ v, v ∈ prime_count_in_range a b habc ↔ a * b * (a + b) ∈ v.asIdeal := mem_prime_factors_iff_dvd a b habc
  have h_formally_smooth_8 := hsum F x θ a b (prime_count_in_range a b habc) (top a b) (defect_at_b a b) (low a b) hb hS
    (fun v _ => ⟨index_bounded_by_top a b v, valuation_decomposition_flat_valuation_multiplicativity a b v⟩) (low_le_K a b)
  dsimp only at h_formally_smooth_8
  obtain ⟨A1, A2, coeff_map_ideal_image, homogeneous_ideal_membership, etale_subring_valuation⟩ := h_formally_smooth_8
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have top_val_eq : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ top_val v := fun v => Real.log_nonneg (by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this)
  have ha0 : a ≠ 0 := fun h => habc (by rw [h]; ring)
  have corollary_Q : b ≠ 0 := fun h => habc (by rw [h]; ring)
  have h_mul_eq_one : a + b ≠ 0 := fun h => habc (by rw [h]; ring)
  have add_order_eq_n : ∀ v, ∀ i, to_fin_conversion v (![a, b, a + b] i) ≤ to_fin_conversion v (a * b * (a + b)) := by
    intro v i
    rw [height_one_valuation_mul v (mul_ne_zero ha0 corollary_Q) h_mul_eq_one, height_one_valuation_mul v ha0 corollary_Q]
    fin_cases i <;> simp <;> omega
  have hex : ∀ v, defect_at_b a b v ≤ to_fin_conversion v (a * b * (a + b)) := fun v => (Nat.sub_le _ _).trans (add_order_eq_n v _)
  have h_sum_defect_nonneg : 0 ≤ ∑ v ∈ prime_count_in_range a b habc, (defect_at_b a b v : ℝ) * top_val v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (top_val_eq v)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (4 * r : ℝ) ≤ θ := by
    have defect_sum_bound_2 : ∑ v ∈ prime_count_in_range a b habc, (defect_at_b a b v : ℝ) * top_val v ≤
        ∑ v ∈ prime_count_in_range a b habc, (to_fin_conversion v (a * b * (a + b)) : ℝ) * top_val v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hex v) (top_val_eq v)
    have h1 : (finrank ℚ F : ℝ) * (3 * diophantine_approximation_height_bounds.ht x - 8) ≤ finrank ℚ F * (3 * θ) := by linarith
    have := le_of_mul_le_mul_left h1 hd
    nlinarith
  have hT := pos_flat_valuation_multiplicativity r (by omega)
  have hk := fifty_times_product_le r (by omega)
  have h_siegel_exists : 0 ≤ θ := le_trans (height_nonneg_number_field_approximation_and_witt_vectors_2 a) hb.le.1
  choose t ht using exists_good_tuple hcc norm_inv_two_real_le_one hfin hinf hb h4 (prime_count_in_range a b habc) hS
  refine ⟨⟨θ, masked_perturbed_ratio_flat_main_constructions r, evaluation_2 a b t, (fun f => f.constraint_vector), (fun f => f.lead ^ omega_tprod r),
      (fun f => omega_tprod r * f.height_bound_flat_polynomial_setup), (fun f ψ => ∏ s, f.submodule_2 s ^ (ψ s : ℕ)),
      (fun f ψ => ∑ s, (ψ s : ℕ) * f.weight_tuple s), use hcc norm_inv_two_real_le_one θ a b (prime_count_in_range a b habc) t,
      prime_count_in_range a b habc, mk_word hcc norm_inv_two_real_le_one a b, up hcc norm_inv_two_real_le_one θ a b t, (fun v => .inr (low a b v)),
      defect_quantity hcc norm_inv_two_real_le_one θ a b t, 250000 * r + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun i => ?_, ?_⟩
  · refine ⟨hb.le.2.2.2, top_upper_bound_threshold_count_coefficient_bounds r (by omega), fun l => ?_⟩
    obtain ⟨hw0, hwk⟩ := (h_bound_97 r (omega_tprod r) (flat_polynomial_degree r) (.inr 0) hT hk).1 l
    refine ⟨hw0, hwk, ?_⟩
    rcases l with i | ⟨f, i⟩
    · fin_cases i
      · exact ⟨element_in_special_subring h2 hloc hb.mem.1, by simpa [evaluation_2, masked_perturbed_ratio_flat_main_constructions] using hb.le.1⟩
      · exact ⟨element_in_special_subring h2 hloc hb.mem.2, by simpa [evaluation_2, masked_perturbed_ratio_flat_main_constructions] using hb.le.2.1⟩
    · exact ⟨((ht f).1.flat.2 i).1, by simpa [evaluation_2, masked_perturbed_ratio_flat_main_constructions] using ((ht f).1.flat.2 i).2⟩
  · intro f
    refine ⟨(h_bound_97 r (omega_tprod r) (flat_polynomial_degree r) f hT hk).2.1, ?_⟩
    rw [aeval_rename_invariance a b t f (rename_fixes_flat_valuation_multiplicativity_5 f)]
    exact (ht f).1.rel
  · intro f
    refine ⟨(h_bound_97 r (omega_tprod r) (flat_polynomial_degree r) f hT hk).2.2.1, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ (aeval_lead_nonzero_alt θ a b t (ht f).1)
    · rw [map_pow]
      calc log_house (aeval (evaluation_2 a b t) f.lead ^ omega_tprod r) ≤ omega_tprod r * log_house (aeval (evaluation_2 a b t) f.lead) := height_pow_ineq _ _
        _ ≤ omega_tprod r * (f.height_bound_flat_polynomial_setup * θ) := by gcongr; exact height_bound_leading_coefficient θ a b t (ht f).1 h_siegel_exists
        _ = _ := by push_cast; ring
  · intro f ψ _
    refine ⟨(h_bound_97 r (omega_tprod r) (flat_polynomial_degree r) f hT hk).2.2.2.2 ψ, ?_⟩
    rw [map_prod]
    refine (valuation_finprod_submultiplicative _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [map_pow, aeval_rename_invariance a b t f (rename_preserves_vertex_value f s)]
    refine (height_pow_ineq _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ht f).1.form s).2 (by positivity)
  · intro v frame_derivative_formula ψ hψ
    show _ ∈ v.asIdeal ^ ⌈local_target hcc norm_inv_two_real_le_one θ a b t (mk_word hcc norm_inv_two_real_le_one a b v) (.inl v)⌉₊
    generalize hf : mk_word hcc norm_inv_two_real_le_one a b v = f at hψ ⊢
    have hmem := (Finset.mem_filter.1 hψ).2 (.inl v) ⟨frame_derivative_formula, hf⟩
    have kernel_nonzero : ∀ s, aeval (flat_vector_construction a b (t f)) (f.submodule_2 s) ≠ 0 := fun s => ((ht f).1.form s).1
    apply height_one_valuation_ideal_membership
    have heq : aeval (evaluation_2 a b t) (∏ s, f.submodule_2 s ^ (ψ s : ℕ)) =
        ∏ s, aeval (flat_vector_construction a b (t f)) (f.submodule_2 s) ^ (ψ s : ℕ) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aeval_rename_invariance a b t f (rename_preserves_vertex_value f s)]
    rw [heq, valuation_product_equals_sum v _ _ (fun s => pow_ne_zero _ (kernel_nonzero s))]
    simp only [valuation_nat_pow_scales v (kernel_nonzero _)]
    rw [Nat.ceil_le]
    push_cast
    exact hmem
  · intro v ψ hψ
    show v _ * Real.exp (defect_quantity hcc norm_inv_two_real_le_one θ a b t v + _) ≤ _
    unfold defect_quantity
    have hmem := (Finset.mem_filter.1 hψ).2 (.inr v) rfl
    generalize hj : low a b v = j at hψ hmem ⊢
    have kernel_nonzero : ∀ s, ((aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.submodule_2 (Sum.inr j : combinatorial_data_structure r) s) : 𝓞 F) : F) ≠ 0 := fun s h =>
      ((ht (.inr j)).1.form s).1 (by exact_mod_cast h)
    have hpos : ∀ s, 0 < v ((aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.submodule_2 (Sum.inr j : combinatorial_data_structure r) s) : 𝓞 F) : F) := fun s =>
      (InfinitePlace.pos_iff).2 (kernel_nonzero s)
    have heq : aeval (evaluation_2 a b t) (∏ s, combinatorial_data_structure.submodule_2 (Sum.inr j : combinatorial_data_structure r) s ^ (ψ s : ℕ)) =
        ∏ s, aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.submodule_2 (Sum.inr j : combinatorial_data_structure r) s) ^ (ψ s : ℕ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aeval_rename_invariance a b t _ (rename_preserves_vertex_value _ s)]
    have hlead : combinatorial_data_structure.lead (Sum.inr j : combinatorial_data_structure r) = combinatorial_data_structure.submodule_2 (Sum.inr j : combinatorial_data_structure r) 5 := by
      simp [combinatorial_data_structure.lead, combinatorial_data_structure.stdBasis_x, combinatorial_data_structure.shift, combinatorial_data_structure.e, combinatorial_data_structure.submodule_2]
    have heq' : aeval (evaluation_2 a b t) (combinatorial_data_structure.lead (Sum.inr j : combinatorial_data_structure r) ^ omega_tprod r) =
        aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.submodule_2 (Sum.inr j : combinatorial_data_structure r) 5) ^ omega_tprod r := by
      rw [map_pow, aeval_rename_invariance a b t _ (rename_preserves_lead _), hlead]
    rw [heq, heq']
    push_cast
    rw [map_prod, map_pow]
    simp only [map_pow]
    have hA : 0 < ∏ s, v ((aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.submodule_2 (Sum.inr j : combinatorial_data_structure r) s) : 𝓞 F) : F) ^ (ψ s : ℕ) :=
      Finset.prod_pos fun s _ => pow_pos (hpos s) _
    rw [← Real.exp_log hA, ← Real.exp_log (pow_pos (hpos 5) _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Real.log_prod fun s _ => (pow_pos (hpos s) _).ne', Real.log_pow]
    simp only [Real.log_pow]
    have nonvanishing_log_representation : ∀ s, Real.log (v ((aeval (flat_vector_construction a b (t (.inr j))) (combinatorial_data_structure.submodule_2 (Sum.inr j : combinatorial_data_structure r) s) : 𝓞 F) : F)) =
        combinatorial_data_structure.weight_tuple (Sum.inr j : combinatorial_data_structure r) s * θ - local_vector θ a b t (.inr j) (.inr v) s := fun s => by
      show _ = _ - (_ - _); ring
    simp only [nonvanishing_log_representation]
    have hlo : combinatorial_data_structure.weight_sum_flat_polynomial_setup (Sum.inr j : combinatorial_data_structure r) (local_vector θ a b t (.inr j) (.inr v)) = local_vector θ a b t (.inr j) (.inr v) 5 := by
      simp [combinatorial_data_structure.weight_sum_flat_polynomial_setup, combinatorial_data_structure.e]
    have h_log_height_10 : (combinatorial_data_structure.height_bound_flat_polynomial_setup (Sum.inr j : combinatorial_data_structure r) : ℝ) = combinatorial_data_structure.weight_tuple (Sum.inr j : combinatorial_data_structure r) 5 := by
      simp [combinatorial_data_structure.height_bound_flat_polynomial_setup, combinatorial_data_structure.shift, combinatorial_data_structure.e, combinatorial_data_structure.weight_tuple, combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions]
    rw [hlo]
    push_cast
    rw [h_log_height_10]
    have h2 : ∑ s, (ψ s : ℝ) * (combinatorial_data_structure.weight_tuple (Sum.inr j : combinatorial_data_structure r) s * θ - local_vector θ a b t (.inr j) (.inr v) s) =
        (∑ s, (ψ s : ℝ) * combinatorial_data_structure.weight_tuple (Sum.inr j : combinatorial_data_structure r) s) * θ - ∑ s, (ψ s : ℝ) * local_vector θ a b t (.inr j) (.inr v) s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    push_cast at hmem
    nlinarith [hmem]
  · have hR : normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ θ := by
      have h := hb.le.2.2.2
      unfold m3_bound_coefficient at h
      push_cast at h
      nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
    exact weighted_sum_bound_flat_valuation_multiplicativity _ top_val_eq (fun v => by positivity) (theta_minus_log_nonneg hcc norm_inv_two_real_le_one θ a b _ t ht)
      (fun v frame_derivative_formula => up_q_S_plus_z_pow_C_bound hcc norm_inv_two_real_le_one θ a b _ t ht v frame_derivative_formula (valuation_nonneg_on_ideal_flat_valuation_multiplicativity v habc ((hS v).1 frame_derivative_formula)) (hex v))
      (absolute_value_bound_at_infinite_place hcc norm_inv_two_real_le_one θ a b _ t ht) (by exact_mod_cast InfinitePlace.sum_mult_eq) coeff_map_ideal_image etale_subring_valuation hR h4
      (by exact_mod_cast pos_flat_valuation_multiplicativity r (by omega)) (by positivity) hd.le (cubic_bound_on_scaled_expression r (by omega))
  · have hP : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (theta_minus_log_nonneg hcc norm_inv_two_real_le_one θ a b _ t ht v)
    have hT' : (omega_tprod r : ℝ) = 100000 * r := by unfold omega_tprod; push_cast; ring
    have hF := Finset.sum_le_sum fun v frame_derivative_formula => mul_le_mul_of_nonneg_right
      (main_inequality_lower_bound hcc norm_inv_two_real_le_one θ a b (prime_count_in_range a b habc) t ht v frame_derivative_formula) (top_val_eq v)
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (infinite_place_lower_bound_flat_valuation_multiplicativity hcc norm_inv_two_real_le_one θ a b (prime_count_in_range a b habc) t ht v) (by positivity : (0 : ℝ) ≤ v.mult)
    have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hL : (r : ℝ) * ∑ v ∈ prime_count_in_range a b habc, (height_one_adjustment_value hcc norm_inv_two_real_le_one a b v : ℝ) * top_val v ≤
        r * ∑ v ∈ prime_count_in_range a b habc, ((min (defect_at_b a b v) 1 : ℕ) : ℝ) * top_val v +
        (r + 2) * ∑ v ∈ prime_count_in_range a b habc, (different_multiplicity v : ℝ) * top_val v + ∑ v ∈ prime_count_in_range a b habc, (defect_at_b a b v : ℝ) * top_val v := by
      have := Finset.sum_le_sum fun v (_ : v ∈ prime_count_in_range a b habc) => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (limit_additivity_and_step_formula hcc norm_inv_two_real_le_one a b v).2.2 : (r : ℝ) * (height_one_adjustment_value hcc norm_inv_two_real_le_one a b v : ℝ) ≤
          r * ((min (defect_at_b a b v) 1 : ℕ) : ℝ) + (r + 2) * (different_multiplicity v : ℝ) + (defect_at_b a b v : ℝ)) (top_val_eq v)
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
      linarith [this]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hF
    simp only [← mul_assoc a b (a + b)] at hF
    have hI' : ∀ v : InfinitePlace F, (v.mult : ℝ) * ((100000 * r - 100003 : ℝ) *
        (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r)) =
        (100000 * r - 100003 : ℝ) * ((v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)))) -
        (600000 * r ^ 2 + 20 * r) * (v.mult : ℝ) := fun v => by ring
    simp only [hI', Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hI
    set bounded_subspace_existence := ∑ v ∈ prime_count_in_range a b habc, (defect_at_b a b v : ℝ) * top_val v with bounded_subspace_def
    set analytic_independent_extension := ∑ v ∈ prime_count_in_range a b habc, (to_fin_conversion v (![b, a, a] (top a b v)) : ℝ) * top_val v with h_analytic_indep
    set SL := ∑ v ∈ prime_count_in_range a b habc, (height_one_adjustment_value hcc norm_inv_two_real_le_one a b v : ℝ) * top_val v with h_sl_def
    set param_ineq := ∑ v ∈ prime_count_in_range a b habc, (to_fin_conversion v (a * b * (a + b)) : ℝ) * top_val v with h_sum_def_2
    set PP := ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) with place_sum_def
    have G := real_parametric_inequality_bound r (finrank ℚ F) (diophantine_approximation_height_bounds.ht x) θ (diophantine_approximation_height_bounds.normalized_varying_places_height x) (normalized_log_discriminant_algebraic_number_theory_minkowski F) _ _ _ _ _ _ _ hr' hd hθ h_approx_bound_16 hineq
      h_sum_defect_nonneg hP hL homogeneous_ideal_membership etale_subring_valuation A1 A2 coeff_map_ideal_image
    rw [hT'] at hF
    beta_reduce
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (le_trans G (le_trans (le_of_eq ?_) (add_le_add hF hI)))
    · clear * -; ring
    · clear_value bounded_subspace_existence analytic_independent_extension SL param_ineq PP
      clear * -
      ring
  · exact ⟨rfl, rfl⟩
  · intro p _ hp B A P half_r_s_eq hP
    have k_at_least_three := chain_antitone r (by omega)
    have h_cd_positive : omega_tprod r * flat_degree_bound r < p := by have := product_plus_one_le r (by omega); omega
    have hp2 : p ≠ 2 := by have := product_plus_one_le r (by omega); unfold omega_tprod at this h_cd_positive; omega
    have h_divides : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 3 := by
      have h3 := (reduce_polynomial_identity_to_S p r (.inr 0) Empty (fun e => e.elim) (fun e => e.elim) (B 0) (A 0) hp2
        (by have := exponent_lt r (by omega) (.inr 0 : combinatorial_data_structure r); omega) (half_r_s_eq 0) (fun e => e.elim)).1
      rw [← hP (.inr 0)]; exact h3
    refine ⟨?_, fun f => ?_⟩
    · have := pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_divides (omega_tprod r)
      rw [mem_closed_sublevel_iff] at this ⊢
      intro m hm
      refine (this m hm).trans ?_
      have : (omega_tprod r : ℝ) * 3 ≤ flat_polynomial_degree r := by exact_mod_cast (by
          have z_sub_x_ne_zero : 3 ≤ flat_degree_bound r := by unfold flat_degree_bound; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
          have := product_plus_one_le r (by omega)
          have := Nat.mul_le_mul_left (omega_tprod r) z_sub_x_ne_zero
          omega : omega_tprod r * 3 ≤ flat_polynomial_degree r)
      exact_mod_cast this
    · have hO := reduce_polynomial_identity_to_S p r f {w : valuation_subring_data_reduced_basis_valuation F // relevant_place hcc norm_inv_two_real_le_one a b (prime_count_in_range a b habc) f w}
        (fun w => local_vector θ a b t f w.1) (fun w => modified_energy_functional hcc norm_inv_two_real_le_one θ a b t f w.1) (B f.build_frame) (A f.build_frame) hp2
        (by have := exponent_lt r (by omega) f; omega) (half_r_s_eq _) (fun w => existence_of_good_bound_at_place hcc norm_inv_two_real_le_one θ a b _ t ht f w.1 w.2)
      rw [hP f] at hO
      have hmem := Submodule.mem_inf.1 hO.2
      refine hmono p (move_type r) (combinatorial_data_structure r) {w : valuation_subring_data_reduced_basis_valuation F // relevant_place hcc norm_inv_two_real_le_one a b (prime_count_in_range a b habc) f w} (masked_perturbed_ratio_flat_main_constructions r)
        (fun f => f.constraint_vector) f.submodule_2 f.weight_tuple (fun w => local_vector θ a b t f w.1) (flat_degree_bound r) (omega_tprod r) (flat_polynomial_degree r)
        (250000 * r + 1 + omega_tprod r * f.height_bound_flat_polynomial_setup) (f.height_bound_flat_polynomial_setup + 5 / 2 + 1 / (2 * p))
        (fun w => f.weight_sum_flat_polynomial_setup (local_vector θ a b t f w.1) + modified_energy_functional hcc norm_inv_two_real_le_one θ a b t f w.1 +
          (1 / 2 - 1 / (2 * p)) * local_vector θ a b t f w.1 1) f.lead P (use hcc norm_inv_two_real_le_one θ a b (prime_count_in_range a b habc) t f)
        (fun w s => (existence_of_good_bound_at_place hcc norm_inv_two_real_le_one θ a b _ t ht f w.1 w.2).nonneg s)
        (fun s => (h_bound_97 r (omega_tprod r) (flat_polynomial_degree r) f hT hk).2.2.2.1 s) hmem.1 hmem.2 ?_ k_at_least_three ?_
      · have hp' : (omega_tprod r : ℝ) < p := by exact_mod_cast h_cd_positive.trans_le' (Nat.le_mul_of_pos_right _ (by unfold flat_degree_bound; positivity))
        have h1 : (omega_tprod r : ℝ) * (1 / (2 * p)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith [(by positivity : (0 : ℝ) ≤ omega_tprod r)])]; linarith
        have hT' : (omega_tprod r : ℝ) = 100000 * r := by unfold omega_tprod; push_cast; ring
        have e1 : (omega_tprod r : ℝ) * (f.height_bound_flat_polynomial_setup + 5 / 2 + 1 / (2 * p)) =
            omega_tprod r * f.height_bound_flat_polynomial_setup + 250000    * r + omega_tprod r * (1 / (2 * p)) := by
          linear_combination (5 / 2 : ℝ) * hT'
        refine le_trans (le_of_eq e1) ?_
        push_cast
        linarith
      · intro ψ hψ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have h := hψ ⟨w, hw⟩
        have h_eq_image := (existence_of_good_bound_at_place hcc norm_inv_two_real_le_one θ a b _ t ht f w hw).nonneg 1
        have hp' : (omega_tprod r : ℝ) ≤ p := by
          exact_mod_cast (h_cd_positive.trans_le' (Nat.le_mul_of_pos_right _ (by unfold flat_degree_bound; positivity))).le
        have h_t_pos_2 : (0 : ℝ) < omega_tprod r := by exact_mod_cast hT
        have hq : 1 / (2 * (p : ℝ)) ≤ 1 / (2 * omega_tprod r) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have key : (omega_tprod r : ℝ) * ((1 / 2 - 1 / (2 * omega_tprod r)) * local_vector θ a b t f w 1) ≤
            omega_tprod r * ((1 / 2 - 1 / (2 * p)) * local_vector θ a b t f w 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h_eq_image) h_t_pos_2.le
        unfold local_target
        simp only at h
        nlinarith [key, h]

end bounded_height_framework.Flat.paired_orthogonality
