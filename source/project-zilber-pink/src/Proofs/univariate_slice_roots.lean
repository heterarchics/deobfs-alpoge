import Proofs.bounded_power_solutions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.Y
open MvPolynomial W K Filter
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)

theorem product_height_bound_galois_field_extension_polynomial_bounds {ι : Type} (s : Finset ι) {d : ι → ℂ} {X : ℝ} (h : ∀ i ∈ s, bounded_integral_element_conjecture_hypothesis_coercions X (d i)) : bounded_integral_element_conjecture_hypothesis_coercions (s.card * X) (∏ i ∈ s, d i) :=
  ⟨IsIntegral.prod _ fun i m => (h i m).1, fun σ => by
    rw [map_prod, norm_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => (h i m).2 σ⟩
theorem integral_element_in_valuation_subring_galois_field_extension_polynomial_bounds {d : ℂ} {X : ℝ} (h : bounded_integral_element_conjecture_hypothesis_coercions X d) (O : ValuationSubring ℂ) : d ∈ O :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.1.tower_top (A := O)); e ▸ w.2
variable {e : ℕ} {q : Fin e → MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra} {x : Fin e → ℂ}
abbrev top_level_sigma_equals_base (q : Fin e → MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra) (x : Fin e → ℂ) (i : Fin e) : Polynomial ℂ := (coprimality_of_Z_up i (q i)).map (int_weight_to_lie x)
theorem twisted_sequence_initial_value {i} (h : int_weight_to_lie x (q i) ≠ 0) : (top_level_sigma_equals_base q x i).coeff 0 ≠ 0 := (variable_substitution_constant_coeff _ x).trans_ne h
theorem univariate_slice_nonzero {i} (h : int_weight_to_lie x (q i) ≠ 0) : top_level_sigma_equals_base q x i ≠ 0 := fun z => twisted_sequence_initial_value h (by rw [z, Polynomial.coeff_zero])
theorem univariate_slice_roots_characterization {i} (h : int_weight_to_lie x (q i) ≠ 0) {r : ℂ} : r ∈ (top_level_sigma_equals_base q x i).roots ↔ int_weight_to_lie (x + Pi.single i r) (q i) = 0 := by
  rw [Polynomial.mem_roots (univariate_slice_nonzero h), Polynomial.IsRoot, variable_substitution_eval]
theorem univariate_slice_degree_bound (i : Fin e) : (top_level_sigma_equals_base q x i).natDegree ≤ (q i).totalDegree := Polynomial.natDegree_map_le.trans variable_substitution_degree_bound.1
theorem univariate_slice_root_count_bound (i : Fin e) : (top_level_sigma_equals_base q x i).roots.toFinset.card ≤ (q i).totalDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (univariate_slice_degree_bound i))
theorem theta_log_map (fr : valuation_embedding_counting) : bounded_power_solution_prop := fun e n => by
  obtain ⟨c, h1⟩ := main_auxiliary_existence_polynomial_coefficient_bounds_approximation fr e n
  have p := (((transcendental_witness.const (e + 1)).mul (transcendental_witness.identity_is_polynomial_growth.add (transcendental_witness.const 2))).mul transcendental_witness.identity_is_polynomial_growth)
  replace p := ((p.add p).add (transcendental_witness.const 2)).pow c
  obtain ⟨c', h2⟩ := ((((transcendental_witness.identity_is_polynomial_growth.pow e).mul p).add p).add ((((transcendental_witness.const e).mul transcendental_witness.identity_is_polynomial_growth).add (transcendental_witness.const 1)).mul transcendental_witness.identity_is_polynomial_growth)).exists
  refine ⟨c', fun κ _ ω j o o' q Q w B hn h => ?_⟩
  obtain ⟨Q_nonneg_diagonal, surj_valuation_struct, e_base_sequence⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have schwarz_form_and_metric_smoothness : 0 ≤ X := hX ▸ by positivity
  have extract_witness_from_existential_bounded_field_degree_framework : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right e_base_sequence
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 surj_valuation_struct).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.to_mvpolynomial i).2.1
  have n1 := fun i => (h.to_mvpolynomial i).1.1
  have shift_two := fun i => (h.to_mvpolynomial i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have degree_triple : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (top_level_sigma_equals_base q x i).roots := fun i c => (univariate_slice_roots_characterization (n0 i)).2 (shift_two i _ c (by simp))
  let F := Fintype.piFinset fun i => (top_level_sigma_equals_base q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ kl_pair_conditions q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (univariate_slice_roots_characterization (n0 i)))
  have hz : ∀ s ⊆ F, bounded_integral_element_conjecture_hypothesis_coercions ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (product_height_bound_galois_field_extension_polynomial_bounds s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (univariate_slice_root_count_bound i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have star_pair_index : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) extract_witness_from_existential_bounded_field_degree_framework)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (top_level_sigma_equals_base q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (degree_triple i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (top_level_sigma_equals_base q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (integral_element_in_valuation_subring_galois_field_extension_polynomial_bounds (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, coeff_in_subring_polynomial_coefficient_bounds_approximation (O := O.toSubring) (twisted_sequence_initial_value (n0 i)) (k i) _, (congrArg (· ∈ O) (star_pair_index _ i l)).mpr (neg_mem (k i _ (degree_triple i l)))]
  · choose f m k using fun i => (top_level_sigma_equals_base q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (degree_triple i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (top_level_sigma_equals_base q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 extract_witness_from_existential_bounded_field_degree_framework)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (singleton_entropy_lift_bound (twisted_sequence_initial_value (n0 i)) ((univariate_slice_degree_bound i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (star_pair_index _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (degree_triple i l)).trans t')]

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.Y
