import Proofs.equiv_polynomial_axioms
import Proofs.height_bound_estimates

noncomputable section

open MvPolynomial NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure

namespace ideal_saturation_main_theorems.E.height_bounds_and_monotonicity

variable {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : approximate_eigen_valuation s N K}

theorem monotone_params_transcendence_degree_vanishing {c c' : ℕ} {H H' : ℝ} (l : c ≤ c') (l' : H ≤ H') : exists_field_extension_with_height_bound c H F → exists_field_extension_with_height_bound c' H' F :=
  fun ⟨L, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, g, h1, h2⟩ => ⟨L, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, g, h1.trans l, fun α => domination l' (h2 α)⟩

omit [NumberField K] in
theorem lifted_data [CharZero K] (o : auxiliary_data_spectral_sl2_analytic) (log2_color_count : valuation_ring_transfer_property) (gi : complex_equivalence_condition) (g : good_polynomial_structure_ideal_saturation_main_theorems n d a b F) (φ : K →+* ℂ) {T e' : ℕ} (y : Fin T → K) (h : coefficient_set_matrix_factorization (zero_adjoined_range y) (N - (n + 1)) e' F) :
    ∃ G : Fin (s + 1) → exponential_map_posdef N ℂ, matrix_determinant_polynomial_ideal_saturation_main_theorems G = map φ F ∧ (∀ j, (G j).totalDegree ≤ d) ∧ (∀ k, approximation_sequence n d a b k G) ∧ coefficient_set_matrix_factorization (zero_adjoined_range (φ ∘ y)) (N - (n + 1)) e' (matrix_determinant_polynomial_ideal_saturation_main_theorems G) := by
  have g' := ((o.h_invariance_props s N n d a b K F).2 ℂ φ).2 g
  obtain ⟨G, gb_result, hG⟩ := o.nonvanishing_det s N n d a b ℂ _ g'
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  refine ⟨G, gb_result.symm, fun j => (hom j).totalDegree_le, (gi s N n d a b G hom).1 (gb_result ▸ g'), ?_⟩
  have := (log2_color_count s N _ d e' K ℂ φ F g.additive_map_vanishes_on_closure).1 _ h
  rwa [zero_adjoined_range, Set.image_insert_eq, map_zero, ← Set.range_comp, gb_result] at this

theorem base_case_implies_step (o : auxiliary_data_spectral_sl2_analytic) (e : environment_bundle) (log2_color_count : valuation_ring_transfer_property) : complex_equivalence_condition → integral_solution_existence_computable_height_bounds_4 → embedding_height_bound_main_implication_chain_5 → primitive_recursive_height_discriminant → representable_via case_a_positive_b_zero_interpolation → base_change_height_bound := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, equivariant_matrix⟩ ⟨E, pE, matrix_divisibility_implies_subspace_preservation, h3, ideal_generation_bounds⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have curry_pair : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have power_of_two_bound_approximation_framework : Computable fun u => cm u * (1 + 1) + ((matrix_divisibility_implies_subspace_preservation u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.closure_under_arithmetic_2 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, power_of_two_bound_approximation_framework.comp curry_pair, fun σ s N n d a b K _ _ F sz a0 g index_three M M0 gt_implies_trivial_gt => ?_⟩
  obtain ⟨H, H0, hH⟩ := sigma_tendsto_at_top o.height_bound_14 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH gt_implies_trivial_gt
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, gb_result, polynomial_evaluation_pairing, ap, gc'⟩ := lifted_data o log2_color_count gi g φ y gc
  obtain ⟨k, beta_r_times_V_b1_eq_M1_c_minus_a, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (polynomial_evaluation_pairing j).trans (by omega)⟩
  obtain ⟨p, conditional_select, τ', fourier_coefficient, mv⟩ := P ⟨a0, index_three⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, lattice_relation⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 fourier_coefficient
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := ideal_generation_bounds u k p _ _ K y τ (by omega) conditional_select (Nat.mul_pos M0 d.factorial_pos) lattice_relation fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have torsion_bound_explicit : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact monotone_params_transcendence_degree_vanishing (Nat.mul_le_mul_right _ (by omega)) ((e.computable_height_bound_3 (cm u) _ _ _ 1 _ 1 r1 torsion_bound_explicit).2.2.2.2.2.2.1 (one_mul _).ge).1
    (equivariant_matrix u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (torsion_bound_explicit.trans (e.computable_height_bound_3 _ 0 _ 0 0 _ 1 r1 torsion_bound_explicit).1) (gb_result ▸ mv) fun i =>
      domination ((Real.exp_le_exp.2 (ht i)).trans (up e.computable_height_bound_3 (matrix_divisibility_implies_subspace_preservation u) r1 M0 D1 (u := u) (by omega))) (o.height_bound_14 K _).1)

theorem computable_height_growth_bound_under_hypotheses (o : auxiliary_data_spectral_sl2_analytic) (e : environment_bundle) (log2_color_count : valuation_ring_transfer_property) : monotone_majorization → complex_equivalence_condition → integral_solution_existence_computable_height_bounds_4 → embedding_height_bound_main_implication_chain_5 → field_embedding_compatibility_main_implication_chain_5 → number_field_solution_height_bound → representable_via case_a_positive_b_positive_interpolation → computable_height_growth_bound := by
  rintro equiv_fin_to_finsupp gi ⟨c1, h1, H1⟩ ⟨cm, hm, equivariant_matrix⟩ tt ⟨E, pE, matrix_divisibility_implies_subspace_preservation, h3, ideal_generation_bounds⟩ fd J left_kernel_of_one_minus_eps
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).2.1
  have power_sum_product_bound : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).2.2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have combined_param : Computable fun u => u * (3 * (u * (2 * u) ^ u)) := mu i0 (mu (cs 3) (mu i0 (power_sum_product_bound (mu (cs 2) i0) i0)))
  obtain ⟨s2, s2_computable, e2⟩ : ∃ s2 : ℕ → ℕ, Computable s2 ∧ ∀ u, s2 u = u + u * (3 * (u * (2 * u) ^ u)) * J (cm u + u) * (2 * u) ^ cm u + u * (3 * (u * (2 * u) ^ u)) :=
    ⟨_, ad (ad i0 (mu (mu combined_param (left_kernel_of_one_minus_eps.comp (ad hm i0))) (power_sum_product_bound (mu (cs 2) i0) hm))) combined_param, fun _ => rfl⟩
  obtain ⟨c2, h2, H2⟩ := fd (fun s k => E (s2 (s + k))) ((pE.comp s2_computable).comp Primrec.nat_add.to_comp).to₂
  obtain ⟨W, power_of_two_bound_approximation_framework, threshold_max_approximation_framework, lift_p_exists⟩ := equiv_fin_to_finsupp (fun u => cm u * (1 + 1) + ((matrix_divisibility_implies_subspace_preservation (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 + u)
    (ad (ad (ad (mu hm (cs _)) (ad (ad (mu (ad (ad (h3.comp s2_computable) (cs 1)) (cs 1)) (cs _)) (ad (ad ((e.closure_under_arithmetic_2 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)) i0)
  have pos_semidef_offdiag_bound : Computable fun σ => σ + c1 σ + c1 σ := ad (ad i0 h1) h1
  refine ⟨fun σ => W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)), power_of_two_bound_approximation_framework.comp (ad pos_semidef_offdiag_bound (h2.comp pos_semidef_offdiag_bound)), fun σ s N n d a b K _ _ F sz a0 g index_three real_span_lie M H M0 H0 gt_implies_trivial_gt hH => ?_⟩
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH gt_implies_trivial_gt
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, gb_result, polynomial_evaluation_pairing, ap, gc'⟩ := lifted_data o log2_color_count gi g φ y gc
  obtain ⟨k, beta_r_times_V_b1_eq_M1_c_minus_a, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (polynomial_evaluation_pairing j).trans (by omega)⟩
  obtain ⟨p, conditional_select, τ', fourier_coefficient, mv⟩ := P ⟨a0, index_three⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, lattice_relation⟩ := (tt _ K ℂ φ _ k p y τ').1 fourier_coefficient
  have lc := (lift_p_exists _).trans (threshold_max_approximation_framework (Nat.add_le_add_left beta_r_times_V_b1_eq_M1_c_minus_a (σ + c1 σ + c1 σ)))
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c1 σ + c1 σ + k := ⟨_, rfl⟩
  beta_reduce at lattice_relation lc ⊢
  rw [← hu] at lattice_relation lc
  generalize W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)) = c at lc ⊢
  have ht := ideal_generation_bounds (s2 u) k _ p _ K y τ (by rw [e2]; omega) (Nat.mul_pos M0 d.factorial_pos) lattice_relation fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have torsion_bound_explicit : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  refine ⟨cm u + u, by omega, by omega, fun H' h_upper_bound_5 hJ' => ?_⟩
  have uniform_exponent_for_power_equality_in_number_fields : finrank ℚ K ≤ u := by omega
  have curry_pair : c1 σ ≤ u := by omega
  have cross_term_matrix := fun i => log_height_upper_bound_height_bounds_and_monotonicity o.height_bound_14 (hy i).1
  have U := up e.computable_height_bound_3 (matrix_divisibility_implies_subspace_preservation (s2 u) + 1) r1 M0 D1 (d := d) (u := u) (by omega)
  have symmetry_condition := torsion_bound_explicit.trans (e.computable_height_bound_3 ((matrix_divisibility_implies_subspace_preservation (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) 0 _ 0 0 _ 1 r1 torsion_bound_explicit).1
  have etale_lifting := ((e.computable_height_bound_3 (cm u) ((matrix_divisibility_implies_subspace_preservation (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) _ _ 1 _ 1 r1 torsion_bound_explicit).2.2.2.2.2.2.1 (one_mul _).ge).1.trans
    ((e.computable_height_bound_3 _ c _ _ 0 _ _ r1 torsion_bound_explicit).2.2.1 (by omega) le_rfl le_rfl)
  refine monotone_params_transcendence_degree_vanishing (Nat.mul_le_mul_right _ (by omega)) ((exists_root_extending_independent_tuple r1 h_upper_bound_5).1.trans_le (mul_le_mul_of_nonneg_right etale_lifting (by positivity)))
    (equivariant_matrix u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (one_le_mul_of_one_le_of_one_le symmetry_condition (exists_root_extending_independent_tuple (B := 1) r1 h_upper_bound_5).2) (gb_result ▸ mv) fun i =>
      domination (fin r1 uniform_exponent_for_power_equality_in_number_fields curry_pair H0 h_upper_bound_5 D1 hJ' cross_term_matrix U ((ht i).trans_eq (by rw [← e2]))) (o.height_bound_14 K _).1)

end ideal_saturation_main_theorems.E.height_bounds_and_monotonicity
