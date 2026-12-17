module
public import Proofs.teichmuller_lift_construction
public import Proofs.affine_witt_fiber_weight
public import Proofs.witt_vector_weighted_span
public import Proofs.hilbert_wire_inequality

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
namespace hilbert_nullstellensatz_growth
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration bounded_height_framework.V.graded_valuation_witt_vectors.Affine
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring (hilbert_property_bound)
open bounded_height_framework.height_bound_implications.equal_sums_powers_main (iterated_max_product hilbert_wire_inequality_holds)

theorem hilbert_nullstellensatz_decomposition {s n k κ : ℕ} (clear : evaluation_extension_property_graded_valuation_witt_vectors) (hn : 0 < n)
    (hκ : hilbert_property_bound ((s + 1) * (n - 1)) (n * k) κ) (p : ℕ) [Fact p.Prime] (hp : κ + 2 * (s + 1) * n < p) (K : Type)
    [Field K] [CharP K p] [Infinite K] (Q : witt_mv_polynomial K n (Fin s)) (h_log_height_nonneg_2 : Q ≠ 0) (h_top_le_preimage : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) :
    ∃ (m : ℕ) (J : Fin m → grid_index_type fun _ : Fin s => n) (A : Fin m → witt_mv_polynomial K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ κ + 2 * (s + 1) * n ∧ map_stab p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, degree_2 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (κ + 2 * (s + 1) * n : ℕ) := by
  classical
  obtain ⟨Qs, nonvanishing, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := clear p K (Fin s) n k Q hn h_top_le_preimage
  have h_alg_indep_ext : ev K _ (affine_embedding_option_fin p K s n) Qs = Q := by
    have h1 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (witt_mv_polynomial K n (Fin s)) 1 (teichm_ller_lift p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_teichmuller_id] at h1
    exact h1
  have h_qs_ne_zero : Qs ≠ 0 := fun h => h_log_height_nonneg_2 (by rw [← h_alg_indep_ext, h, map_zero])
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, height_discriminant, h_mem_ideal_3⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_qs_ne_zero nonvanishing le_rfl
  have h_deformation := filtration_membership_span_decomposition nonvanishing (algebra_map_homogeneous_degree_bound (fun _ => hn) hhom) h_mem_ideal_3
  obtain ⟨T, hT⟩ : ∃ T : Set (witt_mv_polynomial K n (Fin s)), T = {x | ∃ J : grid_index_type fun _ : Fin s => n,
      degree_2 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : grid_index_type fun _ : Option (Fin s) => n, degree_2 p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (affine_embedding_option_fin p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : degree_2 p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := weight_bound_from_coeff (p := p) hn hI'
    obtain ⟨t, c, exp_nilpotent_intertiner, hc⟩ := derivation_expansion_with_filtration (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I (by push_cast at hw ⊢; linarith)
    rw [map_mul, exp_nilpotent_intertiner, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_extra_5 : c J = 0
    · rw [h_extra_5, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_extra_5
    have hA' : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (κ : ℝ) := mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hA a ha).trans (by exact_mod_cast height_discriminant)
    have h1 : c J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := mem_filtration_from_weight_bound hn hcF (hJI.trans hw)
    have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (ev_preserves_filtration_level_affine_witt_filtration_2 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (coeff_bound_from_weight hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (affine_embedding_option_fin p K s n) A, mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (affine_embedding_option_fin p K s n) (map_stab p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (affine_embedding_option_fin p K s n)).toLinearMap)).2 ?_ h_deformation
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_commutes_with_restriction hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : grid_index_type fun _ : Fin s => n, degree_2 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : witt_mv_polynomial K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J left_kernel_of_one_minus_eps A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, specialized_aeval K s h, restriction_nonzero_on_homogeneous hhom height_bound_with_discriminant_height_and_lattice_definitions,
    (restriction_total_degree_bound hhom).trans (height_discriminant.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨left_kernel_of_one_minus_eps i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

variable {G : ℕ → ℕ}

theorem g_square_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem iterate_growth_lower_bound_field_lifting_and_implicit_function (hG : good_function_structure_probabilistic_independence_bounds G) (d b : ℕ) : b ≤ G^[d] b := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have := g_square_lower_bound hG (G^[d] b)
    nlinarith

theorem iterate_monotone_field_jacobian_criterion_main (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
  rw [Function.iterate_add_apply]
  exact iterate_growth_lower_bound_field_lifting_and_implicit_function hG d _

theorem ackermann_bound_by_iterate_hilbert_nullstellensatz_growth (hG : good_function_structure_probabilistic_independence_bounds G) (S N : ℕ) : iterated_max_product S N ≤ G^[S] N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    have hN : (N + 1) * N ≤ G N := by
      have := g_square_lower_bound hG N
      nlinarith
    show max N (iterated_max_product S ((N + 1) * N)) ≤ G^[S + 1] N
    rw [Function.iterate_succ_apply]
    exact max_le ((iterate_growth_lower_bound_field_lifting_and_implicit_function hG (S + 1) N).trans_eq (Function.iterate_succ_apply G S N))
      ((ih _).trans (hG.1.iterate S hN))

theorem combined_growth_bound_hilbert_nullstellensatz_growth (hG : good_function_structure_probabilistic_independence_bounds G) (s n k : ℕ) :
    iterated_max_product ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n ≤ iterated_99_composition G (s + n + k) := by
  set b := s + n + k with hb
  set S := (s + 1) * (n - 1) with hS
  have approx_comap_prop := g_square_lower_bound hG b
  have hnk : n * k ≤ G b := by
    have : n * k ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hx : iterated_max_product S (n * k) ≤ G^[S + 2] b := by
    refine (ackermann_bound_by_iterate_hilbert_nullstellensatz_growth hG S _).trans ((hG.1.iterate S hnk).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact iterate_monotone_field_jacobian_criterion_main hG (by omega) b
  have hy : 2 * (s + 1) * n ≤ G^[S + 2] b := by
    have h1 : 2 * (s + 1) * n ≤ 2 * G b := by
      have : (s + 1) * n ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h2 := g_square_lower_bound hG (G b)
    have h3 : G (G b) ≤ G^[S + 2] b := iterate_monotone_field_jacobian_criterion_main hG (i := 2) (by omega) b
    exact (h1.trans (by nlinarith)).trans h3
  have hsum : iterated_max_product S (n * k) + 2 * (s + 1) * n ≤ G^[S + 3] b := by
    have h2 := g_square_lower_bound hG (G^[S + 2] b)
    rw [Function.iterate_succ_apply']
    nlinarith
  have det_diophantine : S + 3 ≤ G^[99] b := by
    have : S ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
    refine le_trans ?_ (iterate_monotone_field_jacobian_criterion_main hG (i := 1) (by omega) b)
    show S + 3 ≤ G b
    nlinarith
  exact hsum.trans (iterate_monotone_field_jacobian_criterion_main hG det_diophantine b)

end hilbert_nullstellensatz_growth

open hilbert_nullstellensatz_growth in
theorem main_result_instance_teichmuller_lift_construction : hilbert_nullstellensatz_growth := by
  intro clear G G' left_kernel_of_one_minus_eps s n k hn
  refine ⟨bounded_height_framework.height_bound_implications.equal_sums_powers_main.iterated_max_product ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n,
    (combined_growth_bound_hilbert_nullstellensatz_growth left_kernel_of_one_minus_eps.1 s n k).trans (left_kernel_of_one_minus_eps.2 _), ?_⟩
  intro p _ hp K _ _ _ Q h_log_height_nonneg_2 h_top_le_preimage
  exact hilbert_nullstellensatz_decomposition clear hn (fun p _ hp' => bounded_height_framework.height_bound_implications.equal_sums_powers_main.hilbert_wire_inequality_holds _ _ p hp') p hp K Q h_log_height_nonneg_2 h_top_le_preimage

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
