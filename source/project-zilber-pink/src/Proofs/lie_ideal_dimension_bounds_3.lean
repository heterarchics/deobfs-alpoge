import Proofs.lie_ideal_pairing_dimension
import Proofs.block_matrix_posdef

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix theta_series_lie_algebra.axiom_dimension_formula theta_series_lie_algebra.LT.block_matrix_bilinear Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

theorem dimension_monotone_in_submodule (𝔩 : Lie G) (T : triplet_structure G) : product_height 𝔩 T ≤ G ^ 2 := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix, sq])
theorem lie_ideal_monotone {𝔩 𝔨 : Lie G} (h : 𝔩 ≤ 𝔨) (T : triplet_structure G) : product_height 𝔩 T ≤ product_height 𝔨 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem main_equidistribution_estimate_equidistribution_approximation (l : symplectic_orbit_axioms_bundle) {s : triplet_structure (g₁ + r₁)} {T₀ T : triplet_structure (g + r)} {𝔩 : Lie (g + r)} (hs : s ∈ extended_siegel_domain g₁ r₁) (n0 : compatible_tau_lie 𝔩 T₀)
    (w : T ∈ shifted_set 𝔩 T₀) : sd (combine_integrals (combine_integrals s T₀) T) ≤ sd (combine_integrals s T₀) + product_height (𝔩 ⊓ minimal_sub_object T) T := by
  have h0 := (mem_set_block_diag_iff s T₀).2 ⟨hs, n0.1⟩
  have h := (mem_set_block_diag_iff _ T).2 ⟨h0, w.1⟩
  have n1 := ((l.orbit_topology _ _ _ _ n0).2.1 T w).1
  obtain ⟨a1, -, a2, a3, -⟩ := (l.orbit_stabilizer_axioms_2 g r).2.2 T w.1
  obtain ⟨bound_iterated, -, -, card_le_two_pow_T, -⟩ := (l.orbit_stabilizer_axioms_2 g r).2.2 T₀ n0.1
  have height_bound_implications := (a3 𝔩 n0.2.1).1 n1
  have key := generated_elements_are_pair_products l.complex_conjugation_axioms_2 h (fun A B => B ∈ minimal_sub_object T ∧ ∃ A' B₀, A = map_finset_sum_matrix A' B₀ ∧ B₀ ∈ 𝔩.normalizer ∧ B - B₀ ∈ 𝔩)
    ⟨zero_mem _, 0, 0, zero_zero_lie_algebra_decomposition.symm, zero_mem _, by simp⟩ (by
      rintro _ B _ B' ⟨x1, A, C, rfl, c0_prime_bound, n0_times_c0_cubed_bound⟩ ⟨one_le_y_x, A', C', rfl, y2, h_zero_set_cover⟩
      refine ⟨⟨add_mem x1 one_le_y_x, _, _, add_add_lie_algebra_decomposition .., add_mem c0_prime_bound y2, add_sub_add_comm B B' C C' ▸ add_mem n0_times_c0_cubed_bound h_zero_set_cover⟩,
        LieSubalgebra.lie_mem _ x1 one_le_y_x, _, _, bracket_of_pair_products .., LieSubalgebra.lie_mem _ c0_prime_bound y2, ?_⟩
      have := sub_mem ((𝔩.mem_normalizer_iff _).1 c0_prime_bound _ h_zero_set_cover) ((𝔩.mem_normalizer_iff _).1 (height_bound_implications one_le_y_x) _ n0_times_c0_cubed_bound)
      convert this using 1
      simp only [Ring.lie_def]
      noncomm_ring) (by
      rintro c _ B ⟨x1, A, C, rfl, c0_prime_bound, n0_times_c0_cubed_bound⟩
      exact ⟨LieSubalgebra.smul_mem _ c x1, _, _, smul_lie_algebra_decomposition .., LieSubalgebra.smul_mem _ c c0_prime_bound, smul_sub c B C ▸ 𝔩.smul_mem c n0_times_c0_cubed_bound⟩)
    fun f => ⟨lie_algebra_galois_descent.1 a1.2.2 f, _, _, by rw [pairing_additivity l.complex_conjugation_axioms_2 s T₀ h0, blockDiag_map_block_matrix_bilinear _ f.map_zero],
      (card_le_two_pow_T 𝔩 n0.2.1).1 n0 (lie_algebra_galois_descent.1 bound_iterated.2.2 f), Matrix.map_sub f f.map_sub (to_onnf_abbrev T) (to_onnf_abbrev T₀) ▸ lie_algebra_galois_descent.1 w.2 f⟩
  obtain ⟨𝔨, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := holds_lie_ideal_dimension_bounds l _ _ _ _ _ h0 T w.1
  refine unit_shift_lemma.le.trans (Nat.add_le_add_left ((((l.orbit_topology _ _ _ _ matrix_right_inverse).2.2.2.1 _ ((l.orbit_topology _ _ _ _ n1).2.2.2.1 _
    (a2 _ a1).1).1).2.2.2.1.1 fun T' h' => ⟨h'.1, lie_algebra_galois_descent.2 fun f => ?_⟩).trans (lie_ideal_monotone inf_le_right T)) _)
  have c := matrix_left_inverse.le h'
  have d := lie_algebra_galois_descent.1 (sub_mem c.2.2 ((l.orbit_stabilizer_axioms_2 _ _).2.2 _ h).1.2.2) f
  rw [pairing_additivity l.complex_conjugation_axioms_2 _ T' c.1, pairing_additivity l.complex_conjugation_axioms_2 _ T h, sub_sub_2, sub_self, blockDiag_map_block_matrix_bilinear _ f.map_zero,
    Matrix.map_zero _ f.map_zero] at d
  obtain ⟨_, B, ⟨x1, A, C, rfl, -, n0_times_c0_cubed_bound⟩, e⟩ := key _ d
  obtain ⟨e1, rfl⟩ := block_diag_injective_lie_algebra_decomposition e
  obtain ⟨-, rfl⟩ := block_diag_injective_lie_algebra_decomposition (zero_zero_lie_algebra_decomposition.trans e1)
  rw [sub_zero] at n0_times_c0_cubed_bound
  exact ⟨n0_times_c0_cubed_bound, x1⟩

theorem slice_dimension_bound_from_span (l : symplectic_orbit_axioms_bundle) : ultrafilter_limit_structure_probabilistic_independence_bounds_3 := by
  intro g r j 𝔩 τ₀ p n h
  induction j with
  | zero => exact (dimension_monotone_in_submodule _ _).trans (by simp)
  | succ j ih =>
    rcases j with _ | j
    · exact (dimension_monotone_in_submodule _ _).trans (by simp)
    have a := (l.orbit_topology _ _ _ _ n).2.1 _ (h (Fin.last j).castSucc)
    have := main_equidistribution_estimate_equidistribution_approximation l (block_matrix_symm_posdef j (Fin.init (Fin.init p)) fun _ => (h _).1) a.1 (a.2.1.ge (h (Fin.last (j + 1))))
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact this.trans (Nat.add_le_add_right (ih (Fin.init p) fun _ => h _) _)

end theta_series_lie_algebra.lie_ideal_dimension_bounds
