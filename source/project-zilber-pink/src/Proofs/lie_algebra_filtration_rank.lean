import Proofs.symmetric_lie_extension
import Proofs.pigeonhole_stabilized_subgroup
import Proofs.theta_series_quadratic_forms_3

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_polynomial_separation
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric MvPolynomial theta_series_lie_algebra.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_submodule_rank_preservation {m n m' n' : Type} (φ : Matrix m n ℚ → Matrix m' n' ℚ)
    (hφ : ∀ i j, (∀ A, φ A i j = 0) ∨ ∃ a b, ∀ A, φ A i j = A a b) {U : Submodule ℚ (Matrix m n ℚ)}
    {U' : Submodule ℚ (Matrix m' n' ℚ)} {N : ℕ} (h : bounded_rational_submodule U N) (e : ∀ A', A' ∈ U' ↔ ∃ A ∈ U, A' = φ A) : bounded_rational_submodule U' N := by
  have lin : IsLinearMap ℚ φ := ⟨fun A B => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z],
    fun c A => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z]⟩
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := (e _).1 hA'
  refine (Submodule.mem_comap (f := lin.mk' φ) (x := A)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, b, rfl⟩
  have : ∀ i j, ∃ z : ℤ, |z| ≤ N ∧ (z : ℚ) = φ (B.map Int.cast) i j := fun i j => by
    rcases hφ i j with z | ⟨a, c, z⟩
    exacts [⟨0, by simp, by simp [z]⟩, ⟨B a c, b a c, (z (B.map Int.cast)).symm⟩]
  choose B' bound_iterated k_leq_R_bound using this
  exact Submodule.subset_span ⟨(e _).2 ⟨_, a, rfl⟩, Matrix.of B', bound_iterated, Matrix.ext k_leq_R_bound⟩
theorem graded_submodule_rank_transfer (l : symplectic_orbit_axioms_bundle) (g : ℕ) {𝔲 : Sub r} {N : ℕ} (h : bounded_rational_submodule 𝔲 N) : spectral_gap_data (pair_well_formed g 𝔲) N := by
  refine ⟨1, bounded_element_satisfies_condition l (M := 0) (one_mem _), le_trans (matrix_submodule_rank_preservation (U' := (pair_well_formed g 𝔲).toSubmodule) (submodule_of_sub 0 0 (0 : is_product_function g r ℚ))
    (fun i j => ?_) h ((l.seminorm_axioms_2 g r).2.2.1 𝔲)) (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨a, B, b, ?_⟩)⟩
  · obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
      first
      | (refine .inl fun A => ?_; simp [submodule_of_sub, fromBlocks_2]; done)
      | (refine .inr ⟨i, j, fun A => ?_⟩; simp [submodule_of_sub, fromBlocks_2])
  · rw [inv_one, show omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul,
      Matrix.mul_one]
    exact c

theorem lie_algebra_extension_with_filtration (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hs : bounded_rational_submodule 𝔲 N₀) : ∀ (𝔥 : Lie (g + r)) T₀ N, good_sequence_properties 𝔥 T₀ → spectral_gap_data 𝔥 N →
    ∃ witness_lie, spectral_gap_data witness_lie (N + N₀) ∧ ∀ T ∈ extended_siegel_domain g r, good_sequence_properties witness_lie T ↔ ∃ T' ∈ shifted_set (pair_well_formed g 𝔲) T, good_sequence_properties 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.seminorm_axioms_2 g r
  obtain ⟨γ₀, g_at_base, g1⟩ := graded_submodule_rank_transfer l g hs
  have ce : ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∀ A ∈ pair_well_formed g 𝔲, omega_is_good γ.1 * A * omega_is_good γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.symplectic_embedding_axioms_2 g r).2.2.1 γ h
    have := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 _ ((G.f.gram_det_bounds g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [anti_commutes_with_J])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← int_to_rat_mul, mul_inv_cancel]
    simp [make_tuple, omega_is_good]
  intro 𝔥 T₀ N h ⟨γ, s1, s2⟩
  have nm := lie_subalgebra_in_normalizer l 𝔲 h.2.1
  obtain ⟨witness_lie, e⟩ : ∃ witness_lie : Lie (g + r), witness_lie.toSubmodule = (pair_well_formed g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((pair_well_formed g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : pair_well_formed g 𝔲 ≤ witness_lie := fun _ h => e.ge (Submodule.mem_sup_left h)
  have choice_q_H_pi_bound : 𝔥 ≤ witness_lie := fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨𝔭, p1, -⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  refine ⟨witness_lie, ⟨γ, s1, e.trans_le (sup_le (g1.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨l1 a, B, fun i j =>
    (b i j).trans (by omega), by rw [c, ce _ g_at_base A a, ce _ s1 A a]⟩)) (s2.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ =>
      ⟨choice_q_H_pi_bound a, B, fun i j => (b i j).trans (by omega), c⟩)))⟩, fun T hT => ⟨fun a => ?_, fun ⟨T', a, b⟩ => ⟨hT, fun A hA =>
        (p1 A).1 (e.trans_le (sup_le (c := 𝔭.toSubmodule) (fun B hB => (p1 B).2 ((((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.2.2 𝔲
          hu).2.1.2.1 B hB)) fun B hB => (p1 B).2 (h.2.1 B hB)) hA), by
      simpa using sub_mem (orthogonal_antitone choice_q_H_pi_bound b.2.2) (orthogonal_antitone l1 a.2)⟩⟩⟩
  obtain ⟨Y, one_le_y_x, Y', y2, h_zero_set_cover⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := cons_bit (pair_well_formed g 𝔲) ⊔ cons_bit 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show toC (a + b) = toC a + toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) a.2.2)
  have z : ∀ t (S S' : neighborhood_structure r ℂ), submodule_of_sub 0 0 (0 : is_product_function g r ℂ) S + t • submodule_of_sub 0 0 (0 : is_product_function g r ℂ) S' = submodule_of_sub 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : submodule_of_sub 0 0 (0 : is_product_function g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, bound_iterated, rfl⟩ : ∃ S : neighborhood_structure r ℂ, S.IsSymm ∧ Y = submodule_of_sub 0 0 0 S := by
    clear h_zero_set_cover
    induction one_le_y_x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
        simp [toC, submodule_of_sub, fromBlocks_2]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 _ hT.2 (abs_ev T) _ (((l.orbit_decomposition_axioms_2 g r).1 T hT).2.1.add (bound_iterated.smul (I / 2)))
  have linear_bound_coefficient := (l.complex_conjugation_axioms_2 g r _ c1).2.2.1
  rw [c2, abs_le_one_cases, main_result_step_three, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at linear_bound_coefficient
  have main_result_final := linear_bound_coefficient.trans (Eq.trans (by simp [delta_i]) ((congrArg (· + (-1 : ℂ) • submodule_of_sub 0 0 0 S) (l.complex_conjugation_axioms_2 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [main_result_final, add_sub_cancel_left]; exact Submodule.smul_mem _ _ one_le_y_x⟩, c1, h.2.1, by
    rw [main_result_final, ← h_zero_set_cover]; simpa using y2⟩

theorem lie_algebra_double_extension (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hn : bounded_rational_submodule 𝔲 N₀) (g₁ r₁ : ℕ) :
    ∀ (𝔥 : Lie ((g₁ + g) + (r₁ + r))) X N, good_sequence_properties 𝔥 X → spectral_gap_data 𝔥 N → ∃ witness_lie, spectral_gap_data witness_lie (N + N₀) ∧ ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r,
      good_sequence_properties witness_lie (combine_integrals s T) ↔ ∃ T' ∈ shifted_set (pair_well_formed g 𝔲) T, good_sequence_properties 𝔥 (combine_integrals s T') := by
  have hu' : ∀ S ∈ 𝔲.map (matrix_block_embedding ℚ r₁ r), S.IsSymm := by
    rintro _ ⟨S, h, rfl⟩
    exact (IsSymm.fromBlocks isSymm_zero transpose_zero (hu S h)).submatrix _
  have e1 : extend_scalars_submodule_theta_series_lie_algebra ℂ (𝔲.map (matrix_block_embedding ℚ r₁ r)) = (extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲).map (matrix_block_embedding ℂ r₁ r) := by
    rw [extend_scalars_submodule_theta_series_lie_algebra, extend_scalars_submodule_theta_series_lie_algebra, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun S => Matrix.ext fun i j => ?_)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [matrix_block_embedding]
  have e2 : ∀ (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) S, combine_integrals s (T + corner_pair g S) = combine_integrals s T + corner_pair (g₁ + g) (matrix_block_embedding ℂ r₁ r S) :=
    fun s T S => by
      rw [← one_smul ℂ (corner_pair g S), linear_in_first_argument, one_smul]
      congr 1
      ext i j
      obtain ⟨i | i, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective j <;>
        rw [combine_integrals, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [matrix_block_embedding, corner_pair, box_add_rearrangement]
  have hn' : bounded_rational_submodule (𝔲.map (matrix_block_embedding ℚ r₁ r)) N₀ := matrix_submodule_rank_preservation (matrix_block_embedding ℚ r₁ r) (fun i j => by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    exacts [.inl fun A => by simp [matrix_block_embedding], .inl fun A => by simp [matrix_block_embedding], .inl fun A => by simp [matrix_block_embedding],
      .inr ⟨i, j, fun A => by simp [matrix_block_embedding]⟩]) hn fun A => exists_congr fun _ => and_congr_right' eq_comm
  refine fun 𝔥 X N h1 h2 => (lie_algebra_extension_with_filtration G l hu' hn' 𝔥 X N h1 h2).imp fun witness_lie h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.pair_product_compat g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.orbit_stabilizer_axioms_2 _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.orbit_stabilizer_axioms_2 _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

theorem degree_scaling_under_multiplication (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (X : theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {𝔲 : Sub r}
    (Z : poly_degree_bound_structure g r M 𝔲) {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ) : ∃ Z' : poly_degree_bound_structure g r M 𝔲, (∀ i, (Z'.β' i).degree = 4 * M * (Z.β' i).degree) ∧ ∀ δ ∈ star_preserves_lie_bracket g r M, ∀ T ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 ∩ Z.Z,
      multiplicative_action_instance (γ * δ).1 T ∈ Z'.main_hypotheses_bundle_automorphic_transfer_framework_2 ∩ Z'.Z := by
  obtain ⟨π, n, h2⟩ := X.existence_permutation_phase_factor hM hd hγ
  have h1 : ∀ k, ex (n k / (4 * M)) ^ (4 * M) = 1 := fun k => by
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [theta_series_lie_algebra.B.exp_power_rule, ← theta_series_lie_algebra.B.exp_int_one (n k)]
    congr 1
    push_cast
    field_simp
  have e0 : 0 < 4 * M := by omega
  generalize 4 * M = e at h1 e0 ⊢
  have t := theta_series_lie_algebra.N.iterated_power_tower_bounded_height_finiteness (fun _ : optional_ordered_pair r => π) e
  refine ⟨⟨_, _, fun i => (t _).1.trans ((congrArg _ (Z.deg i)).trans (t _).1.symm), fun S hS a => Z.ind S hS fun i =>
    ⟨Z.deg i, fun S' b => mul_left_cancel₀ (Nat.cast_ne_zero.2 e0.ne') (((t _).2.1 fun o => fin_enum_to_poly_ring o ⬝ᵥ S' *ᵥ fin_enum_to_poly_ring o).symm.trans
      (((a i).2 S' b).trans ((t _).2.1 fun o => fin_enum_to_poly_ring o ⬝ᵥ S' *ᵥ fin_enum_to_poly_ring o)))⟩⟩, fun i => (t _).1, fun δ hδ T ⟨⟨a, b⟩, c⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := (graded_alg_hom_iterated.mem δ).1 hδ
  obtain ⟨u, -, d3⟩ := d2 T a
  obtain ⟨s, -, D4_vec_mul_injective⟩ := h2 _ (group_action_preserves_subset G l d1 a)
  rw [← action_composition_group_action_height_bounds_2 G l d1 hγ a, d3] at D4_vec_mul_injective
  have m := group_action_preserves_subset G l (units_mul l hγ d1) a
  have complex_sum_bounded_by : ∀ k : coefficient_sum_type g r M, co M (multiplicative_action_instance (γ * δ).1 T) (k.1, π k.2) ^ e = (s * u) ^ e * co M T k ^ e := fun k => by
    rw [D4_vec_mul_injective, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow, h1, mul_one, mul_pow, mul_pow, mul_assoc]
  have derivation_six_is_zero : (s * u) ^ e ≠ 0 := fun z => ((graded_alg_hom_iterated.off _ m).2 none).elim fun k hk => pow_ne_zero e hk (by
    simpa [z] using complex_sum_bounded_by (none, π.symm k))
  have h_derivation_bound_2 := fun β => (t β).2.2 _ _ _ complex_sum_bounded_by
  exact ⟨⟨m, fun i => ⟨(h_derivation_bound_2 _).trans_ne (mul_ne_zero (pow_ne_zero _ derivation_six_is_zero) (pow_ne_zero _ (b i).1)), (h_derivation_bound_2 _).trans_ne
    (mul_ne_zero (pow_ne_zero _ derivation_six_is_zero) (pow_ne_zero _ (b i).2))⟩⟩, m, funext fun i => (h_derivation_bound_2 _).trans
      ((congrArg₂ (_ ^ · * · ^ e) (Z.deg i) (congrFun c.2 i)).trans (h_derivation_bound_2 _).symm)⟩

end theta_series_lie_algebra.lie_algebra_polynomial_separation
