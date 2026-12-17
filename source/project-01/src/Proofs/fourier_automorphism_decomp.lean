import Proofs.gauss_sum_root_of_unity
import Proofs.symplectic_form_bilinear

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open Matrix Complex matrix_quadratic_form_bounds.poly_q
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (kernel_sub)

theorem semilinear_map_rank_bound {E L D : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L] [Fintype D]
    (K : IntermediateField E L) [FiniteDimensional E K] (P : (K →ₐ[E] L) → D → Prop) (h1 : ∀ ι, ∃ d, P ι d)
    (h2 : ∀ ι ι' d, P ι d → P ι' d → ι = ι') : Module.finrank E K ≤ Fintype.card D := by
  choose f hf using h1
  rw [← AlgHom.card E K L]
  exact Fintype.card_le_of_injective f fun a b e => h2 a b _ (hf a) (e ▸ hf b)
theorem automorphism_conjugacy (aut : F.structural_axioms) {K : Type} [Field K] [Countable K] (a b : K →+* ℂ) :
    ∃ s : ℂ ≃+* ℂ, ∀ x, s (a x) = b x := by
  obtain ⟨s, hs⟩ := (aut a.fieldRange a.rangeRestrictFieldEquiv.symm.injective.countable).1
    (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun x => (hs (a.rangeRestrictFieldEquiv x)).trans
    (congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply x))⟩
theorem congruent_vectors_equal_evaluation (t0 : cocycle_and_monotonicity) {M l : ℕ} (integral_operator_analytic : 0 < l) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (τ : valuation_ring_structure g) {a b : finite_index_full_lattice g}
    (h : ∀ i, ((32 * l ^ 2 : ℕ) : ℤ) ∣ a i - b i) : unit_is_type_fn l c₀ τ a = unit_is_type_fn l c₀ τ b := by
  rw [unit_is_type_fn, unit_is_type_fn, even_length_avg_formula, even_length_avg_formula, gauss_sum_equality_under_congruence t0 (by omega) fun i => Dvd.dvd.trans ⟨1, by push_cast; ring⟩ (h i)]
theorem exponential_identity_even {l : ℕ} (n : ℤ) : complex_exponential_at_rational (2 * l) n = ex (1 / (32 * l ^ 2 : ℕ)) ^ n := by
  rw [complex_exponential_at_rational, ex, ex, ← exp_int_mul]
  congr 1; push_cast; ring
abbrev flatness_data (g M l : ℕ) := Fin (8 * M ^ 2) × (fin_g_coproduct g × fin_g_coproduct g → Fin (32 * l ^ 2))
def iterated_power_tower_bounded_height_finiteness {M l : ℕ} (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (τ : valuation_ring_structure g) (d : flatness_data g M l) (a : finite_index_full_lattice g) : ℂ :=
  ex (1 / (8 * M ^ 2)) ^ d.1.1 * unit_is_type_fn l c₀ τ ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a)
theorem automorphism_fourier_decomposition (sum_measurable : automorphism_preserves_coefficients) (t0 : cocycle_and_monotonicity) {M l : ℕ} (lv : growth_parameters g M) (integral_operator_analytic : 0 < l) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {τ : valuation_ring_structure g}
    (h : τ ∈ symm_implies g) (n0 : rational_theta_series M τ c₀ ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (r : ∀ c, σ (boltzmann_factor M c₀ τ c) = boltzmann_factor M c₀ τ c) : ∃ d : flatness_data g M l, ∀ a, σ (unit_is_type_fn l c₀ τ a) = iterated_power_tower_bounded_height_finiteness c₀ τ d a := by
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have power_eight_le_two_pow : 0 < 8 * M ^ 2 := by positivity
  have block_projection_clm : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, -, -, k, hk⟩ := sum_measurable g M lv σ c₀ τ h τ h n0 z r
  have term_one_x : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (primitive_root_exp_one_over_n power_eight_le_two_pow).pow_eq_one
  replace hk := hk l _ block_projection_clm dvd_rfl
  generalize u _ = A at hk
  have index_three : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨(⟨_, Nat.mod_lt k power_eight_le_two_pow⟩, fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (index_three _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩), fun a => ?_⟩
  rw [hk, iterated_power_tower_bounded_height_finiteness, ← pow_eq_pow_mod k term_one_x]
  refine congrArg _ (congruent_vectors_equal_evaluation t0 integral_operator_analytic _ _ (matrix_congruence_implies_divisibility (fun i j => ?_) a))
  rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (index_three _)]
  exact Int.dvd_self_sub_emod

theorem bounded_degree_property_main_result (sum_measurable : automorphism_preserves_coefficients) (aut : F.structural_axioms) (t0 : cocycle_and_monotonicity) : cocycle_vanishing := by
  intro g M m n lv
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + (8 * M ^ 2 + 7 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)))), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G equiv_fin_to_finsupp valuation_shifted_count integral_operator_analytic ⟨⟨s1, s2, n1, real_combined_power_bound, int_mv_polynomial_eval, exists_derivative_operator⟩, root_of_mapped_polynomial, cross_term_matrix⟩
  have block_projection_clm : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨block_projection_clm.ne'⟩
  have pr := primitive_root_exp_one_over_n block_projection_clm
  have al : Algebra.IsAlgebraic (kernel_sub T) L := equiv_fin_to_finsupp.basis.isAlgebraic_field
  have large_bound_formula : Countable (kernel_sub T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have supported_by_K_only : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (kernel_sub T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [root_of_mapped_polynomial, root_of_mapped_polynomial, exponential_identity_even, exponential_identity_even, zpow_natCast, e])⟩)
  have f2 : ∀ (U : finite_index_full_lattice g → L) τ, (∀ a, G.j (U a) = unit_is_type_fn l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    valuation_gauss_sum_transcendence.periodic_function_finite_range U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact congruent_vectors_equal_evaluation t0 integral_operator_analytic _ _ fun i => ⟨b i, by simp⟩)
  have pair_three_eq_not := ((f1.union (f2 _ _ fun a => (cross_term_matrix a).1)).union (f2 _ _ fun a => (cross_term_matrix a).2)).to_subtype
  let E := IntermediateField.adjoin (kernel_sub T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (kernel_sub T) := by
    rw [IntermediateField.adjoin_adjoin_left, field_data.K, ← Set.union_assoc, ← Set.union_assoc]
  have vec_val_eq_is_prop : FiniteDimensional (kernel_sub T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have iterated_shift_composition : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := semilinear_map_rank_bound (D := Fin (32 * l ^ 2) × flatness_data g M l × flatness_data g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = iterated_power_tower_bounded_height_finiteness c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = iterated_power_tower_bounded_height_finiteness c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := automorphism_conjugacy aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := automorphism_fourier_decomposition sum_measurable t0 lv integral_operator_analytic s1 n1 (σ := s) (int_mv_polynomial_eval ▸ fx _) fun c => (exists_derivative_operator c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := automorphism_fourier_decomposition sum_measurable t0 lv integral_operator_analytic s2 real_combined_power_bound (σ := s) (int_mv_polynomial_eval ▸ fx _) fun c => (exists_derivative_operator c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, root_of_mapped_polynomial, exponential_identity_even, map_zpow₀, e],
        fun a h => by rw [hs, (cross_term_matrix a).1, hd], fun a h => by rw [hs, (cross_term_matrix a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (kernel_sub T) E K, (Module.finrank_mul_finrank (kernel_sub T) E K).ge.trans ?_⟩
  have box_power : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have box_scalar_multiple : Fintype.card (flatness_data g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left box_power _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (equiv_fin_to_finsupp.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul box_power (Nat.mul_le_mul box_scalar_multiple box_scalar_multiple)))

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
