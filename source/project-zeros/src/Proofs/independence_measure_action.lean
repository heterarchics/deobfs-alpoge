module

public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_map_additivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

namespace independence_bijectivity_measure_bounds

open Classical in
theorem indep_measure_bound {Ω : Type} [Fintype Ω] {E : product_finite_type → Ω} (hE : uniform_random_variable E) (P : Ω → Prop) {τ : ℝ} (h_tau0_nonneg : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Ω) : probability_x (fun o => P (E o)) ≤ τ := by
  classical
  rw [independent_family_measure.probability_of_preimage hE P, gl_index_type.probability_x]
  by_cases hc : (Fintype.card Ω : ℝ) = 0
  · rw [hc, div_zero]
    exact h_tau0_nonneg
  · rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc))]
    convert h using 3

theorem indep_map_bijective {Ω T : Type} [Fintype Ω] [Fintype T] {E : product_finite_type → Ω} (hE : uniform_random_variable E) {f : Ω → T}
    (hf : Function.Bijective f) : uniform_random_variable fun o => f (E o) :=
  uniform_random_variable.comp hE (equiv_is_valid (Equiv.ofBijective f hf))

theorem indep_add_mem {Ω : Type} {Z : product_finite_type → Ω} {x y : w.A.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_add_distributive, hx g hg, hy g hg]

theorem indep_add_assoc {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {Z : product_finite_type → Ω} {Z' : product_finite_type → Ω'} (h_transform_inv_cancel : Indep Z Z') {x y y' : w.A.M.F}
    (hx0 : x.step_mean = 0) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) (hy' : stabilizer_of_coloring Z' y') :
    x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  have hN := zero_implies_vanishing_under_hypothesis w.A.prod hx0
  have h0 : is_nonpositive_on_special_set (0 : w.A.M.F) := zero_implies_vanishing_under_hypothesis w.A.prod step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  have hN' : is_nonpositive_on_special_set (x ⊞₂ 0) := by rw [op_zero_right]; exact hN
  have h := (pythagorean_indep_families h_transform_inv_cancel hN h0 hN' hx (zero_fixes_every_X Z) hy hy').2.2
  rw [midpoint_zero_left, op_zero_right] at h
  exact h.symm

theorem injective_fintype_bijective {Ω T : Type} [Fintype Ω] [Fintype T] {f : Ω → T} (hf : Function.Injective f)
    (hc : Fintype.card Ω = Fintype.card T) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩

theorem indep_fst {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : product_finite_type → Γ} {X : product_finite_type → Δ}
    (h : uniform_random_variable fun o => (A o, X o)) : uniform_random_variable A :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 h).1

theorem indep_group_action {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : product_finite_type → Γ} {X : product_finite_type → Δ}
    (h : uniform_random_variable fun o => (A o, X o)) : uniform_random_variable fun o => act (A o) (X o) := by
  have hu := indep_map_bijective (f := fun p : Γ × Δ => (act p.1 p.2, p.2)) h (injective_fintype_bijective (by
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩) rfl)
  exact indep_fst hu

end independence_bijectivity_measure_bounds

variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]

open Classical in
theorem le_approximate_action {act act' : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ S Λ e τ : ℝ} (h : Le act ξ y δ)
    (h_act_def : ∀ d, Function.Bijective fun a => act' a d) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hM : valuation_ordering_property ξ S Λ e) : Le act' ξ y (δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  refine ⟨h_act_def, fun A X h_mul_le_16 => ?_⟩
  have hU := independence_bijectivity_measure_bounds.indep_group_action h.1 h_mul_le_16
  have hU' := independence_bijectivity_measure_bounds.indep_group_action h_act_def h_mul_le_16
  have hpr : probability_x (fun o => act (A o) (X o) ≠ act' (A o) (X o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact hτ
    have hp : probability_x (fun o => act' (A o) (X o) ≠ act (A o) (X o)) ≤ τ :=
      independence_bijectivity_measure_bounds.indep_measure_bound h_mul_le_16 (fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2) h_tau0_nonneg (by convert hc)
    exact le_trans (le_of_eq (independent_family_measure.probability_congr fun o => ne_comm)) hp
  have hm := hM _ _ hU hU' τ h_tau0_nonneg hτ₁ hpr
  have h1 := h.2 A X h_mul_le_16
  have h2 := op_lipschitz (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act' (A o) (X o)) (y.Y X)
  rw [dist_self, add_zero] at h2
  calc _ ≤ dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (ξ.Y (fun o => act' (A o) (X o)) ⊞₂ y.Y X) :=
        dist_triangle _ _ _
    _ ≤ δ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S := by linarith

open Classical in
theorem le_composition_bound [Nonempty Δ] {act : Γ → Δ → Γ} {box_pair_partial_map : Δ → Θ → Δ} {zmod_shift_add_2 : Γ → Θ → Γ} {ξ : approximation_data_field_sieve_construction w Γ}
    {η : approximation_data_field_sieve_construction w Δ} {y : approximation_data_field_sieve_construction w Θ} {α β S Λ e τ : ℝ} (h₁ : Le act ξ η α) (h₂ : Le box_pair_partial_map η y β)
    (h_bijective_jnf : ∀ c, Function.Bijective fun a => zmod_shift_add_2 a c) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (zmod_shift_add_2 p.1 p.2.2) p.2.1 ≠ act p.1 (box_pair_partial_map p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ * Fintype.card Θ))
    (hM : valuation_ordering_property ξ S Λ e) : Le zmod_shift_add_2 ξ y (2 * α + 2 * β + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  refine ⟨h_bijective_jnf, fun A X h_mul_le_16 => ?_⟩
  obtain ⟨D, hD, d_is_integral⟩ := exists_independent_rename Δ h_mul_le_16.1
  have hB0 : uniform_random_variable fun o => (D o, (A o, X o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hD, h_mul_le_16, d_is_integral⟩
  have hcard : Fintype.card (Δ × Γ × Θ) = Fintype.card (Γ × Δ × Θ) := by
    simp only [Fintype.card_prod]; ring
  have h_antidiag_card_bound : Fintype.card (Δ × Γ × Θ) = Fintype.card ((Γ × Δ) × Θ) := by
    simp only [Fintype.card_prod]; ring
  have i₁ := fun d => (h₁.1 d).1
  have i₂ := fun c => (h₂.1 c).1
  have i₃ := fun c => (h_bijective_jnf c).1
  have u₀ : uniform_random_variable fun o => (A o, (D o, X o)) :=
    independence_bijectivity_measure_bounds.indep_map_bijective (f := fun p : Δ × Γ × Θ => (p.2.1, (p.1, p.2.2))) hB0
      (independence_bijectivity_measure_bounds.injective_fintype_bijective (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        exact ⟨hh.2.1, hh.1, hh.2.2⟩) hcard)
  have u₁ : uniform_random_variable fun o => ((A o, box_pair_partial_map (D o) (X o)), X o) :=
    independence_bijectivity_measure_bounds.indep_map_bijective (f := fun p : Δ × Γ × Θ => ((p.2.1, box_pair_partial_map p.1 p.2.2), p.2.2)) hB0
      (independence_bijectivity_measure_bounds.injective_fintype_bijective (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨ha, hd⟩, hc⟩ := hh
        subst hc
        exact ⟨i₂ c hd, ha, rfl⟩) h_antidiag_card_bound)
  have sum_problem_instance_parameters : uniform_random_variable fun o => (act (A o) (box_pair_partial_map (D o) (X o)), (box_pair_partial_map (D o) (X o), X o)) :=
    independence_bijectivity_measure_bounds.indep_map_bijective (f := fun p : Δ × Γ × Θ => (act p.2.1 (box_pair_partial_map p.1 p.2.2), (box_pair_partial_map p.1 p.2.2, p.2.2))) hB0
      (independence_bijectivity_measure_bounds.injective_fintype_bijective (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc
        rw [hd] at hb
        exact ⟨i₂ c hd, i₁ _ hb, rfl⟩) hcard)
  have u₃ : uniform_random_variable fun o => (act (zmod_shift_add_2 (A o) (X o)) (D o), (D o, X o)) :=
    independence_bijectivity_measure_bounds.indep_map_bijective (f := fun p : Δ × Γ × Θ => (act (zmod_shift_add_2 p.2.1 p.2.2) p.1, (p.1, p.2.2))) hB0
      (independence_bijectivity_measure_bounds.injective_fintype_bijective (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c (i₁ d hb), rfl⟩) hcard)
  have u₄ : uniform_random_variable fun o => (zmod_shift_add_2 (A o) (X o), (D o, X o)) :=
    independence_bijectivity_measure_bounds.indep_map_bijective (f := fun p : Δ × Γ × Θ => (zmod_shift_add_2 p.2.1 p.2.2, (p.1, p.2.2))) hB0
      (independence_bijectivity_measure_bounds.injective_fintype_bijective (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hcard)
  have u₅ : uniform_random_variable fun o => ((zmod_shift_add_2 (A o) (X o), D o), X o) :=
    independence_bijectivity_measure_bounds.indep_map_bijective (f := fun p : Δ × Γ × Θ => ((zmod_shift_add_2 p.2.1 p.2.2, p.1), p.2.2)) hB0
      (independence_bijectivity_measure_bounds.injective_fintype_bijective (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨hb, hd⟩, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) h_antidiag_card_bound)
  obtain ⟨hA, hX, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_mul_le_16
  obtain ⟨-, hDX, iA⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u₀
  have h_det_eq_one_2 := (indep_pair_iff_probabilistic_independence_bounds_3.1 u₁).1
  obtain ⟨h_bounded_2, prob_indep_bound_3, identity_in_set⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 sum_problem_instance_parameters
  have h_orthogonality_6 := (indep_pair_iff_probabilistic_independence_bounds_3.1 prob_indep_bound_3).1
  obtain ⟨h_unit_cofactor, -, iC⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u₃
  obtain ⟨dense_in, -, h_indep_bound_12⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u₄
  have h_indep_fwd := (indep_pair_iff_probabilistic_independence_bounds_3.1 u₅).1
  have spec_inclusion_localization := ξ.fix A hA
  have spec_inclusion_to_invertible_subalgebra := ξ.fix _ h_bounded_2
  have const_in_poly_filtration := ξ.fix _ h_unit_cofactor
  have h_fix := ξ.fix _ dense_in
  have h_stabilizer_mono_3 : stabilizer_of_coloring (fun o => (D o, X o)) (η.Y D) := (η.fix D hD).mono fun ω ω' h => congrArg Prod.fst h
  have stabilizer_fixed_pt_17 : stabilizer_of_coloring (fun o => (D o, X o)) (y.Y X) := (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have stabilizer_fixed_point_15 : stabilizer_of_coloring (fun o => (D o, X o)) (η.Y fun o => box_pair_partial_map (D o) (X o)) :=
    (η.fix _ h_orthogonality_6).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have h_stabilizer_12 : stabilizer_of_coloring (fun o => (box_pair_partial_map (D o) (X o), X o)) (η.Y fun o => box_pair_partial_map (D o) (X o)) :=
    (η.fix _ h_orthogonality_6).mono fun ω ω' h => congrArg Prod.fst h
  have h_stabilizer_18 : stabilizer_of_coloring (fun o => (box_pair_partial_map (D o) (X o), X o)) (y.Y X) :=
    (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have e0 : (ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D = ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X) := by
    rw [← independence_bijectivity_measure_bounds.indep_add_assoc iA (ξ.mean A hA) spec_inclusion_localization stabilizer_fixed_pt_17 h_stabilizer_mono_3, op_commutativity (y.Y X)]
  have e1 : ξ.Y A ⊞₂ ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X :=
    independence_bijectivity_measure_bounds.indep_add_assoc iA (ξ.mean A hA) spec_inclusion_localization stabilizer_fixed_point_15 stabilizer_fixed_pt_17
  have e2 := independence_bijectivity_measure_bounds.indep_add_assoc identity_in_set (ξ.mean _ h_bounded_2) spec_inclusion_to_invertible_subalgebra h_stabilizer_12 h_stabilizer_18
  have bounded_rational_projection_from_linear_map := independence_bijectivity_measure_bounds.indep_add_assoc iC (ξ.mean _ h_unit_cofactor) const_in_poly_filtration h_stabilizer_mono_3 stabilizer_fixed_pt_17
  have bounded_height_and_index_main_implication : (ξ.Y (fun o => zmod_shift_add_2 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X =
      (ξ.Y (fun o => zmod_shift_add_2 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D := by
    rw [← independence_bijectivity_measure_bounds.indep_add_assoc h_indep_bound_12 (ξ.mean _ dense_in) h_fix h_stabilizer_mono_3 stabilizer_fixed_pt_17, op_commutativity (η.Y D),
      independence_bijectivity_measure_bounds.indep_add_assoc h_indep_bound_12 (ξ.mean _ dense_in) h_fix stabilizer_fixed_pt_17 h_stabilizer_mono_3]
  have n_diagonal_twist := h₂.2 D X hDX
  have dα := h₁.2 A _ h_det_eq_one_2
  have dα' := h₁.2 _ D h_indep_fwd
  have hpr : probability_x (fun o => act (A o) (box_pair_partial_map (D o) (X o)) ≠ act (zmod_shift_add_2 (A o) (X o)) (D o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (zmod_shift_add_2 p.1 p.2.2) p.2.1 ≠ act p.1 (box_pair_partial_map p.2.1 p.2.2)).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
      exact hτ.trans_eq (by ring)
    have hp : probability_x (fun o => act (zmod_shift_add_2 (A o) (X o)) (D o) ≠ act (A o) (box_pair_partial_map (D o) (X o))) ≤ τ :=
      independence_bijectivity_measure_bounds.indep_measure_bound u₀ (fun p : Γ × Δ × Θ => act (zmod_shift_add_2 p.1 p.2.2) p.2.1 ≠ act p.1 (box_pair_partial_map p.2.1 p.2.2))
        h_tau0_nonneg (by convert hc)
    exact le_trans (le_of_eq (independent_family_measure.probability_congr fun o => ne_comm)) hp
  have matrix_fderiv := hM _ _ h_bounded_2 h_unit_cofactor τ h_tau0_nonneg hτ₁ hpr
  have m1 := op_lipschitz (ξ.Y A) (η.Y D ⊞₂ y.Y X) (ξ.Y A) ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X)
  have double_poly_map := op_lipschitz (ξ.Y A ⊞₂ η.Y fun o => box_pair_partial_map (D o) (X o)) (y.Y X)
    (ξ.Y (fun o => act (A o) (box_pair_partial_map (D o) (X o))) ⊞₂ η.Y fun o => box_pair_partial_map (D o) (X o)) (y.Y X)
  have implication_chain_3 := op_lipschitz (ξ.Y fun o => act (A o) (box_pair_partial_map (D o) (X o))) ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (zmod_shift_add_2 (A o) (X o)) (D o)) ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X)
  have galois_division_valuation := op_lipschitz (ξ.Y fun o => act (zmod_shift_add_2 (A o) (X o)) (D o)) ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (zmod_shift_add_2 (A o) (X o)) (D o)) (η.Y D ⊞₂ y.Y X)
  have transfer_integral_closure := op_lipschitz (ξ.Y (fun o => act (zmod_shift_add_2 (A o) (X o)) (D o)) ⊞₂ η.Y D) (y.Y X)
    (ξ.Y (fun o => zmod_shift_add_2 (A o) (X o)) ⊞₂ η.Y D) (y.Y X)
  rw [dist_self, zero_add] at m1 galois_division_valuation
  rw [dist_self, add_zero] at double_poly_map implication_chain_3 transfer_integral_closure
  rw [dist_comm] at dα'
  have h_dist_bound_8 : dist ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X) (η.Y D ⊞₂ y.Y X) ≤ β := by
    rw [dist_comm]; exact n_diagonal_twist
  have hcan : dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => zmod_shift_add_2 (A o) (X o)) ⊞₂ y.Y X) =
      dist ((ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D) ((ξ.Y (fun o => zmod_shift_add_2 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D) := by
    refine (dist_independent_shift h_mul_le_16.1 hD.1 d_is_integral.symm ?_ ?_ (η.fix D hD) ?_ ?_ (η.mean D hD)).symm
    · exact independence_bijectivity_measure_bounds.indep_add_mem (spec_inclusion_localization.mono fun ω ω' h => congrArg Prod.fst h)
        ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
    · refine independence_bijectivity_measure_bounds.indep_add_mem (h_fix.mono fun ω ω' h => ?_) ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ξ.mean A hA, y.mean X hX, add_zero]
    · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ξ.mean _ dense_in, y.mean X hX, add_zero]
  rw [hcan, e0, ← bounded_height_and_index_main_implication]
  calc _ ≤ dist (ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X)) (ξ.Y A ⊞₂ ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X)) +
        dist (ξ.Y A ⊞₂ ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => zmod_shift_add_2 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ β + (dist ((ξ.Y A ⊞₂ η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X)
          ((ξ.Y (fun o => act (A o) (box_pair_partial_map (D o) (X o))) ⊞₂ η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (box_pair_partial_map (D o) (X o))) ⊞₂ ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => zmod_shift_add_2 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X)) := by
        refine add_le_add (by linarith) ?_
        rw [e1, ← e2]
        exact dist_triangle _ _ _
    _ ≤ β + (α + (e + Λ * sqrt_three_tau_power_plus_tau_h τ S + (β + α))) := by
        refine add_le_add le_rfl (add_le_add (by linarith) ?_)
        refine (dist_triangle _
          (ξ.Y (fun o => act (zmod_shift_add_2 (A o) (X o)) (D o)) ⊞₂ ((η.Y fun o => box_pair_partial_map (D o) (X o)) ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        refine (dist_triangle _ (ξ.Y (fun o => act (zmod_shift_add_2 (A o) (X o)) (D o)) ⊞₂ (η.Y D ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        rw [bounded_rational_projection_from_linear_map]
        linarith
    _ = 2 * α + 2 * β + e + Λ * sqrt_three_tau_power_plus_tau_h τ S := by ring

end matrix_word_data

end spectral_character_approximation
