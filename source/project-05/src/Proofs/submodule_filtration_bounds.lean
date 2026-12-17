import Proofs.tower_equidistribution_conjectures

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup sieve_parameter_conditions main_structure_unitary_approximation_setup alg_hom_rename product_gaussian_measure)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (tree_node_tree_pullback_submodule)

section Chain
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {κ : Type} [DecidableEq κ]

private theorem submodule_product_bound_power_of_two_bounds (V : Finset κ → M.Sub Unit) (f : κ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (c : ℝ)
    (short : ∀ I β, β ∉ I → log_cubed_bound (V I ⊓ Sub.comap_algEndo (f β) ⊥) ≤ c)
    (sieve_swap_invariance : ∀ I β, β ∉ I → (V I).map_algEndo (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      log_cubed_bound (V I ⊓ Sub.comap_algEndo (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).map_algEndo (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.comap_algEndo (1 : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.map_algEndo_one _).ge.trans ((Sub.gc_map_comap_algEndo _).l_u_le _))
    simp [bot, val_bot_eq_zero_matroid_filtration_valuation, Sub.map_algEndo_one]
  | β :: l, hl, I, hI => by
    obtain ⟨h_beta_ne_l, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      submodule_product_bound_power_of_two_bounds V f c short sieve_swap_invariance l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, h_beta_ne_l⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [entropy_comap_add (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((rank_mono_x (le_inf ?_ ?_)).trans (short _ β hβ))
        ((rank_mono_x (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.sub_map_le_of_le _ inf_le_left).trans ih₂
      · refine (Sub.gc_map_comap_algEndo _).le_u ?_
        rw [← Sub.map_algEndo_mul]
        exact (Sub.gc_map_comap_algEndo _).l_le inf_le_right
    · rw [Sub.map_algEndo_mul, List.toFinset_cons, Finset.union_insert]
      exact (Sub.sub_map_le_of_le _ ih₂).trans (sieve_swap_invariance _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem commutation_relation_power_of_two_bounds (Z : algebraic_framework p dep) (β : tree_node_tree_pullback_submodule dep) (k : ℕ) (t : tree_node_tree_pullback_submodule dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.sieve_swap_invariance, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem filtration_step_bound_power_of_two_bounds (Z : algebraic_framework p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (tree_node_tree_pullback_submodule dep)) (β : tree_node_tree_pullback_submodule dep) (hβ : β ∉ I) :
    (Z.G.sub_2 {t | ∀ β', normalized_monomial_degree p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).map_algEndo
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.sub_2 {t | ∀ β',
        normalized_monomial_degree p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.mulLeft_le_supr_image (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.fixed_points_monotone ?_)
  · rw [commutation_relation_power_of_two_bounds, mul_assoc, commutation_relation_power_of_two_bounds, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | kernel_nonzero
    · have e : normalized_monomial_degree p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = normalized_monomial_degree p t β' + h := by
        simp only [normalized_monomial_degree, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : normalized_monomial_degree p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change normalized_monomial_degree p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : normalized_monomial_degree p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = normalized_monomial_degree p t β' := by
        simp [normalized_monomial_degree, Pi.single_eq_of_ne kernel_nonzero]
      change normalized_monomial_degree p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, kernel_nonzero, false_or]
      exact ht β'
end Shift

theorem main_result_121 : valuation_subring_approximation_4 := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ
  obtain ⟨v, boolean_component_weight, h_theta_transformations, h_v_exists_4, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ boolean_component_weight
    have : 0 ≤ compute_bound_expression_power_of_two_bounds dep n a e := by
      unfold compute_bound_expression_power_of_two_bounds
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.band_bounded_set ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.measurable_P_y (B := tree_node_tree_pullback_submodule dep)
    refine P.measurableSet_P_band_measure_sets_5.inter ?_
    measurability
  have real_le_log_bound : (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real E ≤ log_cubed_bound (S.Z.L.lift (S.X.C.cell E)) := by
    have embed_lipschitz_homomorphism_fiber_function : E ∩ P.lower_bound_set = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have h_bad_ring_empty : E ∩ (P.lower_bound_set \ P.band_bounded_set) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : log_cubed_bound (S.X.C.cell E) = (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.cell_measure_eq E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.kernel_sub, ← S.X.C.cell_inter_inf _ _ hE P.measurableSet_P_band_measure_sets_2,
      ← S.X.C.cell_inter_inf _ _ hE (P.measurableSet_P_band_measure_sets_2.diff P.measurableSet_P_band_measure_sets_5), embed_lipschitz_homomorphism_fiber_function, h_bad_ring_empty,
      S.X.C.cell_empty_eq_bot, val_bot_eq_zero_matroid_filtration_valuation, sub_zero, cell] at len
    linarith
  have cubic_bound_inequality : v ≤ log_cubed_bound (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine h_theta_transformations.trans (real_le_log_bound.trans (rank_mono_x ((S.Z.L.lift_le _ hE).trans (S.Z.G.fixed_points_monotone ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have of_target := abs_le.1 (hd β)
    have digit_set_bounds := hω β
    constructor <;> linarith
  let V : Finset (tree_node_tree_pullback_submodule dep) → S.Z.N.Sub Unit := fun I => S.Z.G.sub_2 {t | ∀ β',
    normalized_monomial_degree p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      log_cubed_bound (V I ⊓ Sub.comap_algEndo (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (h_v_exists_4 I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (submodule_product_bound_power_of_two_bounds V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => filtration_step_bound_power_of_two_bounds S.Z.toalgebraic_framework _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have cauchy_kernel_lower_bound : log_cubed_bound (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (tree_node_tree_pullback_submodule dep) * c := by
    have box_monotone_extension : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.fixed_points_monotone fun t ht _ β' => ?_
      simpa using ht β'
    refine (rank_mono_x (inf_le_inf_right _ box_monotone_extension)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (tree_node_tree_pullback_submodule dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (tree_node_tree_pullback_submodule dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) *
      (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (tree_node_tree_pullback_submodule dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) * (1 / σ) = Fintype.card (tree_node_tree_pullback_submodule dep) / σ := by ring
    have e₂ : (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (tree_node_tree_pullback_submodule dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (tree_node_tree_pullback_submodule dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end bounded_height_framework.power_of_two_bounds_2
