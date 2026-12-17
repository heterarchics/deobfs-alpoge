import Proofs.tower_equidistribution_conjectures
import Proofs.submodule_map_lattice
import Proofs.lattice_val_pair_ineq

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup growth_parameters product_gaussian_measure orthogonal_idempotent_decomposition_unitary_approximation_setup main_structure_unitary_approximation_setup sieve_parameter_conditions alg_hom_rename psi_beta)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (tree_node_tree_pullback_submodule)

private theorem valuation_bound_complement {L : Type*} [valued_complete_lattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (morphism_evaluation_at_points : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := valued_lattice.val_monotone_modular_lattice_metric_2 (inf_le_inf_left E morphism_evaluation_at_points)
  have h₂ := valued_lattice.val_meet_diff_le_val_diff E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := valued_lattice.val_add_lattice (Y ⊔ V') T
  have h₄ := valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    valued_lattice.val_monotone_modular_lattice_metric_2 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

private theorem measurable_set_finite_intersection {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section h_section_2
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem aeval_preserves_norm {g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ}
    {A : M.Sub Unit} (hA : A ≤ Sub.comap_algEndo (g ^ n) ⊥) :
    log_cubed_bound (A.map_algEndo (Polynomial.aeval g f) : M.Sub Unit) = log_cubed_bound A := by
  have frobenius_composition : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := frobenius_composition.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.comap_algEndo (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.map_algEndo_one _).ge.trans ?_)
    rw [← one]
    refine (Sub.map_algEndo_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.map_algEndo_mul] <;>
      refine (Sub.sub_map_le_of_le _ ((Sub.gc_map_comap_algEndo _).l_le ?_)).trans (Sub.sub_map_bot_submodule_lattice_operations_2 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [entropy_comap_add (Polynomial.aeval g f) A, bot, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

private theorem aeval_power_bound {g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.comap_algEndo (g ^ n) ⊥) (h : ∀ i ≤ n, A.map_algEndo (g ^ i) ≤ B) :
    A.map_algEndo (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sub_map_finset_sum_le fun i _ => (Sub.sub_map_smul_le_submodule_lattice_operations_2 _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.map_algEndo_mul]
    exact ((Sub.sub_map_le_of_le _ ((Sub.gc_map_comap_algEndo _).l_le hA)).trans (Sub.sub_map_bot_submodule_lattice_operations_2 _).le).trans bot_le

private theorem aeval_invariant_submodule {g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.map_algEndo g ≤ A) : A.map_algEndo (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.map_algEndo (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.map_algEndo_one]
    | succ i ih =>
      rw [pow_succ, Sub.map_algEndo_mul]
      exact (Sub.sub_map_le_of_le _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.sub_map_finset_sum_le fun i _ => (Sub.sub_map_smul_le_submodule_lattice_operations_2 _ _ _).trans (pow i)

private theorem sub_module_index_bound {ι : Type} {G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι} {S : M.Sub Unit} (hS : G.filtration_data_structure_module_map_teichmuller S)
    (s : Set ι) : S.map_algEndo (G.probability_x s) ≤ S := by
  classical
  unfold orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x Finsupp.sum
  refine Sub.sub_map_finset_sum_le fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.map_algEndo_zero S).trans_le bot_le
private theorem length_equality_disjoint_decomposition {ι : Type} {G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hU : (G.sub_2 U).map_algEndo g ≤ G.sub_2 U)
    (h_sub_map_le_sub : (G.sub_2 (H ∪ U)).map_algEndo g ≤ G.sub_2 (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (h_subgroup_le : A ≤ G.sub_2 H)
    (hA : A ≤ Sub.comap_algEndo (g ^ h) ⊥) :
    log_cubed_bound A = log_cubed_bound ((A.map_algEndo (Polynomial.aeval g f)).map_algEndo (G.probability_x H)) := by
  set F := Polynomial.aeval g f with hF
  have indicator_idempotent_filtration_shift_and_stabilization : ∀ s, G.probability_x s * G.probability_x s = G.probability_x s := fun s => by rw [G.indicator_mul_inter, Set.inter_self]
  set B := A ⊓ Sub.comap_algEndo (G.probability_x H * F) ⊥ with hB
  have support_subset_2 : B.map_algEndo F ≤ G.sub_2 U := by
    rw [Sub.sub_mem_iff]
    intro x hx
    have h₁ := aeval_invariant_submodule f h_sub_map_le_sub
      ⟨x, (inf_le_left.trans (h_subgroup_le.trans (G.fixed_points_monotone fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.probability_x H).1 (F.1 (x ())) = 0 := congrFun (Sub.mem_submodule_bot_iff.1 (Sub.mem_comap_algEndo.1 hx.2)) ()
    change _ ∈ (Sub.map_algEndo (G.probability_x (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.map_algEndo (G.probability_x U) ⊤).1
    rw [Sub.sub_map_top_idempotent_mem_iff (indicator_idempotent_filtration_shift_and_stabilization _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.indicator_disjoint_union hdisj] at h₃
    change (G.probability_x H).1 (F.1 (x ())) + (G.probability_x U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have frobenius_composition : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := frobenius_composition.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have b_le_g_sub_u : B ≤ G.sub_2 U := by
    refine (Sub.map_algEndo_one B).ge.trans ?_
    rw [← one]
    refine (Sub.map_algEndo_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.map_algEndo_mul]
    · exact (Sub.sub_map_le_of_le _ support_subset_2).trans (aeval_invariant_submodule u hU)
    · exact (Sub.sub_map_le_of_le _ ((Sub.gc_map_comap_algEndo _).l_le (inf_le_left.trans hA))).trans
        ((Sub.sub_map_bot_submodule_lattice_operations_2 _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans h_subgroup_le) b_le_g_sub_u
    rwa [← G.fixed_points_inter, hdisj.inter_eq, G.fixed_points_empty, le_bot_iff] at h₁
  have h₁ := entropy_comap_add (G.probability_x H * F) A
  rwa [← hB, hB0, val_bot_eq_zero_matroid_filtration_valuation, add_zero, Sub.map_algEndo_mul] at h₁
end h_section_2

section good_shift_structure
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem weight_single_addition (t : tree_node_tree_pullback_submodule dep → ℕ) (β β' : tree_node_tree_pullback_submodule dep) (i : ℕ) :
    normalized_monomial_degree p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      normalized_monomial_degree p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold normalized_monomial_degree
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem commutation_pi_nu (Z : algebraic_framework p dep) (β : tree_node_tree_pullback_submodule dep) (k : ℕ) (t : tree_node_tree_pullback_submodule dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.sieve_swap_invariance, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem action_shift_maps_set (Z : algebraic_framework p dep) (β : tree_node_tree_pullback_submodule dep) (i : ℕ)
    {H H' : Set (tree_node_tree_pullback_submodule dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : tree_node_tree_pullback_submodule dep → ℕ,
      (∀ β', normalized_monomial_degree p t' β' = normalized_monomial_degree p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.sub_2 H).map_algEndo ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.sub_2 H' := by
  rw [← pow_mul]
  refine (Z.G.mulLeft_le_supr_image (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.fixed_points_monotone ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, commutation_pi_nu]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (weight_single_addition t β · i)
end good_shift_structure


theorem main_result_instance_power_of_two_bounds : prop_hypothesis_b := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (tree_node_tree_pullback_submodule dep)
  set P := corner_pair b n a e σ
  obtain ⟨iterate_sum_bound, h_scale, -, h_scale_result, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (tree_node_tree_pullback_submodule dep → ℕ) := {t | ∀ β', normalized_monomial_degree p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (tree_node_tree_pullback_submodule dep → ℕ) := {t | (∀ β' ≠ β, normalized_monomial_degree p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ normalized_monomial_degree p t β}
  have h_degree_in_ico : ∀ t ∈ H, normalized_monomial_degree p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(h_degree_in_ico t ht).2, hu.2]
  set V := S.Z.G.sub_2 H ⊓ Sub.comap_algEndo (S.Z.ν β ^ (q * h)) ⊥
  have existence_of_differentiable_determinant_function : V ≤ Sub.comap_algEndo (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have h_v_le_sub : V ≤ S.Z.G.sub_2 H := inf_le_left
  have u_le_u_sq : (S.Z.G.sub_2 U).map_algEndo g ≤ S.Z.G.sub_2 U := by
    have := action_shift_maps_set S.Z.toalgebraic_framework β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' kernel_nonzero => ?_, ?_⟩
      · simp only [ht' β', kernel_nonzero, ↓reduceIte, add_zero]
        exact ht.1 β' kernel_nonzero
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have h_sub_map_le_sub : (S.Z.G.sub_2 (H ∪ U)).map_algEndo g ≤ S.Z.G.sub_2 (H ∪ U) := by
    have := action_shift_maps_set S.Z.toalgebraic_framework β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, normalized_monomial_degree p t' β' = normalized_monomial_degree p t β' := fun β' kernel_nonzero => by
        simp only [ht' β', kernel_nonzero, ↓reduceIte, add_zero]
      have top : normalized_monomial_degree p t' β = normalized_monomial_degree p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : normalized_monomial_degree p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | kernel_nonzero
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(h_degree_in_ico t ht).1], hlt⟩
          · rw [other β' kernel_nonzero]
            exact ht β'
        · exact Or.inr ⟨fun β' kernel_nonzero => (other β' kernel_nonzero).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' kernel_nonzero => (other β' kernel_nonzero).symm ▸ ht.1 β' kernel_nonzero, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : log_cubed_bound V = log_cubed_bound ((V.map_algEndo F).map_algEndo (S.Z.G.probability_x H)) :=
    length_equality_disjoint_decomposition hdisj u_le_u_sq h_sub_map_le_sub rational_in_zmultiples_implies_zero h_v_le_sub existence_of_differentiable_determinant_function
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set field_bound_b_exponential := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.band_bounded_set ∩ {ω : growth_parameters (tree_node_tree_pullback_submodule dep) | a₀ ≤ (ω β).1}
  set h_good_ring_set := P.band_bounded_set ∩ {ω : growth_parameters (tree_node_tree_pullback_submodule dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : growth_parameters (tree_node_tree_pullback_submodule dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have second_coordinate_set_measurable : MeasurableSet (P.band_bounded_set : Set (growth_parameters (tree_node_tree_pullback_submodule dep))) := P.measurableSet_P_band_measure_sets_5
  have first_coordinate_set_measurable : MeasurableSet (P.lower_bound_set : Set (growth_parameters (tree_node_tree_pullback_submodule dep))) := P.measurableSet_P_band_measure_sets_2
  have range_e_mulvec_iff_fixed : MeasurableSet (P.band_set : Set (growth_parameters (tree_node_tree_pullback_submodule dep))) := P.measurableSet_P_band_measure_sets_4
  have substitution_preserves_property : MeasurableSet {ω : growth_parameters (tree_node_tree_pullback_submodule dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have E_in_algebra : MeasurableSet E := second_coordinate_set_measurable.inter substitution_preserves_property
  have my := P.measurable_P_y (B := tree_node_tree_pullback_submodule dep)
  have measurable_p_y : ∀ β', Measurable fun ω : growth_parameters (tree_node_tree_pullback_submodule dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have h_measurable_set_2 : MeasurableSet h_good_ring_set :=
    second_coordinate_set_measurable.inter (measurable_set_finite_intersection fun β' => (measurable_p_y β').sub_const _ measurableSet_Icc)
  have tree_node_real_valued : ∀ τ : tree_node_tree_pullback_submodule dep → ℝ,
      MeasurableSet (P.band_bounded_set ∩ {ω : growth_parameters (tree_node_tree_pullback_submodule dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => second_coordinate_set_measurable.inter (measurable_set_finite_intersection fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((measurable_p_y β').sub_const _)) measurable_const)
  have image_in_domain : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have good_ring_subset : P.band_bounded_set ⊆ (P.lower_bound_set : Set (growth_parameters (tree_node_tree_pullback_submodule dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have h_e_le_m : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.cell_monotone_ae E_in_algebra first_coordinate_set_measurable (LE.le.eventuallySubset (Set.inter_subset_left.trans good_ring_subset))
  set W := V.map_algEndo F
  set doubly_stoch_matrix_field := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift field_bound_b_exponential := by
    refine (Sub.sub_map_le_of_le _ h_v_le_sub).trans (S.Z.G.sub_map_sub_le fun t ht => hf t a' ?_)
    linarith [(h_degree_in_ico t ht).2]
  have h_w_le_lift : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine aeval_power_bound f existence_of_differentiable_determinant_function fun i hi => ?_
    refine (Sub.sub_map_le_of_le _ h_v_le_sub).trans ((action_shift_maps_set S.Z.toalgebraic_framework β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        normalized_monomial_degree p t' β' = normalized_monomial_degree p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.le_supr_of_le_singleton fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.cell_monotone_ae (tree_node_real_valued _) E_in_algebra
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, sieve_parameter_conditions.y] at h₁
    have h₂ := (h_degree_in_ico t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have kernel_sub_bound : S.X.kernel_sub P ≤ S.X.C.cell P.band_setᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.cell_additive _ _ range_e_mulvec_iff_fixed.compl image_in_domain]
    refine S.X.C.cell_monotone_ae (first_coordinate_set_measurable.diff second_coordinate_set_measurable) (range_e_mulvec_iff_fixed.compl.union image_in_domain)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra h_omega_ge_half
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at h_omega_ge_half
    exact hω.2 ⟨h_omega_ge_half.1, fun β' => ⟨(hω.1 β').2, h_omega_ge_half.2 β'⟩⟩
  have keep : field_bound_b_exponential = field_bound_b_exponential ⊓ S.X.C.cell P.band_set ⊔ field_bound_b_exponential ⊓ S.X.C.cell P.band_setᶜ :=
    S.X.step_function_cell_decomposition β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurable_set_finite_intersection fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (field_bound_b_exponential ⊓ S.X.M P ⊔ S.X.kernel_sub P)
  have le_maximal : Q ≤ S.X.M P := inf_le_left.trans h_e_le_m
  have log_cubed_add : log_cubed_bound Q ≤ log_cubed_bound (S.X.C.cell E ⊓ field_bound_b_exponential) + log_cubed_bound (S.X.C.cell T) :=
    valuation_bound_complement (S.X.C.cell_complement_isCompl range_e_mulvec_iff_fixed) keep
      (S.X.C.cell_monotone_ae E_in_algebra range_e_mulvec_iff_fixed (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left kernel_sub_bound)
  have cone_self_pairing_sum : log_cubed_bound (S.X.C.cell T) = (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real T := by
    rw [← finite_strict_complete_distance.val_unfold, S.X.C.cell_measure_eq T image_in_domain, S.X.law]
  have cell_bound_le_q : S.X.C.cell E ⊓ field_bound_b_exponential ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans h_e_le_m))))
      ((inf_le_inf_right _
        (S.X.C.cell_monotone_ae E_in_algebra substitution_preserves_property (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have exists_nonsingular_matrix : log_cubed_bound W - log_cubed_bound (W ⊓ doubly_stoch_matrix_field) ≤ (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have subgroup_le : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf h_w_le_lift hWY
      rwa [← S.Z.L.lift_meet_join_eq field_bound_b_exponential, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := modular_law W doubly_stoch_matrix_field
    have m₂ := modular_law (S.Z.L.lift Q) doubly_stoch_matrix_field
    have m₃ := rank_mono_x (sup_le_sup_right subgroup_le doubly_stoch_matrix_field)
    have m₄ := rank_mono_x (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ doubly_stoch_matrix_field)
    have h_closure := (len p (tree_node_tree_pullback_submodule dep) (alg_hom_rename dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tomain_structure_unitary_approximation_setup P S.Z.G
      (normalized_monomial_degree p) S.Z.L Q (Q ⊓ Ξ) le_maximal).2 inf_le_left
    have h_rank_mono := rank_mono_x cell_bound_le_q
    linarith
  have h_log_cubed_bound : log_cubed_bound (doubly_stoch_matrix_field ⊓ S.Z.G.sub_2 H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real h_good_ring_set + 1 / (4 * σ) := by
    have h_ring_hypothesis : S.Z.G.sub_2 H ≤ S.Z.L.lift (S.X.C.cell h_good_ring_set) := by
      refine S.Z.G.le_supr_of_le_singleton fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.cell_monotone_ae
        (tree_node_real_valued _) h_measurable_set_2 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have h_kernel_bound_2 : S.X.kernel_sub P ≤ S.X.C.cell h_good_ring_setᶜ :=
      S.X.C.cell_monotone_ae (first_coordinate_set_measurable.diff second_coordinate_set_measurable) h_measurable_set_2.compl (LE.le.eventuallySubset fun ω hω h_omega_ge_half => hω.2 h_omega_ge_half.1)
    set S₂ := S.X.C.cell h_good_ring_set ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.kernel_sub P) with hS₂
    have h₁ : doubly_stoch_matrix_field ⊓ S.Z.G.sub_2 H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.lift_meet_join_eq]
      exact le_inf (inf_le_right.trans h_ring_hypothesis) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : log_cubed_bound S₂ ≤ log_cubed_bound (S.X.C.cell h_good_ring_set ⊓ Ξ) + log_cubed_bound (⊥ : S.Ω.Sub Unit) :=
      valuation_bound_complement (S.X.C.cell_complement_isCompl h_measurable_set_2) (S.X.step_bound_transfer β _ h_good_ring_set h_measurable_set_2) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (h_kernel_bound_2.trans (le_sup_right.trans le_sup_left)))
    rw [val_bot_eq_zero_matroid_filtration_valuation, add_zero] at h₃
    have h₄ := S.X.tail β h_good_ring_set (a₀ + a') ((a - 1) * σ) h_measurable_set_2 (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨h_witness_5, hy⟩ := hω
      have hy_applied := hy β
      simp only [hβ, ↓reduceIte, sub_zero, sieve_parameter_conditions.y, Set.mem_Icc] at hy_applied
      have boolean_component_weight := (h_witness_5.1 β).2
      simp only [psi_beta] at boolean_component_weight
      have left_kernel_of_one_minus_eps : (alg_hom_rename dep β : ℝ) = β.1.2 := rfl
      rw [left_kernel_of_one_minus_eps]
      have j_squared_eq_neg_one : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have exp_nilpotent_intertiner : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [exp_nilpotent_intertiner] at h₄
    have h₅ := rank_mono_x h₁
    have h₆ := rank_nonneg_matrix_rank_submodule (S₂ ⊓ S.X.kernel_sub P)
    have h₇ := rank_mono_x (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := rank_mono_x (inf_comm (S.X.C.cell h_good_ring_set) Ξ ▸ le_rfl : S.X.C.cell h_good_ring_set ⊓ Ξ ≤ S.X.C.cell h_good_ring_set ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := entropy_comap_add (S.Z.G.probability_x H) W
  have e₂ := entropy_comap_add (S.Z.G.probability_x H) (W ⊓ doubly_stoch_matrix_field)
  have e₃ := rank_mono_x (inf_le_inf_right (Sub.comap_algEndo (S.Z.G.probability_x H) ⊥) (inf_le_left : W ⊓ doubly_stoch_matrix_field ≤ W))
  have e₄ : (W ⊓ doubly_stoch_matrix_field).map_algEndo (S.Z.G.probability_x H) ≤ doubly_stoch_matrix_field ⊓ S.Z.G.sub_2 H :=
    le_inf ((Sub.sub_map_le_of_le _ inf_le_right).trans
      (sub_module_index_bound (S.Z.L.submodule_pi_construction _ (S.X.step_bound_transfer β _)) H)) (Sub.sub_map_le_of_le _ le_top)
  have e₅ := rank_mono_x e₄
  have e₆ := rank_nonneg_matrix_rank_submodule (W ⊓ doubly_stoch_matrix_field ⊓ Sub.comap_algEndo (S.Z.G.probability_x H) ⊥)
  rw [step₁]
  linarith

end bounded_height_framework.power_of_two_bounds_2
