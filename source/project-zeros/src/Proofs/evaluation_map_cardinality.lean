module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.carry_truncation_partition
import Proofs.free_lattice_independence
import Proofs.normed_cone_structure
import Proofs.product_metric_decomp
import Proofs.cone_tendsto_product_dist
import Proofs.fiber_cardinality_sieve
import Proofs.convex_sum_pairing_bounds
import Proofs.independent_family_props
import Proofs.coordinate_dependence_reindex
import Proofs.kernel_equivariance_local

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.evaluation_map_loc_pushforward

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure spectral_character_approximation.cone_evaluation_bounds

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def evaluation_map_from_finset {G : Type} {κ r : ℕ} (𝓔 : Finset (is_norm_on_R2 κ r → ℤ)) (N : ℕ) (γ : G → lifted_state 𝓔 N) : index_type_sieve_approximation_main_theorems G κ r → ℤ :=
  fun α => lifted_eval 𝓔 N (γ α.1.1) (α.1.2, α.2)

theorem card_bound_injective_eval {κ r : ℕ} (𝓔 : Finset (is_norm_on_R2 κ r → ℤ)) (N : ℕ) [NeZero N] (b : ℕ)
    (hinj : Function.Injective (lifted_eval 𝓔 N)) (hb : ∀ x α, |lifted_eval 𝓔 N x α| ≤ (b : ℤ)) :
    Fintype.card (lifted_state 𝓔 N) ≤ (2 * b + 1) ^ Fintype.card (is_norm_on_R2 κ r) := by
  have hsub : Finset.univ.image (lifted_eval 𝓔 N) ⊆
      Fintype.piFinset fun _ : is_norm_on_R2 κ r => Finset.Icc (-(b : ℤ)) b := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact Fintype.mem_piFinset.2 fun α => Finset.mem_Icc.2 (abs_le.1 (hb x α))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Finset.card_univ] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem composition_preserves_loc {Γ Δ : Type} {X : product_finite_type → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

theorem loc_pushforward_property {Γ Δ : Type} {X : product_finite_type → Γ} (hX : Loc X) (f : Γ → Δ) :
    stabilizer_of_coloring X (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X)) := by
  intro g hg
  refine W_Z_satisfies_predicate (composition_preserves_loc hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

theorem pushforward_in_range {Γ Δ : Type} [Fintype Γ] {X : product_finite_type → Γ} (hX : Loc X) (f : Γ → Δ) :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X) ∈ zero_valued_set w.A X := by
  refine ⟨loc_pushforward_property hX f, ?_⟩
  have e : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Set.rangeFactorization f ∘ X) :=
    W_eq_of_mutual_equiv (fun _ _ h => congrArg Subtype.val h) (fun _ _ h => Subtype.ext h)
  rw [e]
  exact tow_mean_of_local_zero _ (composition_preserves_loc hX _)

theorem foldr_mem_measure_set {Γ ι : Type} (Z : product_finite_type → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ zero_valued_set w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ zero_valued_set w.A Z := by
  induction l with
  | nil => exact (admissible_set_property w.A Z).zero
  | cons i l ih => exact (admissible_set_property w.A Z).box _ (hu i) _ ih

theorem sum_commute_foldr_list {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, product_finite_type → Γ k} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ zero_valued_set w.A (Z k)) :
    span_of_finset_pairwise Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => span_of_finset_pairwise Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, normed_smul_metric_space.op_zero_right]
  | cons i l ih =>
    show span_of_finset_pairwise Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      span_of_finset_pairwise Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => span_of_finset_pairwise Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((product_dist_and_shift w.A one_point_weighted_sum_probabilistic_independence_bounds (fun k => hu k i)
      fun k => foldr_mem_measure_set (Z k) l (u k) fun j => hu k j).2).symm

theorem main_inequality_with_evaluation {G : Type} [Fintype G] [DecidableEq G] {κ r : ℕ} (𝓔 : Finset (is_norm_on_R2 κ r → ℤ)) (N : ℕ)
    [NeZero N] (hinj : Function.Injective (lifted_eval 𝓔 N)) (v : option_int_type) (ρ : ℝ≥0) :
    corner_distance_structure (sieve_equidistribution.mk_tower_field (w := w) r v ρ (evaluation_map_from_finset (G := G) 𝓔 N))
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction ρ id (make_filter_object (w := w) r v (lifted_eval 𝓔 N))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨indep_transfer, hI⟩ := (indep_pi_iff (E := fun g o => X o g)).1 hX
  have hL : ∀ g, Loc (fun o => X o g) := fun g => (indep_transfer g).1
  have height_bound_bilinear : ∀ i, kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation v i (evaluation_map_from_finset (G := G) 𝓔 N (X o))) =
      span_of_finset_pairwise Finset.univ fun g => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (lifted_eval 𝓔 N (X o g)) := by
    intro i
    refine Eq.trans ?_
      (product_of_local_spaces w.A (injective_map_composition hI fun _ x => filter_truncation v i (lifted_eval 𝓔 N x)) fun g => composition_preserves_loc (hL g) _).symm
    refine W_eq_of_mutual_equiv ?_ ?_
    · intro o o' e
      funext p
      exact congrFun (congrFun e p.1.1) (p.1.2, p.2)
    · intro o o' e
      funext g p
      exact congrFun e ((g, p.1), p.2)
  have coeff_in_filter_shifted : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => evaluation_map_from_finset (G := G) 𝓔 N (X o)) =
      span_of_finset_pairwise Finset.univ fun g => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o g) := by
    have e : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => evaluation_map_from_finset (G := G) 𝓔 N (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := by
      refine W_eq_of_mutual_equiv ?_ ?_
      · intro o o' e
        exact congrArg (evaluation_map_from_finset (G := G) 𝓔 N) e
      · intro o o' e
        funext g
        apply hinj
        funext p
        exact congrFun e ((g, p.1), p.2)
    rw [e]
    exact (product_of_local_spaces w.A hI hL).symm
  have hmem : ∀ g i, (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (lifted_eval 𝓔 N (X o g))) ∈
      zero_valued_set w.A (fun o => X o g) := fun g i => pushforward_in_range (hL g) (fun x => filter_truncation v i (lifted_eval 𝓔 N x))
  have hA : ∀ g, (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (lifted_eval 𝓔 N (X o g))) ∈
      zero_valued_set w.A (fun o => X o g) := fun g => foldr_mem_measure_set _ _ _ fun i => hmem g i
  have hB : ∀ g, (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o g)) ∈ zero_valued_set w.A (fun o => X o g) :=
    fun g => (admissible_set_property w.A _).smul ρ _ (pushforward_in_range (hL g) id)
  have e1 : (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (evaluation_map_from_finset (G := G) 𝓔 N (X o))) =
      span_of_finset_pairwise Finset.univ fun g => span_of_finset_pairwise (Finset.range r) fun i =>
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (lifted_eval 𝓔 N (X o g)) := by
    rw [show (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (evaluation_map_from_finset (G := G) 𝓔 N (X o))) =
      fun i => span_of_finset_pairwise Finset.univ fun g => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (lifted_eval 𝓔 N (X o g)) from funext height_bound_bilinear]
    exact (sum_commute_foldr_list hI (Finset.range r).toList
      (fun g i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (lifted_eval 𝓔 N (X o g))) hmem).symm
  have e2 : ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => evaluation_map_from_finset (G := G) 𝓔 N (X o)) =
      span_of_finset_pairwise Finset.univ fun g => ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o g) := by
    rw [coeff_in_filter_shifted, additive_combinatorics_sieve.scalar_mul_sum_commutes]
  show (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (evaluation_map_from_finset (G := G) 𝓔 N (X o))) ⊞₂
      ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => evaluation_map_from_finset (G := G) 𝓔 N (X o)) =
    span_of_finset_pairwise Finset.univ fun g => (span_of_finset_pairwise (Finset.range r) fun i =>
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (lifted_eval 𝓔 N (X o g))) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o g)
  rw [e1, e2]
  exact (product_dist_and_shift w.A hI hA hB).2

theorem lower_bound_le_quantitative_estimate {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) {G : Type} [Fintype G] [DecidableEq G]
    {κ r : ℕ} (𝓔 : Finset (is_norm_on_R2 κ r → ℤ)) (N : ℕ) [NeZero N] (B Θ : ℝ) (hinj : Function.Injective (lifted_eval 𝓔 N))
    (hB : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ B) {q q' : ℕ} [NeZero q] [NeZero q'] (hq' : B * sc.T ^ 4 ≤ q')
    (approximation_bound_4 : (q' : ℝ) ≤ q) (h_log_inverse_eq : Real.log q ≤ Θ) (hΘ : 100 ≤ Θ) (ρ₀ : ℕ) (hρ : (ρ₀ : ℝ) ≤ Θ) (hr : (r : ℝ) + ρ₀ ≤ sc.T)
    (hM : (Fintype.card (index_type_sieve_approximation_main_theorems G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (Y : approximation_data_field_sieve_construction w (Box fun _ : index_type_sieve_approximation_main_theorems G κ r => q)) :
    Le (lift_residue_map (G := G) 𝓔 N) (sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ r => q') v (ρ₀ : ℝ≥0) Y)
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction (ρ₀ : ℝ≥0) id (make_filter_object (w := w) r v (lifted_eval 𝓔 N))) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h_radius : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have h_le_submodule : (Fintype.card (index_type_sieve_approximation_main_theorems G κ r) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have h_support_finite_4 : ∀ (γ : G → lifted_state 𝓔 N) (α : index_type_sieve_approximation_main_theorems G κ r), (|evaluation_map_from_finset 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ q' := by
    intro γ α
    have h1 : |((evaluation_map_from_finset 𝓔 N γ α : ℤ) : ℝ)| ≤ B := hB _ _
    calc (|evaluation_map_from_finset 𝓔 N γ α| : ℝ) * sc.T ^ 4 ≤ B * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (by simpa only [Int.cast_abs] using h1) (by positivity)
      _ ≤ q' := hq'
  have h_log_bound_81 : Real.log q' ≤ Θ := (Real.log_le_log (by linarith) approximation_bound_4).trans h_log_inverse_eq
  have h_eq_q : Real.log (∏ _α : index_type_sieve_approximation_main_theorems G κ r, (q : ℝ)) + Real.log (∏ _α : index_type_sieve_approximation_main_theorems G κ r, (q' : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left h_log_inverse_eq (Nat.cast_nonneg (Fintype.card (index_type_sieve_approximation_main_theorems G κ r)) : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left h_log_bound_81 (Nat.cast_nonneg (Fintype.card (index_type_sieve_approximation_main_theorems G κ r)) : (0 : ℝ) ≤ _)
    nlinarith
  obtain ⟨b, hb, hbq⟩ : ∃ b : ℕ, (∀ x α, |lifted_eval 𝓔 N x α| ≤ (b : ℤ)) ∧ (b : ℝ) ≤ q := by
    refine ⟨⌊B⌋.toNat, fun x α => ?_, ?_⟩
    · have h1 : |((lifted_eval 𝓔 N x α : ℤ) : ℝ)| ≤ B := hB x α
      have h2 : |lifted_eval 𝓔 N x α| ≤ ⌊B⌋ := Int.le_floor.2 (by rw [Int.cast_abs]; exact h1)
      exact h2.trans (Int.self_le_toNat _)
    · have h3 : (((⌊B⌋.toNat : ℕ) : ℤ) : ℝ) ≤ max B 0 := by
        rw [Int.toNat_eq_max]
        push_cast
        exact max_le_max (Int.floor_le B) le_rfl
      rw [Int.cast_natCast] at h3
      refine h3.trans (max_le ?_ (by linarith))
      by_cases hB0 : B ≤ 0
      · linarith
      · have h4 : B ≤ B * sc.T ^ 4 := le_mul_of_one_le_right (le_of_lt (not_le.1 hB0)) (one_le_pow₀ analytic_approx)
        linarith
  have hcard := card_bound_injective_eval 𝓔 N b hinj hb
  have card_sieve_eq_product : (Fintype.card (index_type_sieve_approximation_main_theorems G κ r) : ℝ) = (Fintype.card (is_norm_on_R2 κ r) * Fintype.card G : ℕ) := by
    simp only [index_type_sieve_approximation_main_theorems, is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_constants_bound : Real.log (3 * q) ≤ 2 * Θ := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hΓ : Real.log (Fintype.card (G → lifted_state 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [Fintype.card_fun]
    have house_pow_le_pow_house : ((Fintype.card (lifted_state 𝓔 N) ^ Fintype.card G : ℕ) : ℝ) ≤
        (3 * q : ℝ) ^ (Fintype.card (is_norm_on_R2 κ r) * Fintype.card G) := by
      rw [pow_mul]
      push_cast
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ ((2 * b + 1 : ℕ) : ℝ) ^ Fintype.card (is_norm_on_R2 κ r) := by exact_mod_cast hcard
        _ ≤ (3 * q) ^ Fintype.card (is_norm_on_R2 κ r) := pow_le_pow_left₀ (by positivity) (by push_cast;     linarith) _
    rcases Nat.eq_zero_or_pos (Fintype.card (lifted_state 𝓔 N) ^ Fintype.card G) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg valuation_subring_integral _
    · calc Real.log ((Fintype.card (lifted_state 𝓔 N) ^ Fintype.card G : ℕ) : ℝ)
            ≤ Real.log ((3 * q : ℝ) ^ (Fintype.card (is_norm_on_R2 κ r) * Fintype.card G)) :=
            Real.log_le_log (by exact_mod_cast hpos) house_pow_le_pow_house
        _ = ((Fintype.card (is_norm_on_R2 κ r) * Fintype.card G : ℕ) : ℝ) * Real.log (3 * q) := Real.log_pow _ _
        _ ≤ (Fintype.card (index_type_sieve_approximation_main_theorems G κ r) : ℝ) * (2 * Θ) := by
            rw [card_sieve_eq_product]
            exact mul_le_mul_of_nonneg_left h_constants_bound (Nat.cast_nonneg _)
        _ ≤ _ := h_le_submodule
  have hnm : (Fintype.card (index_type_sieve_approximation_main_theorems G κ r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hM
  have h_measure_bound_4 := sieve_equidistribution.main_le_bound_with_truncated (Φ := G × Fin κ) (r := r) (q := fun _ => q) (q' := fun _ => q')
    (Γ := G → lifted_state 𝓔 N) eval2_homogeneous_scaling_compatible_embedding_lifting v (ρ₀ : ℝ≥0) (by exact_mod_cast hr) Y (evaluation_map_from_finset 𝓔 N) h_support_finite_4 h_eq_q hΓ hnm
  have h2 := le_approximate_triangle_y h_measure_bound_4 (main_inequality_with_evaluation (w := w) (G := G) 𝓔 N hinj v (ρ₀ : ℝ≥0))
  rw [mul_zero, add_zero] at h2
  exact h2

end spectral_character_approximation.pairing_pattern_structure.evaluation_map_loc_pushforward
