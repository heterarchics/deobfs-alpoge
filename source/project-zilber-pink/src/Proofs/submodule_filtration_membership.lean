module
public import Proofs.chain_submodule_construction
@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]
theorem mem_pi_submodule_iff_submodule_filtration_floor_decomposition {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (singletons_iInf A).1 ↔ ∀ j, s j ∈ submodule_of_sub (A j) :=
  pi_mem_iff_forall A s
theorem mem_map_proj_iff {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ submodule_of_sub (S.map (submodule_finite_support_basis K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  refine ⟨fun h => (by simpa [mulVec_apply_x, submodule_finite_support_basis, Fin.val_inj] using congrFun h ()), fun h => ?_⟩
  funext u
  simpa [mulVec_apply_x, submodule_finite_support_basis, Fin.val_inj] using h
theorem preserves_idempotent (X : integral_element_structure M) {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hu : u * u = u) (hX : ∀ e, (X.b e).filter_structure_shift_lift_convexity u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.cons_vector γ q).filter_structure_shift_lift_convexity u.1 := by
  have := hu
  have h : X.cons_vector γ q ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism u (X.cons_vector γ q) := by
    refine iSup_le fun e => (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo u).le_iff_le.1 ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_commutativity]
    refine le_trans (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y hy => ?_)
      (le_iSup (fun e => ((X.b e).preimage_2 (left_J_negation γ e)).map (trunc K q e)) e)
    obtain ⟨z, hz, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
    obtain ⟨w, hw, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.1 hz
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨fun i => u.1 (w i), ?_, rfl⟩
    show multiplicative_action_instance M.W _ (fun i => u.1 (w i)) ∈ (X.b e).1
    rw [matroid_structure_entropy_decomposition_determinant_4.matrix_vector_commutes_with_endomorphism]
    exact hX e _ hw
  exact fun x hx => h hx
theorem subsequence_membership_via_arithmetic_embedding (X : integral_element_structure M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ
    < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (compatible_family_truncated_gauge_approximation.pull r (X.cons_vector γ) n).1) (fintype_index : Fin m →
        Fin n)
    (hix : ∀ b, (fintype_index b : ℕ) = r * b + ρ) : (fun b => s (fintype_index b)) ∈ (X.cons_vector γ m).1 := by
  have hm' : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le (by omega)).2
    (by rw [mul_comm]; omega)
  have hs' := (iInf_le (fun ρ' : Fin r => (X.cons_vector γ _).preimage_2 (one_point_case_split_teichmuller_lift_aggregation K r ρ' n)) ⟨ρ, hρ⟩) hs
  rw [← X.map_trunc_compatibility_filtration_winding_number_lattice_3 hγ hm']
  refine ⟨_, hs', funext fun b => ?_⟩
  have hb : (b : ℕ) < (n + r - 1 - ρ) / r := lt_of_lt_of_le b.2 hm'
  rw [mulVec_apply_x, Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hj => by
      rw [show trunc K m _ b j = 0 from ite_eq_right fun h => hj (Fin.ext h.symm), zero_smul]) (by
          simp),
    show trunc K m _ b ⟨b, hb⟩ = 1 from ite_eq_left rfl, one_smul, mulVec_apply_x,
    Finset.sum_eq_single (fintype_index b) (fun i _ hi => by
      rw [show one_point_case_split_teichmuller_lift_aggregation K r ρ n ⟨b, hb⟩ i = 0 from ite_eq_right fun h => hi (Fin.ext (h.trans (hix
          b).symm)), zero_smul])
      (by simp),
    show one_point_case_split_teichmuller_lift_aggregation K r ρ n ⟨b, hb⟩ (fintype_index b) = 1 from ite_eq_left (hix b), one_smul]
theorem integer_linear_inequality_equiv {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  constructor
  · intro h
    rcases lt_trichotomy a x with hax | rfl | hax
    · exact Or.inl hax
    · exact Or.inr ⟨rfl, by linarith⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ a by omega) (show 0 ≤ r by omega)]
  · rintro (hax | ⟨rfl, h⟩)
    · nlinarith [mul_le_mul_of_nonneg_left (show a + 1 ≤ x by omega) (show 0 ≤ r by omega)]
    · linarith
namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
variable {F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I} {x : I → ℤ}
theorem structure_lt_m.mem_step_filter_characterization {c : matrix_step_filtration_foundations.pair_with_step_bound M} {f : I → ℤ} (hc : F.structure_lt_m c f) (X : integral_element_structure M) (γ : Matrix (Fin 2)
    (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ submodule_of_sub (X.div_nat_map γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.cons_vector γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ submodule_of_sub (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have hA : ∀ i : Fin (2 * c.R + 1), c.z.step ((c.R : ℝ) - (i : ℕ) + if (i : ℕ) < (j : ℕ) then 1
      else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.approximate_function]; congr 1; split_ifs <;> push_cast <;> ring
  have hB : c.z.step ((c.R : ℝ) - (j : ℕ) + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by
    rw [← hc.approximate_function]; congr 1; push_cast; ring
  have hC : c.z'.step ((j : ℕ) - (c.R : ℝ)) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by
    rw [← hc.step_backward_equals_lower_level_set]; congr 1; push_cast; ring
  simp only [integral_element_structure.div_nat_map, hA, hB, hC, mem_inf_sub_unit_to_submodule_iff, carrier_sup_iff_sum_decomposition]
  constructor
  · rintro ⟨⟨u, hu, v, boolean_component_weight, rfl⟩, hy⟩
    obtain ⟨s, ⟨witness_not_subset, h_pow_2⟩, rfl⟩ := (mem_map_proj_iff j).1 hu
    have hs := mem_pi_submodule_iff_submodule_filtration_floor_decomposition.1 h_pow_2
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    have h1 : s j + v ∈ submodule_of_sub (F.E ({k | (c.R : ℤ) - (j : ℕ) ≤ f k} ∩ {k | f k ≤ (c.R : ℤ) - (j : ℕ)}))
        := by
      rw [F.E_inter_eq_inf]
      exact ⟨Submodule.add_mem _ hsj (sub_le_implies_sub_le (F.E_monotone (by intro k hk; tiles)) boolean_component_weight), hy⟩
    refine ⟨s, witness_not_subset, hs, ?_⟩
    rw [← F.projection_identity_on_subset h1 (B := {k | f k = c.R - (j : ℕ)}) (by tiles), map_add, F.projection_zero_on_disjoint boolean_component_weight (by
        tiles),
      add_zero]
  · rintro ⟨s, witness_not_subset, hs, rfl⟩
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    refine ⟨⟨s j, (mem_map_proj_iff j).2 ⟨s, ⟨witness_not_subset, mem_pi_submodule_iff_submodule_filtration_floor_decomposition.2 hs⟩, rfl⟩, _, ?_, add_sub_cancel _
        _⟩,
      sub_le_implies_sub_le (F.E_monotone (by intro k hk; tiles)) (F.p_mem_E _ _)⟩
    refine F.projection_zero_membership (Submodule.sub_mem _ (sub_le_implies_sub_le (F.E_monotone (by intro k hk; tiles))
        (F.p_mem_E _ _)) hsj)
      (B := {k | f k = c.R - (j : ℕ)}) ?_ (by tiles)
    simp only [map_sub, F.p_composition_eq_inter, Set.inter_self, sub_self]
variable (F x) in
def bounded_sum_sub (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ singletons_iInf fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    singletons_iInf fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    singletons_iInf fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem membership_in_sum_construction {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ submodule_of_sub (F.bounded_sum_sub x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ submodule_of_sub (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  have sum_j_times_jprime_eq_one : ∀ (t : Fin (2 * R + 1) → M.W) u,
      multiplicative_action_instance M.W (fun _ _ => (1 : K) : Matrix Unit (Fin (2 * R + 1)) K) t u = ∑ i, t i :=
    fun t u => (mulVec_apply_x _ t u).trans (by simp)
  constructor
  · intro hw
    obtain ⟨t, ⟨ht, max_coefficient_norm⟩, e⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hw
    obtain ⟨a, ⟨haJ, h_a_le_d⟩, b, hb, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.1 ht
    have ha := mem_pi_submodule_iff_submodule_filtration_floor_decomposition.1 h_a_le_d
    have hb' := mem_pi_submodule_iff_submodule_filtration_floor_decomposition.1 hb
    have h3 := mem_pi_submodule_iff_submodule_filtration_floor_decomposition.1 max_coefficient_norm
    refine ⟨a, haJ, ha, (Finset.sum_congr rfl fun i _ => ?_).trans ((sum_j_times_jprime_eq_one _ ()).symm.trans (congrFun
        e ()))⟩
    have main_hypothesis_chain_two_unconditional : F.p {k | x k = R - (i : ℕ)} (b i) = 0 := F.projection_zero_on_disjoint (hb' i) (by tiles)
    have h1 : (a + b) i ∈ submodule_of_sub (F.E ({k | (R : ℤ) - (i : ℕ) ≤ x k} ∩ {k | x k ≤ (R : ℤ) - (i : ℕ)}))
        := by
      rw [F.E_inter_eq_inf]
      exact ⟨Submodule.add_mem _ (ha i) (sub_le_implies_sub_le (F.E_monotone (by intro k hk; tiles)) (hb' i)), h3 i⟩
    rw [← F.projection_identity_on_subset h1 (B := {k | x k = R - (i : ℕ)}) (by tiles), Pi.add_apply, map_add, main_hypothesis_chain_two_unconditional,
        add_zero]
  · rintro ⟨s, witness_not_subset, hs, rfl⟩
    have hq : ∀ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) ∈ submodule_of_sub (F.E {k | (R : ℤ) - (i :
        ℕ) ≤ x k}) :=
      fun i => sub_le_implies_sub_le (F.E_monotone (by intro k hk; tiles)) (F.p_mem_E _ _)
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.2 ⟨s, ⟨witness_not_subset,
      mem_pi_submodule_iff_submodule_filtration_floor_decomposition.2 hs⟩, _, mem_pi_submodule_iff_submodule_filtration_floor_decomposition.2 fun i => ?_, add_sub_cancel s _⟩, mem_pi_submodule_iff_submodule_filtration_floor_decomposition.2 fun i =>
        sub_le_implies_sub_le (F.E_monotone (by intro k hk; tiles)) (F.p_mem_E _ _)⟩, funext fun u => sum_j_times_jprime_eq_one _ u⟩
    refine F.projection_zero_membership (Submodule.sub_mem _ (hq i) (hs i)) (B := {k | x k = R - (i : ℕ)})
        ?_ (by tiles)
    simp only [map_sub, F.p_composition_eq_inter, Set.inter_self, sub_self]
theorem energy_bound_for_construction {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (left_kernel_of_one_minus_eps : ∀ m, J.filter_structure_shift_lift_convexity (F.p {k | h
    k = m})) :
    F.common_eigenspace_of_embedding h (F.bounded_sum_sub x R J) := by
  intro m w hw
  obtain ⟨s, witness_not_subset, hs, rfl⟩ := membership_in_sum_construction.1 hw
  refine membership_in_sum_construction.2 ⟨fun i => F.p {k | h k = m} (s i), left_kernel_of_one_minus_eps m s witness_not_subset, fun i => F.projection_range_preservation (hs i) (by
      tiles), ?_⟩
  simp only [map_sum, F.p_composition_eq_inter, Set.inter_comm]
theorem valuation_bound_of_construction {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : integral_element_structure M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ :
    γ.det ≠ 0) :
    val (F.bounded_sum_sub x R (X.cons_vector γ _)) ≤ X.rank_in_subset := by
  obtain ⟨c, hR, hc⟩ := F.tov_nonempty hx
  subst hR
  rw [← F.preserves_val_central_idempotent_projection (-x)]
  refine (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (F.sort_le_subunit_criterion fun n z hz hz' => ?_)).trans (integral_element_structure.swap_image_rank_one hγ X c).le
  obtain ⟨s, witness_not_subset, hs, rfl⟩ := membership_in_sum_construction.1 hz
  by_cases hn : -(c.R : ℤ) ≤ n ∧ n ≤ c.R
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {k | (-x) k = n}) fun k hk => hn ?_, F.central_proj_empty]
    · exact Submodule.zero_mem _
    · have := abs_le.1 (hx k); simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega
  set j : Fin (2 * c.R + 1) := ⟨(c.R + n).toNat, by omega⟩ with h_j_def_2
  have hj : ((j : ℕ) : ℤ) = c.R + n := by simp only [h_j_def_2]; omega
  have comp : ∀ (i : Fin (2 * c.R + 1)) (A : Set I), (∀ k ∈ A, x k = c.R - (i : ℕ)) →
      F.p A (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = F.p A (s i) := by
    intro i A hA
    rw [map_sum, Finset.sum_eq_single i (fun i' _ hi' => F.projection_zero_on_disjoint (F.p_mem_E _ _) fun k hk hk' =>
        hi' (Fin.ext (by have := hA k hk'; simp only [Set.mem_ofPred_eq] at hk; omega))) (by simp),
            F.p_composition_eq_inter]
    exact F.p_agree_on_E_when_agree_on_A (F.mem_E_iff_fixed_point.2 (F.central_proj_univ _)) fun k _ => ⟨fun h => h.1, fun h => ⟨h, hA k h⟩⟩
  rw [comp j _ fun k hk => by simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega]
  rw [F.p_agree_on_E_when_agree_on_A (F.mem_E_iff_fixed_point.2 (F.central_proj_univ (s j))) (B' := {k | x k = c.R - (j : ℕ)}) fun k _ => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]; omega]
  refine sub_le_implies_sub_le (le_iSup (fun j : Fin (2 * c.R + 1) => X.div_nat_map γ c.z c.R j ⊓ c.z'.step (j - c.R)) j)
    ((hc.mem_step_filter_characterization X γ j).2 ⟨s, witness_not_subset, fun i => ?_, rfl⟩)
  split_ifs with hij
  · have h0 : F.p {k | x k = c.R - (i : ℕ)}
        (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = 0 :=
      F.projection_zero_on_disjoint hz' fun k hk hk' => by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk hk'; omega
    rw [comp i {k | x k = c.R - (i : ℕ)} fun k hk => hk] at h0
    exact F.projection_zero_membership (hs i) h0 (by tiles)
  · simpa using hs i
theorem pull_smul_identity {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : integral_element_structure M) (Λ : chain_threshold_structure K) (s₀ : OnePoint K)
    {w : I → ℤ} (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : matrix_step_filtration_foundations.pair_with_step_bound M}
    (hc : F.structure_lt_m c fun k => Λ.q * x k + w k) :
    (X.pull Λ).proj_map_x (one_point_matrix_matrix_step_filtration_foundations s₀) c =
      F.to_onnf_abbrev (-x) (F.to_onnf_abbrev w (F.bounded_sum_sub x R (X.cons_vector (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s₀)) _))) := by
  have hq := Λ.q_pos
  have differentiability_of_matrix_determinant : ∀ t : OnePoint K, (one_point_matrix_matrix_step_filtration_foundations t).det ≠ 0 := fun t => by
    rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hy : ∀ k, |Λ.q * x k + w k| ≤ ((Λ.q * R + (Λ.q - 1) : ℕ) : ℤ) := fun k => by
    have h1 := abs_le.1 (hx k)
    have h2 := hw k
    have h3 : (Λ.q : ℤ) * -R ≤ Λ.q * x k := mul_le_mul_of_nonneg_left h1.1 (by positivity)
    have h4 : (Λ.q : ℤ) * x k ≤ Λ.q * R := mul_le_mul_of_nonneg_left h1.2 (by positivity)
    rw [abs_le]; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; constructor <;> nlinarith
  obtain ⟨c', hR', hc'⟩ := F.tov_nonempty hy
  obtain ⟨hz, hz'⟩ := hc.eq hc'
  rw [← integral_element_structure.map_invariant_under_z_shift (differentiability_of_matrix_determinant s₀) (X.pull Λ) c (differentiability_of_matrix_determinant s₀) (a := 1) (by simp) c' 0 (by rw [hz,
      Int.cast_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self])
    (by rw [hz', Int.cast_zero, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self])]
  refine valued_lattice.antisymmetry_of_val ?_ ?_
  swap
  · rw [F.preserves_val_central_idempotent_projection, F.preserves_val_central_idempotent_projection]
    refine (valuation_bound_of_construction hx X (differentiability_of_matrix_determinant _)).trans (le_of_eq ?_)
    rw [← (integral_element_structure.pull_scales_by_q X Λ).1]
    exact (integral_element_structure.swap_image_rank_one (differentiability_of_matrix_determinant s₀) (X.pull Λ) c').symm
  refine iSup_le fun j => injective_order fun v boolean_component_weight => ?_
  obtain ⟨s, witness_not_subset, hs, rfl⟩ := (hc'.mem_step_filter_characterization (X.pull Λ) (one_point_matrix_matrix_step_filtration_foundations s₀) j).1 boolean_component_weight
  rw [integral_element_structure.pull_factors_through] at witness_not_subset
  have sum_over_fintype : ((c'.R : ℕ) : ℤ) = Λ.q * R + Λ.q - 1 := by
    rw [hR']; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; ring
  obtain ⟨index_three, ρ', h_one_le_rho_2, hj⟩ : ∃ index_three ρ', ρ' < Λ.q ∧ (j : ℕ) = Λ.q * index_three + ρ' :=
    ⟨_, _, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  have compatible_structure_canonical_family : ∀ k, (Λ.q : ℤ) * x k + w k = (c'.R : ℤ) - (j : ℕ) ↔
      x k = R - index_three ∧ w k = Λ.q - 1 - ρ' := by
    intro k
    have e : (c'.R : ℤ) - (j : ℕ) = Λ.q * ((R : ℤ) - index_three) + (Λ.q - 1 - ρ') := by
      rw [sum_over_fintype, hj]; push_cast; ring
    rw [e]
    have h1 := integer_linear_inequality_equiv (r := Λ.q) (a := (R : ℤ) - index_three) (u := Λ.q - 1 - ρ') (x := x k) (w := w k)
      (by omega) (by omega) (hw k).1 (hw k).2
    have h2 := integer_linear_inequality_equiv (r := Λ.q) (a := x k) (u := w k) (x := (R : ℤ) - index_three) (w := Λ.q - 1 - ρ')
      (hw k).1 (hw k).2.le (by omega) (by omega)
    constructor
    · intro h; have := h1.1 h.symm.le; have := h2.1 h.le; omega
    · rintro ⟨h, h'⟩; rw [h, h']
  by_cases hb : index_three < 2 * R + 1
  swap
  · rw [F.projection_zero_on_disjoint (F.mem_E_iff_fixed_point.2 (F.central_proj_univ (s j))) fun k _ hk => ?_]
    · exact Submodule.zero_mem _
    · have := (compatible_structure_canonical_family k).1 hk; have := abs_le.1 (hx k); omega
  let fintype_index : Fin (2 * R + 1) → Fin (2 * c'.R + 1) := fun b => ⟨Λ.q * b + ρ', by
    have hb' : ((b : ℕ) : ℤ) ≤ 2 * R := by omega
    have h1 : ((Λ.q * b + ρ' : ℕ) : ℤ) < 2 * (c'.R : ℤ) + 1 := by
      have h0 : (0 : ℤ) ≤ Λ.q := by positivity
      push_cast; rw [sum_over_fintype]; nlinarith [mul_le_mul_of_nonneg_left hb' h0]
    exact_mod_cast h1⟩
  have hix : ∀ b, ((fintype_index b : Fin _) : ℕ) = Λ.q * b + ρ' := fun b => rfl
  have hlt : ∀ b : Fin (2 * R + 1), (fintype_index b : ℕ) < (j : ℕ) ↔ (b : ℕ) < index_three := fun b => by
    rw [hix, hj]; constructor <;> intro h <;> nlinarith
  have ht := subsequence_membership_via_arithmetic_embedding X (differentiability_of_matrix_determinant _) h_one_le_rho_2 (m := 2 * R + 1) (by
    have h1 : ((Λ.q * (2 * R + 1) + ρ' : ℕ) : ℤ) < (2 * c'.R + 1 : ℕ) + Λ.q := by
      push_cast; rw [sum_over_fintype]; nlinarith
    exact_mod_cast h1) witness_not_subset fintype_index hix
  have scaled_indicator : ∀ (b : Fin (2 * R + 1)) k, k ∈ {k | (c'.R : ℤ) - ((fintype_index b : ℕ) : ℤ) +
      (if (fintype_index b : ℕ) < (j : ℕ) then 1 else 0) ≤ Λ.q * x k + w k} →
      (R : ℤ) - (b : ℕ) ≤ x k ∧
        (x k = R - (b : ℕ) → (Λ.q - 1 - ρ' : ℤ) + (if (b : ℕ) < index_three then 1 else 0) ≤ w k) := by
    intro b k hk
    simp only [Set.mem_ofPred_eq, hlt] at hk
    have e : (c'.R : ℤ) - ((fintype_index b : ℕ) : ℤ) = Λ.q * ((R : ℤ) - (b : ℕ)) + (Λ.q - 1 - ρ') := by
      rw [sum_over_fintype, hix]; push_cast; ring
    rw [e, add_assoc] at hk
    have hwk := hw k
    split_ifs at hk ⊢
    · have := (integer_linear_inequality_equiv (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 1)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
    · have := (integer_linear_inequality_equiv (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 0)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
  set u := ∑ b : Fin (2 * R + 1), F.p {k | x k = R - (b : ℕ)} (s (fintype_index b)) with h_u_exists_2
  have hu : u ∈ submodule_of_sub (F.bounded_sum_sub x R (X.cons_vector (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s₀)) (2 * R + 1))) :=
    membership_in_sum_construction.2 ⟨fun b => s (fintype_index b), ht, fun b => sub_le_implies_sub_le (F.E_monotone fun k hk => (scaled_indicator b k hk).1)
      (hs (fintype_index b)), rfl⟩
  have hu1 : u ∈ submodule_of_sub (F.E {k | (Λ.q - 1 - ρ' : ℤ) ≤ w k}) :=
    Submodule.sum_mem _ fun b _ => F.projection_range_preservation (hs (fintype_index b)) fun k hk hk' => by
      have := (scaled_indicator b k hk).2 hk'
      simp only [Set.mem_ofPred_eq]
      split_ifs at this <;> omega
  have hu2 : F.p {k | w k = Λ.q - 1 - ρ'} u ∈ submodule_of_sub (F.E {k | -((R : ℤ) - index_three) ≤ (-x) k}) := by
    rw [h_u_exists_2, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [F.p_composition_eq_inter]
    refine F.projection_range_preservation (hs (fintype_index b)) fun k hk hk' => ?_
    obtain ⟨h1, h2⟩ := hk'
    have := (scaled_indicator b k hk).2 h2
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h2 ⊢
    split_ifs at this <;> omega
  have hfin := mem_saturated_char (f := -x) (n := -((R : ℤ) - index_three)) 
    (mem_saturated_char (f := w) (n := Λ.q - 1 - ρ') hu hu1) hu2
  convert hfin using 1
  rw [h_u_exists_2, map_sum, map_sum, Finset.sum_eq_single ⟨index_three, hb⟩ (fun b _ hb' => ?_) (by simp)]
  · rw [F.p_composition_eq_inter, F.p_composition_eq_inter, show fintype_index ⟨index_three, hb⟩ = j from Fin.ext (by rw [hix]; exact hj.symm)]
    refine F.p_agree_on_E_when_agree_on_A (F.mem_E_iff_fixed_point.2 (F.central_proj_univ _)) fun k _ => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply]
    rw [compatible_structure_canonical_family k]
    constructor <;> intro h <;> omega
  · rw [F.p_composition_eq_inter, F.p_composition_eq_inter, F.projection_zero_on_disjoint (F.mem_E_iff_fixed_point.2 (F.central_proj_univ _)) fun k _ hk => ?_]
    obtain ⟨⟨h1, -⟩, h3⟩ := hk
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h3
    exact hb' (Fin.ext (by simp only; omega))
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
