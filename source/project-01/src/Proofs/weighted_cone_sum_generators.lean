module
public import Proofs.dense_approximation_lattice
public import Proofs.finite_sum_identities

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}
namespace graded_system
variable (S : graded_system D)

def span_single (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : reduction_structure_residue_map_module_structure W n := fun E =>
  box_finset_sum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : product_finite_type → ZMod (p ^ n)}

theorem weighted_cone_sum_zero_coeff (γ : ℝ → ℝ≥0) (E : product_finite_type → ZMod (p ^ n)) : S.span_single γ n 0 E = 0 :=
  finsum_eq_zero_of_all_zero_probabilistic_independence_bounds fun _ _ => normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 _

theorem weighted_cone_sum_scalar_mul (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : product_finite_type → ZMod (p ^ n)) :
    S.span_single γ n (t • a) E = t • S.span_single γ n a E := by
  rw [span_single, span_single, finsum_smul_distrib_probabilistic_independence_bounds]
  exact finsum_congr_probabilistic_independence_bounds fun j _ => mul_smul _ _ _

theorem g_in_cone (hγ : approximation_transfer_3 p γ) {j : ℕ} (hj : j ≤ n) (E : product_finite_type → ZMod (p ^ n)) : Cone (S.coeff_invert_map n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem product_ev_in_ideal_product (hγ : approximation_transfer_3 p γ) (t : ℝ≥0) (j : Fin n) (E : product_finite_type → ZMod (p ^ n)) :
    Cone (S.coeff_invert_map n E) (t • S.G γ n (j + 1) E) := .smul t (S.g_in_cone hγ j.2 E)

theorem top_mem_D (E : product_finite_type → ZMod (p ^ n)) : Cone (S.coeff_invert_map n E) (algebraic_zeros_property W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem weighted_cone_sum_is_cone_element (hγ : approximation_transfer_3 p γ) (hE : proper_analytic_action_data E) (a : Fin n → ℝ≥0) : Cone (S.coeff_invert_map n E) (S.span_single γ n a E) :=
  (S.cone_nonempty_and_properties hE).1.finsum_mem_cone fun j _ => S.product_ev_in_ideal_product hγ (a j) j E

theorem weighted_cone_sum_additive (hγ : approximation_transfer_3 p γ) (hE : proper_analytic_action_data E) (a b : Fin n → ℝ≥0) :
    S.span_single γ n (a + b) E = S.span_single γ n a E ⊞₂ S.span_single γ n b E := by
  rw [span_single, span_single, span_single, ← (S.cone_nonempty_and_properties hE).1.finsum_distrib (fun j _ => S.product_ev_in_ideal_product hγ (a j) j E)
    fun j _ => S.product_ev_in_ideal_product hγ (b j) j E]
  exact finsum_congr_probabilistic_independence_bounds fun j _ => (midpoint_smul_add _ _ _).symm

theorem weighted_cone_sum_single_support (hγ : approximation_transfer_3 p γ) (hE : proper_analytic_action_data E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.span_single γ n a E = a j • S.G γ n (j + 1) E :=
  (S.cone_nonempty_and_properties hE).1.finsum_single_eq (Finset.mem_univ j) (S.product_ev_in_ideal_product hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]

theorem weighted_cone_sum_pairing_formula (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') (hE : proper_analytic_action_data E) (a b : Fin n → ℝ≥0) :
    inner_product_def (S.span_single γ n a E) (S.span_single γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * inner_product_module_map_teichmuller p γ γ') * b j' := by
  rw [span_single, span_single, (S.cone_nonempty_and_properties hE).1.inner_product_of_sums (fun j _ => S.product_ev_in_ideal_product hγ (a j) j E)
    fun j _ => S.product_ev_in_ideal_product hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [bregman_smul_left, bregman_smul_right, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem sum_equiv_scaled_weight (hγ : approximation_transfer_3 p γ) (hE : proper_analytic_action_data E) (a : Fin n → ℝ≥0) :
    inner_product_def (S.span_single γ n a E) (algebraic_zeros_property W E) = measure_minkowski_constructions.top_val n (integral_single p γ) a := by
  rw [dist_symm_normed_cone_structure, span_single, (S.cone_nonempty_and_properties hE).1.pair_finsum_distrib (S.top_mem_D E) fun j _ => S.product_ev_in_ideal_product hγ (a j) j E, measure_minkowski_constructions.top_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bregman_smul_right, S.S_G_dense_approximation_value hγ j.2 hE]
  push_cast
  ring

theorem sum_equiv_exists (hγ : approximation_transfer_3 p γ) (a : Fin n → ℝ≥0) : eqv_and_measurable_structure (S.span_single γ n a) where
  eqv g E hE := by
    rw [span_single, smul_finsum_x]
    exact finsum_congr_probabilistic_independence_bounds fun j _ => by rw [smul_comm, (S.S_G_is hγ j.2).eqv g E hE]
  phi_satisfies_property E hE := ((S.cone_nonempty_and_properties hE).2 _ (S.weighted_cone_sum_is_cone_element hγ hE a)).1

theorem sum_invariant_unit_scaling (hγ : approximation_transfer_3 p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : proper_analytic_action_data E) :
    S.span_single γ n a (fun ω => β * E ω) = S.span_single γ n a E :=
  finsum_congr_probabilistic_independence_bounds fun j _ => by rw [S.S_G_unit_scaling_invariant hγ j.2 β hE]

private theorem shift_rearrange {E E' : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.coeff_invert_map n E) x) (hx' : Cone (S.coeff_invert_map n E) x') (hy : Cone (S.coeff_invert_map n E') y)
    (hy' : Cone (S.coeff_invert_map n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have sub := (S.cone_nonempty_and_properties h₁).2
  have sub' := (S.cone_nonempty_and_properties h₂).2
  exact (pythagorean_independent_families ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem shift_additive_bounds (hγ : approximation_transfer_3 p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : cone_pairing_decomposition.approx_condition_A χ (S.span_single γ n a) (S.span_single γ n b)) (s' : cone_pairing_decomposition.approx_condition_A χ (S.span_single γ n a') (S.span_single γ n b')) :
    cone_pairing_decomposition.approx_condition_A χ (S.span_single γ n (a + a')) (S.span_single γ n (b + b')) := fun E E' hE => by
  have h_k_exists_2 := cone_pairing_decomposition.independent_add_multiple hE χ
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have h₃ := (indep_pair_iff_probabilistic_independence_bounds_2.1 h_k_exists_2).1
  have m := fun {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) => S.weighted_cone_sum_is_cone_element hγ hE
  rw [S.weighted_cone_sum_additive hγ h₃, S.weighted_cone_sum_additive hγ h₁, S.weighted_cone_sum_additive hγ h₂, S.shift_rearrange h_k_exists_2 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.shift_rearrange hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem relation_monotone (hγ : approximation_transfer_3 p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, measure_minkowski_constructions.tag_of a m ≤ measure_minkowski_constructions.tag_of b m) :
    cone_pairing_decomposition.approx_condition_A χ (S.span_single γ n a) (S.span_single γ n b) := by
  have single : ∀ (j : Fin n) t E, proper_analytic_action_data E →
      S.span_single γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.weighted_cone_sum_single_support hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine cone_pairing_decomposition.tail_sum_induction (ι := Unit) 0
    (P := fun A B => cone_pairing_decomposition.approx_condition_A χ (S.span_single γ n fun k => A ((), k)) (S.span_single γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.shift_additive_bounds hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.weighted_cone_sum_zero_coeff γ _).trans (S.weighted_cone_sum_zero_coeff γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem le_bound_scaled_weight (hγ : approximation_transfer_3 p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.span_single γ n a) fun E => (lam * ∑ j, a j) • algebraic_zeros_property W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [span_single]
  | succ m =>
    have top : cone_pairing_decomposition.approx_condition_A 1 (S.span_single γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.relation_monotone hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.weighted_cone_sum_single_support hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have Z_equiv := S.S_G_is hγ (le_refl (m + 1))
    have mid : eqv_and_measurable_structure fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, Z_equiv.eqv g E hE], fun E hE => (Z_equiv.phi_satisfies_property E hE).smul _⟩
    have last := (S.g_bounded_by_lambda_W hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (cone_pairing_decomposition.shifted_le_one_iff_le.1 top).trans (S.sum_equiv_exists hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, gaussian_measure_finite_type_equivalence g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem low_is_valid_measure (hγ : approximation_transfer_3 p γ) (j i : ℕ) : measurable_bdd_above_condition p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, cone_pairing_decomposition.zero_orthogonal_lift_decomposition]

include S in
private theorem pairing_shift_mixed (hγ : approximation_transfer_3 p γ) (hE : proper_analytic_action_data E) {j j' : ℕ} (hj : j ≤ n) :
    inner_product_def (digit_weighted_sum D n (low γ j) E) (digit_weighted_sum D n (low γ j') E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ := by
  rw [(weighted_measure_linearity (low_is_valid_measure hγ j) (low_is_valid_measure hγ j') 1 hE).2.2, D.D_measure_eq_canonical (le_trans (by norm_num) S.prime_bound),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => inner_product_module_map_teichmuller p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', inner_product_module_map_teichmuller]]
  simp

theorem existence_dominating_sequence (hγ : approximation_transfer_3 p γ) (hE : proper_analytic_action_data E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_condition p (δ i)) ∧ witt_congruence_pair (taylor_expand_map W n E) (S.span_single γ n a E) (digit_weighted_sum D n δ E) := by
  obtain ⟨E', -, ind⟩ := integer_module_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block ind.symm
  obtain ⟨H_dominates_image, -, -, lift_preserves, -⟩ := base_and_box_sum_properties (D := D) hE hB
  have G : span_structure (taylor_expand_map W n E) (box_sum_with_base W n B E) (cone_pairing_decomposition.unit_coefficient_set D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = digit_weighted_sum D n (low γ j) E := by
    refine ⟨H_dominates_image, cone_pairing_decomposition.unit_coefficient_set_is_dense hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact lift_preserves δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, low_is_valid_measure hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.S_G_relation hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.pairing_shift_mixed hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.span_single γ n a E) _ :=
    Span.box_finset_sum fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = digit_weighted_sum D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.span_target_in_B span
  exact ⟨δ, hδ, e ▸ G.span_relation_implies span⟩

end graded_system
end entropy_decomposition_determinant.module_map_teichmuller
