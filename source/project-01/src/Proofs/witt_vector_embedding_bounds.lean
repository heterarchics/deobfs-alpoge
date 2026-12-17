module
public import Proofs.graded_ideal_witt_constructions
public import Auxiliary.mv_poly_rename_fin

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.paulson_type_abbreviation
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def family_restrict_to_inl (v : tree_node_tree_pullback_submodule fun _ : Fin d => n) : valuation_weight_filtration.V d := v.1

theorem embed_fin_d_to_V_injective : Function.Injective (family_restrict_to_inl : tree_node_tree_pullback_submodule (fun _ : Fin d => n) → valuation_weight_filtration.V d) := Subtype.val_injective

theorem weight_univ_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [indicator_function_graded_ideal_witt_constructions]

theorem weight_map_domain_formula (a : spanning_communicator_condition fun _ : Fin d => n) :
    (Finsupp.weight (valuation_weight_filtration.weight_value p) (a.mapDomain family_restrict_to_inl) : ℝ) = degree_2 p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := weight_finsupp_identity (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (valuation_weight_filtration.weight_value p) (a.mapDomain family_restrict_to_inl) = Finsupp.weight (indicator_nonneg_real p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj embed_fin_d_to_V_injective]
    simp [indicator_nonneg_real, valuation_weight_filtration.weight_value, family_restrict_to_inl]
  rw [e, ← mul_div_assoc, ← weight_univ_eq_one, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem support_rename_preimage {Q : computable_with_exp_bound K fun _ : Fin d => n} {b : valuation_weight_filtration.V d →₀ ℕ} (hb : b ∈ (rename family_restrict_to_inl Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain family_restrict_to_inl := by
  classical
  rw [support_rename_of_injective embed_fin_d_to_V_injective, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem rename_preserves_weight_bound {N : ℝ} {Q : computable_with_exp_bound K fun _ : Fin d => n} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N) :
    valuation_weight_filtration.mv_polynomial_weight_bounded (valuation_weight_filtration.weight_value p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename family_restrict_to_inl Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := support_rename_preimage hb
  refine Nat.le_floor ?_
  rw [weight_map_domain_formula]
  exact mul_le_mul_of_nonneg_right (mem_closed_sublevel_iff.1 hQ a ha) (by positivity)

theorem rename_in_supported_set_strict_bound {θ : ℝ} (hθ : 0 < θ) {Q : computable_with_exp_bound K fun _ : Fin d => n} (hQ : Q ∈ weight_gt_submodule p _ K 1 θ) :
    valuation_weight_filtration.mv_polynomial_weight_lower_bound (valuation_weight_filtration.weight_value p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename family_restrict_to_inl Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := support_rename_preimage hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [weight_map_domain_formula]
  exact mul_lt_mul_of_pos_right (mem_open_superlevel_iff.1 hQ a ha) (by positivity)

theorem rename_degree_bound (Q : computable_with_exp_bound K fun _ : Fin d => n) :
    rename family_restrict_to_inl Q ∈ supported K {v : valuation_weight_filtration.V d | valuation_weight_filtration.pair_to_nat_index v < n * d} := by
  classical
  rw [mem_supported]
  intro v ratio_le_sum_cross
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename family_restrict_to_inl Q (Finset.mem_coe.1 ratio_le_sum_cross))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem trans_rename_commutes (z : valuation_ring_structure p (Fin d) K) (Q : computable_with_exp_bound K fun _ : Fin d => n) :
    valuation_weight_filtration.trans z (rename family_restrict_to_inl Q) = rename family_restrict_to_inl (sqrt_eight_lambda_eta _ K z Q) := by
  have e : valuation_weight_filtration.trans z (rename family_restrict_to_inl Q) =
      ev K (fun _ : Fin d => n) (fun i => valuation_weight_filtration.const_nat_is_pred p K (MvPolynomial (valuation_weight_filtration.V d) K) (z i) + valuation_weight_filtration.teichm_ller_lift p K i) Q := by
    rw [valuation_weight_filtration.trans, valuation_weight_filtration.ev, aeval_rename]
    rfl
  rw [e, sqrt_eight_lambda_eta, ev_map_commute]
  refine DFunLike.congr_fun (eval_congr_on_vars fun i => ?_) Q
  rw [valuation_ring_structure.witt_map_add, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [valuation_ring_structure.map, valuation_weight_filtration.const_nat_is_pred]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) family_restrict_to_inl (⟨(i, j), j.2⟩ : tree_node_tree_pullback_submodule fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, valuation_ring_structure.map, teichm_ller_lift, valuation_weight_filtration.teichm_ller_lift, j.2, family_restrict_to_inl]

omit [Fact p.Prime] in
theorem box_vanishing_implies_zero [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem exists_floor_interval (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : computable_with_exp_bound K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := valuation_weight_filtration.hilbert_nullstellensatz_degree_bound (n * d) M
  refine ⟨D, fun p _ h_prime_2 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h_log_height_nonneg_2
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_family_bound_2 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, split_factor, h_weight_compat⟩ := hD (valuation_weight_filtration.shift_weight_compatibility (p := p) (n := d) (k := K)) (rename family_restrict_to_inl Q) _ _
    (fun h => h_log_height_nonneg_2 (rename_injective family_restrict_to_inl embed_fin_d_to_V_injective (by simpa using h))) (rename_degree_bound Q) (rename_preserves_weight_bound hQ)
    (Nat.succ_pos _) h_family_bound_2
  obtain ⟨H₀, rfl, total_coeff_degree⟩ := valuation_weight_filtration.mv_poly_rename_fin.mv_poly_rename_to_fin h_prime_2 split_factor
  refine hH ?_
  rw [box_vanishing_implies_zero h_prime_2 total_coeff_degree fun ω h => ?_, map_zero]
  have h2 := h_weight_compat (valuation_weight_filtration.trans (int_to_witt_vector p K ω)) (valuation_weight_filtration.trans_satisfies_property _) (valuation_weight_filtration.trans_is_shift_compatible _) (by
    rw [trans_rename_commutes]
    exact rename_in_supported_set_strict_bound hθ (hω ω h))
  rw [valuation_weight_filtration.constant_coeff_eq_eval, valuation_weight_filtration.ev, aeval_rename] at h2
  simpa [Function.comp_def, teichmuller_coeff_zero_graded_ideal_witt_constructions, aeval_eq_eval] using h2

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.paulson_type_abbreviation
