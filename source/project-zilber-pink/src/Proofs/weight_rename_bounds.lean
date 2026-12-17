module
public import Proofs.weighted_degree_components
public import Auxiliary.rename_total_degree_bound

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.paulson_type_abbreviation
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def smul_linear_map (v : tree_node_tree_pullback_submodule fun _ : Fin d => n) : valuation_weight_filtration.V d := v.1

theorem injective_map_x : Function.Injective (smul_linear_map : tree_node_tree_pullback_submodule (fun _ : Fin d => n) → valuation_weight_filtration.V d) :=
  fun _ _ h => Subtype.ext h

theorem univ_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] : coefficients_small_mod_p (Finset.univ : Finset ι) = 1 :=
  funext fun l => if_pos (Finset.mem_univ l)

theorem weight_map_domain_eq (a : spanning_communicator_condition fun _ : Fin d => n) :
    (Finsupp.weight (valuation_weight_filtration.weight_value p) (a.mapDomain smul_linear_map) : ℝ) = degree_2 p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : Finsupp.weight (valuation_weight_filtration.weight_value p) (a.mapDomain smul_linear_map) =
      Finsupp.weight (indicator_nonneg_real p n Finset.univ) a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
    | single v k =>
      rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
      simp only [indicator_nonneg_real, Finset.mem_univ, if_true, Nat.sub_self, add_zero, valuation_weight_filtration.weight_value, smul_linear_map]
  have h := weight_function_finsupp_weight (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  rw [univ_eq_one] at h
  rw [e, mul_div_assoc', eq_div_iff hp, h]

variable {K : Type} [Field K]

theorem support_rename_preimage {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n} {b : valuation_weight_filtration.V d →₀ ℕ}
    (hb : b ∈ (rename smul_linear_map Q).support) : ∃ a ∈ Q.support, b = a.mapDomain smul_linear_map := by
  classical
  rw [support_rename_of_injective injective_map_x] at hb
  exact (Finset.mem_image.1 hb).imp fun a ⟨ha, e⟩ => ⟨ha, e.symm⟩

theorem floor_bound_rename {N : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N) :
    valuation_weight_filtration.mv_polynomial_weight_bounded (valuation_weight_filtration.weight_value p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename smul_linear_map Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := support_rename_preimage hb
  apply Nat.le_floor
  rw [weight_map_domain_eq]
  gcongr
  exact mem_closed_sublevel_iff.1 hQ a ha

theorem theta_bound_rename {θ : ℝ} (hθ : 0 < θ) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n} (hQ : Q ∈ weight_gt_submodule p _ K 1 θ) :
    valuation_weight_filtration.mv_polynomial_weight_lower_bound (valuation_weight_filtration.weight_value p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename smul_linear_map Q) := by
  have hc : (0 : ℝ) < (p : ℝ) ^ n / p := by have := (Fact.out : p.Prime).pos; positivity
  intro b hb
  obtain ⟨a, ha, rfl⟩ := support_rename_preimage hb
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), weight_map_domain_eq]
  gcongr
  exact mem_open_superlevel_iff.1 hQ a ha

theorem rename_supported_degree_bound (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n) :
    rename smul_linear_map Q ∈ supported K {v : valuation_weight_filtration.V d | valuation_weight_filtration.pair_to_nat_index v < n * d} := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename smul_linear_map Q)).trans ?_
  intro v boolean_component_weight
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 boolean_component_weight)
  show u.1.2 * d + (u.1.1 : ℕ) < n * d
  have h := Nat.mul_le_mul_right d (show u.1.2 + 1 ≤ n from u.2)
  rw [add_mul] at h
  have := u.1.1.2
  omega

theorem trans_rename_commute (z : triplet_structure p (Fin d) K) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n) :
    valuation_weight_filtration.trans z (rename smul_linear_map Q) = rename smul_linear_map (transpose_2 _ K z Q) := by
  rw [transpose_2, ev_commutes_with_alg_hom_graded_ideal_witt_constructions, valuation_weight_filtration.trans, valuation_weight_filtration.ev, aeval_rename]
  change ev K (fun _ : Fin d => n) (fun i => valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements p K _ (z i) + valuation_weight_filtration.teichm_ller_lift p K i) Q = _
  refine DFunLike.congr_fun (eval_congr_on_vars fun i => ?_) Q
  rw [triplet_structure.map_add_graded_ideal_witt_constructions, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [triplet_structure.map, valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements]
  · refine TruncatedWittVector.ext fun j => ?_
    simp [WittVector.coeff_truncate, triplet_structure.map, teichm_ller_lift, valuation_weight_filtration.teichm_ller_lift, j.2, smul_linear_map]
    exact (rename_X (R := K) smul_linear_map (⟨(i, j), j.2⟩ : tree_node_tree_pullback_submodule fun _ : Fin d => n)).symm

omit [Fact p.Prime] in
theorem schwartz_vanishing [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K}
    (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  classical
  let S : Finset K := (Finset.range (D + 1)).image Nat.cast
  have hS : S.card = D + 1 := by
    rw [Finset.card_image_of_injOn fun a ha b hb => CharP.natCast_injOn_Iio K p
      (show a < p by simp at ha; omega) (show b < p by simp at hb; omega), Finset.card_range]
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S) (fun i => ?_) fun x hx => ?_
  · rw [hS]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    convert h (fun i => (k i : ℤ)) (fun i => by have := Finset.mem_range.1 (hk i); omega) using 3
    exact funext fun i => by simp [hkx]

theorem scaled_product_sum (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → Q = 0 := by
  obtain ⟨B, hB⟩ := valuation_weight_filtration.auxiliary_degree_bound_existence (n * d) M
  refine ⟨B, fun p _ d_pow_d_pos K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h_log_height_nonneg_2
  have h_family_bound : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    apply Nat.floor_le_of_le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := by gcongr
      _ = M * (θ * ((p : ℝ) ^ n / p)) := by ring
      _ ≤ M * ((⌊θ * ((p : ℝ) ^ n / p)⌋₊ : ℝ) + 1) := by gcongr; exact (Nat.lt_floor_add_one _).le
      _ = ((M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  have h_one_le_gr : rename smul_linear_map Q ≠ 0 := fun h =>
    h_log_height_nonneg_2 (rename_injective smul_linear_map injective_map_x (h.trans (map_zero _).symm))
  obtain ⟨H, h_alg_indep_apply, split_factor, h_weight_compat⟩ := hB (valuation_weight_filtration.shift_is_frobenius_lift (p := p) (n := d) (k := K)) (rename smul_linear_map Q) _ _
    h_one_le_gr (rename_supported_degree_bound Q) (floor_bound_rename hQ) (Nat.succ_pos _) h_family_bound
  obtain ⟨H₀, rfl, total_coeff_degree⟩ := valuation_weight_filtration.mv_poly_rename_fin.N_eq_zero d_pow_d_pos split_factor
  apply h_alg_indep_apply
  suffices hz : H₀ = 0 by rw [hz, map_zero]
  refine schwartz_vanishing d_pow_d_pos total_coeff_degree fun ω omega_bound_5 => ?_
  have key := h_weight_compat (valuation_weight_filtration.trans (int_to_witt_vector p K ω)) (valuation_weight_filtration.trans_is_ring_hom _) (valuation_weight_filtration.trans_is_additive_morphism _) (by
    rw [trans_rename_commute]
    exact theta_bound_rename hθ (hω ω omega_bound_5))
  rw [valuation_weight_filtration.constant_coeff_trans_eq_eval, valuation_weight_filtration.ev, aeval_rename] at key
  simpa [Function.comp_def, has_deriv_at_coeff_zero_eq_z, aeval_eq_eval] using key

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.paulson_type_abbreviation
