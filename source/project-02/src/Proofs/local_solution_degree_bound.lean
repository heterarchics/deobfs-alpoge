module

public import Proofs.asymptotic_closeness_valuation
public import Proofs.perturbation_independence
import Proofs.zeta_ratio_convergence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space zeta_function_truncation
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem opaque_theorem_10 [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {E E'} (h : R.zmod_equidistribution_main Z E) (h' : R.zmod_equidistribution_main Z E') (a) :
    S.witt_congruence_pair (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.weighted_sum_is_homomorphism.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact asymptotically_close_of_eventually_eq (both.mono fun p hp => (zeta_E_zero hp.1 hp.2.1).trans (zeta_E_zero hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((asymptotically_close_of_eventually_eq (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (lift_box_private_bound ha hb)).trans
      (asymptotically_close_of_eventually_eq (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((asymptotically_close_of_eventually_eq (both.mono fun p hp => xi_zeta_conversion hp.1 hp.2.1 q t)).trans
      (zeta_function_relation (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (asymptotically_close_of_eventually_eq (both.mono fun p hp => (xi_zeta_conversion hp.1 hp.2.2 q t).symm))

private theorem opaque_theorem_5 [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {E} (hE : R.zmod_equidistribution_main Z E) {x : S.X} {a}
    (h : S.valuation_compatibility_lattice_reduction_main x fun p => S.ζ p (E p) a) (g : ideal_saturation_main_theorems) :
    S.valuation_compatibility_lattice_reduction_main (g • x) fun p => S.ζ p (fun α => loc_rename (g p.1) (E p α)) a :=
  (h.map_4 g).congr (asymptotically_close_of_eventually_eq ((S.weighted_sum_is_homomorphism.and hE.1).mono fun p hp => hp.1.r_equivariance_under_sl2z _ a (g p.1) hp.2))

theorem opaque_theorem_7 {Z : indexed_integer_family_abbrev} {z} (h : R.distribution_approximation Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.weight_function_sieve_bilinear_intersection_axioms z ∧
    ∀ E, R.zmod_equidistribution_main (fun _ : Unit => Z) E → S.valuation_compatibility_lattice_reduction_main x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, of_target⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := admissible_sequence_has_limit adm hat.1 of_target
  obtain ⟨g, hg⟩ := ultrafilter_growth_data.equal_in_law_implies_scalar_witness hL.1 h.1 (ultrafilter_growth_data.indexed_family_independence.congr_right_2 hL h)
  refine ⟨g • x, (S.depth_group_action_invariant g x).trans_le ((S.depth_bounded_by_height rep).trans height), fun E hE => ?_⟩
  exact (S.opaque_theorem_5 hat ⟨y, rep, of_target⟩ g).congr (S.opaque_theorem_10 ((hat.smul hL.1 g).exchange_pair_eq hg) hE _)

private theorem tensor_product_residue_map [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.distribution_approximation (Z α) (z α)) {E} (hE : R.zmod_equidistribution_main Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.weight_function_sieve_bilinear_intersection_axioms (z q.1)) ∧ S.valuation_compatibility_lattice_reduction_main x fun p => S.ζ p (E p) a := by
  have both := S.weighted_sum_is_homomorphism.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, extend_valuation_zero.congr (asymptotically_close_of_eventually_eq (both.mono fun p hp => (zeta_E_zero hp.1 hp.2).symm))⟩
    simpa using (S.D_smul_scaling 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, rho_x_equals_T⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.depth_triangle_inequality x y).trans ((add_le_add hx hy).trans_eq ?_),
      (rho_x_equals_T.box ry).congr (asymptotically_close_of_eventually_eq (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, rho_x_equals_T⟩ := S.opaque_theorem_7 (h q.1) q.2
    refine ⟨t • x, ?_, ((rho_x_equals_T _ (hE.comp (only q.1))).smul t).congr (asymptotically_close_of_eventually_eq (both.mono fun p hp => ?_))⟩
    · rw [S.D_smul_scaling, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← xi_zeta_conversion hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem local_solution_implies_loc {Z : σ → indexed_integer_family_abbrev} (h : ∀ α, ∃ z, R.distribution_approximation (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem K_satisfies [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : ∀ α, ∃ z, R.distribution_approximation (Z α) z) {E} (hE : R.zmod_equidistribution_main Z E) (a) :
    S.valuation_compatibility_lattice_reduction_main (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.tensor_product_residue_map (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', h_k_exists, red⟩ := good.2.choose_spec
    exact red.congr (S.opaque_theorem_10 (decidable_eq_independence_zeta_function_truncation_2 _ _ h_k_exists) hE a)
  · exact absurd ⟨local_solution_implies_loc h, x, E, decidable_eq_independence_zeta_function_truncation_2 _ _ hE, hx⟩ good

private theorem K_vanishes_without_solution {Z : σ → indexed_integer_family_abbrev} (hi : ¬ R.modular_asymptotic_boundedness Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@ultrafilter_growth_data.zmod_equidistribution_main.exchange_pair_implies_condition _ _ _ (_) _ _ hE l)

theorem K_is_combination [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) (h : ∀ α, ∃ z, R.distribution_approximation (Z α) z) (hi : R.modular_asymptotic_boundedness Z) :
    ∃ c : bilinear_embedding_structure S.X (σ × Fin R.n) (vandermonde_moment_matrix σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair (local_solution_implies_loc h) hi
  have both := S.weighted_sum_is_homomorphism.and hE.1
  have red := S.K_satisfies h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (asymptotically_close_of_eventually_eq (both.mono fun p hp => hp.1.add _ a b hp.2))).unique_2
      ((red a).box (red b))
  · exact ((red _).congr (asymptotically_close_of_eventually_eq (both.mono fun p hp => hp.1.smul _ t a hp.2))).unique_2 ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).inner_product_tendsto (red b)) (zeta_ratio_tendsto hE.1 a b)
theorem K_embedding_invariance (Z : σ → indexed_integer_family_abbrev) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.distribution_approximation (Z α) z)
    (hi : R.modular_asymptotic_boundedness Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair (local_solution_implies_loc h) hi
  exact ((S.K_satisfies h hE a).congr (asymptotically_close_of_eventually_eq ((S.weighted_sum_is_homomorphism.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).unique_2 (S.K_satisfies (fun β => h (e β)) (hE.comp e) _)
theorem K_scalar_compatibility (Z : σ → indexed_integer_family_abbrev) (g : ideal_saturation_main_theorems) (a) (h : ∀ α, ∃ z, R.distribution_approximation (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.distribution_approximation (g • Z α) z := fun α => (h α).imp fun z hz => ultrafilter_growth_data.indexed_family_independence.smul hz g
  by_cases hi : R.modular_asymptotic_boundedness Z
  · obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair (local_solution_implies_loc h) hi
    exact (S.opaque_theorem_5 hE (S.K_satisfies h hE a) g).unique_2 (S.K_satisfies h' (hE.smul (local_solution_implies_loc h) g) a)
  · rw [S.K_vanishes_without_solution hi, S.K_vanishes_without_solution fun hi' => hi
      (hi'.relation_preserved_under_equivalence (local_solution_implies_loc h') (local_solution_implies_loc h) (ultrafilter_growth_data.smul_preserves_equal_in_law (local_solution_implies_loc h) g))]
    have zero : S.limit_scalar_mult g 0 = 0 := by simpa only [normed_smul_metric_space.zero_smul'] using S.action_preserves_smul g 0 0
    exact Subtype.ext zero
theorem K_equivalence_invariance (Z Z' : σ → indexed_integer_family_abbrev) (a) (h : ∀ α, ∃ z, R.distribution_approximation (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.distribution_approximation (Z' α) z := fun α => (h α).imp fun z hz =>
    ultrafilter_growth_data.indexed_family_independence.relation_preserved_under_equivalence hz (fun _ => l α) (ultrafilter_growth_data.locally_equal_implies_equal_in_law hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.modular_asymptotic_boundedness Z
  · obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair (local_solution_implies_loc h) hi
    exact (S.K_satisfies h hE a).unique_2 (S.K_satisfies h' (hE.exchange_pair_eq e) a)
  · rw [S.K_vanishes_without_solution hi, S.K_vanishes_without_solution fun hi' => hi
      (hi'.relation_preserved_under_equivalence l (local_solution_implies_loc h) (ultrafilter_growth_data.locally_equal_implies_equal_in_law (local_solution_implies_loc h) l e).symm)]
theorem K_update_invariance [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) (α γ : σ) (β χ : integer_sequences) (a) (kernel_nonzero : α ≠ γ)
    (h : ∀ α, ∃ z, R.distribution_approximation (Z α) z) (hi : R.modular_asymptotic_boundedness Z) (hβ : R.subexponential_growth_ultrafilter_limit_independence β) (h_chi_indep : R.subexponential_growth_ultrafilter_limit_independence χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.distribution_approximation (β • Z α + χ • Z γ) z)
    (hl : ∀ l, tag_of (fun j => a (α, j)) l ≤ tag_of (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair (local_solution_implies_loc h) hi
  have h' : ∀ δ, ∃ z, R.distribution_approximation (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.K_satisfies h' (hE.shear_map kernel_nonzero hβ h0) a).congr (asymptotically_close_of_eventually_eq ?_)).unique_2 (S.K_satisfies h hE a)
  filter_upwards [S.weighted_sum_is_homomorphism, hE.1, entropy_asymptotic_bounds.unit_mod_prime_power_eventually hβ h0] with p hζ hu unit using hζ.shear_map _ a α γ _ _ kernel_nonzero unit hu hl
theorem K_single_degree_bound (Z : indexed_integer_family_abbrev) (z) (a : Fin R.n → ℝ≥0) (h : R.distribution_approximation Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ top_val R.n S.κ a * R.weight_function_sieve_bilinear_intersection_axioms z := by
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair h.1 (ultrafilter_growth_data.indexed_family_independence.independence_implies h)
  obtain ⟨x, hx, red⟩ := S.tensor_product_residue_map (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.K_satisfies (fun _ => ⟨z, h⟩) hE _).unique_2 red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, top_val, Finset.sum_mul, mul_assoc]
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
