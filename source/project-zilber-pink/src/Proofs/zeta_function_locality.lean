module
public import Proofs.asymptotic_low_rank_witness
public import Proofs.ultrafilter_limit_independence_2
import Proofs.zeta_asymptotic_equiv

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space zeta_function_truncation
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem zeta_function_congruence [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {E E'} (h : R.zmod_equidistribution_main Z E) (h' : R.zmod_equidistribution_main Z E') (a) :
    S.witt_congruence_pair (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  induction a using Pi.single_induction with
  | zero =>
    refine eventually_eq_implies ?_
    filter_upwards [S.property_row_ops_weighted_comb, h.1, h'.1] with p hz hu hu'
    rw [zeta_function_truncation.zeta_at_zero hz hu, zeta_function_truncation.zeta_at_zero hz hu']
  | add a b ha hb =>
    refine ((eventually_eq_implies ?_).trans (zeta_function_truncation.lift_additive_approximation ha hb)).trans
      (eventually_eq_implies ?_)
    · filter_upwards [S.property_row_ops_weighted_comb, h.1] with p hz hu using hz.add _ a b hu
    · filter_upwards [S.property_row_ops_weighted_comb, h'.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    have one := zeta_function_truncation.equiv_zeta_same_param (S := S) (h.comp (zeta_function_truncation.only q.1))
      (h'.comp (zeta_function_truncation.only q.1)) (Pi.single ((), q.2) t)
    refine ((eventually_eq_implies ?_).trans one).trans (eventually_eq_implies ?_)
    · filter_upwards [S.property_row_ops_weighted_comb, h.1] with p hz hu using zeta_function_truncation.xi_zeta_conversion hz hu q t
    · filter_upwards [S.property_row_ops_weighted_comb, h'.1] with p hz hu using (zeta_function_truncation.xi_zeta_conversion hz hu q t).symm

theorem bounded_degree_element_existence {Z : indexed_integer_family_abbrev} {z} (h : R.equidistribution_bound_probabilistic_independence_bounds Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.weight_function_sieve_bilinear_intersection_axioms z ∧
    ∀ E, R.zmod_equidistribution_main (fun _ : Unit => Z) E → S.approximable_by_witness x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, hD, h_disjoint_surj_3, Z_satisfies_relation⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, hx⟩ := zeta_function_truncation.endo_factors_through_coeff adm h_disjoint_surj_3.1 Z_satisfies_relation
  obtain ⟨g, hg⟩ := ultrafilter_growth_data.exists_smul_equiv (Z := fun _ : Unit => L) (Z' := fun _ : Unit => Z) hL.1 h.1
    (ultrafilter_growth_data.indexed_family_independence.unique_ultrafilter_limit_independence hL h)
  refine ⟨g • x, (S.depth_group_smul_eq g x).trans_le ((S.height_bound_by_D hx).trans hD), fun E hE => ?_⟩
  have h_witt_in_filter := (h_disjoint_surj_3.smul hL.1 g).exchangeability_eq_in_distribution hg
  refine ((approximable_by_witness.map_submodule_by_linear ⟨y, hx, Z_satisfies_relation⟩ g).congr (eventually_eq_implies ?_)).congr
    (zeta_function_truncation.equiv_zeta_same_param h_witt_in_filter hE _)
  filter_upwards [S.property_row_ops_weighted_comb, h_disjoint_surj_3.1] with p hz hu using hz.r_equivariance_under_sl2z _ _ _ hu

private theorem weighted_degree_bound_existence [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.equidistribution_bound_probabilistic_independence_bounds (Z α) (z α)) {E} (hE : R.zmod_equidistribution_main Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.weight_function_sieve_bilinear_intersection_axioms (z q.1)) ∧ S.approximable_by_witness x fun p => S.ζ p (E p) a := by
  induction a using Pi.single_induction with
  | zero =>
    have zero_pos_def : S.D 0 = 0 := by simpa [normed_lattice_class.zero_smul'] using S.D_smul_eq 0 0
    refine ⟨0, by simp [zero_pos_def], projection_preserves_zero.congr (eventually_eq_implies ?_)⟩
    filter_upwards [S.property_row_ops_weighted_comb, hE.1] with p hz hu using (zeta_function_truncation.zeta_at_zero hz hu).symm
  | add a b ha hb =>
    obtain ⟨x, hx, submatrix_reindex⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.D_add_le x y).trans ?_, (submatrix_reindex.box ry).congr (eventually_eq_implies ?_)⟩
    · simpa [add_mul, Finset.sum_add_distrib] using add_le_add hx hy
    · filter_upwards [S.property_row_ops_weighted_comb, hE.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    obtain ⟨x, hx, submatrix_reindex⟩ := S.bounded_degree_element_existence (h q.1) q.2
    have hq := hE.comp (zeta_function_truncation.only q.1)
    refine ⟨t • x, ?_, ((submatrix_reindex _ hq).smul t).congr (eventually_eq_implies ?_)⟩
    · rw [S.D_smul_eq, Finset.sum_eq_single q
        (fun r _ hr => by rw [Pi.single_eq_of_ne hr, NNReal.coe_zero, zero_mul]) (by simp),
        Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.2
    · filter_upwards [S.property_row_ops_weighted_comb, hE.1, hq.1] with p hz hu hu'
      rw [zeta_function_truncation.xi_zeta_conversion hz hu q t, ← hz.smul _ t _ hu']
      congr 1
      ext r
      simp [Pi.single_apply]

omit [Fintype σ] in
private theorem locality_from {Z : σ → indexed_integer_family_abbrev} (h : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).elim fun _ hz => hz.1 () i

private theorem K_operator_preserves_zeta [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) {E} (hE : R.zmod_equidistribution_main Z E) {a}
    {x : S.X} (hx : S.approximable_by_witness x fun p => S.ζ p (E p) a) : S.approximable_by_witness (S.K Z a) fun p => S.ζ p (E p) a := by
  unfold K
  split_ifs with hc
  · obtain ⟨E', h_k_exists_3, hx'⟩ := hc.2.choose_spec
    exact hx'.congr (S.zeta_function_congruence (zeta_function_truncation.decidable_eq_independence_zeta_function_truncation_3 _ _ h_k_exists_3) hE a)
  · exact absurd ⟨l, x, E, zeta_function_truncation.decidable_eq_independence_zeta_function_truncation_3 _ _ hE, hx⟩ hc

private theorem K_operator_vanishes {Z : σ → indexed_integer_family_abbrev} (hi : ¬ R.modular_asymptotic_boundedness Z) (a) : S.K Z a = 0 := by
  classical
  unfold K
  split_ifs with hc
  · obtain ⟨-, E, hE, -⟩ := hc.2
    exact absurd ((zeta_function_truncation.decidable_eq_independence_zeta_function_truncation_3 _ (Classical.decEq σ) hE).exchangeability_implies_condition hc.1) hi
  · rfl

private theorem smul_zero_eq_zero_indexed_family_kernel_3 (g : ideal_saturation_main_theorems) : g • (0 : S.X) = 0 := by
  have e : g • ((0 : ℝ≥0) • (0 : S.X)) = (0 : ℝ≥0) • (g • 0) := Subtype.ext (S.action_preserves_smul g 0 _)
  rwa [normed_lattice_class.zero_smul', normed_lattice_class.zero_smul'] at e

theorem K_operator_matches_zeta [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) {E} (hE : R.zmod_equidistribution_main Z E) (a) :
    S.approximable_by_witness (S.K Z a) fun p => S.ζ p (E p) a := by
  choose z hz using h
  obtain ⟨x, -, hx⟩ := S.weighted_degree_bound_existence hz hE a
  exact S.K_operator_preserves_zeta (fun α i => (hz α).1 () i) hE hx

theorem K_operator_as_linear_combination [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) (h : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) (hi : R.modular_asymptotic_boundedness Z) :
    ∃ c : bilinear_embedding_structure S.X (σ × Fin R.n) (inner_product_of_Z_up σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction (locality_from h) hi
  have red := fun a => S.K_operator_matches_zeta h hE a
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · refine (red (a + b)).lift_ae_eq_implies_eq (((red a).box (red b)).congr (eventually_eq_implies ?_))
    filter_upwards [S.property_row_ops_weighted_comb, hE.1] with p hz hu using (hz.add _ a b hu).symm
  · refine (red (t • a)).lift_ae_eq_implies_eq (((red a).smul t).congr (eventually_eq_implies ?_))
    filter_upwards [S.property_row_ops_weighted_comb, hE.1] with p hz hu using (hz.smul _ t a hu).symm
  · exact tendsto_nhds_unique ((red a).binary_op_continuous (red b)) (zeta_function_truncation.zeta_covariance_limit hE.1 a b)

theorem entropy_invariant_under_embedding_reindex (Z : σ → indexed_integer_family_abbrev) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z)
    (hi : R.modular_asymptotic_boundedness Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction (locality_from h) hi
  refine (S.K_operator_matches_zeta h hE a).lift_ae_eq_implies_eq
    ((S.K_operator_matches_zeta (fun β => h (e β)) (hE.comp e) _).congr (eventually_eq_implies ?_))
  filter_upwards [S.property_row_ops_weighted_comb, hE.1] with p hz hu using (hz.sub _ e a hu ha).symm

theorem entropy_scalar_mul_commutes (Z : σ → indexed_integer_family_abbrev) (g : ideal_saturation_main_theorems) (a) (h : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have l := locality_from h
  by_cases hi : R.modular_asymptotic_boundedness Z
  · obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction l hi
    have hs : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (g • Z α) z :=
      fun α => (h α).imp fun _ hz => ultrafilter_growth_data.indexed_family_independence.smul hz g
    refine ((S.K_operator_matches_zeta h hE a).map_submodule_by_linear g).lift_ae_eq_implies_eq
      ((S.K_operator_matches_zeta hs (hE.smul l g) a).congr (eventually_eq_implies ?_))
    filter_upwards [S.property_row_ops_weighted_comb, hE.1] with p hz hu using (hz.r_equivariance_under_sl2z _ a _ hu).symm
  · have hi' : ¬ R.modular_asymptotic_boundedness fun α => g • Z α := fun h' =>
      hi (h'.transfer_ultrafilter_limit_independence (fun α i => (l α i).loc_action (g i)) l (ultrafilter_growth_data.smul_ultrafilter_limit_independence_4 l g))
    rw [S.K_operator_vanishes hi, S.K_operator_vanishes hi', S.smul_zero_eq_zero_indexed_family_kernel_3]

theorem entropy_local_equivalence_invariance (Z Z' : σ → indexed_integer_family_abbrev) (a) (h : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  by_cases hi : R.modular_asymptotic_boundedness Z
  · obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction (locality_from h) hi
    exact (S.K_operator_matches_zeta h hE a).lift_ae_eq_implies_eq (S.K_operator_preserves_zeta l (hE.exchangeability_eq_in_distribution e) (S.K_operator_matches_zeta h hE a))
  · have hi' : ¬ R.modular_asymptotic_boundedness Z' := fun h' => hi (h'.transfer_ultrafilter_limit_independence l (locality_from h)
      (ultrafilter_growth_data.of_ultrafilter_limit_independence l (locality_from h) fun α => (e α).symm))
    rw [S.K_operator_vanishes hi, S.K_operator_vanishes hi']

theorem entropy_update_invariance [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) (α γ : σ) (β χ : integer_sequences) (a) (kernel_nonzero : α ≠ γ)
    (h : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) (hi : R.modular_asymptotic_boundedness Z) (hβ : R.subexponential_growth_ultrafilter_limit_independence β) (h_chi_indep : R.subexponential_growth_ultrafilter_limit_independence χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (β • Z α + χ • Z γ) z)
    (hl : ∀ l, tag_of (fun j => a (α, j)) l ≤ tag_of (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction (locality_from h) hi
  have l' : ∀ δ i, Loc (Function.update Z α (β • Z α + χ • Z γ) δ i) := fun δ i => by
    by_cases hδ : δ = α
    · rw [hδ, Function.update_self]
      exact hs.elim fun _ hz => hz.1 () i
    · rw [Function.update_of_ne hδ]
      exact locality_from h δ i
  have h_k_exists_3 := hE.apply_equiv_x (χ := χ) kernel_nonzero hβ h0
  refine (S.K_operator_preserves_zeta l' h_k_exists_3 ((S.K_operator_matches_zeta h hE a).congr (eventually_eq_implies ?_))).lift_ae_eq_implies_eq
    ((S.K_operator_matches_zeta h hE a).congr (eventually_eq_implies ?_)) <;>
  · filter_upwards [S.property_row_ops_weighted_comb, hE.1, entropy_asymptotic_bounds.eventually_isUnit_mod_p_pow_n hβ h0] with p hz hu hb
    exact (hz.apply_equiv_x _ a α γ _ _ kernel_nonzero hb hu hl).symm

theorem entropy_single_family_bound (Z : indexed_integer_family_abbrev) (z) (a : Fin R.n → ℝ≥0) (h : R.equidistribution_bound_probabilistic_independence_bounds Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ lift_sum_formula R.n S.κ a * R.weight_function_sieve_bilinear_intersection_axioms z := by
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction h.1 (ultrafilter_growth_data.indexed_family_independence.rel_implies_rel h)
  obtain ⟨x, hD, hx⟩ := S.weighted_degree_bound_existence (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.K_operator_matches_zeta (fun _ => ⟨z, h⟩) hE _).lift_ae_eq_implies_eq hx]
  refine hD.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, lift_sum_formula, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
