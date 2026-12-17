module
public import Proofs.valuation_poly_annihilation
public import Proofs.module_endomorphism_galois
public import Proofs.fast_growing_iterate_bounds
public import Proofs.lift_monomial_valuation_basis
public import Proofs.degree_torsion_bounds
public import Proofs.galois_valuation_cover

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace galois_valuation_degree_bounds
open Polynomial bounded_height_framework.V.algebraic_independence_bounding bounded_polynomial_transfer valuation_residue_reduction

theorem aeval_total_degree_bound_galois_descent_height_bounds {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have H_product_rule : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans
        (Finset.sum_mul _ _ _).symm.le)
  have := MvPolynomial.le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  exact H_product_rule.trans (Nat.mul_le_mul_right D this)

theorem law_total_degree_le_g {S : number_field_setup} {g : ℕ} {θ : S.k} (h : S.setup_satisfies_conditions g θ) (j : Fin S.G.n)
    (l : Fin (S.r + 1)) : (S.G.law j l).totalDegree ≤ g := by
  obtain ⟨_, -, analyticity_hyp⟩ := h
  obtain ⟨q, hq, q_ne_zero_2⟩ := analyticity_hyp j l
  rw [← q_ne_zero_2]
  refine (aeval_total_degree_bound_galois_descent_height_bounds (D := 1) _ (fun o => ?_) q).trans (by simpa using hq.1)
  cases o with
  | none => simp
  | some i => simp

theorem rank_leq_degree_bound {S : number_field_setup} {g : ℕ} {θ : S.k} (h : S.setup_satisfies_conditions g θ) : S.r + 1 ≤ g := by
  obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := h
  exact hr

theorem lower_bound_on_prime_function {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {g : ℕ} (hg : 2 ≤ g) : G (5 * (g + 2) ^ 2) ≤ G' g := by
  have h1 : 5 * (g + 2) ^ 2 ≤ G g := by
    have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hx : 5 ≤ (g + 2) ^ 2 := by nlinarith
    have h5 : 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 4 :=
      calc 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hx
        _ = (g + 2) ^ 4 := by ring
    exact h5.trans (h4.trans (left_kernel_of_one_minus_eps.1.2 g))
  have h2 : G (5 * (g + 2) ^ 2) ≤ G^[2] g := left_kernel_of_one_minus_eps.1.1 h1
  have h3 : G^[2] g ≤ G^[G^[99] g] g := left_kernel_of_one_minus_eps.1.lift_iterate_monotone (by have := left_kernel_of_one_minus_eps.1.iterate_growth_bound_growing_function_iteration_bounds 99 g; omega) le_rfl
  exact h2.trans (h3.trans (left_kernel_of_one_minus_eps.2 g))

end galois_valuation_degree_bounds

open Polynomial bounded_height_framework.V.algebraic_independence_bounding bounded_polynomial_transfer valuation_residue_reduction galois_valuation_degree_bounds in
theorem implication_chain_to_main_statement : galois_valuation_degree_bounds := by
  intro total_coeff_degree _ hCE h_smul_collinear G G' left_kernel_of_one_minus_eps shift_span_pair_third S g θ hab O hO q σ hq denominator_exists hσ
  obtain ⟨hsize, hΛ, K₀, _, _, _, _, Z, -, -, -, -, morphism_evaluation_at_points⟩ := hab
  obtain ⟨H, H₁, hH, hH₁, h_height_def_2⟩ := h_smul_collinear S O hO
  obtain ⟨law, c, h_congruence_law, hc⟩ := main_congruence_law_existence S O hO H H₁ hH h_height_def_2
  have := residue_field_alg_closed_valuation_residue_reduction O
  have h_sigma_2 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have valuation_preserved : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have h_aeval_integral : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_sigma_2 a h_aeval_integral)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a h_aeval_integral
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have h_j_bound_5 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have h_derivation_vanishes_2 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d h_derivation_vanishes_2) h2
    rwa [sub_add_cancel] at this
  have h_main_bound_2 : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← reduce_pow O ha, reduce_eq_iff_valuation_lt_one O (h_sigma_2 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have h_denom_clearing : ∀ y, S.integral_unital_tuple O y → S.integral_unital_tuple O fun l => σ (y l) := fun y hy =>
    ⟨fun l => h_sigma_2 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, valuation_preserved _ hy.2.choose_spec.2⟩
  have h_mem_filter_2 : ∀ p ∈ H, S.base_tag_true σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, h_denom_clearing y hyp⟩
  have h_base_tag_mem_2 : ∀ p ∈ H₁, S.base_tag_true σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, h_denom_clearing x hxp,
      fun l => ?_⟩
    · have := S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · change O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact h_j_bound_5 _ (hxy l)
  let f_cod_restrict : H →+ H := ((S.base_tag_true σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => h_mem_filter_2 p p.2
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap f_cod_restrict := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact h_base_tag_mem_2 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ f_cod_restrict hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x boolean_component_weight
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 boolean_component_weight
    refine (hc _ _).2 ⟨f_cod_restrict p, rfl, fun l => σ (y l), S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      h_denom_clearing y hyp, ?_⟩
    funext l
    exact (h_main_bound_2 (y l) (hyp.1 l)).symm
  have hint : ∀ p, p ∈ H := fun p => (hH p).2 (trivial_valuation_implies_integral S hΛ O p)
  have h_char_poly_div := surjective_valuation_implies_top_add_subgroup S hCE morphism_evaluation_at_points
  let φ : S.G.pointed_stalk_hom S.E →+ H ⧸ H₁.addSubgroupOf H :=
    (QuotientAddGroup.mk' _).comp ((AddMonoidHom.id _).codRestrict H hint)
  have hφ : ∀ p, φ (S.base_tag_true σ p) = π (φ p) := fun _ => rfl
  let W : AddSubgroup (H ⧸ H₁.addSubgroupOf H) := (AddCommGroup.torsion (S.G.pointed_stalk_hom S.E)).map φ
  have prod_pow_in_set : ∀ v, v ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ φ u = v := fun v => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have h_divisible_2 : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w := by
    intro m hm w hw
    obtain ⟨u, hu, rfl⟩ := (prod_pow_in_set w).1 hw
    obtain ⟨t, -, hmt⟩ := h_char_poly_div m hm u (AddSubgroup.mem_top u)
    have h_norm_sq_nonneg : IsOfFinAddOrder t := by
      obtain ⟨N, hN, h_nu_in_lattice⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * m, Nat.mul_pos hN (Nat.pos_of_ne_zero hm), ?_⟩
      rw [mul_nsmul', hmt, h_nu_in_lattice]
    exact ⟨φ t, (prod_pow_in_set _).2 ⟨t, h_norm_sq_nonneg, rfl⟩, by rw [← map_nsmul, hmt]⟩
  have pi_eq_aeval : ∀ w ∈ W, π w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (prod_pow_in_set w).1 hw
    obtain ⟨N, hN, h_nu_in_lattice⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (prod_pow_in_set _).2 ⟨S.base_tag_true σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, hφ u⟩
    rw [← map_nsmul, h_nu_in_lattice, map_zero]
  let s : Module.End ℤ W :=
    ((π.toAddMonoidHom.comp W.subtype).codRestrict W fun w => pi_eq_aeval w w.2).toIntLinearMap
  have h_divisible : divisible_subgroup (⊤ : AddSubgroup W) := fun m hm w _ => by
    obtain ⟨w', hw', h⟩ := h_divisible_2 m hm w w.2
    exact ⟨⟨w', hw'⟩, AddSubgroup.mem_top _, Subtype.ext h⟩
  have h_fin_add_order : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨u, hu, hw⟩ := (prod_pow_in_set w).1 w.2
    obtain ⟨N, hN, h_nu_in_lattice⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← hw, ← map_nsmul, h_nu_in_lattice, map_zero, AddSubgroup.coe_zero]
  obtain ⟨C, hC⟩ := torsion_subgroup_card_bound c total_coeff_degree W h_divisible_2
  have hg : 2 ≤ g := hq.trans denominator_exists
  have hL : law_total_degree law ≤ g :=
    Finset.sup_le fun p _ => (h_congruence_law p.1 p.2).trans (law_total_degree_le_g hsize _ _)
  have hr := rank_leq_degree_bound hsize
  have hgg : g ≤ 5 * (g + 2) ^ 2 := by nlinarith
  have exp_nilpotent_intertiner : 4 * (law_total_degree law + 2) * (S.r + 1) ≤ 5 * (g + 2) ^ 2 := by
    have h1 : 4 * (law_total_degree law + 2) * (S.r + 1) ≤ 4 * (g + 2) * g :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    exact h1.trans (by nlinarith)
  obtain ⟨Φ, hΦ, hΦs, continuous_within_at⟩ := shift_span_pair_third (5 * (g + 2) ^ 2) (IsLocalRing.ResidueField O) S.r S.G.n law _ c q π hq
    (by nlinarith) (fun j l => (h_congruence_law j l).trans ((law_total_degree_le_g hsize j l).trans hgg)) hπ W s W.subtype
    (fun _ => rfl) h_divisible h_fin_add_order (fun m hm => (hC m hm).1)
    ⟨C, fun m hm => (hC m hm).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) exp_nilpotent_intertiner))⟩
  have hb := lower_bound_on_prime_function left_kernel_of_one_minus_eps hg
  refine ⟨Φ, hΦ, ⟨hΦs.1.trans hb, fun i => (hΦs.2 i).trans hb⟩, fun u hu => ?_⟩
  have h0 := continuous_within_at ⟨φ u, (prod_pow_in_set _).2 ⟨u, hu, rfl⟩⟩
  have is_unit_preserved_under_ring_map := module_end_int_poly_commute φ (S.base_tag_true σ) π hφ Φ u
  change aeval π Φ (φ u) = 0 at h0
  rw [← is_unit_preserved_under_ring_map] at h0
  change ((⟨_, hint _⟩ : H) : H ⧸ H₁.addSubgroupOf H) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  exact (hH₁ _).1 h0

end valuation_height_bounds_4.derivation_height_main
