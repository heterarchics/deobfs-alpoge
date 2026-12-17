module
public import Proofs.graded_ideal_witt_constructions

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def min_pair_ratio (I J L : grid_index_type dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem divided_power_coeff_cast (I J L : grid_index_type dep) : (D p A J (monomial L 1)).coeff I = (min_pair_ratio p I J L : A) := by
  have h := hasse_derivative_map_commutes (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem degree_additive_when_structure_constant_nonzero [DecidableEq ι] {I J L : grid_index_type dep} (h : min_pair_ratio p I J L ≠ 0) : level_weight p L = level_weight p I + level_weight p J := by
  obtain ⟨b, hb, hw⟩ := hasse_derivative_support_weight_bound (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem structure_constant_symmetric_first_two_args (I J L : grid_index_type dep) : min_pair_ratio p I J L = min_pair_ratio p J I L := by
  unfold min_pair_ratio
  rw [← constant_coeff_hasse_derivative (p := p) I, ← constant_coeff_hasse_derivative (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (hasse_derivatives_commute I J).eq]

theorem divided_power_coeff_formula (I J : grid_index_type dep) (Q : computable_with_exp_bound A dep) {s : Finset (grid_index_type dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, min_pair_ratio p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, divided_power_coeff_cast, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem eval_as_sum_over_monomials (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (Q : computable_with_exp_bound A dep) {s : Finset (grid_index_type dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem eval_commutes_with_algebra_map_dual_module_derivation_divided_power_2 {B : Type} [CommRing B] [Algebra B S] (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι A) (I : grid_index_type dep) :
    ev B dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, main_hypothesis_structure_valuation_geometric_conditions_2.map, map_finsuppProd]

theorem eval_zero_gives_constant_coeff (Q : computable_with_exp_bound A dep) : ev A dep (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := ev_map_commute (Algebra.ofId A S) (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p ι A) Q
  have h0 : main_hypothesis_structure_valuation_geometric_conditions_2.map (Algebra.ofId A S : A →+* S) (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, map_zero_index_is_bot] at h
  exact h.symm

theorem multiplicative_eval_implies_divided_power_formula {T : computable_with_exp_bound A dep}
    (h : ∀ x y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (computable_with_exp_bound (computable_with_exp_bound A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (I : grid_index_type dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : computable_with_exp_bound A dep →+* computable_with_exp_bound (computable_with_exp_bound A dep) dep) (teichm_ller_lift p dep A)) T = C T := by
    have := ev_map_commute (IsScalarTower.toAlgHom A (computable_with_exp_bound A dep) (computable_with_exp_bound (computable_with_exp_bound A dep) dep)) (teichm_ller_lift p dep A) T
    rw [ev_teichmuller_id] at this
    exact this.symm
  have h2 : ev A dep (teichm_ller_lift p dep (computable_with_exp_bound A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (teichm_ller_lift p dep (computable_with_exp_bound A dep)) = mapAlgHom (Algebra.ofId A (computable_with_exp_bound A dep)) := by
      refine algHom_ext fun v => ?_
      rw [ev_X_eq_coeff]
      simp [teichm_ller_lift, v.2]
      rfl
    rw [this]
    rfl
  rw [D_eq_coeff, frobenius_composition, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem divided_power_formula_implies_multiplicative_eval {T : computable_with_exp_bound A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [truncated_binomial_matrix x y T (s := (frobenius_composition p dep A T).support ∪ T.support) Finset.subset_union_left,
    eval_as_sum_over_monomials y T (s := (frobenius_composition p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem product_of_span_elements_in_submodule {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem sum_in_submodule_via_degree_condition [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : grid_index_type dep) (s : Finset (grid_index_type dep)) {t : grid_index_type dep → E} (h : ∀ L, level_weight p L = level_weight p I + level_weight p J → t L ∈ M) :
    ∑ L ∈ s, min_pair_ratio p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : min_pair_ratio p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (degree_additive_when_structure_constant_nonzero h0)) _

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
