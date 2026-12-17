module
public import Proofs.divided_power_submodule

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.graded_submonoid_weight_frobenius
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem frobenius_coeff_char_p_graded_submonoid_weight_frobenius_2 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k

theorem iterated_frobenius_coeff (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', frobenius_coeff_char_p_graded_submonoid_weight_frobenius_2 hp, ih, ← pow_mul, ← pow_succ]

theorem multi_witt_frobenius_coeff (hp : (p : S) = 0) (i : ι → ℕ) (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (l : ι) (k : ℕ) :
    (main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  iterated_frobenius_coeff hp _ _ _

theorem ghost_component_additive (i : ι → ℕ) (x y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) : main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius i (x + y) = main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius i x + main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem map_zero_of_eq_zero {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S] [Algebra A S] :
    (p : S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem coeff_of_p_eq_X (v : tree_node_tree_pullback_submodule dep) : (teichm_ller_lift p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left v.2]
  rfl

theorem eval_expand_eq_eval (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (Q : computable_with_exp_bound A dep) :
    ev A dep (main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have : ev A dep (main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_X_eq_coeff, multi_witt_frobenius_coeff (map_zero_of_eq_zero hp S), AlgHom.comp_apply, expand_X, map_pow, ev_X_eq_coeff, pow_one]
  rw [this, AlgHom.comp_apply]

variable (p dep A) in
def bool_indexed_poly (b : Bool) : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (MvPolynomial (Bool × tree_node_tree_pullback_submodule dep) A) :=
  main_hypothesis_structure_valuation_geometric_conditions_2.map ((rename (Prod.mk b) : computable_with_exp_bound A dep →ₐ[A] _) : computable_with_exp_bound A dep →+* MvPolynomial (Bool × tree_node_tree_pullback_submodule dep) A) (teichm_ller_lift p dep A)

theorem expand_map_bool_poly (hp : (p : A) = 0) (b : Bool) :
    main_hypothesis_structure_valuation_geometric_conditions_2.map ((expand p (σ := Bool × tree_node_tree_pullback_submodule dep) (R := A) :) : _ →+* _) (bool_indexed_poly p dep A b) =
      main_hypothesis_structure_valuation_geometric_conditions_2.iterated_frobenius (fun _ => 1) (bool_indexed_poly p dep A b) := by
  funext l
  ext1 k
  rw [multi_witt_frobenius_coeff (map_zero_of_eq_zero hp _)]
  simp only [main_hypothesis_structure_valuation_geometric_conditions_2.map, bool_indexed_poly, WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · have e : rename (Prod.mk b) (X ⟨(l, k), h⟩ : computable_with_exp_bound A dep) = X (b, (⟨(l, k), h⟩ : tree_node_tree_pullback_submodule dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out : p.Prime).ne_zero]

theorem eval_add_mul_from_bool {T : computable_with_exp_bound A dep}
    (h : ev A dep (bool_indexed_poly p dep A false + bool_indexed_poly p dep A true) T =
      ev A dep (bool_indexed_poly p dep A false) T * ev A dep (bool_indexed_poly p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × tree_node_tree_pullback_submodule dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ : ∀ b l, WittVector.truncate (dep l) (main_hypothesis_structure_valuation_geometric_conditions_2.map (ψ : _ →+* S) (bool_indexed_poly p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk : (teichm_ller_lift p dep A l).coeff k = X ⟨(l, k), k.2⟩ := coeff_of_p_eq_X ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, main_hypothesis_structure_valuation_geometric_conditions_2.map, bool_indexed_poly, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := ev_truncate_congruence (K := A) (hψ false)
  have hy := ev_truncate_congruence (K := A) (hψ true)
  have hxy : ev A dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (ψ : _ →+* S) (bool_indexed_poly p dep A false) +
      main_hypothesis_structure_valuation_geometric_conditions_2.map (ψ : _ →+* S) (bool_indexed_poly p dep A true)) = ev A dep (x + y) :=
    ev_truncate_congruence fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, ev_map_commute, ev_map_commute, ev_map_commute, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add, hx, hy, hxy] at this
  exact this

theorem exists_preimage_under_expand {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A} (h : ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra boolean_component_weight
    have cons_le_sum_pairs : a v ≠ 0 := fun h0 => boolean_component_weight (h0 ▸ dvd_zero p)
    have e : a - Finsupp.single v 1 + Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 cons_le_sum_pairs))
    have e' : (((a - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : A) + 1 = (a v : A) := by
      have := congrArg (fun f : σ →₀ ℕ => ((f v : ℕ) : A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu : IsUnit (a v : A) := by
      have : IsCoprime (p : A) (a v : A) := (((Fact.out : p.Prime).coprime_iff_not_dvd).2 boolean_component_weight).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem property_reflects_under_expand (hp : (p : A) = 0) {T : computable_with_exp_bound A dep} (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p (expand p T)) : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] at this
  add := eval_add_mul_from_bool <| expand_injective (Fact.out : p.Prime).pos <| by
    rw [map_mul, ev_map_commute, ev_map_commute, ev_map_commute, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_add, expand_map_bool_poly hp, expand_map_bool_poly hp, ← ghost_component_additive,
      eval_expand_eq_eval hp, eval_expand_eq_eval hp, eval_expand_eq_eval hp, h.add]

theorem witt_expand_preimage [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : computable_with_exp_bound A dep}
    (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : computable_with_exp_bound A dep, multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T' ∧ expand p T' = T := by
  have hd : ∀ v : tree_node_tree_pullback_submodule dep, pderiv v T = 0 := fun v =>
    pderiv_vanishes_if_D_vanishes (p := p) (fun u _ => by rw [h.divided_power_deriv_eq_coeff_mul, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := exists_preimage_under_expand hp hd
  exact ⟨T', property_reflects_under_expand hp h, rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.graded_submonoid_weight_frobenius
