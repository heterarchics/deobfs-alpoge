module
public import Proofs.bivariate_poly_bijection

@[expose] public section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
namespace bezout_implies_alg_closed_relation
open Polynomial

variable {M : Type} [Field M] [CharZero M]

theorem aeval_aeval_eq_eval_map_valuation_ring_eval_bounds {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (F : lie_adjoint_and_bilinear_forms) :
    aevalAeval u v F = (F.map (aeval (R := ℚ) u).toRingHom).eval v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n c => simp

theorem aeval_alg_hom_compat {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (u v : A) (F : lie_adjoint_and_bilinear_forms) : f (aevalAeval u v F) = aevalAeval (f u) (f v) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_algHom_apply]

theorem derivation_algebraic_is_zero_derivation_and_valuation_properties (D : Derivation ℚ M M) {b : M} (hb : IsAlgebraic ℚ b) : D b = 0 := by
  have hi := hb.isIntegral
  have hsep : (minpoly ℚ b).Separable := (minpoly.irreducible hi).separable
  have h := D.map_aeval (minpoly ℚ b) b
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ b))

theorem coeff_derivative_commute (F : lie_adjoint_and_bilinear_forms) (n : ℕ) : (polynomial_derivative F).coeff n = derivative (F.coeff n) := by
  rw [polynomial_derivative, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.mp h]

theorem formal_derivative_add_fraction_ring_derivations (F G : lie_adjoint_and_bilinear_forms) : polynomial_derivative (F + G) = polynomial_derivative F + polynomial_derivative G := by
  ext1 n; simp [coeff_derivative_commute]

theorem formal_derivative_monomial_fraction_ring_derivations (n : ℕ) (c : ℚ[X]) : polynomial_derivative (monomial n c) = monomial n (derivative c) := by
  ext1 m; simp only [coeff_derivative_commute, coeff_monomial]; split_ifs <;> simp

theorem derivation_aeval_two_vars (D : Derivation ℚ M M) (u v : M) (F : lie_adjoint_and_bilinear_forms) :
    D (aevalAeval u v F) = aevalAeval u v (polynomial_derivative F) * D u + aevalAeval u v (derivative F) * D v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, formal_derivative_add_fraction_ring_derivations, hp, hq]; ring
  | monomial n c =>
    rw [formal_derivative_monomial_fraction_ring_derivations, aeval_aeval_eq_eval_map_valuation_ring_eval_bounds, aeval_aeval_eq_eval_map_valuation_ring_eval_bounds, aeval_aeval_eq_eval_map_valuation_ring_eval_bounds]
    simp [derivative_monomial, D.leibniz, D.leibniz_pow, D.map_aeval]
    ring

theorem integral_root_in_valuation_ring {O : ValuationSubring M} {g : M[X]} (hm : g.Monic) (hc : ∀ n, g.coeff n ∈ O)
    {z : M} (hz : g.eval z = 0) : z ∈ O := by
  by_cases hn : g.natDegree = 0
  · rw [hm.natDegree_eq_zero.mp hn, eval_one] at hz
    exact absurd hz one_ne_zero
  rw [← O.valuation_le_one_iff]
  by_contra hf
  push Not at hf
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hz
  apply_fun O.valuation at hz
  rw [Valuation.map_neg, map_pow] at hz
  refine ne_of_lt ?_ hz
  refine O.valuation.map_sum_lt (pow_ne_zero _ (hf.trans' zero_lt_one).ne') fun i hi => ?_
  rw [map_mul, map_pow]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr (hc i))
    (pow_lt_pow_right₀ hf (Finset.mem_range.mp hi))


section Val
variable (O : ValuationSubring M)

omit [CharZero M] in
theorem valuation_mul_lt_one_derivation_and_valuation_properties {u w : M} (hu : u ∈ O) (hw : O.valuation w < 1) : O.valuation (u * w) < 1 := by
  rw [map_mul]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr hu) hw

theorem valuation_rat_eq_one (hQ : ∀ q : ℚ, (q : M) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : M) = 1 := by
  have hu : IsUnit (⟨q, hQ q⟩ : O) :=
    isUnit_iff_exists_inv.mpr ⟨(⟨(q⁻¹ : ℚ), hQ _⟩ : O), Subtype.ext (by simp [hq])⟩
  exact (O.valuation_eq_one_iff _).mp hu

def valuation_subring_to_subalgebra_derivation_and_valuation_properties (hQ : ∀ q : ℚ, (q : M) ∈ O) : Subalgebra ℚ M :=
  { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }

theorem aeval_closed_in_subalgebra (hQ : ∀ q : ℚ, (q : M) ∈ O) {u v : M} (hu : u ∈ O) (boolean_component_weight : v ∈ O) (F : lie_adjoint_and_bilinear_forms) :
    aevalAeval u v F ∈ O := by
  have h := aeval_alg_hom_compat (valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ).val (⟨u, hu⟩ : valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ) ⟨v, boolean_component_weight⟩ F
  simp only [Subalgebra.coe_val] at h
  rw [← h]
  exact (aevalAeval (⟨u, hu⟩ : valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ) ⟨v, boolean_component_weight⟩ F).2

theorem aeval_close_elements (hQ : ∀ q : ℚ, (q : M) ∈ O) {a b c : M} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
    (hab : O.valuation (a - b) < 1) (F : lie_adjoint_and_bilinear_forms) :
    O.valuation (aevalAeval a c F - aevalAeval b c F) < 1 := by
  obtain ⟨k, hk⟩ : ((⟨a, ha⟩ : valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ) - ⟨b, hb⟩) ∣
      aevalAeval (⟨a, ha⟩ : valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ) ⟨c, hc⟩ F - aevalAeval ⟨b, hb⟩ ⟨c, hc⟩ F := by
    rw [← Bivariate.aevalAeval_swap (⟨c, hc⟩ : valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ) ⟨a, ha⟩ F,
      ← Bivariate.aevalAeval_swap (⟨c, hc⟩ : valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ) ⟨b, hb⟩ F, aeval_aeval_eq_eval_map_valuation_ring_eval_bounds,
      aeval_aeval_eq_eval_map_valuation_ring_eval_bounds]
    exact sub_dvd_eval_sub (⟨a, ha⟩ : valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ) ⟨b, hb⟩ _
  have h := congrArg (⇑(valuation_subring_to_subalgebra_derivation_and_valuation_properties O hQ).val) hk
  simp only [map_sub, map_mul, aeval_alg_hom_compat, Subalgebra.coe_val] at h
  rw [h, mul_comm]
  exact valuation_mul_lt_one_derivation_and_valuation_properties O k.2 hab

theorem approx_root_algebraic [IsAlgClosed M] (h : (algebraicClosure ℚ M)[X]) (hm : h.Monic) (w : M)
    (hw : O.valuation ((h.map (algebraMap (algebraicClosure ℚ M) M)).eval w) < 1) :
    ∃ b : M, IsAlgebraic ℚ b ∧ O.valuation (w - b) < 1 := by
  have : IsAlgClosed (algebraicClosure ℚ M) := IsAlgClosure.isAlgClosed ℚ
  rw [(IsAlgClosed.splits h).eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod,
    eval_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
    Multiset.map_map] at hw
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  refine not_le.mpr hw (Multiset.one_le_prod_of_one_le fun t ht => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp ht
  simpa using kernel_nonzero _ (mem_algebraicClosure_iff.mp r.2)

end Val

section Pos
variable (P : integral_data M) (O : ValuationSubring M)

theorem predicate_holds_zero : P.bracket_ratio_sum_representation O 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem predicate_holds_add {φ ψ : M} (h₁ : P.bracket_ratio_sum_representation O φ) (h₂ : P.bracket_ratio_sum_representation O ψ) :
    P.bracket_ratio_sum_representation O (φ + ψ) := by
  obtain ⟨n, c, u, v, hc, rfl⟩ := h₁
  obtain ⟨m, c', u', v', hc', rfl⟩ := h₂
  refine ⟨n + m, Fin.append c c', Fin.append u u', Fin.append v v', fun i => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hc' i) i
  · simp [Fin.sum_univ_add]

theorem predicate_holds_mul_small {c u v : M} (hc : O.valuation c < 1) :
    P.bracket_ratio_sum_representation O (c * (P.wronskian_bracket u v / (u * v))) :=
  ⟨1, fun _ => c, fun _ => u, fun _ => v, fun _ => hc, by simp⟩

theorem predicate_holds_finset_sum {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, P.bracket_ratio_sum_representation O (f i)) :
    P.bracket_ratio_sum_representation O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_zero P O
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact predicate_holds_add P O (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Pos

theorem partial_fraction_decomposition_derivation_and_valuation_properties [IsAlgClosed M] [DecidableEq M] {g a : M[X]} (hm : g.Monic)
    (hs : g.Separable)
    (ha : a.degree < g.natDegree) {y : M} (hy : g.eval y ≠ 0) :
    a.eval y / g.eval y = ∑ ρ ∈ g.roots.toFinset, a.eval ρ / (derivative g).eval ρ / (y - ρ) := by
  classical
  have hnd : g.roots.Nodup := nodup_roots hs
  have h_nodal_eq_map : Lagrange.nodal g.roots.toFinset id = g := by
    rw [Lagrange.nodal]
    conv_rhs =>
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    rfl
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  have norm_yt_bound : ∀ ρ ∈ g.roots.toFinset, y ≠ id ρ := by
    intro ρ hρ h
    apply hy
    rw [h]
    exact (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  have key := Lagrange.eval_interpolate_not_at_node (fun ρ => a.eval (id ρ)) norm_yt_bound
  rw [← Lagrange.eq_interpolate (Set.injOn_id _) (by rwa [hcard]), h_nodal_eq_map] at key
  rw [key, mul_div_cancel_left₀ _ hy]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.eval_nodal_derivative_eval_node_eq hρ, h_nodal_eq_map]
  simp only [id]
  ring

theorem main_result (hS : finite_dg_structure) : pair_relation_alg_closed := by
  classical
  intro M _ _ _ P O G A hG aeval_homogeneous_scaling_span_integrality_transcendence hadj hQ h_generic
  obtain ⟨h_dual, h_dual_2, dual_component, h_obtained_12⟩ := P.dual
  set g : M[X] := G.map (aeval (R := ℚ) P.x).toRingHom with hg
  set a : M[X] := A.map (aeval (R := ℚ) P.x).toRingHom with ha
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (u : M) (F : lie_adjoint_and_bilinear_forms),
      aevalAeval P.x u F = (F.map (aeval (R := ℚ) P.x).toRingHom).eval u :=
    fun u F => aeval_aeval_eq_eval_map_valuation_ring_eval_bounds _ _ _
  have hxt : ∀ w : ℚ[X], w ≠ 0 → aeval P.x w ≠ 0 := fun w hw h0 => by
    have h := derivation_algebraic_is_zero_derivation_and_valuation_properties P.D₁ ⟨w, hw, h0⟩
    rw [h_dual] at h
    exact one_ne_zero h
  have hgm : g.Monic := hG.map _
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG aeval_homogeneous_scaling_span_integrality_transcendence
  have hsep : g.Separable := by
    have h : p.map (aeval (R := ℚ) P.x).toRingHom * g + q.map (aeval (R := ℚ) P.x).toRingHom *
        derivative g = C (aeval P.x w) := by
      have h0 := congrArg (Polynomial.map (aeval (R := ℚ) P.x).toRingHom) hpq
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← derivative_map,
        ← hg] at h0
      exact h0
    refine ⟨C (aeval P.x w)⁻¹ * p.map (aeval (R := ℚ) P.x).toRingHom,
      C (aeval P.x w)⁻¹ * q.map (aeval (R := ℚ) P.x).toRingHom, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ (hxt w hw), C_1]
  have h_log_height_bound_12 : ∀ ρ : M, aevalAeval P.x ρ (derivative G) = (derivative g).eval ρ := fun ρ => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, hg, derivative_map]
  have bounded_integral_power_and_root : ∀ ρ : M, g.eval ρ = 0 → aevalAeval P.x ρ G = 0 ∧ (derivative g).eval ρ ≠ 0 ∧
      P.D₂ ρ = 0 ∧ aevalAeval P.x ρ (polynomial_derivative G) + (derivative g).eval ρ * P.D₁ ρ = 0 := by
    intro ρ hρ
    have h_min_spec : aevalAeval P.x ρ G = 0 := (homogeneous_form_eval_diophantine_approximation_main_2 ρ G).trans hρ
    have hd : (derivative g).eval ρ ≠ 0 := by
      simpa using hsep.aeval_derivative_ne_zero (x := ρ) (by simpa using hρ)
    have h1 := derivation_aeval_two_vars P.D₁ P.x ρ G
    have h2 := derivation_aeval_two_vars P.D₂ P.x ρ G
    rw [h_min_spec, map_zero, h_dual, mul_one, h_log_height_bound_12] at h1
    rw [h_min_spec, map_zero, dual_component, mul_zero, zero_add, h_log_height_bound_12] at h2
    exact ⟨h_min_spec, hd, (mul_eq_zero.mp h2.symm).resolve_left hd, h1.symm⟩
  have hy : g.eval P.y ≠ 0 := fun h => by
    have h2 := (bounded_integral_power_and_root _ h).2.2.1
    rw [h_obtained_12] at h2
    exact one_ne_zero h2
  have total_coeff_degree : a.degree < g.natDegree := by
    rw [hG.natDegree_map]
    calc a.degree ≤ a.natDegree := degree_le_natDegree
      _ ≤ A.natDegree := by exact_mod_cast natDegree_map_le
      _ < G.natDegree := by exact_mod_cast hadj.1
  change P.bracket_ratio_sum_representation O (aevalAeval P.x P.y A / aevalAeval P.x P.y G)
  rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2, ← ha, ← hg, partial_fraction_decomposition_derivation_and_valuation_properties hgm hsep total_coeff_degree hy]
  refine predicate_holds_finset_sum P O _ _ fun ρ hρ => ?_
  have h_delta_bound_4 : g.eval ρ = 0 := (mem_roots hgm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  obtain ⟨h_min_spec, hd, h_root_bound_3, himp⟩ := bounded_integral_power_and_root ρ h_delta_bound_4
  have norm_yt_bound : P.y - ρ ≠ 0 := fun h => by
    rw [sub_eq_zero.mp h, h_root_bound_3] at h_obtained_12
    exact zero_ne_one h_obtained_12
  have h_a_eq_rho_a_prime : aevalAeval P.x ρ A = a.eval ρ := by rw [homogeneous_form_eval_diophantine_approximation_main_2, ha]
  by_cases hx : P.x ∉ O
  · have hx0 : P.x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have hc := hadj.2 M O P.x ρ hQ hx h_min_spec
    rw [h_a_eq_rho_a_prime, h_log_height_bound_12] at hc
    have hj : P.wronskian_bracket P.x (P.y - ρ) = 1 := by simp [integral_data.wronskian_bracket, h_dual, dual_component, h_obtained_12, h_root_bound_3]
    convert predicate_holds_mul_small P O hc using 1
    rw [hj]
    field_simp
  push Not at hx
  have coefficients_realizable_as_mvpolynomials : ∀ c : ℚ[X], aeval P.x c ∈ O := fun c => by
    simpa using aeval_closed_in_subalgebra O hQ hx hx (C c)
  obtain ⟨n, hn, v_none_eq_x⟩ : ∃ n : ℚ[X], n ≠ 0 ∧ O.valuation (aeval P.x n) ≠ 1 := by
    simpa [independent_pair_structure] using h_generic
  have hlt : O.valuation (aeval P.x n) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (coefficients_realizable_as_mvpolynomials n)) v_none_eq_x
  obtain ⟨α, hα, h_x_exists_2⟩ := approx_root_algebraic O
    ((n * C n.leadingCoeff⁻¹).map (algebraMap ℚ (algebraicClosure ℚ M)))
    ((monic_mul_leadingCoeff_inv hn).map _) P.x (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap, map_mul, aeval_C,
        map_mul, show algebraMap ℚ M n.leadingCoeff⁻¹ = ((n.leadingCoeff⁻¹ : ℚ) : M) by simp,
        valuation_rat_eq_one O hQ (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), mul_one]
      exact hlt)
  have automorphic_transfer : α ∈ O := by
    have h : P.x - α ∈ O := (O.valuation_le_one_iff _).mp h_x_exists_2.le
    simpa using O.sub_mem hx h
  have h_valuation_4 : ρ ∈ O :=
    integral_root_in_valuation_ring hgm (fun k => by simpa [hg, coeff_map] using coefficients_realizable_as_mvpolynomials (G.coeff k)) h_delta_bound_4
  obtain ⟨β, hβ, h_rho_comp⟩ := approx_root_algebraic O
    (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ : algebraicClosure ℚ M)).toRingHom)
    (hG.map _) ρ (by
      have e : (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ :
          algebraicClosure ℚ M)).toRingHom).map (algebraMap (algebraicClosure ℚ M) M) =
          G.map (aeval (R := ℚ) α).toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun c => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e, ← aeval_aeval_eq_eval_map_valuation_ring_eval_bounds, ← sub_zero (aevalAeval α ρ G), ← h_min_spec]
      exact aeval_close_elements O hQ automorphic_transfer hx h_valuation_4 (by rw [← Valuation.map_neg, neg_sub]; exact h_x_exists_2) G)
  obtain ⟨p', q', r', h_smooth_frac⟩ := aeval_homogeneous_scaling_span_integrality_transcendence
  have hk := congrArg (aevalAeval P.x ρ) h_smooth_frac
  simp only [map_add, map_mul, map_one, h_min_spec, mul_zero, add_zero, h_log_height_bound_12] at hk
  have key : (derivative g).eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) = 1 := by
    linear_combination hk - aevalAeval P.x ρ p' * himp
  have e1 : P.wronskian_bracket (P.x - α) (P.y - ρ) = 1 := by
    simp [integral_data.wronskian_bracket, h_dual, dual_component, h_obtained_12, h_root_bound_3, derivation_algebraic_is_zero_derivation_and_valuation_properties P.D₁ hα, derivation_algebraic_is_zero_derivation_and_valuation_properties P.D₂ hα]
  have e2 : P.wronskian_bracket (ρ - β) (P.y - ρ) = P.D₁ ρ := by
    simp [integral_data.wronskian_bracket, h_dual_2, h_obtained_12, h_root_bound_3, derivation_algebraic_is_zero_derivation_and_valuation_properties P.D₁ hβ, derivation_algebraic_is_zero_derivation_and_valuation_properties P.D₂ hβ]
  have h_x_ne_alpha : P.x - α ≠ 0 := fun h => by
    have h1 := derivation_algebraic_is_zero_derivation_and_valuation_properties P.D₁ (show IsAlgebraic ℚ P.x from (sub_eq_zero.mp h) ▸ hα)
    rw [h_dual] at h1
    exact one_ne_zero h1
  have hsplit : a.eval ρ / (derivative g).eval ρ / (P.y - ρ) =
      a.eval ρ * aevalAeval P.x ρ q' * (P.x - α) *
          (P.wronskian_bracket (P.x - α) (P.y - ρ) / ((P.x - α) * (P.y - ρ))) +
        -(a.eval ρ * aevalAeval P.x ρ p' * (ρ - β)) *
          (P.wronskian_bracket (ρ - β) (P.y - ρ) / ((ρ - β) * (P.y - ρ))) := by
    have hinv : a.eval ρ / (derivative g).eval ρ =
        a.eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) := by
      rw [div_eq_iff hd]
      linear_combination (-(a.eval ρ)) * key
    rw [hinv, e1, e2]
    by_cases h_rho_minus_beta : ρ - β = 0
    · have hD : P.D₁ ρ = 0 := by rw [sub_eq_zero.mp h_rho_minus_beta]; exact derivation_algebraic_is_zero_derivation_and_valuation_properties P.D₁ hβ
      rw [h_rho_minus_beta, hD]
      field_simp
      ring
    · field_simp
      ring
  rw [hsplit]
  have h_aeval_integral : a.eval ρ ∈ O := h_a_eq_rho_a_prime ▸ aeval_closed_in_subalgebra O hQ hx h_valuation_4 A
  refine predicate_holds_add P O (predicate_holds_mul_small P O ?_) (predicate_holds_mul_small P O ?_)
  · exact valuation_mul_lt_one_derivation_and_valuation_properties O (mul_mem h_aeval_integral (aeval_closed_in_subalgebra O hQ hx h_valuation_4 q')) h_x_exists_2
  · rw [Valuation.map_neg]
    exact valuation_mul_lt_one_derivation_and_valuation_properties O (mul_mem h_aeval_integral (aeval_closed_in_subalgebra O hQ hx h_valuation_4 p')) h_rho_comp

end bezout_implies_alg_closed_relation

theorem bezout_alg_closed_key_lemma : bezout_implies_alg_closed_relation := bezout_implies_alg_closed_relation.main_result

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
