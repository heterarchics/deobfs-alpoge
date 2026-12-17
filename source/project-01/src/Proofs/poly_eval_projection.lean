import Proofs.transcendence_bounded_freeness_7
import Proofs.homogeneous_polynomial_grading
import Proofs.orbit_height_bound
set_option autoImplicit false

namespace transcendence_bounded_freeness.embedding_data_multivariate_system_framework
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425
noncomputable section
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {τ τ' : Type}

def term_app {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) : τ → L := fun j => aeval x (a j)
theorem vec_mat_smul_left {k L : Type} [Field k] [CommRing L] [Algebra k L] {a : τ → MvPolynomial τ' k} {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d)
    (c : L) (x : τ' → L) : term_app a (c • x) = c ^ d • term_app a x := funext fun j => aeval_smul_homogeneous_derivation_conductor_valuation_2 (h j) c x
theorem aeval_bind_composition {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) (G : MvPolynomial τ R) :
    aeval (term_app a x) G = aeval x (bind₁ a G) := (aeval_bind₁ x a G).symm
theorem ideal_containment_preserved_under_scaling {k L : Type} [Field k] [CommRing L] [Algebra k L] {I : Ideal (MvPolynomial τ k)} (h : Hom I) {x : τ → L}
    (hx : ∀ G ∈ I, aeval x G = 0) (c : L) : ∀ G ∈ I, aeval (c • x) G = 0 := fun G g => by
  rw [← sum_homogeneousComponent G, map_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [aeval_smul_homogeneous_derivation_conductor_valuation_2 (homogeneousComponent_isHomogeneous m G), hx _ (h G g m), mul_zero]

def succ_from_bound (p : MvPolynomial τ σ.Q) (i : σ.I) : MvPolynomial τ dual_algebraic_closure_Q := ∑ α ∈ p.support, monomial α (σ.rep (p.coeff α) i)
def germ_rep (x : τ → σ.Q) (i : σ.I) : τ → dual_algebraic_closure_Q := fun j => σ.rep (x j) i
theorem coeff_rep_commutes (p : MvPolynomial τ σ.Q) (α : τ →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (p.coeff α) i = (succ_from_bound p i).coeff α := by
  classical
  simp only [succ_from_bound, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · exact .of_forall fun _ => rfl
  · rw [notMem_support_iff.1 h]; exact σ.rep_zero_eventually
theorem homogeneous_preserved_by_projection {p : MvPolynomial τ σ.Q} {d : ℕ} (h : p.IsHomogeneous d) (i : σ.I) : (succ_from_bound p i).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ a => isHomogeneous_monomial _ (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
theorem ultrapower_aeval_coefficientwise (p : MvPolynomial τ σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval x p) i = aeval (germ_rep x i) (succ_from_bound p i) := by
  have e : ∀ a : σ.Q, Germ.coeRingHom (σ.U : Filter σ.I) (σ.rep a) = a := σ.rep_coe_eq_ultraproduct_valuation_measure
  refine (σ.rep_coe_eventually_eq (a := aeval x p) (f := ∑ α ∈ p.support, σ.rep (p.coeff α) * ∏ j ∈ α.support, σ.rep (x j) ^ α j) ?_).mono fun i h => ?_
  · change _ = Germ.coeRingHom (σ.U : Filter σ.I) _
    simp only [map_sum, map_mul, map_prod, map_pow, e]
    rw [aeval_def, eval₂_eq]; rfl
  · rw [h, succ_from_bound, map_sum]
    simp only [aeval_monomial, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]; rfl
theorem eval_composition_projection [Finite τ] (a : τ → MvPolynomial τ' σ.Q) (x : τ' → σ.Q) :
    ∀ᶠ i in σ.U, germ_rep (term_app a x) i = term_app (fun j => succ_from_bound (a j) i) (germ_rep x i) :=
  (eventually_all.2 fun j => ultrapower_aeval_coefficientwise (a j) x).mono fun _ h => funext h
theorem scalar_projection_commutes [Finite τ] (c : σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, germ_rep (c • x) i = σ.rep c i • germ_rep x i :=
  (eventually_all.2 fun j => σ.ultraproduct_rep_mul c (x j)).mono fun _ h => funext h
theorem map_field_element (D : exterior_clifford_module_structure σ) (j) : (D.F j).IsHomogeneous D.δ := fun α h => by_contra fun n => by
  obtain ⟨i, a, b⟩ := ((D.lim j α).and (σ.rep_eq_zero_iff ((D.F j).coeff α))).exists
  exact h (b.1 (a.trans (by_contra fun e => n (D.is_homogeneous_7 i j e))))
theorem box_f_component (D : exterior_clifford_module_structure σ) : ∀ᶠ i in σ.U, D.f i = fun j => succ_from_bound (D.F j) i := by
  refine (eventually_all.2 fun j => (eventually_all_finite (Finsupp.finite_of_degree_le D.δ)).2 fun α _ =>
    (D.lim j α).and (coeff_rep_commutes (D.F j) α)).mono fun i h => funext fun j => MvPolynomial.ext _ _ fun α => ?_
  by_cases e : α.degree = D.δ
  · exact (h j α e.le).1.symm.trans (h j α e.le).2
  · exact ((D.is_homogeneous_7 i j).coeff_eq_zero e).trans ((homogeneous_preserved_by_projection (map_field_element D j) i).coeff_eq_zero e).symm
theorem derivation_eval_projection (D : exterior_clifford_module_structure σ) (x : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, germ_rep (primrec_fst_of_tuple D.F x) i = primrec_fst_of_tuple (D.f i) (germ_rep x i) := by
  filter_upwards [box_f_component D, eval_composition_projection D.F x] with i a b
  rw [a]; exact b
theorem lifting_projected_points [Finite τ] (z : σ.I → τ → dual_algebraic_closure_Q) : ∃ x : τ → σ.Q, ∀ᶠ i in σ.U, germ_rep x i = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → dual_algebraic_closure_Q) : σ.Q), (eventually_all.2 fun j => σ.rep_of_coe_eventually_eq fun i => z i j).mono fun _ h => funext h⟩
theorem germ_forall_swap [Finite τ] {Φ : σ.I → (τ → dual_algebraic_closure_Q) → Prop} (h : ∀ x : τ → σ.Q, ∀ᶠ i in σ.U, Φ i (germ_rep x i)) : ∀ᶠ i in σ.U, ∀ z, Φ i z := by
  have : ∀ i, ∃ z, Φ i z → ∀ z', Φ i z' := fun i => by
    by_cases a : ∀ z', Φ i z'
    · exact ⟨0, fun _ => a⟩
    · obtain ⟨z, a⟩ := not_forall.1 a
      exact ⟨z, fun b => (a b).elim⟩
  choose z hz using this
  obtain ⟨x, hx⟩ := lifting_projected_points z
  filter_upwards [h x, hx] with i a b
  exact hz i (b ▸ a)
theorem function_existence_transfer [Finite τ] (I : Ideal (MvPolynomial τ σ.Q)) :
    ∃ V : σ.I → Set (τ → dual_algebraic_closure_Q), ∀ x : τ → σ.Q, I ≤ witt_ideal σ.Q x ↔ ∀ᶠ i in σ.U, germ_rep x i ∈ V i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  refine ⟨fun i => {z | ∀ g ∈ s, aeval z (succ_from_bound g i) = 0}, fun x => Submodule.span_le.trans
    (Iff.trans (forall₂_congr fun g _ => ?_) (eventually_all_finset s).symm)⟩
  have e : ∀ᶠ i in σ.U, aeval (germ_rep x i) (succ_from_bound g i) = 0 ↔ aeval x g = 0 := by
    filter_upwards [ultrapower_aeval_coefficientwise g x, σ.rep_eq_zero_iff (aeval x g)] with i a b
    rwa [← a]
  exact ⟨fun h => e.mono fun _ a => a.2 h, fun h => let ⟨_, a, b⟩ := (h.and e).exists; b.1 a⟩
theorem iterate_next {k : Type} [Field k] (V : Set (τ' → k)) (f' : (τ' → k) → τ' → k) (f : (τ → k) → τ → k) (a : (τ' → k) → τ → k) {δ d : ℕ}
    (hf : ∀ (c : k) y, f (c • y) = c ^ δ • f y) (ha : ∀ (c : k) x, a (c • x) = c ^ d • a x)
    (h : ∀ z ∈ V, f' z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f' z) = c • f (a z)) {z} (hz : z ∈ V) {m n : ℕ} {c : k}
    (e : f'^[n] z = c • f'^[m] z) : ∃ c' : k, f^[n] (a z) = c' • f^[m] (a z) := by
  have l : ∀ n, f'^[n] z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f'^[n] z) = c • f^[n] (a z) := fun n => by
    induction n with
    | zero => exact ⟨hz, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨v, c, c0, e⟩ := ih
      obtain ⟨v', c', c1, e'⟩ := h _ v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨v', c' * c ^ δ, mul_ne_zero c1 (pow_ne_zero _ c0), by rw [e', e, hf, mul_smul]⟩
  obtain ⟨-, p, p0, hp⟩ := l n
  obtain ⟨-, q, -, hq⟩ := l m
  exact ⟨p⁻¹ * (c ^ d * q), by rw [mul_smul, mul_smul, ← hq, ← ha, ← e, hp, inv_smul_smul₀ p0]⟩
theorem degree_bound_preserved_under_embedding (D : exterior_clifford_module_structure σ) {x : Fin (D.M + 1) → σ.Q} (h : D.I ≤ witt_ideal σ.Q x) : D.I ≤ witt_ideal σ.Q (primrec_fst_of_tuple D.F x) := fun G g =>
  (aeval_bind_composition D.F x G).trans (h (D.maps G g))
theorem membership_in_diophantine_set_via_map (D D' : exterior_clifford_module_structure σ) (a : Fin (D.M + 1) → tangent_space_structure D'.M σ.Q) {d : ℕ} (ha : ∀ j, (a j).IsHomogeneous d)
    (h : ∀ x : Fin (D'.M + 1) → σ.Q, D'.I ≤ witt_ideal σ.Q x → ∃ c : σ.Q, c ≠ 0 ∧ term_app a (primrec_fst_of_tuple D'.F x) = c • primrec_fst_of_tuple D.F (term_app a x)) {x} (hx : x ∈ D'.P)
    (h0 : term_app a x ≠ 0) (h1 : D.I ≤ witt_ideal σ.Q (term_app a x)) (h2 : ∀ j, poly_roots_set (term_app a x j)) : term_app a x ∈ D.P := by
  obtain ⟨V, hV⟩ := function_existence_transfer D'.I
  have E : ∀ᶠ i in σ.U, ∀ z ∈ V i, primrec_fst_of_tuple (D'.f i) z ∈ V i ∧ ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧
      term_app (fun j => succ_from_bound (a j) i) (primrec_fst_of_tuple (D'.f i) z) = c • primrec_fst_of_tuple (D.f i) (term_app (fun j => succ_from_bound (a j) i) z) :=
    germ_forall_swap fun x => Ultrafilter.eventually_imp.2 fun v => by
      have v := (hV x).2 v
      obtain ⟨c, c0, e⟩ := h x v
      filter_upwards [(hV _).1 (degree_bound_preserved_under_embedding D' v), derivation_eval_projection D' x, eval_composition_projection a (primrec_fst_of_tuple D'.F x), eval_composition_projection a x, derivation_eval_projection D (term_app a x),
        scalar_projection_commutes c (primrec_fst_of_tuple D.F (term_app a x)), σ.rep_eq_zero_iff c] with i e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 h_weight_3
      rw [← e2, ← phi_preserves_sum_condition, ← bounded_rational_projection_from_linear_map, ← bounded_height_and_index_main_implication]
      exact ⟨e1, _, fun z => c0 (h_weight_3.1 z), by rw [e, nonzero_weight_existence_main_implication_chains_2]⟩
  refine ⟨h0, h1, h2, ?_⟩
  filter_upwards [E, (hV x).1 hx.2.1, hx.2.2.2, eval_composition_projection a x] with i e1 e2 ⟨m, n, c, extended_model, phi_preserves_sum_condition⟩ bounded_rational_projection_from_linear_map
  obtain ⟨c', e⟩ := iterate_next (V i) _ _ _ (vec_mat_smul_left (D.is_homogeneous_7 i)) (vec_mat_smul_left fun j => homogeneous_preserved_by_projection (ha j) i) e1 e2 phi_preserves_sum_condition
  rw [← bounded_rational_projection_from_linear_map] at e
  exact ⟨m, n, c', extended_model, e⟩

theorem rationals_satisfy_predicate (q : ℚ) : poly_roots_set (q : σ.Q) := (σ.pred_comp_constant q).mono fun _ h => ⟨q, by rwa [map_ratCast] at h⟩
theorem predicate_closed_under_addition_birational_change {a b : σ.Q} (h : poly_roots_set a) (h' : poly_roots_set b) : poly_roots_set (a + b) := by
  filter_upwards [h, h', σ.rep_add a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p + q, by rw [e2, e, e', Rat.cast_add]⟩
theorem property_closed_under_mul {a b : σ.Q} (h : poly_roots_set a) (h' : poly_roots_set b) : poly_roots_set (a * b) := by
  filter_upwards [h, h', σ.ultraproduct_rep_mul a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p * q, by rw [e2, e, e', Rat.cast_mul]⟩
theorem predicate_closed_under_inverse {a : σ.Q} (h : poly_roots_set a) : poly_roots_set a⁻¹ := by
  filter_upwards [h, σ.rep_inv a] with i ⟨p, e⟩ e2
  exact ⟨p⁻¹, by rw [e2, e, Rat.cast_inv]⟩
theorem predicate_closed_under_negation_birational_change {a : σ.Q} (h : poly_roots_set a) : poly_roots_set (-a) := by simpa using property_closed_under_mul (rationals_satisfy_predicate (-1)) h
theorem scalar_multiple_preserves_set_membership (D : exterior_clifford_module_structure σ) {x} (hx : x ∈ D.P) {c : σ.Q} (c0 : c ≠ 0) (r : poly_roots_set c) : c • x ∈ D.P := by
  have e : ∀ y : Fin (D.M + 1) → σ.Q, term_app (fun j => C c * X j) y = c • y := fun y => funext fun j => by simp [term_app]
  have := membership_in_diophantine_set_via_map D D (fun j => C c * X j) (fun j => (isHomogeneous_X _ j).C_mul c) (fun y _ => ⟨c * (c ^ D.δ)⁻¹,
    mul_ne_zero c0 (inv_ne_zero (pow_ne_zero _ c0)), by
      rw [e, e, mul_smul]
      exact congrArg _ ((eq_inv_smul_iff₀ (pow_ne_zero _ c0)).2 (vec_mat_smul_left (map_field_element D) c y).symm)⟩) hx
  rw [e] at this
  exact this (smul_ne_zero c0 hx.1) (ideal_containment_preserved_under_scaling D.hom hx.2.1 c) fun j => property_closed_under_mul r (hx.2.2.1 j)
theorem normalize_nonzero_coordinate_birational_change (D : exterior_clifford_module_structure σ) {x} (hx : x ∈ D.P) {j} (h : x j ≠ 0) : (x j)⁻¹ • x ∈ D.P ∧ ((x j)⁻¹ • x) j = 1 :=
  ⟨scalar_multiple_preserves_set_membership D hx (inv_ne_zero h) (predicate_closed_under_inverse (hx.2.2.1 j)), inv_mul_cancel₀ h⟩
theorem composition_height_bound_birational_change [Fintype τ] [Fintype τ'] (x : τ → dual_algebraic_closure_Q) (g : τ' → τ) : weighted_sum_sieve_parameters_and_approximation (x ∘ g) ≤ weighted_sum_sieve_parameters_and_approximation x :=
  (norm_compatible_with_embedding (number_field_data.gen x) fun i => ⟨x (g i), number_field_data.mem_3 x _⟩).trans_le
    (div_le_div_of_nonneg_right (Height.logHeight_comp_le g fun i => (⟨x i, number_field_data.mem_3 x i⟩ : (number_field_data.gen x).F)) (Nat.cast_nonneg _))
theorem bounded_rationals_finite (B : ℝ) : {a : dual_algebraic_closure_Q | (∃ q : ℚ, a = q) ∧ weighted_sum_sieve_parameters_and_approximation ![1, a] ≤ B}.Finite := by_contra fun h => by
  let e := Set.Infinite.natEmbedding _ h
  obtain ⟨m, n, extended_model, c, hc⟩ := graded_system.bounded_sequences_have_proportional_pair ⟨⊥, inferInstance⟩ (fun n => ![1, (e n).1])
    (fun n => Fin.forall_fin_two.2 ⟨one_mem _, by obtain ⟨q, hq⟩ := (e n).2.1; exact hq ▸ SubfieldClass.ratCast_mem _ q⟩)
    (fun n z => one_ne_zero (congrFun z 0)) B fun n => (e n).2.2
  have c1 : (1 : dual_algebraic_closure_Q) = c * 1 := congrFun hc 0
  have c2 : (e m).1 = c * (e n).1 := congrFun hc 1
  exact extended_model (e.injective (Subtype.ext (by rw [c2, ← mul_one c, ← c1, one_mul])))

end
end transcendence_bounded_freeness.embedding_data_multivariate_system_framework
