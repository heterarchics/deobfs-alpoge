import Proofs.integral_dependence_homogeneous
set_option autoImplicit false

namespace transcendence_bounded_freeness.asymptotic_height_bound
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal
noncomputable section
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {ι : Type}

theorem ultrapower_aeval_coefficientwise (g : MvPolynomial ι σ.Q) (p : σ.I → MvPolynomial ι dual_algebraic_closure_Q) (S : Finset (ι →₀ ℕ)) (hS : ∀ i, ∀ α ∉ S, (p i).coeff α = 0)
    (h : ∀ α, ∀ᶠ i in σ.U, σ.rep (g.coeff α) i = (p i).coeff α) (z : ι → σ.Q) :
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  obtain ⟨G, hG⟩ := mv_polynomial_exists_from_finitely_supported (R := σ.I → dual_algebraic_closure_Q) S (fun α i => (p i).coeff α) fun α a => funext fun i => hS i α a
  have e1 : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) G = g := MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; exact ((σ.rep_coe_eq_ultraproduct_valuation_measure _).symm.trans (Germ.coe_eq.2 (h α))).symm
  have e2 : ∀ i, MvPolynomial.map (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i) G = p i := fun i => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; rfl
  refine (σ.rep_coe_eventually_eq (f := eval (fun j => σ.rep (z j)) G) ?_).mono fun i e => e.trans ?_
  · refine ((map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) _ G).trans ?_).symm
    rw [e1]
    exact congrArg (eval · g) (funext fun j => σ.rep_coe_eq_ultraproduct_valuation_measure (z j))
  · refine (map_eval (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i) _ G).trans ?_
    rw [e2]; rfl
theorem exists_coefficient_family_for_aeval (g : MvPolynomial ι σ.Q) : ∃ p : σ.I → MvPolynomial ι dual_algebraic_closure_Q, ∀ z : ι → σ.Q,
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  classical
  choose p hp using fun i => mv_polynomial_exists_from_finitely_supported g.support (fun α => if α ∈ g.support then σ.rep (g.coeff α) i else 0) fun α a => if_neg a
  refine ⟨p, ultrapower_aeval_coefficientwise g p g.support (fun i α a => (hp i α).trans (if_neg a)) fun α => ?_⟩
  by_cases a : α ∈ g.support
  · exact .of_forall fun i => ((hp i α).trans (if_pos a)).symm
  · rw [notMem_support_iff.1 a]
    exact σ.rep_zero_eventually.mono fun i e => e.trans ((hp i α).trans (if_neg a)).symm
theorem ultrapower_preserves_structured_map (D : exterior_clifford_module_structure σ) (z : Fin (D.M + 1) → σ.Q) :
    ∀ᶠ i in σ.U, (fun j => σ.rep (primrec_fst_of_tuple D.F z j) i) = primrec_fst_of_tuple (D.f i) fun j => σ.rep (z j) i :=
  (eventually_all.2 fun j => ultrapower_aeval_coefficientwise (D.F j) (D.f · j) (Finsupp.finite_of_degree_le D.δ).toFinset
    (fun i α a => (D.is_homogeneous_7 i j).coeff_eq_zero fun e => a ((Set.Finite.mem_toFinset _).2 e.le)) (D.lim j) z).mono fun _ => funext
theorem lift_finite_index_family [Finite ι] (z : σ.I → ι → dual_algebraic_closure_Q) : ∃ w : ι → σ.Q, ∀ᶠ i in σ.U, (fun j => σ.rep (w j) i) = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → dual_algebraic_closure_Q) : σ.Q), (eventually_all.2 fun j => σ.rep_of_coe_eventually_eq fun i => z i j).mono fun _ => funext⟩
theorem ideal_nonvanishing_ultraproduct [Fintype ι] (I : Ideal (MvPolynomial ι σ.Q)) : ∃ V : σ.I → Set (ι → dual_algebraic_closure_Q), (∀ i, 0 ∉ V i) ∧
    ∀ z : ι → σ.Q, z ≠ 0 ∧ I ≤ witt_ideal σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose p hp using fun g : MvPolynomial ι σ.Q => exists_coefficient_family_for_aeval g
  refine ⟨fun i => {z | z ≠ 0 ∧ ∀ g ∈ s, aeval z (p g i) = 0}, fun i h => h.1 rfl, fun z => ⟨fun h => (σ.nonzero_family_nonzero_ae h.1).and
    ((eventually_all_finset s).2 fun g a => ((hp g z).and (σ.rep_eq_zero_iff (aeval z g))).mono fun i e =>
      e.1.symm.trans (e.2.2 (h.2 (hs.le (Submodule.subset_span a))))), fun h => ⟨?_, hs.ge.trans (Submodule.span_le.2 fun g a => ?_)⟩⟩⟩
  · rintro rfl
    obtain ⟨i, a, b⟩ := (h.and σ.rep_zero_eventually).exists
    exact a.1 (funext fun _ => b)
  · obtain ⟨i, u, v, w⟩ := (h.and ((hp g z).and (σ.rep_eq_zero_iff (aeval z g)))).exists
    exact w.1 (v.trans (u.2 g a))
theorem exists_adic_neighborhoods_avoiding_zero (D : exterior_clifford_module_structure σ) : ∃ V : σ.I → Set (Fin (D.M + 1) → dual_algebraic_closure_Q), (∀ i, 0 ∉ V i) ∧
    (∀ z, z ≠ 0 ∧ D.I ≤ witt_ideal σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i) ∧ ∀ᶠ i in σ.U, ∀ z ∈ V i, primrec_fst_of_tuple (D.f i) z ∈ V i := by
  obtain ⟨V, v0, a⟩ := ideal_nonvanishing_ultraproduct D.I
  refine ⟨V, v0, a, by_contra fun n => ?_⟩
  obtain ⟨z, hz⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i => not_forall.1).choice
  obtain ⟨w, e⟩ := lift_finite_index_family z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ (Classical.not_imp.1 q.1).1)
  obtain ⟨i, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi⟩ := (hz.and (e.and (((a _).1 ⟨mt (D.nd w v.2) v.1, commutation_of_transform_and_push D.maps v.2⟩).and (ultrapower_preserves_structured_map D w)))).exists
  rw [existence_of_z_v_t_pi, existence_of_t_and_pi] at ev_negation_identity
  exact field_extension_valuation_closure fun _ => ev_negation_identity
theorem exists_dominating_element_for_scale_invariant_function (D : exterior_clifford_module_structure σ) {x} (hx : x ∈ D.P) (h : σ.I → (Fin (D.M + 1) → dual_algebraic_closure_Q) → ℝ)
    (hs : ∀ i (c : dual_algebraic_closure_Q) z, c ≠ 0 → h i (c • z) = h i z) : ∃ z : Fin (D.M + 1) → σ.Q, z ≠ 0 ∧ D.I ≤ witt_ideal σ.Q z ∧ ∀ᶠ i in σ.U,
      h i (fun j => σ.rep (x j) i) ≤ h i (fun j => σ.rep (z j) i) ∧
        h i (fun j => σ.rep (primrec_fst_of_tuple D.F z j) i) ≤ h i (fun j => σ.rep (z j) i) := by
  obtain ⟨V, v0, a, b⟩ := exists_adic_neighborhoods_avoiding_zero D
  have k : ∀ᶠ i in σ.U, ∃ z, z ∈ V i ∧ h i (fun j => σ.rep (x j) i) ≤ h i z ∧ h i (primrec_fst_of_tuple (D.f i) z) ≤ h i z := by
    filter_upwards [b, (a x).1 ⟨hx.1, hx.2.1⟩, hx.2.2.2] with i b v ⟨m, n, c, l, e⟩
    have o : ∀ k, (primrec_fst_of_tuple (D.f i))^[k] (fun j => σ.rep (x j) i) ∈ V i := fun k => Set.MapsTo.iterate b k v
    obtain ⟨k, nat_index_eq, pair_two_eq_add⟩ := (Finset.range n).exists_max_image (fun k => h i ((primrec_fst_of_tuple (D.f i))^[k] fun j => σ.rep (x j) i))
      ⟨m, Finset.mem_range.2 l⟩
    refine ⟨_, o k, pair_two_eq_add 0 (Finset.mem_range.2 (Nat.zero_lt_of_lt l)), ?_⟩
    rw [← Function.iterate_succ_apply' (primrec_fst_of_tuple (D.f i))]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 nat_index_eq)).eq_or_lt with r | r
    · rw [r, e, hs _ _ _ fun c0 => v0 i (by simpa only [e, c0, zero_smul] using o n)]
      exact pair_two_eq_add m (Finset.mem_range.2 l)
    · exact pair_two_eq_add _ (Finset.mem_range.2 r)
  obtain ⟨z, hz⟩ := k.choice
  obtain ⟨w, e⟩ := lift_finite_index_family z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ q.1.1)
  refine ⟨w, v.1, v.2, ?_⟩
  filter_upwards [hz, e, ultrapower_preserves_structured_map D w] with i field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity
  rw [ev_negation_identity, existence_of_t_and_pi]
  exact field_extension_valuation_closure.2

end
end transcendence_bounded_freeness.asymptotic_height_bound
