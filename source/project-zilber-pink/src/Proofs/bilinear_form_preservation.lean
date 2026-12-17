import Proofs.galois_subgroup_conditions

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
open Matrix almost_complex_lattice_automorphic.L
open lie_adjugation_intertwining (is_symplectic_form)
open scoped Pointwise
variable {n : ℕ} {L : structure_alt_jac n} {e g g' a : sq_matrix n ℂ} {𝔰 s_etale_lifting : is_symplectic_form n ℂ}

theorem multiplicative_jordan_chevalley {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex] (h : ∀ x, ∃ u, u * x * u⁻¹ ∈ H) : H = ⊤ := by
  classical
  haveI := Subgroup.fintypeQuotientOfFiniteIndex (H := H)
  have i : ∀ q : G ⧸ H, (H.comap (MulAut.conj q.out⁻¹).toMonoidHom).index = H.index := fun q =>
    Subgroup.index_comap_of_surjective _ (MulAut.conj _).surjective
  have d := Subgroup.pairwiseDisjoint_leftCoset_cover_of_sum_inv_index_eq_one (s := Finset.univ) (g := fun _ => 1)
    (H := fun q : G ⧸ H => H.comap (MulAut.conj q.out⁻¹).toMonoidHom) (Set.eq_univ_of_forall fun x => by
      obtain ⟨u, p⟩ := h x
      obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H u⁻¹
      refine Set.mem_iUnion₂.2 ⟨(u⁻¹ : G), Finset.mem_univ _, ?_⟩
      simpa [e, mul_assoc] using mul_mem (mul_mem (inv_mem k.2) p) k.2) (by
      simp only [i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero))
  have m : ∀ q : G ⧸ H, q ∈ (Finset.univ.filter fun q : G ⧸ H => (H.comap (MulAut.conj q.out⁻¹).toMonoidHom).FiniteIndex : Set _) :=
    fun q => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(i q).trans_ne Subgroup.FiniteIndex.index_ne_zero⟩⟩
  refine (Subgroup.eq_top_iff' H).2 fun x => ?_
  simpa using QuotientGroup.eq.1 (by_contra fun c => Set.not_disjoint_iff.2 ⟨1, by simp, by simp⟩ (d (m (1 : G)) (m x) c))
theorem scaled_sequence_is_cauchy {K : Type} [Field K] {g : sq_matrix n K} (h : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h)⟩
theorem preserves_form_iff_unit_commute : good_element_condition_valuation_integrality_spectral_2 L e g ↔ IsUnit g ∧ Commute g e ∧ ∀ x, g * (ad L ℂ (e *ᵥ x) * e) = ad L ℂ (e *ᵥ g *ᵥ x) * e * g :=
  and_congr_right fun _ => and_congr_right fun c => forall_congr' fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, mul_assoc, c]
theorem unit_commute_implies_preserves (u : IsUnit g) (c : Commute g e) (h : parabolic_automorphism_structure L g) : good_element_condition_valuation_integrality_spectral_2 L e g := ⟨u, c, fun x => by rw [h]⟩
theorem one_preserves_form : good_element_condition_valuation_integrality_spectral_2 L e 1 := unit_commute_implies_preserves isUnit_one (Commute.one_left e) fun x => by simp
theorem preserves_form_mul (h : good_element_condition_valuation_integrality_spectral_2 L e g) (h' : good_element_condition_valuation_integrality_spectral_2 L e g') : good_element_condition_valuation_integrality_spectral_2 L e (g * g') := by
  rw [preserves_form_iff_unit_commute] at *
  exact ⟨h.1.mul h'.1, h.2.1.mul_left h'.2.1, fun x => by rw [mul_assoc, h'.2.2, ← mul_assoc, h.2.2, mul_assoc, mulVec_mulVec x]⟩
theorem preserves_form_inv (h : good_element_condition_valuation_integrality_spectral_2 L e g) : good_element_condition_valuation_integrality_spectral_2 L e g⁻¹ := by
  obtain ⟨⟨u, rfl⟩, c, k⟩ := preserves_form_iff_unit_commute.1 h
  rw [← coe_units_inv]
  exact preserves_form_iff_unit_commute.2 ⟨Units.isUnit _, c.units_inv_left, fun x => by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, k, mulVec_mulVec x, u.mul_inv, one_mulVec, Units.mul_inv_cancel_right]⟩
theorem preserves_form_adjoint_identity (h : good_element_condition_valuation_integrality_spectral_2 L e g) {x y : vec_2 n ℂ} (p : e *ᵥ x = x) (q : e *ᵥ y = y) : g *ᵥ ad L ℂ x *ᵥ y = ad L ℂ (g *ᵥ x) *ᵥ g *ᵥ y := by
  simpa only [← mulVec_mulVec, p, q] using congrArg (· *ᵥ y) (h.2.2 x)
theorem preserves_form_e_action (h : good_element_condition_valuation_integrality_spectral_2 L e g) {x : vec_2 n ℂ} (p : e *ᵥ x = x) : e *ᵥ g *ᵥ x = g *ᵥ x := by rw [mulVec_mulVec, ← h.2.1, ← mulVec_mulVec, p]
theorem spectrum_conjugation_invariant (u : IsUnit a) (g : sq_matrix n ℂ) : spectrum ℂ (a * g * a⁻¹) = spectrum ℂ g := by
  obtain ⟨u, rfl⟩ := u
  rw [← coe_units_inv, spectrum.units_conjugate]
theorem group_member_preserves_form (h : g ∈ admissible_automorphism L e) : good_element_condition_valuation_integrality_spectral_2 L e g := Submonoid.closure_induction (fun _ p => p.1) one_preserves_form (fun _ _ _ _ => preserves_form_mul) h
theorem group_member_inv_preserves_form (h : g ∈ admissible_automorphism L e) : g⁻¹ ∈ admissible_automorphism L e := by
  induction h using Submonoid.closure_induction with
  | mem g p =>
    refine Submonoid.subset_closure ⟨preserves_form_inv p.1, fun z m => p.2 z ((Subgroup.closure_le _).2 (fun u q => ?_) m)⟩
    obtain ⟨⟨v, rfl⟩, -⟩ := p.1
    rw [← coe_units_inv] at q
    exact inv_mem_iff.1 (Subgroup.subset_closure (spectrum.inv_mem_iff.1 q))
  | one => rw [inv_one]; exact one_mem _
  | mul _ _ _ _ p q => rw [Matrix.mul_inv_rev]; exact mul_mem q p
theorem group_conjugation_closure (k : good_element_condition_valuation_integrality_spectral_2 L e a) (h : g ∈ admissible_automorphism L e) : a * g * a⁻¹ ∈ admissible_automorphism L e := by
  induction h using Submonoid.closure_induction with
  | mem g p => exact Submonoid.subset_closure ⟨preserves_form_mul (preserves_form_mul k p.1) (preserves_form_inv k), by rw [spectral_torsion_free, spectrum_conjugation_invariant k.1]; exact p.2⟩
  | one => rw [mul_one, (scaled_sequence_is_cauchy k.1).1]; exact one_mem _
  | mul x y _ _ p q => simpa only [mul_assoc, ← mul_assoc a⁻¹, (scaled_sequence_is_cauchy k.1).2, one_mul] using mul_mem p q
theorem map_mul' : 𝔰.map (g * g').mulVecLin = (𝔰.map g'.mulVecLin).map g.mulVecLin := by rw [mulVecLin_mul, Submodule.map_comp]
theorem map_inv' (u : IsUnit g) (h : 𝔰.map g.mulVecLin = s_etale_lifting) : s_etale_lifting.map g⁻¹.mulVecLin = 𝔰 := by
  rw [← h, ← map_mul', (scaled_sequence_is_cauchy u).2, mulVecLin_one, Submodule.map_id]
theorem eigenspace_map_preservation (k : good_element_condition_valuation_integrality_spectral_2 L e g) (l : ∀ x ∈ 𝔰, e *ᵥ x = x) (h : 𝔰.map g.mulVecLin = s_etale_lifting) {ν : vec_2 n ℂ} (m : ν ∈ e_is_idempotent L e 𝔰) :
    g *ᵥ ν ∈ e_is_idempotent L e s_etale_lifting := ⟨h.le ⟨ν, m.1, rfl⟩, by
  have := (preserves_form_iff_unit_commute.1 k).2.2 ν
  rw [preserves_form_e_action k (l ν m.1), l ν m.1] at this
  rw [← spectrum_conjugation_invariant (preserves_form_inv k).1, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 k.1), mul_assoc, ← this, ← mul_assoc, (scaled_sequence_is_cauchy k.1).2, one_mul]
  exact m.2⟩
theorem map_eq_of_le_and_fixed (c : finite_type_cartan_matrix L e 𝔰) (c' : finite_type_cartan_matrix L e s_etale_lifting) (k : good_element_condition_valuation_integrality_spectral_2 L e g) (h : s_etale_lifting ≤ 𝔰.map g.mulVecLin) : 𝔰.map g.mulVecLin = s_etale_lifting := by
  refine le_antisymm ?_ h
  rintro _ ⟨x, m, rfl⟩
  refine (c'.1 _).2 ⟨preserves_form_e_action k ((c.1 x).1 m).1, fun s q => ?_⟩
  obtain ⟨y, p, rfl⟩ := h q
  exact (preserves_form_adjoint_identity k ((c.1 y).1 p).1 ((c.1 x).1 m).1).symm.trans (by rw [((c.1 x).1 m).2 y p, mulVec_zero])
variable (L e 𝔰) in
def stabilizer_subgroup_form_preservation_diophantine : Subgroup (sq_matrix n ℂ)ˣ where
  carrier := {g | g.1 ∈ def_root_group_frobenius L e 𝔰}
  one_mem' := ⟨one_mem _, by rw [Units.val_one, mulVecLin_one, Submodule.map_id]⟩
  mul_mem' p q := ⟨mul_mem p.1 q.1, by rw [Units.val_mul, map_mul', q.2, p.2]⟩
  inv_mem' {g} p := Set.mem_of_eq_of_mem (s := def_root_group_frobenius L e 𝔰) (coe_units_inv g) ⟨group_member_inv_preserves_form p.1, map_inv' g.isUnit p.2⟩
theorem finite_generation_implies_galois_transfer (wf : problem_valid) : galois_transfer_property := by
  refine fun n => (wf n).imp fun c wf L e 𝔰 d s action_preserves_C s_etale_lifting K a a' ha ha' h ω m => ?_
  obtain ⟨⟨S, -, -, hS⟩, -⟩ := wf L e 𝔰 d s action_preserves_C
  obtain ⟨-, -, g₁, m₁, k₁, -⟩ := h 1 (one_mem (stabilizer_subgroup_form_preservation_diophantine L e 𝔰))
  have A := fun g (m : g ∈ admissible_automorphism L e) => preserves_form_mul (preserves_form_mul ha' (group_member_preserves_form m)) ha
  have l : ∀ x ∈ s_etale_lifting, e *ᵥ x = x := by rw [← k₁]; rintro _ ⟨x, p, rfl⟩; exact preserves_form_e_action (A _ m₁) ((action_preserves_C.1 x).1 p).1
  have submatrix_2 := fun (g : stabilizer_subgroup_form_preservation_diophantine L e s_etale_lifting) ν => eigenspace_map_preservation (ν := ν) (group_member_preserves_form g.2.1) l g.2.2
  let Γ : Subgroup (stabilizer_subgroup_form_preservation_diophantine L e s_etale_lifting) := ⟨⟨⟨{g | ∃ τ ∈ bounded_chart_structure K, ∀ ν ∈ e_is_idempotent L e s_etale_lifting, τ ∘ ν = g.1.1 *ᵥ ν}, fun {g g'} ⟨τ, p, q⟩ ⟨τ', p', q'⟩ =>
    ⟨τ * τ', mul_mem p p', fun ν m => ((congrArg (τ ∘ ·) (q' ν m)).trans (q _ (submatrix_2 g' ν m))).trans (mulVec_mulVec _ _ _)⟩⟩,
    1, one_mem _, fun ν _ => (one_mulVec ν).symm⟩, fun {g} ⟨τ, p, q⟩ => ⟨τ⁻¹, inv_mem p, fun ν m => by
      have := q _ (submatrix_2 g⁻¹ ν m)
      rw [mulVec_mulVec, show g.1.1 * g⁻¹.1.1 = 1 from g.1.mul_inv, one_mulVec] at this
      exact funext fun i => (RingEquiv.symm_apply_eq τ).2 (congrFun this i).symm⟩⟩
  obtain ⟨u, e₁⟩ := (A _ m₁).1
  have make_tuple : ∀ g : stabilizer_subgroup_form_preservation_diophantine L e s_etale_lifting, (u⁻¹ * g.1 * u).1 ∈ def_root_group_frobenius L e 𝔰 := fun g => ⟨by
    have := group_conjugation_closure (preserves_form_inv (A _ m₁)) g.2.1
    rwa [← e₁, ← coe_units_inv, ← coe_units_inv, inv_inv] at this, by
    rw [Units.val_mul, Units.val_mul, map_mul', map_mul', coe_units_inv, e₁, k₁, g.2.2, map_inv' (A _ m₁).1 k₁]⟩
  haveI : Γ.FiniteIndex := by
    choose f f1 f2 using fun g => hS _ (make_tuple g)
    haveI : Finite (stabilizer_subgroup_form_preservation_diophantine L e s_etale_lifting ⧸ Γ) := Finite.of_injective (fun q => (⟨f q.out, f1 _⟩ : S)) fun q q' t =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ⟨1, one_mem _, fun ν m => by
        obtain ⟨x, p, rfl⟩ := k₁.ge m.1
        have := congrArg (((q.out.1⁻¹ * u).1) *ᵥ ·) ((f2 _ x p).trans (((congrArg (·.1 *ᵥ x) t)).trans (f2 _ x p).symm))
        refine Eq.trans (show _ = _ *ᵥ x from rfl) ?_
        simpa only [mulVec_mulVec, ← Units.val_mul, mulVecLin_apply, ← e₁, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
          Subgroup.coe_mul, Subgroup.coe_inv] using this⟩)
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨ω, rfl⟩ := (group_member_preserves_form m.1).1
  refine Exists.imp (fun τ p => ⟨p.1, by rw [mulVecLin_one, Submodule.map_id], by simpa only [one_mulVec] using p.2⟩)
    ((multiplicative_jordan_chevalley Γ fun x => ?_).ge (Subgroup.mem_top ⟨ω, m⟩))
  obtain ⟨τ, p, g, m, k, q⟩ := h _ (make_tuple x)
  obtain ⟨v, e₂⟩ := (A _ m).1
  refine ⟨⟨v * u⁻¹, ?_, ?_⟩, τ, p, fun ν t => ?_⟩
  · have := group_conjugation_closure ha' (mul_mem m (group_member_inv_preserves_form m₁))
    rwa [Units.val_mul, coe_units_inv, e₁, e₂, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, ← mul_assoc a, (scaled_sequence_is_cauchy ha.1).1, one_mul,
      ← mul_assoc, mul_assoc a']
  · rw [Units.val_mul, map_mul', coe_units_inv, e₁, e₂, map_inv' (A _ m₁).1 k₁, k]
  · have := q _ (eigenspace_map_preservation (preserves_form_inv (A _ m)) l (map_inv' (A _ m).1 k) t)
    simpa only [← e₂, ← coe_units_inv, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, Subgroup.coe_mul,
      Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_assoc] using this

end almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
