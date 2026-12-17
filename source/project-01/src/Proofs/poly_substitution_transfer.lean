import Proofs.homogeneous_substitution_finiteness
import Proofs.integral_extension_lift
import Proofs.homogeneous_valuation_transfer
set_option autoImplicit false

noncomputable section
open MvPolynomial
namespace derivation_frame_existence
namespace ideal_dimension_formula
theorem resolution_transfer_to_subfield (K L ι κ : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [Finite κ] (x : ι → K) (T : κ → L)
    (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) : ∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : ι → F),
    (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ∃ (A : Subring L) (ψ : A →+* F),
      (∀ j, T j ∈ A) ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap K L (aeval x P) ∈ A, ψ ⟨_, h⟩ = aeval y P := by
  let R := Algebra.adjoin ℚ (Set.range x)
  have : Algebra.IsAlgebraic R K := ⟨fun a => IntermediateField.isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : IntermediateField.adjoin ℚ (Set.range x)))⟩
  have := Algebra.IsAlgebraic.trans R K L
  obtain ⟨g, r, g_at_base, h⟩ := gl_valuation_lift.finite_set_witnesses_P (R := R) ((algebraMap K L).injective.comp Subtype.val_injective) T
  have e := Algebra.adjoin_range_eq_range_aeval ℚ x
  let π : MvPolynomial ι ℚ →+* R := (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom.codRestrict R fun P => e.ge ⟨P, rfl⟩
  have s : Function.Surjective π := fun a => (e.le a.2).imp fun _ => Subtype.ext
  obtain ⟨u, rfl⟩ := s g
  refine ⟨u, fun z => g_at_base (Subtype.ext z), fun F _ _ _ y k n => ?_⟩
  obtain ⟨φ, hφ⟩ := gl_valuation_lift.factorization_into_roots π s (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] F).toRingHom fun P z => k P (congrArg Subtype.val z)
  obtain ⟨F', A, ψ, f, -, m, v⟩ := h F φ ((hφ u).trans_ne n)
  let l : F' →ₐ[F] F := IsAlgClosed.lift
  exact ⟨A, l.toRingHom.comp ψ, m, fun P => (v (π P)).imp fun _ q => (congrArg l q).trans ((l.commutes _).trans (hφ P))⟩
theorem fin {σ Ω : Type} [CommRing Ω] (D : Finset (σ →₀ ℕ)) (R : D → Multiset Ω) : {P : MvPolynomial σ Ω | (∀ α : D, P.coeff α.1 ∈ R α) ∧ ∀ α ∉ D, P.coeff α = 0}.Finite := by
  refine Set.Finite.of_injOn (f := fun (P : MvPolynomial σ Ω) (α : D) => P.coeff α.1) ?_ ?_ (Set.Finite.pi' fun α => (R α).finite_toSet)
  · exact fun _ m => m.1
  · exact fun P m P' m' e => MvPolynomial.ext _ _ fun α => (em (α ∈ D)).elim (fun a => congrFun e ⟨α, a⟩) fun a => (m.2 α a).trans (m'.2 α a).symm
theorem root_of_mapped_polynomial {A Ω : Type} [CommRing A] [Field Ω] {f : A →+* Ω} {Q : Polynomial A} {z : Ω} (a : f Q.leadingCoeff ≠ 0) (b : Q.eval₂ f z = 0) : z ∈ (Q.map f).roots :=
  Polynomial.mem_roots'.2 ⟨fun e => a ((Polynomial.coeff_map f _).symm.trans (congrArg (Polynomial.coeff · Q.natDegree) e)), (Polynomial.eval_map _ _).trans b⟩
end ideal_dimension_formula
theorem substitution_identities_imply_linear_substitution_finiteness : subst_operational_identities → linear_substitution_finiteness_property := by
  intro pointwise_subset_of_family_eq n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, u0, h⟩ := ideal_dimension_formula.resolution_transfer_to_subfield K (AlgebraicClosure K) (bounded_multi_indices n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ bounded_multi_indices n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun Ω _ _ _ v => ⟨(ideal_dimension_formula.fin (bounded_multi_indices n d) fun α => ((Q α.1).map (aeval v : MvPolynomial (Fin p) ℚ →ₐ[ℚ] Ω).toRingHom).roots).toFinset, fun y hy n0 ratio_le_sum_cross => ?_⟩⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, image_in_domain, hP⟩ := h Ω y hy (left_ne_zero_of_mul n0)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at image_in_domain
  obtain ⟨G, z, hz⟩ := gl_lift_degree_bounds.computable_binary_composition_computable_function_closure_5 pointwise_subset_of_family_eq j (RingHom.id Ω) x y g A ψ image_in_domain.2.1 image_in_domain.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  rw [MvPolynomial.map_id] at hz
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨fun α => ?_, fun α a => by rw [(hz α).2.1, (hz α).2.2 a, map_zero]⟩⟩
  have k := gl_lift_degree_bounds.index_type_constructor j (RingHom.id Ω) ψ hw (right_ne_zero_of_mul n0) image_in_domain.1 hP (z α.1) (hQ α.1).1 (image_in_domain.2.2.2 α.1 α.2) (by
    rw [(hz α.1).1]
    exact (hQ α.1).2)
  obtain rfl : v = fun a => RingHom.id Ω (aeval y (w a) / aeval y u₀) := funext ratio_le_sum_cross
  rw [(hz α.1).2.1]
  exact ideal_dimension_formula.root_of_mapped_polynomial k.1 k.2
end derivation_frame_existence
