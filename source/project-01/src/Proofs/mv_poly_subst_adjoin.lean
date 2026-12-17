import Proofs.bounded_coeff_dependence

set_option autoImplicit false
noncomputable section
open MvPolynomial IntermediateField
open Filter hiding map
namespace derivation_frame_existence.primcodable_structure
namespace mv_poly_subst_adjoin
theorem vandermonde_smul {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (ψ : A →+* B) (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial.map ψ (subst g F) = subst (g.map ψ) (MvPolynomial.map ψ F) :=
  RingHom.congr_fun (f := (MvPolynomial.map ψ).comp (aeval _ : _ →ₐ[A] _).toRingHom) (g := (aeval _ : _ →ₐ[B] _).toRingHom.comp (MvPolynomial.map ψ))
    (ringHom_ext (by simp) (by simp)) F
theorem Q_a_le_J {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) : subst 1 F = F := by
  simp [subst, Matrix.one_apply, apply_ite]
theorem mem_2 {L M ι : Type} [Field L] [Field M] {_ : Algebra ℚ L} {_ : Algebra ℚ M} (ψ : L →+* M) {τ : ι → L} {c : L} (h : c ∈ adjoin ℚ (Set.range τ)) :
    ψ c ∈ adjoin ℚ (Set.range (ψ ∘ τ)) :=
  (adjoin_le_iff (T := (adjoin ℚ (Set.range (ψ ∘ τ))).comap ψ.toRatAlgHom)).2 (Set.range_subset_iff.2 fun i => subset_adjoin ℚ _ ⟨i, rfl⟩) h
theorem adjoin_algebraic_of_algebraically_independent {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] {_ : Algebra ℚ M} (ψ : L →+* M) {T : IntermediateField ℚ M} (m : ∀ a, ψ (algebraMap K L a) ∈ T) {c : L}
    (h : IsAlgebraic K c) : IsAlgebraic T (ψ c) := (h.isIntegral.map_of_comp_eq ((ψ.comp (algebraMap K L)).codRestrict T m) ψ rfl).isAlgebraic
theorem gen {ι : Type} (y : ι → ℂ) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra K ℂ) (z : ι → K), y = algebraMap K ℂ ∘ z ∧ adjoin ℚ (Set.range z) = ⊤ := by
  refine ⟨Subfield.closure (Set.range y), inferInstance, inferInstance, inferInstance, fun i => ⟨y i, Subfield.subset_closure ⟨i, rfl⟩⟩, rfl, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨x', m, e⟩ := (Subfield.closure_le (t := (adjoin ℚ (Set.range fun i => (⟨y i, Subfield.subset_closure ⟨i, rfl⟩⟩ : Subfield.closure (Set.range y)))).toSubfield.map
    (Subfield.subtype _))).2 (Set.range_subset_iff.2 fun i => ⟨_, subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩) x.2
  exact Subtype.ext e ▸ m
theorem fin {σ A : Type} [CommRing A] (P : MvPolynomial σ A) : (Set.range fun α => P.coeff α).Finite :=
  ((P.support.finite_toSet.image fun α => P.coeff α).insert 0).subset (Set.range_subset_iff.2 fun α => (em (α ∈ P.support)).elim (fun h => .inr ⟨α, h, rfl⟩) fun h => .inl (notMem_support_iff.1 h))
end mv_poly_subst_adjoin

open mv_poly_subst_adjoin in
theorem main_composite_theorem_computable_height_bounds_4 : subst_operational_identities → main_frame_existence_theorem → conditions → transcendence_height_bounds → height_bound_adjoin_top → homogeneous_poly_realization → distance_completeness := by
  intro _ fib sz tr fourier_coefficient coordinate_cell n d N y d3 ny
  obtain ⟨K, _, _, _, z, rfl, top⟩ := gen y
  obtain ⟨ho, sum_is_type_fn, mp⟩ := (coordinate_cell n d N K).1 z
  obtain ⟨G_composition, -, nz⟩ := mp ℂ (algebraMap K ℂ)
  have nz := nz (algebraMap K ℂ).injective ny
  obtain ⟨p, m, τ, f, g, forall_measurable, pair_zero_eq_eq, ga, fr⟩ := fib n d ℚ K (degree_bounded_polynomial z) {Set.range z} d3 ho (sum_is_type_fn nz) (Set.finite_singleton _) fun T e O _ l => by
    subst e
    obtain ⟨-, s, q⟩ := (coordinate_cell n d N O).1 fun i => ⟨z i, l ⟨i, rfl⟩⟩
    exact ⟨_, 1, ⟨_, (q K O.subtype).1.symm, s ((q K O.subtype).2.2 Subtype.val_injective nz)⟩, (Q_a_le_J _).symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ := ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e : subst (g.val.map ψ) (degree_bounded_polynomial (algebraMap K ℂ ∘ z)) = MvPolynomial.map ψ (subst g.val (MvPolynomial.map (algebraMap K _) (degree_bounded_polynomial z))) := by
    rw [vandermonde_smul, MvPolynomial.map_map, hψ, G_composition]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((sz _ ℂ (algebraMap K ℂ ∘ z) _).2 (adjoin_algebraic_of_algebraically_independent (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ mem_2 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (fin _)).2 (Set.forall_mem_range (p := fun c => ∀ᶠ b in atTop, polynomial_data_structure b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
    ((sz _ ℂ (algebraMap K ℂ ∘ τ) _).2 (adjoin_algebraic_of_algebraically_independent ψ (fun a => hψ ▸ mem_2 ψ a.2) (ga α))).1)
  filter_upwards [eventually_ge_atTop p, fourier_coefficient _ K p m z τ f top forall_measurable pair_zero_eq_eq fun O o => by simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O o,
    a1, a2] with b l c u v E
  exact ⟨p, l, _, ((tr _ K ℂ _ E b p z).2 _).2 ⟨τ, rfl, c E⟩, g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e, coeff_map]; exact v _ ⟨α, rfl⟩⟩
end derivation_frame_existence.primcodable_structure
