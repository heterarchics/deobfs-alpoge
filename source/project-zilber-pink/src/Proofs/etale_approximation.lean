module
public import Proofs.weighted_homogeneous_jacobian
public import Proofs.etale_away_localization
public import Proofs.etale_localization

@[expose] public section

open MvPolynomial

namespace derivation_lift_etale_smooth

private lemma etale_invariant_under_variable_reindexing {A S σ τ : Type*} [CommRing A] [CommRing S] [Algebra A S]
    (e : σ ≃ τ) (y : τ → S) (h : (aeval (y ∘ e) : MvPolynomial σ A →ₐ[A] S).toRingHom.Etale) :
    (aeval y : MvPolynomial τ A →ₐ[A] S).toRingHom.Etale := by
  have hcomp : (aeval y : MvPolynomial τ A →ₐ[A] S) =
      (aeval (y ∘ e) : MvPolynomial σ A →ₐ[A] S).comp (renameEquiv A e.symm).toAlgHom := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp
  have hbij : (renameEquiv A e.symm).toAlgHom.toRingHom.Etale :=
    RingHom.Etale.of_bijective (renameEquiv A e.symm).bijective
  rw [hcomp]
  algebraize [(renameEquiv A e.symm).toAlgHom.toRingHom,
    (aeval (y ∘ e) : MvPolynomial σ A →ₐ[A] S).toRingHom,
    ((aeval (y ∘ e) : MvPolynomial σ A →ₐ[A] S).comp (renameEquiv A e.symm).toAlgHom).toRingHom]
  have : IsScalarTower (MvPolynomial τ A) (MvPolynomial σ A) S := .of_algebraMap_eq' rfl
  exact Algebra.Etale.comp (MvPolynomial τ A) (MvPolynomial σ A) S

theorem main_tale_approximation_theorem {A K H V ι Φ : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] [CommRing H] [IsDomain H]
    [Algebra K H] [Algebra A H] [IsScalarTower A K H] [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Finite Φ] (wt : V → ℕ) (z : V → H) (I : Ideal (MvPolynomial V A))
    (existence_of_differentiable_determinant_function : ∀ G, G ∈ I ↔ aeval z G = 0)
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent wt m G ∈ I)
    (fr : Φ → ι ↪ V) (t : Φ → MvPolynomial V A) (ht : ∀ l, ∃ m, (t l).IsWeightedHomogeneous wt m)
    (t' : Φ → H) (ht' : ∀ l, aeval z (t l) * t' l = 1)
    (d : Φ → ι → Derivation K H H) (w : Φ → H)
    (hw : ∀ l, w l ∈ Algebra.adjoin K (insert (t' l) (Set.range z)))
    (differentiability_of_matrix_determinant : ∀ l, w l * (Matrix.of fun a j ↦ d l a (z (fr l j))).det = 1)
    (hs : ∀ l v i,
      ((Matrix.of fun a j ↦ d l a (z (fr l j))).updateCol i fun a ↦ d l a (z v)).det ∈
        Algebra.adjoin K (insert (t' l) (Set.range z)))
    (pred_trace : Algebra.trdeg A (MvPolynomial V A ⧸ I) ≤ Fintype.card ι) :
    ∃ (a : A) (n : ℕ) (frame : Fin n → Φ)
      (eqn : ∀ α, ((Finset.univ.map (fr (frame α)))ᶜ : Finset V) → MvPolynomial V A)
      (Δ : Fin n → MvPolynomial V A), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ I) ∧ (∀ α, ∃ m, (Δ α).IsWeightedHomogeneous wt m) ∧
      (∀ α, (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset V) ↦
        pderiv (j : V) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, C a * t (frame α) ∣ Δ α) ∧
      (∀ l, C a * t l ∈ (I ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ l, (aeval fun j ↦ algebraMap (MvPolynomial V A ⧸ I)
        (Localization.Away (Ideal.Quotient.mk I (C a * t l))) (Ideal.Quotient.mk I (X (fr l j))) :
          MvPolynomial ι A →ₐ[A]
            Localization.Away (Ideal.Quotient.mk I (C a * t l))).toRingHom.Etale := by
  classical
  have := Fintype.ofFinite Φ
  let φ : (MvPolynomial V A ⧸ I) →ₐ[A] H := Ideal.Quotient.liftₐ I (aeval z) fun G hG ↦ (existence_of_differentiable_determinant_function G).1 hG
  have h_quotient_aeval_eq : ∀ G, φ (Ideal.Quotient.mk I G) = aeval z G := fun G ↦ rfl
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [h_quotient_aeval_eq] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((existence_of_differentiable_determinant_function G).2 hx)
  let s : Set (MvPolynomial V A ⧸ I) := Set.range fun v ↦ Ideal.Quotient.mk I (X v)
  have hgen : Algebra.adjoin A s = ⊤ := by
    have hs' : s = Ideal.Quotient.mkₐ A I '' Set.range X := by
      rw [← Set.range_comp]; rfl
    rw [hs', ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
      AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective A I
  have h_zero_locus_prop : φ '' s = Set.range z := by
    rw [← Set.range_comp]
    ext; simp [h_quotient_aeval_eq]
  have hloc : ∀ l, ∃ a : A, a ≠ 0 ∧ (aeval fun j ↦ algebraMap (MvPolynomial V A ⧸ I)
      (Localization.Away (algebraMap A (MvPolynomial V A ⧸ I) a * Ideal.Quotient.mk I (t l)))
      (Ideal.Quotient.mk I (X (fr l j))) : MvPolynomial ι A →ₐ[A] _).toRingHom.Etale := by
    intro l
    refine etale_localization_main (K := K) φ hφ s (Set.finite_range _) hgen
      (Ideal.Quotient.mk I (t l)) (t' l) (ht' l) (fun j ↦ Ideal.Quotient.mk I (X (fr l j))) (d l)
      (w l) ?_ ?_ ?_ pred_trace
    · rw [h_zero_locus_prop]; exact hw l
    · simpa [h_quotient_aeval_eq] using differentiability_of_matrix_determinant l
    · rintro _ ⟨v, rfl⟩ i
      rw [h_zero_locus_prop]
      simpa [h_quotient_aeval_eq] using hs l v i
  choose a' ha' h_point_eq_2 using hloc
  let a : A := ∏ l, a' l
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ ↦ ha' l
  have h_quotient_mk : ∀ l, Ideal.Quotient.mk I (C a * t l) =
      algebraMap A (MvPolynomial V A ⧸ I) a * Ideal.Quotient.mk I (t l) := fun l ↦ by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
  have h_remainder_9 : ∀ l, (aeval fun j ↦ algebraMap (MvPolynomial V A ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I (C a * t l)))
      (Ideal.Quotient.mk I (X (fr l j))) : MvPolynomial ι A →ₐ[A] _).toRingHom.Etale := by
    intro l
    rw [h_quotient_mk]
    obtain ⟨c, hc⟩ : a' l ∣ a := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    refine etale_aeval_away_localization_transfer _
      (fun _ : Unit ↦ algebraMap A (MvPolynomial V A ⧸ I) (a' l) * Ideal.Quotient.mk I (t l)) _
      (Ideal.le_radical ?_) fun _ ↦ h_point_eq_2 l
    have : algebraMap A (MvPolynomial V A ⧸ I) a * Ideal.Quotient.mk I (t l) =
        algebraMap A (MvPolynomial V A ⧸ I) c *
          (algebraMap A (MvPolynomial V A ⧸ I) (a' l) * Ideal.Quotient.mk I (t l)) := by
      rw [hc, map_mul]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(), rfl⟩)
  have eventually_near_zero : ∀ l, ∃ (n : ℕ) (eqn : Fin n → ((Finset.univ.map (fr l))ᶜ : Finset V) →
      MvPolynomial V A) (Δ : Fin n → MvPolynomial V A),
      (∀ α i, eqn α i ∈ I) ∧ (∀ α, ∃ m, (Δ α).IsWeightedHomogeneous wt m) ∧
      (∀ α, (Matrix.of fun i j : ((Finset.univ.map (fr l))ᶜ : Finset V) ↦
        pderiv (j : V) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, C a * t l ∣ Δ α) ∧ C a * t l ∈ (I ⊔ Ideal.span (Set.range Δ)).radical := by
    intro l
    obtain ⟨m, hm⟩ := ht l
    refine weighted_jacobian_tale_criterion wt I hI _ (C a * t l)
      ((isWeightedHomogeneous_C wt a).mul hm) ?_
    let e : ι ≃ {v // v ∉ ((Finset.univ.map (fr l))ᶜ : Finset V)} :=
      Equiv.ofBijective (fun j ↦ ⟨fr l j, by simp⟩)
        ⟨fun i j h ↦ (fr l).injective (congrArg Subtype.val h), fun ⟨v, boolean_component_weight⟩ ↦ by
          simp only [Finset.mem_compl, not_not, Finset.mem_map, Finset.mem_univ, true_and] at boolean_component_weight
          obtain ⟨j, rfl⟩ := boolean_component_weight
          exact ⟨j, rfl⟩⟩
    exact etale_invariant_under_variable_reindexing e _ (h_remainder_9 l)
  choose n eqn Δ h_separation_6 hhom differentiability_of_matrix_determinant h_deformation hdvd delta_bound_hypothesis using eventually_near_zero
  let E := Fintype.equivFin (Σ l, Fin (n l))
  refine ⟨a, Fintype.card (Σ l, Fin (n l)), fun α ↦ (E.symm α).1,
    fun α ↦ eqn (E.symm α).1 (E.symm α).2, fun α ↦ Δ (E.symm α).1 (E.symm α).2, ha,
    fun α i ↦ h_separation_6 _ _ i, fun α ↦ hhom _ _, fun α ↦ differentiability_of_matrix_determinant _ _, fun α ↦ h_deformation _ _,
    fun α ↦ hdvd _ _, fun l ↦ Ideal.radical_mono (sup_le_sup_left (Ideal.span_mono ?_) I) (delta_bound_hypothesis l),
    h_remainder_9⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨E ⟨l, k⟩, by dsimp only; rw [E.symm_apply_apply]⟩

end derivation_lift_etale_smooth
