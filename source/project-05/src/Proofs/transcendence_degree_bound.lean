module
public import Proofs.derivation_height_basis
public import Proofs.projective_aeval_jacobian
public import Proofs.trans_degree_vanishing_transfer
public import Proofs.fraction_ring_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transcendence_degree_linear_independence
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem linear_independent_from_delta {L : Type} [Field L] {m g : ℕ} {e : Fin m → Fin g → L}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent L e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem linear_indep_scalar_extension {L : Type} [Field L] [Algebra k L] {n g : ℕ} {e : Fin n → Fin g → k}
    (he : LinearIndependent k e) : LinearIndependent L fun i a => algebraMap k L (e i a) := by
  classical
  obtain ⟨m, e', σ, coroot_commutes_with_other_e, hδ, homogeneous_submodule_as_span⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (Submodule.span k (Set.range e))
  have hli : LinearIndependent k e' := linear_independent_from_delta hδ
  have h_deformation : Submodule.span k (Set.range e') = Submodule.span k (Set.range e) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨s, rfl⟩
      exact coroot_commutes_with_other_e s
    · rintro _ ⟨i, rfl⟩
      rw [homogeneous_submodule_as_span _ (Submodule.subset_span ⟨i, rfl⟩)]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hmn : m = n := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card he
    rw [h_deformation, h2] at h1
    simpa using h1.symm
  have h_ring_extension : LinearIndependent L fun s a => algebraMap k L (e' s a) :=
    linear_independent_from_delta (σ := σ) fun s s' => by rw [hδ]; split_ifs <;> simp
  have hN : Submodule.span L (Set.range fun s a => algebraMap k L (e' s a)) ≤
      Submodule.span L (Set.range fun i a => algebraMap k L (e i a)) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (coroot_commutes_with_other_e s)
    have : (fun a => algebraMap k L (e' s a)) = ∑ i, algebraMap k L (c i) • fun a => algebraMap k L (e i a) := by
      rw [← hc]
      funext a
      simp [Finset.sum_apply, Algebra.smul_def]
    show (fun a => algebraMap k L (e' s a)) ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  refine le_antisymm ?_ ((finrank_range_le_card _).trans (by simp))
  calc n = m := hmn.symm
    _ = Module.finrank L (Submodule.span L (Set.range fun s a => algebraMap k L (e' s a))) := by
      rw [finrank_span_eq_card h_ring_extension, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono hN

theorem derivation_sum_decomposition (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l) := by
  have h : ∀ i l, ∃ p, aeval (fun j => ξ j / ξ b) p = Φ.D i (ξ l / ξ b) := fun i l => by
    have := Φ.regular b hb i l
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose d hd using h
  exact ⟨d, fun i l => (hd i l).symm⟩

theorem polynomial_relation_vanishes (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅)
    (tail_in_ball : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (i : Fin Φ.n) (a : Fin ω.g) :
    aeval (fun j => ξ j / ξ b) (∑ l, ω.c a b l * d i l - C (Φ.e i a)) = 0 := by
  have h := (gluing_data_structure_derivation_height_main.derivation_explicit_sum_formula hρ Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds tail_in_ball a (Φ.D i)).symm.trans (Φ.coloring_product_expansion i a)
  simp only [hb, Finset.notMem_empty, if_false, hd] at h
  simp [map_sub, map_sum, map_mul, h]

theorem linear_indep_of_polynomial_evals (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (tail_in_ball : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : def_specialization k (fun j => ξ j / ξ b) x) :
    LinearIndependent L fun i l => aeval x (d i l) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hl : ∀ l, ∑ i, α i * aeval x (d i l) = 0 := fun l => by
    have := congrFun hα l
    simpa [Finset.sum_apply] using this
  have key : ∑ i, α i • (fun a => algebraMap k L (Φ.e i a)) = 0 := by
    funext a
    have hx' : ∀ i, algebraMap k L (Φ.e i a) = ∑ l, aeval x (ω.c a b l) * aeval x (d i l) := fun i => by
      have := hx _ (polynomial_relation_vanishes hρ Φ hb tail_in_ball hd i a)
      simp only [map_sub, map_sum, map_mul, aeval_C, sub_eq_zero] at this
      exact this.symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hx', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    calc ∑ i, α i * (aeval x (ω.c a b l) * aeval x (d i l))
        = aeval x (ω.c a b l) * ∑ i, α i * aeval x (d i l) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hl l, mul_zero]
  have hind : LinearIndependent L fun i a => algebraMap k L (Φ.e i a) :=
    linear_indep_scalar_extension (L := L) Φ.independent
  exact Fintype.linearIndependent_iff.1 hind α key

theorem transcendence_degree_lower_bound_transcendence_degree_linear_independence [CharZero k] (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (tail_in_ball : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (left_kernel_of_one_minus_eps : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (hst : ∀ i, ∀ s ∈ J, ∑ l, d i l * pderiv l s ∈ J) :
    (Φ.n : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (Set.range (variables_in_fraction_ring J))) := by
  have hx : def_specialization k (fun j => ξ j / ξ b) (variables_in_fraction_ring J) := fun q hq =>
    (aeval_vanishes_iff_in_ideal J q).2 (left_kernel_of_one_minus_eps (RingHom.mem_ker.2 hq))
  have h := card_bound_by_transcendence_degree J (fun i l => aeval (variables_in_fraction_ring J) (d i l))
    (linear_indep_of_polynomial_evals hρ Φ hb tail_in_ball hd hx) fun i s hs => by
      have := (aeval_vanishes_iff_in_ideal J _).2 (hst i s hs)
      simpa [map_sum, map_mul, mul_comm] using this
  simpa using h

theorem prime_ideal_kernel_equality [CharZero k] (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (tail_in_ball : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (left_kernel_of_one_minus_eps : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (hst : ∀ i, ∀ s ∈ J, ∑ l, d i l * pderiv l s ∈ J) :
    J ≤ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
  classical
  obtain ⟨t, y', hy'⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := K) Φ.adjoin
  obtain ⟨b', -⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (K := K) hy'
  have alternative_bound_from_bundle_holds : t = Φ.n := by
    have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
    simpa using this
  have h_inr_eq_one : ξ o = 1 := Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1
  have hy_coeff : IntermediateField.adjoin k (Set.range fun j => ξ j / ξ b) = ⊤ := by
    refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
      rw [h_inr_eq_one]
      field_simp
    rw [hl]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have ht : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j => ξ j / ξ b)) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (variables_in_fraction_ring J))) := by
    rw [hy_coeff, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin, alternative_bound_from_bundle_holds]
    exact transcendence_degree_lower_bound_transcendence_degree_linear_independence hρ Φ hb tail_in_ball hd J left_kernel_of_one_minus_eps hst
  intro q hq
  exact RingHom.mem_ker.2 (tensor_product_transcendence_degree.transcendence_degree_polynomial_vanishing_transfer _ _
    (fun q' hq' => (aeval_vanishes_iff_in_ideal J q').2 (left_kernel_of_one_minus_eps (RingHom.mem_ker.2 hq'))) ht q
    ((aeval_vanishes_iff_in_ideal J q).2 hq))

end valuation_height_bounds_4.derivation_height_main.transcendence_degree_linear_independence
