module
public import Proofs.etale_away_localization
public import Proofs.etale_localization

@[expose] public section

namespace derivation_lift_etale_smooth

variable {A K H : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [CharZero K]
  [Algebra A K] [IsFractionRing A K] [CommRing H] [IsDomain H] [Algebra K H] [Algebra A H]
  [IsScalarTower A K H]

theorem etale_localization_existence {C ι : Type*} [CommRing C] [Algebra A C]
    [Fintype ι] [DecidableEq ι] (φ : C →ₐ[A] H) (hφ : Function.Injective φ)
    (s : Set C) (hfin : s.Finite) (hgen : Algebra.adjoin A s = ⊤) (t : C) (t' : H)
    (ht : φ t * t' = 1) (x : ι → C) (d : ι → Derivation K H H) (w : H)
    (hw : w ∈ Algebra.adjoin K (insert t' (φ '' s)))
    (det_bound_divisibility : w * (Matrix.of fun a j ↦ d a (φ (x j))).det = 1)
    (hs : ∀ y ∈ s, ∀ a, d a (φ y) ∈ Algebra.adjoin K (insert t' (φ '' s)))
    (pred_trace : Algebra.trdeg A C ≤ Fintype.card ι) :
    ∃ a : A, a ≠ 0 ∧ (MvPolynomial.aeval
      (fun i ↦ algebraMap C (Localization.Away (algebraMap A C a * t)) (x i)) :
        MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A C a * t)).toRingHom.Etale := by
  classical
  set C' := Algebra.adjoin K (insert t' (φ '' s)) with hC'
  have h_phi_in_field : ∀ c, φ c ∈ C' := by
    intro c
    have hc : c ∈ Algebra.adjoin A s := hgen ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A K H]
      exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have hdmem : ∀ a c, d a (φ c) ∈ C' := by
    intro a c
    have hc : c ∈ Algebra.adjoin A s := hgen ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem y hy => exact hs y hy a
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A K H, Derivation.map_algebraMap]
      exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz =>
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (h_phi_in_field y) hz) (mul_mem (h_phi_in_field z) hy)
  have hdet' : ∀ M : Matrix ι ι H, (∀ i j, M i j ∈ C') → M.det ∈ C' := by
    intro M hM
    rw [Matrix.det_apply']
    exact Subalgebra.sum_mem _ fun σ _ ↦ mul_mem (intCast_mem _ _)
      (Subalgebra.prod_mem _ fun i _ ↦ hM _ _)
  refine etale_localization_main φ hφ s hfin hgen t t' ht x d w hw det_bound_divisibility ?_ pred_trace
  intro y _ i
  refine hdet' _ fun a j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa [Matrix.updateCol_self] using hdmem a y
  · simpa [Matrix.updateCol_ne hj] using hdmem a (x j)

private lemma div_implies_radical_span {S : Type*} [CommRing S] {v w : S} (hvw : v ∣ w) :
    w ∈ (Ideal.span (Set.range fun _ : Unit ↦ v)).radical := by
  refine Ideal.le_radical ?_
  rw [Set.range_const, Ideal.mem_span_singleton]
  exact hvw

theorem tale_smooth_localization_composite {R C ι σ Φ : Type*} [CommRing R] [CommRing C]
    [Algebra A R] [Algebra A C] [Algebra R C] [IsScalarTower A R C]
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Finite Φ]
    (φ : C →ₐ[A] H) (hφ : Function.Injective φ) (main_result_ref : Function.Injective (algebraMap R C))
    (norm_at_infty : Set R) (h_nonlattice_tuple : norm_at_infty.Finite) (h_adjoin_top_3 : Algebra.adjoin A norm_at_infty = ⊤)
    (gaussian_sum : Set C) (h_nonzero_finite : gaussian_sum.Finite) (h_adjoin_eq_top : Algebra.adjoin A gaussian_sum = ⊤)
    (t : R) (W : Φ → R) (ht : t ∈ (Ideal.span (Set.range W)).radical) (f : Φ → ι → R)
    (u : C) (x : σ → C) (W' : Φ → H) (hW' : ∀ l, φ (algebraMap R C (W l)) * W' l = 1)
    (u' : H) (hu' : φ u * u' = 1)
    (E : Φ → ι → Derivation K H H) (δ : σ → Derivation K H H)
    (h_eq_to_matrix : ∀ l i j, E l i (φ (algebraMap R C (f l j))) = if i = j then 1 else 0)
    (h_taylor_eq : ∀ l i, ∀ y ∈ norm_at_infty, E l i (φ (algebraMap R C y)) ∈
      Algebra.adjoin K (insert (W' l) ((fun r ↦ φ (algebraMap R C r)) '' norm_at_infty)))
    (e_le_c : ∀ l i, ∀ y ∈ gaussian_sum, E l i (φ y) ∈ Algebra.adjoin K (insert (W' l * u') (φ '' gaussian_sum)))
    (h_iterated_derivations : ∀ j r, δ j (φ (algebraMap R C r)) = 0)
    (h_delta_orthogonality : ∀ i j, δ i (φ (x j)) = if i = j then 1 else 0)
    (h_closure_bound_2 : ∀ l j, ∀ y ∈ gaussian_sum, δ j (φ y) ∈ Algebra.adjoin K (insert (W' l * u') (φ '' gaussian_sum)))
    (trdeg_bound_2 : Algebra.trdeg A R ≤ Fintype.card ι)
    (trdeg_bound : Algebra.trdeg A C ≤ (Fintype.card ι + Fintype.card σ : ℕ)) :
    ∃ a : A, a ≠ 0 ∧
      (∀ l, (MvPolynomial.aeval
        (fun i ↦ algebraMap R (Localization.Away (algebraMap A R a * W l)) (f l i)) :
        MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A R a * W l)).toRingHom.Etale) ∧
      Algebra.Smooth A (Localization.Away (algebraMap A R a * t)) ∧
      (MvPolynomial.aeval
        (fun i ↦ algebraMap C (Localization.Away (algebraMap R C (algebraMap A R a * t) * u)) (x i)) :
        MvPolynomial σ R →ₐ[R]
          Localization.Away (algebraMap R C (algebraMap A R a * t) * u)).toRingHom.Etale := by
  classical
  have := Fintype.ofFinite Φ
  have hR : ∀ l, ∃ a : A, a ≠ 0 ∧ (MvPolynomial.aeval
      (fun i ↦ algebraMap R (Localization.Away (algebraMap A R a * W l)) (f l i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A R a * W l)).toRingHom.Etale := by
    intro l
    refine etale_localization_existence (K := K) (φ.comp (IsScalarTower.toAlgHom A R C))
      (hφ.comp main_result_ref) norm_at_infty h_nonlattice_tuple h_adjoin_top_3 (W l) (W' l) (hW' l) (f l) (E l) 1 (one_mem _) ?_ ?_ trdeg_bound_2
    · rw [one_mul]
      convert Matrix.det_one (n := ι) (R := H)
      ext i j
      simp [h_eq_to_matrix, Matrix.one_apply]
    · intro y hy i
      exact h_taylor_eq l i y hy
  have hC : ∀ l, ∃ b : A, b ≠ 0 ∧ (MvPolynomial.aeval
      (fun i ↦ algebraMap C (Localization.Away (algebraMap A C b * (algebraMap R C (W l) * u)))
        (Sum.elim (fun i ↦ algebraMap R C (f l i)) x i)) :
      MvPolynomial (ι ⊕ σ) A →ₐ[A]
        Localization.Away (algebraMap A C b * (algebraMap R C (W l) * u))).toRingHom.Etale := by
    intro l
    refine etale_localization_existence (K := K) φ hφ gaussian_sum h_nonzero_finite h_adjoin_eq_top
      (algebraMap R C (W l) * u) (W' l * u') ?_ _ (Sum.elim (E l) δ) 1 (one_mem _) ?_ ?_ ?_
    · rw [map_mul, mul_mul_mul_comm, hW', hu', one_mul]
    · rw [one_mul]
      have hM : (Matrix.of fun a j ↦ Sum.elim (E l) δ a
          (φ (Sum.elim (fun i ↦ algebraMap R C (f l i)) x j))) =
          Matrix.fromBlocks 1 (Matrix.of fun i j ↦ E l i (φ (x j))) 0 1 := by
        ext (a | a) (j | j) <;> simp [h_eq_to_matrix, h_iterated_derivations, h_delta_orthogonality, Matrix.one_apply]
      rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
    · rintro y hy (i | j)
      · exact e_le_c l i y hy
      · exact h_closure_bound_2 l j y hy
    · rwa [Fintype.card_sum]
  choose a ha h_main_apply using hR
  choose b hb range_bdd_above using hC
  set c : A := ∏ l, a l * b l with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ mul_ne_zero (ha l) (hb l)
  have hac : ∀ l, a l ∣ c := fun l ↦
    (dvd_mul_right (a l) (b l)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have hbc : ∀ l, b l ∣ c := fun l ↦
    (dvd_mul_left (b l) (a l)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have h_transform_set_2 : ∀ l, (MvPolynomial.aeval
      (fun i ↦ algebraMap R (Localization.Away (algebraMap A R c * W l)) (f l i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A R c * W l)).toRingHom.Etale := by
    intro l
    refine etale_aeval_away_localization_transfer (f l) (fun _ : Unit ↦ algebraMap A R (a l) * W l) _
      (div_implies_radical_span (mul_dvd_mul_right (map_dvd _ (hac l)) _)) fun _ ↦ h_main_apply l
  have htc : algebraMap A R c * t ∈
      (Ideal.span (Set.range fun l ↦ algebraMap A R c * W l)).radical := by
    obtain ⟨n, hn⟩ := ht
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn
    refine ⟨n + 1, ?_⟩
    have h1 : algebraMap A R c * t ^ n ∈
        Ideal.span (Set.range fun l ↦ algebraMap A R c * W l) := by
      rw [← hg, Finset.mul_sum]
      refine Ideal.sum_mem _ fun l _ ↦ ?_
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
    have h2 : (algebraMap A R c * t) ^ (n + 1) = (algebraMap A R c ^ n * t) *
        (algebraMap A R c * t ^ n) := by ring
    rw [h2]
    exact Ideal.mul_mem_left _ _ h1
  refine ⟨c, hc0, h_transform_set_2, ?_, ?_⟩
  · exact smooth_of_away_localizations_cover_pointwise _ _ htc fun l ↦ etale_implies_smooth (B := A) _ (h_transform_set_2 l)
  · refine etale_aeval_combined_localization (A := A) _ _ htc f u x h_transform_set_2 fun l ↦ ?_
    refine etale_aeval_away_localization_transfer _
      (fun _ : Unit ↦ algebraMap A C (b l) * (algebraMap R C (W l) * u)) _ ?_ fun _ ↦ range_bdd_above l
    refine div_implies_radical_span ?_
    rw [map_mul, ← mul_assoc, ← IsScalarTower.algebraMap_apply]
    exact mul_dvd_mul_right (mul_dvd_mul_right (map_dvd _ (hbc l)) _) _

end derivation_lift_etale_smooth
