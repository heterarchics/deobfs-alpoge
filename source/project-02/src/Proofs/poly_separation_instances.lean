module
public import Proofs.torus_quotient_separation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace subtraction_law_exists
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)

theorem multivariate_polynomial_separation (b b' : Fin (r + 1)) :
    ∃ H : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k,
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.tree_truncation_data L) x y, T.compatibility_condition_extension_data_boundedness P x → T.compatibility_condition_extension_data_boundedness Q y →
        (T.good_parametrization_structure b → T.good_parametrization_structure b' → x b ≠ 0 → y b' ≠ 0 → ∃ j l, aeval (Sum.elim x y) (H j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (H j l) ≠ 0 → T.compatibility_condition_extension_data_boundedness (P - Q) fun l => aeval (Sum.elim x y) (H j l) := by
  by_cases hc : T.good_parametrization_structure b ∧ T.good_parametrization_structure b'
  swap
  · refine ⟨0, fun L _ _ P Q x y _ _ => ⟨fun h h' => absurd ⟨h, h'⟩ hc, fun j l h => ?_⟩⟩
    simp at h
  obtain ⟨hb, hb'⟩ := hc
  let A := MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ torus_ideal ρ b b'
  obtain ⟨P₀, hP₀⟩ := left_torus_point_exists T (b' := b') hb
  obtain ⟨Q₀, prod_monic⟩ := right_torus_point_exists T (b := b) hb'
  choose J left_kernel_of_one_minus_eps using T.isOpen (P₀ - Q₀)
  have htop : (⨆ j ∈ (Finset.univ : Finset (Fin (r + 1))), J j) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    letI : Field (A ⧸ m) := Ideal.Quotient.field m
    obtain ⟨j, z, hz⟩ := T.cover (T.map (Ideal.Quotient.mkₐ k m) (P₀ - Q₀))
    have h1 := (left_kernel_of_one_minus_eps j (A ⧸ m) (Ideal.Quotient.mkₐ k m)).mp ⟨z, hz⟩
    have h_in_restrict_support : J j ≤ m := le_trans (le_iSup₂_of_le j (Finset.mem_univ j) le_rfl) hle
    have h2 : (J j).map (Ideal.Quotient.mkₐ k m) = ⊥ := by
      refine le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr fun t ht => ?_)
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h_in_restrict_support ht)]
    rw [h2] at h1
    exact bot_ne_top h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum J (1 : A)).mp (htop ▸ Submodule.mem_top)
  let g : Fin (r + 1) → A := fun j => (μ j : A)
  have hsum : ∑ j, g j = 1 := hμ
  have hloc : ∀ j, ∃ (N : ℕ) (z : Fin (r + 1) → A), ∀ {L : Type} [Field L] [Algebra k L] (f : A →ₐ[k] L),
      f (g j) ≠ 0 → T.solution_point_data (T.map f (P₀ - Q₀)) j fun l => f (z l) / f (g j) ^ N := by
    intro j
    let S := Localization.Away (g j)
    obtain ⟨w, hw⟩ := (left_kernel_of_one_minus_eps j S (IsScalarTower.toAlgHom k A S)).mpr
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (μ j).2)
        (by rw [IsScalarTower.coe_toAlgHom']; exact IsLocalization.Away.algebraMap_isUnit (S := S) (g j)))
    obtain ⟨⟨c, hc⟩, h_aeval_eq_submodule⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (g j)) w
    obtain ⟨N, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hc
    choose z hz using fun l => RingHom.mem_rangeS.mp (h_aeval_eq_submodule l)
    refine ⟨N, z, fun {L} _ _ f hf => ?_⟩
    let φ : S →ₐ[k] L := IsLocalization.Away.liftAlgHom (S := S) (g j) (f := f) (isUnit_iff_ne_zero.mpr hf)
    have hφ : ∀ t, φ (algebraMap A S t) = f t := fun t => by simp [φ]
    have h := T.divisibility_condition_sigma_equiv φ hw
    rw [T.map_map, show φ.comp (IsScalarTower.toAlgHom k A S) = f from AlgHom.ext fun t => by simp [hφ]] at h
    convert h using 2 with l
    have e := congrArg φ (hz l)
    rw [hφ, Algebra.smul_def, map_mul, hφ, map_pow] at e
    rw [e]
    field_simp
  choose N z hz using hloc
  choose g' hg' using fun j => Ideal.Quotient.mk_surjective (g j)
  choose z' hz' using fun j l => Ideal.Quotient.mk_surjective (z j l)
  choose D₀ hH using fun t : Fin (r + 1) × Fin (r + 1) => exists_divisor_aeval_factorization b b' (g' t.1 * z' t.1 t.2)
  let D := Finset.univ.sup D₀
  choose H h_witness_31 using fun t => hH t D (Finset.le_sup (Finset.mem_univ t))
  refine ⟨fun j l => X (Sum.inl b) * X (Sum.inr b') * H (j, l), fun L _ _ P Q x y hP hQ => ?_⟩
  have key : x b ≠ 0 → y b' ≠ 0 → ∃ f : A →ₐ[k] L, T.map f (P₀ - Q₀) = P - Q ∧ ∀ j l,
      aeval (Sum.elim x y) (X (Sum.inl b) * X (Sum.inr b') * H (j, l)) =
        (x b * y b' * (x b * y b') ^ D) * (f (g j) * f (z j l)) := by
    intro hx hy
    have hPb := normalize_nonzero_coordinate_torus_quotients_and_separation T hP hb hx
    have hQb := normalize_nonzero_coordinate_torus_quotients_and_separation T hQ hb' hy
    let f := torus_quotient_lift (ρ := ρ) b b' ((x b)⁻¹ • x) ((y b')⁻¹ • y) (T.valuation_condition_equiv_invariance hPb).1 (T.valuation_condition_equiv_invariance hQb).1
      (T.valuation_condition_equiv_invariance hPb).2 (T.valuation_condition_equiv_invariance hQb).2
    have hf : ∀ q, f (Ideal.Quotient.mk _ q) = aeval (Sum.elim ((x b)⁻¹ • x) ((y b')⁻¹ • y)) q := fun q => rfl
    refine ⟨f, ?_, fun j l => ?_⟩
    · have h1 := T.divisibility_condition_sigma_equiv f hP₀
      have h2 := T.divisibility_condition_sigma_equiv f prod_monic
      simp only [hf, aeval_X, Sum.elim_inl, Sum.elim_inr] at h1 h2
      rw [map_sub, T.ext h1 hPb, T.ext h2 hQb]
    · rw [map_mul, map_mul, aeval_X, aeval_X, h_witness_31 (j, l) L x y hx hy, ← hg' j, ← hz' j l, hf, hf, ← map_mul]
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
  refine ⟨fun _ _ hx hy => ?_, fun j l kernel_nonzero => ?_⟩
  · obtain ⟨f, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := key hx hy
    have hs : ∑ j, f (g j) ≠ 0 := by rw [← map_sum, hsum, map_one]; exact one_ne_zero
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨j, j, ?_⟩
    simp only [homogeneous_form_eval_diophantine_approximation_main_2]
    have h1 := (T.valuation_condition_equiv_invariance (hz j f hj)).1
    have h_val_cj_eq_cprime : f (z j j) ≠ 0 := fun h0 => by rw [h0, zero_div] at h1; exact zero_ne_one h1
    have hc : x b * y b' * (x b * y b') ^ D ≠ 0 := by positivity
    exact mul_ne_zero hc (mul_ne_zero hj h_val_cj_eq_cprime)
  · have hx : x b ≠ 0 := fun h0 => kernel_nonzero (by simp [h0])
    have hy : y b' ≠ 0 := fun h0 => kernel_nonzero (by simp [h0])
    obtain ⟨f, w_homogeneous, homogeneous_form_eval_diophantine_approximation_main_2⟩ := key hx hy
    simp only [homogeneous_form_eval_diophantine_approximation_main_2] at kernel_nonzero ⊢
    have h_gj_eq_zero : f (g j) ≠ 0 := fun h0 => kernel_nonzero (by simp [h0])
    have h_val_cj_eq_cprime := hz j f h_gj_eq_zero
    rw [w_homogeneous] at h_val_cj_eq_cprime
    have hc : x b * y b' * (x b * y b') ^ D ≠ 0 := by positivity
    convert scale_weighted_homogeneous_point T h_val_cj_eq_cprime (u := x b * y b' * (x b * y b') ^ D * f (g j) * f (g j) ^ N j)
      (by positivity) using 1
    ext l
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

end subtraction_law_exists

theorem multivariate_polynomial_separation_instance : subtraction_law_exists := by
  intro k _ r ι ρ T
  choose H hH using fun t : Fin (r + 1) × Fin (r + 1) => subtraction_law_exists.multivariate_polynomial_separation T t.1 t.2
  let e := Fintype.equivFin (Fin (r + 1) × Fin (r + 1) × Fin (r + 1))
  refine ⟨Fintype.card (Fin (r + 1) × Fin (r + 1) × Fin (r + 1)),
    fun i => H ((e.symm i).1, (e.symm i).2.1) (e.symm i).2.2,
    fun L _ _ P Q x y hP hQ => ⟨?_, fun i l h => (hH _ L P Q x y hP hQ).2 _ l h⟩⟩
  obtain ⟨b, hxb, hPb⟩ := hP
  obtain ⟨b', hyb, hQb⟩ := hQ
  obtain ⟨j, l, h⟩ := (hH (b, b') L P Q x y ⟨b, hxb, hPb⟩ ⟨b', hyb, hQb⟩).1 (T.affine_open_contains_evaluation_range hPb) (T.affine_open_contains_evaluation_range hQb)
    hxb hyb
  exact ⟨e (b, b', j), l, by simpa using h⟩

end valuation_height_bounds_3.derivation_height_main
