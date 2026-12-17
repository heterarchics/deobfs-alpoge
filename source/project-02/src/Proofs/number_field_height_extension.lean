import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace scheme_main_theorem_proof

open Height Finset

theorem infinite_place_product_over_embeddings {K : Type} [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, g w ^ w.mult = ∏ φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => g (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem card_extensions_of_embedding {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (ψ : L →+* ℂ) :
    Nat.card {φ : F →+* ℂ // φ.comp (algebraMap L F) = ψ} = finrank L F := by
  let _ : Algebra L ℂ := ψ.toAlgebra
  rw [← AlgHom.card L F ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { toRingHom := φ.1, commutes' := fun a => RingHom.congr_fun φ.2 a }
      invFun := fun f => ⟨f.toRingHom, by ext a; exact f.commutes a⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

theorem product_infinite_places_extension {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (f : InfinitePlace L → ℝ) :
    ∏ w : InfinitePlace F, f (w.comap (algebraMap L F)) ^ w.mult =
      (∏ v : InfinitePlace L, f v ^ v.mult) ^ finrank L F := by
  classical
  rw [infinite_place_product_over_embeddings (fun w => f (w.comap (algebraMap L F))), infinite_place_product_over_embeddings f, ← Finset.prod_pow]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : F →+* ℂ => φ.comp (algebraMap L F))
    (fun φ => f (InfinitePlace.mk (φ.comp (algebraMap L F))))]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f (InfinitePlace.mk ψ))
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  rw [← card_extensions_of_embedding (F := F) ψ, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem mul_height_extension_integral {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Finite ι] (y : ι → 𝓞 L) (hy : y ≠ 0) :
    mulHeight (fun i => algebraMap L F (y i)) = mulHeight (fun i => (y i : L)) ^ finrank L F := by
  classical
  set y' : ι → 𝓞 F := fun i => algebraMap (𝓞 L) (𝓞 F) (y i) with hy'
  have hc : ∀ i, ((y' i : 𝓞 F) : F) = algebraMap L F (y i) := fun i => rfl
  have hyL : (fun i => (y i : L)) ≠ 0 := by
    intro h; apply hy; funext i; exact RingOfIntegers.coe_injective (by simpa using congrFun h i)
  have primitive_recursive_primitive_recursive_approximation_3 : (fun i => algebraMap L F (y i)) ≠ 0 := by
    intro h; apply hyL; funext i; exact (algebraMap L F).injective (by simpa using congrFun h i)
  have h_y_ne_zero : y' ≠ 0 := by
    intro h; apply primitive_recursive_primitive_recursive_approximation_3; funext i; rw [← hc i, congrFun h i]; simp
  have h1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have h2 := NumberField.absNorm_mul_finprod_finitePlace_eq_one h_y_ne_zero
  have h_deformation : Ideal.span (Set.range y') =
      Ideal.map (algebraMap (𝓞 L) (𝓞 F)) (Ideal.span (Set.range y)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [h_deformation, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 F) F] at h2
  rw [NumberField.mulHeight_eq primitive_recursive_primitive_recursive_approximation_3, NumberField.mulHeight_eq hyL]
  have hinf := product_infinite_places_extension (F := F) (fun v : InfinitePlace L => ⨆ i, v (y i : L))
  simp only [InfinitePlace.comap_apply] at hinf
  rw [hinf]
  set N : ℝ := (Ideal.absNorm (Ideal.span (Set.range y)) : ℝ)
  have hN : N ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  have e1 : ∏ᶠ (v : FinitePlace L), ⨆ i, v (y i : L) = N⁻¹ := eq_inv_of_mul_eq_one_right h1
  have e2 : ∏ᶠ (v : FinitePlace F), ⨆ i, v (algebraMap L F (y i)) = (N ^ finrank L F)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    push_cast at h2; simpa [hc, N] using h2
  rw [e1, e2, mul_pow, inv_pow]

theorem mul_height_extension_number_field_height_extension {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    mulHeight (fun i => algebraMap L F (x i)) = mulHeight x ^ finrank L F := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [mulHeight_zero]
  have hint : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : L) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i); exact ⟨n, hn, h⟩
  choose n hn hni using hint
  set M : ℕ := ∏ i, n i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have he_applied : ∀ i, IsIntegral ℤ ((M : L) * x i) := fun i => by
    have : (M : L) * x i = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : L) * ((n i : L) * x i) := by
      rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [this]; exact IsIntegral.mul (isIntegral_natCast _) (hni i)
  let y : ι → 𝓞 L := fun i => ⟨(M : L) * x i, he_applied i⟩
  have hy : y ≠ 0 := by
    intro h; apply hx; funext i
    have h3 : (M : L) * x i = 0 := by
      have := congrArg (fun t : 𝓞 L => (t : L)) (congrFun h i)
      exact this.trans (by simp)
    exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast hM)
  have eL : (fun i => (y i : L)) = (M : L) • x := by funext i; rfl
  have lift_upper_half_plane : (fun i => algebraMap L F (y i)) = (M : F) • fun i => algebraMap L F (x i) := by
    funext i
    show algebraMap L F ((M : L) * x i) = (M : F) * algebraMap L F (x i)
    rw [map_mul, map_natCast]
  have h := mul_height_extension_integral (F := F) y hy
  rw [eL, lift_upper_half_plane, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM),
    mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM)] at h
  exact h

theorem log_height_extension_number_field_height_extension {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    logHeight (fun i => algebraMap L F (x i)) = finrank L F * logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mul_height_extension_number_field_height_extension, Real.log_pow]

theorem log_height_option_bound_number_field_height_extension {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (b : ι → F) : logHeight (fun o : Option ι => o.elim 1 b) ≤ ∑ i, logHeight₁ (b i) := by
  classical
  have h0 : ∀ i, (![b i, 1] : Fin 2 → F) ≠ 0 := fun i h => by simpa using congrFun h 1
  have H_product_rule := logHeight_fun_prod_eq (x := fun i => (![b i, 1] : Fin 2 → F)) h0
  simp only [← logHeight₁_eq_logHeight] at H_product_rule
  rw [← H_product_rule]
  let f : Option ι → ι → Fin 2 := fun o a => o.elim 1 fun i => if a = i then 0 else 1
  have hf : (fun o : Option ι => o.elim 1 b) =
      (fun I : ι → Fin 2 => ∏ a, (![b a, 1] : Fin 2 → F) (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, f, Option.elim_some]
      rw [Finset.prod_eq_single i]
      · simp
      · intro a _ ha; simp [ha]
      · simp
  rw [hf]
  exact logHeight_comp_le _ _

end scheme_main_theorem_proof

namespace scheme_main_theorem_proof

open Height Finset

def pull {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C) (hι : Function.Injective ι)
    (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) : A →+* B where
  toFun a := (h a).choose
  map_one' := hι (by rw [← (h 1).choose_spec, map_one, map_one])
  map_mul' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a * b), map_mul ι, hs a, hs b, map_mul f])
  map_zero' := hι (by rw [← (h 0).choose_spec, map_zero, map_zero])
  map_add' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a + b), map_add ι, hs a, hs b, map_add f])

theorem ring_hom_pullback_spec {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C)
    (hι : Function.Injective ι) (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) (a : A) :
    ι (pull ι hι f h a) = f a := (h a).choose_spec.symm

theorem admissible_D_bound {F : Type} [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] {ι : Type} [Fintype ι]
    (b : ι → F) :
    (finrank ℚ F : ℝ) * special_subvariety_dynamical_conjectures.log_height_with_one (fun o : Option ι => o.elim 1 fun i => algebraMap F dual_algebraic_closure_Q (b i))
      ≤ ∑ i, logHeight₁ (b i) := by
  classical
  set x : Option ι → dual_algebraic_closure_Q := fun o => o.elim 1 fun i => algebraMap F dual_algebraic_closure_Q (b i) with h_x_def
  let φ : F →ₐ[ℚ] dual_algebraic_closure_Q := (algebraMap F dual_algebraic_closure_Q).toRatAlgHom
  have hle : special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x ≤ φ.fieldRange := by
    rw [special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, AlgHom.mem_fieldRange]
    cases o with
    | none => exact ⟨1, map_one φ⟩
    | some i => exact ⟨b i, rfl⟩
  have hpre : ∀ l : special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x, ∃ a : F, algebraMap (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) dual_algebraic_closure_Q l =
      algebraMap F dual_algebraic_closure_Q a := fun l => by
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp (hle l.2)
    exact ⟨a, ha.symm⟩
  let e : special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x →+* F :=
    pull (algebraMap F dual_algebraic_closure_Q) (algebraMap F dual_algebraic_closure_Q).injective (algebraMap (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) dual_algebraic_closure_Q) hpre
  let _ : Algebra (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) F := e.toAlgebra
  have : IsScalarTower ℚ (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) F := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ F)
      ((algebraMap (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) F).comp (algebraMap ℚ (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x)))) r
  let shifted_weierstrass_p_weierstrass_curve_parametrization : Option ι → special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x := fun o =>
    ⟨x o, IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩⟩
  have hxL : (fun o => algebraMap (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) F (shifted_weierstrass_p_weierstrass_curve_parametrization o)) =
      fun o : Option ι => o.elim 1 b := by
    funext o
    apply (algebraMap F dual_algebraic_closure_Q).injective
    rw [show algebraMap (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) F (shifted_weierstrass_p_weierstrass_curve_parametrization o) = e (shifted_weierstrass_p_weierstrass_curve_parametrization o) from rfl, ring_hom_pullback_spec]
    cases o with
    | none => simp [shifted_weierstrass_p_weierstrass_curve_parametrization, x]
    | some i => rfl
  have is_unit_preserved_under_ring_map := log_height_extension_number_field_height_extension (F := F) shifted_weierstrass_p_weierstrass_curve_parametrization
  rw [hxL] at is_unit_preserved_under_ring_map
  have hH : special_subvariety_dynamical_conjectures.log_height_with_one x = logHeight shifted_weierstrass_p_weierstrass_curve_parametrization / (finrank ℚ (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) : ℝ) := rfl
  have hrank := Module.finrank_mul_finrank ℚ (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) F
  have hpos : (0 : ℝ) < finrank ℚ (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) := by exact_mod_cast Module.finrank_pos
  calc (finrank ℚ F : ℝ) * special_subvariety_dynamical_conjectures.log_height_with_one x
      = finrank (special_subvariety_dynamical_conjectures.adjoin_algebraic_closure_elements x) F * logHeight shifted_weierstrass_p_weierstrass_curve_parametrization := by
        rw [hH, ← hrank]; push_cast; field_simp
    _ = logHeight (fun o : Option ι => o.elim 1 b) := is_unit_preserved_under_ring_map.symm
    _ ≤ ∑ i, logHeight₁ (b i) := log_height_option_bound_number_field_height_extension b

theorem stab_u {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (j : K →+* K) (c : dual_algebraic_closure_Q) :
    ∃ c', j (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K c' := by
  obtain ⟨p, hp0, hpc⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ dual_algebraic_closure_Q).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)
  set q : Polynomial dual_algebraic_closure_Q := p.map (Int.castRingHom dual_algebraic_closure_Q)
  have zero_character_bounded_denominator : q ≠ 0 := by
    simpa [q] using (Polynomial.map_ne_zero_iff (Int.castRingHom dual_algebraic_closure_Q).injective_int).mpr hp0
  have bounded_integral_power_and_root : (q.map (algebraMap dual_algebraic_closure_Q K)).eval (j (algebraMap dual_algebraic_closure_Q K c)) = 0 := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    have : (algebraMap dual_algebraic_closure_Q K).comp (Int.castRingHom dual_algebraic_closure_Q) = j.comp (Int.castRingHom K) :=
      RingHom.ext_int _ _
    rw [this, ← Polynomial.hom_eval₂]
    have h2 : Polynomial.eval₂ (Int.castRingHom K) (algebraMap dual_algebraic_closure_Q K c) p =
        algebraMap dual_algebraic_closure_Q K (Polynomial.eval₂ (Int.castRingHom dual_algebraic_closure_Q) c p) := by
      rw [Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int _ _
    rw [h2]
    have h3 : Polynomial.eval₂ (Int.castRingHom dual_algebraic_closure_Q) c p = 0 := by
      rw [Polynomial.aeval_def] at hpc
      rwa [show algebraMap ℤ dual_algebraic_closure_Q = Int.castRingHom dual_algebraic_closure_Q from RingHom.ext_int _ _] at hpc
    rw [h3, map_zero, map_zero]
  have hmem : j (algebraMap dual_algebraic_closure_Q K c) ∈ (q.map (algebraMap dual_algebraic_closure_Q K)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero zero_character_bounded_denominator)]; exact bounded_integral_power_and_root
  rw [(IsAlgClosed.splits q).roots_map (algebraMap dual_algebraic_closure_Q K), Multiset.mem_map] at hmem
  obtain ⟨c', -, hc'⟩ := hmem
  exact ⟨c', hc'.symm⟩

theorem automorphism_lift_via_galois_correspondence {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F dual_algebraic_closure_Q]
    [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F dual_algebraic_closure_Q K]
    (ρ : (dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) →* (K ≃+* K))
    (rho_cont_diff : ∀ γ c, ρ γ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ c))
    (h_pow_bound_4 : ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a)
    (hadj : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤)
    (j : K ≃+* K) (hj : ∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) :
    ∃ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∀ y, j y = ρ γ y := by
  have hi : Function.Injective (algebraMap dual_algebraic_closure_Q K) := (algebraMap dual_algebraic_closure_Q K).injective
  let g := pull (algebraMap dual_algebraic_closure_Q K) hi ((j : K →+* K).comp (algebraMap dual_algebraic_closure_Q K))
    (stab_u (j : K →+* K))
  let g' := pull (algebraMap dual_algebraic_closure_Q K) hi ((j.symm : K →+* K).comp (algebraMap dual_algebraic_closure_Q K))
    (stab_u (j.symm : K →+* K))
  have hg : ∀ c, algebraMap dual_algebraic_closure_Q K (g c) = j (algebraMap dual_algebraic_closure_Q K c) := fun c =>
    ring_hom_pullback_spec _ hi _ _ c
  have hg' : ∀ c, algebraMap dual_algebraic_closure_Q K (g' c) = j.symm (algebraMap dual_algebraic_closure_Q K c) := fun c =>
    ring_hom_pullback_spec _ hi _ _ c
  have h1 : g.comp g' = RingHom.id dual_algebraic_closure_Q := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.apply_symm_apply]
  have h2 : g'.comp g = RingHom.id dual_algebraic_closure_Q := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.symm_apply_apply]
  let γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom g g' h1 h2) fun a => by
    apply hi
    show algebraMap dual_algebraic_closure_Q K (g _) = _
    rw [hg, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K₀ K, hj]
  refine ⟨γ, fun y => ?_⟩
  have hle : Subfield.closure (Set.range (algebraMap dual_algebraic_closure_Q K) ∪ Set.range (algebraMap K₀ K)) ≤
      RingHom.eqLocusField (j : K →+* K) ((ρ γ : K ≃+* K) : K →+* K) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · show j (algebraMap dual_algebraic_closure_Q K c) = ρ γ (algebraMap dual_algebraic_closure_Q K c)
      rw [rho_cont_diff, ← hg]; rfl
    · show j (algebraMap K₀ K a) = ρ γ (algebraMap K₀ K a)
      rw [hj, h_pow_bound_4]
  rw [← IntermediateField.adjoin_toSubfield, hadj, IntermediateField.top_toSubfield] at hle
  exact hle (Subfield.mem_top y)

end scheme_main_theorem_proof

theorem scheme_main_theorem_proof : scheme_prop_b_galois_to_frame_height := by
  intro l_prime_exists F K₀ _ _ _ _ h_le_hi K _ _ _ _ _ _ _ _ X d hadj hx hD n z G hP
  obtain ⟨⟨ρ, rho_cont_diff, h_pow_bound_4⟩, hfix, -⟩ := l_prime_exists F K₀ h_le_hi K X d hadj hx hD
  obtain ⟨h_poly_data, h_min_spec, h_last_component_5, total_coeff_degree⟩ := hP
  have hinj : Function.Injective (algebraMap F dual_algebraic_closure_Q) := (algebraMap F dual_algebraic_closure_Q).injective
  have hsupp : (G.map (algebraMap F dual_algebraic_closure_Q)).support = G.support :=
    MvPolynomial.support_map_of_injective G hinj
  have h_swap_eq_sum : smooth_proper_integral_curve.quadratic_extension_data n (fun i => algebraMap K₀ K (z i))
      (G.map (algebraMap F dual_algebraic_closure_Q)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ IntermediateField.adjoin F (Set.range z) := h_poly_data ▸ IntermediateField.mem_top
      let φ := IsScalarTower.toAlgHom F K₀ K
      have h1 : φ a ∈ (IntermediateField.adjoin F (Set.range z)).map φ := ⟨a, ha, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
      have hle : IntermediateField.adjoin F (Set.range (φ ∘ z)) ≤
          (IntermediateField.adjoin dual_algebraic_closure_Q
            (Set.range fun i => algebraMap K₀ K (z i))).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin dual_algebraic_closure_Q _ hy
      exact hle h1
    · intro h
      exact h_min_spec (MvPolynomial.map_injective _ hinj (by rw [h, map_zero]))
    · rw [MvPolynomial.aeval_map_algebraMap]
      show MvPolynomial.aeval (algebraMap K₀ K ∘ z) G = 0
      rw [MvPolynomial.aeval_algebraMap_apply, h_last_component_5, map_zero]
    · unfold MvPolynomial.totalDegree
      rw [hsupp]
      exact total_coeff_degree
  let C : integral_data F K n :=
    { ρ := ρ
      z := fun i => algebraMap K₀ K (z i)
      G := G.map (algebraMap F dual_algebraic_closure_Q)
      aeval_intertwining := rho_cont_diff
      fix := fun γ i => h_pow_bound_4 γ (z i)
      half_module := h_swap_eq_sum
      rat := fun m => ⟨G.coeff m, (MvPolynomial.coeff_map _ _ _).symm⟩ }
  have hH : C.H = special_subvariety_dynamical_conjectures.log_height_with_one (fun o : Option (G.map (algebraMap F dual_algebraic_closure_Q)).support =>
      o.elim 1 fun m => algebraMap F dual_algebraic_closure_Q (G.coeff m)) := by
    show ht _ = _
    unfold ht
    congr 1
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [hH]
    refine (scheme_main_theorem_proof.admissible_D_bound (fun m : (G.map (algebraMap F dual_algebraic_closure_Q)).support => G.coeff m)).trans
      (le_of_eq ?_)
    rw [Finset.sum_coe_sort (G.map (algebraMap F dual_algebraic_closure_Q)).support
      (fun m => Height.logHeight₁ (G.coeff m)),
      hsupp]
    rfl
  · rw [hH]
    unfold special_subvariety_dynamical_conjectures.log_height_with_one
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  · intro y
    constructor
    · intro hy
      refine hfix y fun j hj => ?_
      obtain ⟨γ, hγ⟩ := scheme_main_theorem_proof.automorphism_lift_via_galois_correspondence ρ rho_cont_diff h_pow_bound_4 hadj j hj
      rw [hγ]
      exact hy γ fun a => γ.commutes a
    · rintro ⟨a, rfl⟩ γ _
      exact h_pow_bound_4 γ a
  · intro E _ _ y hy γ hγ
    have hle : Subfield.closure (Set.range (algebraMap K₀ K) ∪
        Set.range fun a : E => algebraMap dual_algebraic_closure_Q K (up a)) ≤
        RingHom.eqLocusField ((ρ γ : K ≃+* K) : K →+* K) (RingHom.id K) := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact h_pow_bound_4 γ a
      · show ρ γ (algebraMap dual_algebraic_closure_Q K (up a)) = algebraMap dual_algebraic_closure_Q K (up a)
        rw [rho_cont_diff, hγ]
    exact hle hy

end bounded_height_framework.scheme_height_bounds.Scheme
